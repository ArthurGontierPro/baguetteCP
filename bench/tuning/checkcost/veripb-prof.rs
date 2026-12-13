//! agent-checkcost (baguette D-0386): a MEASUREMENT build of VeriPB 3.0.2 (source d5644ca4).
//! Times every rule the forwards checker executes, by rule kind, and two sub-phases of the
//! unhinted `rup` check (bringing the propagation index up to date, and the propagation itself).
//! Never an oracle: the verdicts are the unmodified checker's, this only reads a clock around them.
//!
//! Environment:
//!   VERIPB_PROF_OUT=<file>    totals so far, rewritten after the first rule that ends 30 s or
//!                             more after the last rewrite, and at the end
//!   VERIPB_PROF_LINES=<file>  one 13-byte record per executed rule: line (u32 LE), kind (u8),
//!                             MICROseconds (u32 LE, saturated), database length (u32 LE)
use std::cell::RefCell;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::{Duration, Instant};

pub const NK: usize = 24;
pub const KIND_NAMES: [&str; NK] = [
    "rup-unhinted",
    "rup-hinted",
    "pol",
    "ia",
    "red",
    "del",
    "comment",
    "sol/soli",
    "obju",
    "conclusion/output/end",
    "header/f",
    "core",
    "set-level",
    "other",
    "", "", "", "", "", "", "", "", "", "",
];
pub const K_RUP: u8 = 0;
pub const K_RUP_H: u8 = 1;
pub const K_POL: u8 = 2;
pub const K_IA: u8 = 3;
pub const K_RED: u8 = 4;
pub const K_DEL: u8 = 5;
pub const K_COMMENT: u8 = 6;
pub const K_SOL: u8 = 7;
pub const K_OBJU: u8 = 8;
pub const K_END: u8 = 9;
pub const K_HEADER: u8 = 10;
pub const K_CORE: u8 = 11;
pub const K_LEVEL: u8 = 12;
pub const K_OTHER: u8 = 13;

pub const NSUB: usize = 4;
pub const SUB_NAMES: [&str; NSUB] = [
    "rup-unhinted: update_propagation_index",
    "rup-unhinted: reverse_unit_propagation_check",
    "del: delete_constraints",
    "",
];

struct Prof {
    ns: [u64; NK],
    cnt: [u64; NK],
    max_ns: [u64; NK],
    max_line: [u64; NK],
    hist_cnt: [[u64; 40]; NK],
    hist_ns: [[u64; 40]; NK],
    sub_ns: [u64; NSUB],
    sub_cnt: [u64; NSUB],
    lines: Option<BufWriter<File>>,
    out: Option<String>,
    start: Instant,
    last_dump: Instant,
    load_ns: u64,
    calls: u64,
    last_line: u64,
    last_db: u64,
}

thread_local! {
    static PROF: RefCell<Option<Prof>> = const { RefCell::new(None) };
}

/// Start the clock; called first thing in `run_checker`.
pub fn init() {
    let out = std::env::var("VERIPB_PROF_OUT").ok();
    let lines = std::env::var("VERIPB_PROF_LINES")
        .ok()
        .and_then(|p| File::create(p).ok())
        .map(|f| BufWriter::with_capacity(1 << 20, f));
    if out.is_none() && lines.is_none() {
        return;
    }
    let now = Instant::now();
    PROF.with(|p| {
        *p.borrow_mut() = Some(Prof {
            ns: [0; NK],
            cnt: [0; NK],
            max_ns: [0; NK],
            max_line: [0; NK],
            hist_cnt: [[0; 40]; NK],
            hist_ns: [[0; 40]; NK],
            sub_ns: [0; NSUB],
            sub_cnt: [0; NSUB],
            lines,
            out,
            start: now,
            last_dump: now,
            load_ns: 0,
            calls: 0,
            last_line: 0,
            last_db: 0,
        })
    });
}

pub fn enabled() -> bool {
    PROF.with(|p| p.borrow().is_some())
}

/// The formula is parsed and the database built: everything up to now is the load.
pub fn loaded() {
    PROF.with(|p| {
        if let Some(p) = p.borrow_mut().as_mut() {
            p.load_ns = p.start.elapsed().as_nanos() as u64;
        }
    });
}

pub fn sub(i: usize, d: Duration) {
    PROF.with(|p| {
        if let Some(p) = p.borrow_mut().as_mut() {
            p.sub_ns[i] += d.as_nanos() as u64;
            p.sub_cnt[i] += 1;
        }
    });
}

pub fn record(line: usize, kind: u8, d: Duration, db_len: usize) {
    PROF.with(|p| {
        if let Some(p) = p.borrow_mut().as_mut() {
            let ns = d.as_nanos() as u64;
            let k = kind as usize;
            p.ns[k] += ns;
            p.cnt[k] += 1;
            if ns > p.max_ns[k] {
                p.max_ns[k] = ns;
                p.max_line[k] = line as u64;
            }
            let b = (64 - ns.leading_zeros() as usize).min(39);
            p.hist_cnt[k][b] += 1;
            p.hist_ns[k][b] += ns;
            p.last_line = line as u64;
            p.last_db = db_len as u64;
            if let Some(w) = p.lines.as_mut() {
                let mut rec = [0u8; 13];
                rec[0..4].copy_from_slice(&(line as u32).to_le_bytes());
                rec[4] = kind;
                rec[5..9].copy_from_slice(&((ns / 1000).min(u32::MAX as u64) as u32).to_le_bytes());
                rec[9..13].copy_from_slice(&(db_len.min(u32::MAX as usize) as u32).to_le_bytes());
                let _ = w.write_all(&rec);
            }
            p.calls += 1;
            if p.last_dump.elapsed().as_secs() >= 30 {
                p.last_dump = Instant::now();
                dump(p, false);
            }
        }
    });
}

pub fn finish() {
    PROF.with(|p| {
        if let Some(p) = p.borrow_mut().as_mut() {
            if let Some(w) = p.lines.as_mut() {
                let _ = w.flush();
            }
            dump(p, true);
        }
    });
}

fn dump(p: &mut Prof, done: bool) {
    let Some(path) = p.out.clone() else { return };
    if let Some(w) = p.lines.as_mut() {
        let _ = w.flush();
    }
    let total = p.start.elapsed().as_nanos() as u64;
    let ruled: u64 = p.ns.iter().sum();
    let mut s = String::new();
    s.push_str(&format!(
        "done\t{}\nelapsed_s\t{:.3}\nload_s\t{:.3}\nrules_s\t{:.3}\nparse_and_rest_s\t{:.3}\nlast_line\t{}\ndb_len\t{}\n",
        done as u8,
        total as f64 * 1e-9,
        p.load_ns as f64 * 1e-9,
        ruled as f64 * 1e-9,
        (total.saturating_sub(ruled).saturating_sub(p.load_ns)) as f64 * 1e-9,
        p.last_line,
        p.last_db
    ));
    for k in 0..NK {
        if p.cnt[k] > 0 {
            s.push_str(&format!(
                "kind\t{}\t{}\t{:.3}\tmax_ms\t{:.3}\tline\t{}\n",
                KIND_NAMES[k],
                p.cnt[k],
                p.ns[k] as f64 * 1e-9,
                p.max_ns[k] as f64 * 1e-6,
                p.max_line[k]
            ));
        }
    }
    for i in 0..NSUB {
        if p.sub_cnt[i] > 0 {
            s.push_str(&format!(
                "sub\t{}\t{}\t{:.3}\n",
                SUB_NAMES[i],
                p.sub_cnt[i],
                p.sub_ns[i] as f64 * 1e-9
            ));
        }
    }
    for k in 0..NK {
        for b in 0..40 {
            if p.hist_cnt[k][b] > 0 {
                s.push_str(&format!(
                    "hist\t{}\t<2^{}ns\t{}\t{:.3}\n",
                    KIND_NAMES[k], b, p.hist_cnt[k][b], p.hist_ns[k][b] as f64 * 1e-9
                ));
            }
        }
    }
    let tmp = format!("{path}.tmp");
    if std::fs::write(&tmp, s).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}
