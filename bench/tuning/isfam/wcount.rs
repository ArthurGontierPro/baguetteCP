//! agent-isfam (D-0390): a MEASUREMENT module for VeriPB 3.0.2's general PB watcher, never a checker of
//! record. Counts, per constraint (its first core or derived id, which is baguette's `@c` id), the linear
//! searches of `watched_but_not_contributing` in `update_watch` (general_pb_watcher.rs:283) and the
//! positions they scan, and the rescans of that vector by `reset_not_contributing`. Dumped by prof.rs
//! next to its own totals, to VERIPB_WCOUNT_OUT. Copy to veripb-propagator/src/wcount.rs.
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;

use veripb_formula::prelude::*;

#[derive(Default, Clone)]
pub struct Entry {
    pub searches: u64,
    pub scanned: u64,
    pub max_vec: usize,
    pub resets: u64,
    pub reset_scanned: u64,
    pub len: usize,
    pub maxc: String,
}

thread_local! {
    static W: RefCell<HashMap<usize, Entry>> = RefCell::new(HashMap::new());
    static ON: bool = std::env::var("VERIPB_WCOUNT_OUT").is_ok();
    static CUR: RefCell<u64> = const { RefCell::new(0) };
    static LINES: RefCell<Option<std::io::BufWriter<std::fs::File>>> = RefCell::new(
        std::env::var("VERIPB_WCOUNT_LINES").ok().and_then(|p| std::fs::File::create(p).ok()).map(std::io::BufWriter::new));
}

/// Called by prof.rs after each rule: one 12-byte record (line u32 LE, positions scanned u64 LE)
/// for every rule whose linear searches scanned at least one position, to VERIPB_WCOUNT_LINES.
pub fn line_end(line: usize) {
    let d = CUR.with(|c| std::mem::replace(&mut *c.borrow_mut(), 0));
    if d > 0 {
        LINES.with(|l| {
            if let Some(w) = l.borrow_mut().as_mut() {
                let mut rec = [0u8; 12];
                rec[0..4].copy_from_slice(&(line as u32).to_le_bytes());
                rec[4..12].copy_from_slice(&d.to_le_bytes());
                let _ = w.write_all(&rec);
            }
        })
    }
}

#[inline]
pub fn on() -> bool {
    ON.with(|o| *o)
}

pub fn key(c: &DBConstraint) -> usize {
    let h = c.header.borrow();
    if let Some(&i) = h.core_ids.first() {
        i
    } else if let Some(&i) = h.derived_ids.first() {
        i
    } else {
        usize::MAX
    }
}

pub fn search(k: usize, scanned: usize, vec_len: usize, len: usize, maxc: &dyn Fn() -> String) {
    W.with(|w| {
        let mut w = w.borrow_mut();
        let e = w.entry(k).or_insert_with(|| Entry { len, maxc: maxc(), ..Default::default() });
        e.searches += 1;
        e.scanned += scanned as u64;
        CUR.with(|c| *c.borrow_mut() += scanned as u64);
        if vec_len > e.max_vec {
            e.max_vec = vec_len;
        }
    })
}

pub fn reset(k: usize, vec_len: usize, len: usize, maxc: &dyn Fn() -> String) {
    W.with(|w| {
        let mut w = w.borrow_mut();
        let e = w.entry(k).or_insert_with(|| Entry { len, maxc: maxc(), ..Default::default() });
        e.resets += 1;
        e.reset_scanned += vec_len as u64;
        if vec_len > e.max_vec {
            e.max_vec = vec_len;
        }
    })
}

pub fn dump_env() {
    LINES.with(|l| {
        if let Some(w) = l.borrow_mut().as_mut() {
            let _ = w.flush();
        }
    });
    let Ok(path) = std::env::var("VERIPB_WCOUNT_OUT") else { return };
    W.with(|w| {
        let w = w.borrow();
        let mut v: Vec<(&usize, &Entry)> = w.iter().collect();
        v.sort_by(|a, b| (b.1.scanned + b.1.reset_scanned).cmp(&(a.1.scanned + a.1.reset_scanned)));
        let (mut ts, mut tn, mut tr, mut trs) = (0u64, 0u64, 0u64, 0u64);
        for (_, e) in v.iter() {
            ts += e.scanned;
            tn += e.searches;
            tr += e.resets;
            trs += e.reset_scanned;
        }
        let tmp = format!("{path}.tmp");
        if let Ok(mut f) = std::fs::File::create(&tmp) {
            let _ = writeln!(f, "# constraints {} searches {} scanned {} resets {} reset_scanned {}", v.len(), tn, ts, tr, trs);
            let _ = writeln!(f, "# id\tsearches\tscanned\tmax_vec\tresets\treset_scanned\tterms\tmax_coeff");
            for (k, e) in v.iter().take(2000) {
                let _ = writeln!(f, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", k, e.searches, e.scanned, e.max_vec, e.resets, e.reset_scanned, e.len, e.maxc);
            }
            drop(f);
            let _ = std::fs::rename(&tmp, &path);
        }
    })
}
