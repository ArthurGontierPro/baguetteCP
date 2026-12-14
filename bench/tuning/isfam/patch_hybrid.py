# agent-isfam (D-0390): the HYBRID variant of the VeriPB change proposed in D-0390 section 7, applied to a
# pristine copy of 3.0.2 (source d5644ca4): the general PB watcher keeps watched_but_not_contributing as a
# vector, and beside it, only while it holds at least NC_INDEX_MIN literals, a map from each literal to its
# position, so that update_watch removes a literal in O(1) on a long vector and by the same linear search as
# before on a short one. Run: python3 patch_hybrid.py <source root>. Never a checker of record.
import sys
root = sys.argv[1]
p = root + "/veripb-propagator/src/general_pb_watcher.rs"
s = open(p).read()

def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (old, s.count(old))
    s = s.replace(old, new)

rep("""    pub watched_but_not_contributing: Vec<(Lit, N)>,
""", """    pub watched_but_not_contributing: Vec<(Lit, N)>,
    /// Position of each literal in `watched_but_not_contributing`, kept only while that vector holds at
    /// least `NC_INDEX_MIN` literals: below that a linear search costs less than hashing.
    nc_index: Option<HashMap<Lit, usize>>,
""")
rep("""\n                watched_but_not_contributing: Vec::new(),\n""",
    """\n                watched_but_not_contributing: Vec::new(),\n                nc_index: None,\n""", 2)
rep("""\n            watched_but_not_contributing: Vec::new(),\n""",
    """\n            watched_but_not_contributing: Vec::new(),\n            nc_index: None,\n""")
rep("""impl<N: Int> GeneralPBWatcher<N> {}
""", """impl<N: Int> GeneralPBWatcher<N> {}

/// Below this many literals in `watched_but_not_contributing` no position map is kept.
const NC_INDEX_MIN: usize = 64;

#[inline]
fn nc_rebuild<N>(vec: &[(Lit, N)], index: &mut Option<HashMap<Lit, usize>>) {
    if vec.len() >= NC_INDEX_MIN {
        let mut map = HashMap::with_capacity(vec.len());
        for (pos, (lit, _)) in vec.iter().enumerate() {
            map.insert(*lit, pos);
        }
        *index = Some(map);
    } else {
        *index = None;
    }
}

#[inline]
fn nc_push<N>(vec: &mut Vec<(Lit, N)>, index: &mut Option<HashMap<Lit, usize>>, lit: Lit, coeff: N) {
    vec.push((lit, coeff));
    if index.is_some() {
        index.as_mut().unwrap().insert(lit, vec.len() - 1);
    } else if vec.len() >= NC_INDEX_MIN {
        nc_rebuild(vec, index);
    }
}

#[inline]
fn nc_remove<N>(vec: &mut Vec<(Lit, N)>, index: &mut Option<HashMap<Lit, usize>>, lit: Lit) -> N {
    let pos = if index.is_some() {
        index.as_mut().unwrap().remove(&lit).expect("literal should be watched")
    } else {
        vec.iter().position(|&(l, _)| l == lit).expect("literal should be watched")
    };
    let (_, coeff) = vec.swap_remove(pos);
    if index.is_some() {
        if pos < vec.len() {
            let moved = vec[pos].0;
            index.as_mut().unwrap().insert(moved, pos);
        }
        if vec.len() < NC_INDEX_MIN / 2 {
            *index = None;
        }
    }
    coeff
}
""")
rep("""                BoolValue::Assigned(false) => {
                    self.watched_but_not_contributing
                        .push((term.get_lit(), term.get_coeff().clone()));
""", """                BoolValue::Assigned(false) => {
                    nc_push(
                        &mut self.watched_but_not_contributing,
                        &mut self.nc_index,
                        term.get_lit(),
                        term.get_coeff().clone(),
                    );
""")
rep("""            let index = self
                .watched_but_not_contributing
                .iter()
                .position(|&(lit, _)| lit == old_watch)
                .expect("literal should be watched");
            (_, coeff_old_watch) = self.watched_but_not_contributing.swap_remove(index);
""", """            coeff_old_watch = nc_remove(
                &mut self.watched_but_not_contributing,
                &mut self.nc_index,
                old_watch,
            );
""")
rep("""        self.watched_but_not_contributing
            .push((old_watch, coeff_old_watch));
""", """        nc_push(
            &mut self.watched_but_not_contributing,
            &mut self.nc_index,
            old_watch,
            coeff_old_watch,
        );
""")
rep("""        self.watched_but_not_contributing = watched_but_not_contributing_new;
""", """        self.watched_but_not_contributing = watched_but_not_contributing_new;
        nc_rebuild(&self.watched_but_not_contributing, &mut self.nc_index);
""")
open(p, "w").write(s)
print("ok")
