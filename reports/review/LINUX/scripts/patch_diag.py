import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
reps = [
("""    pub fn assert_def_eq(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>) { assert!(self.def_eq(u, v)) }""",
"""    pub fn assert_def_eq(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>) {
        // DIAGNOSTIC VARIANT (2026-12-19): same check; on failure, name the declaration being checked.
        if !self.def_eq(u, v) {
            match self.declar_info {
                Some(info) => eprintln!("NANODA-DIAG def_eq failed while checking {:?}", self.ctx.debug_print(info.name)),
                None => eprintln!("NANODA-DIAG def_eq failed (no declaration info)"),
            }
            panic!("assertion failed: self.def_eq(u, v)")
        }
    }"""),
("""    pub fn check_all_declars_serial(&self) {
        for declar in self.declars.values() {
            self.check_declar(declar);
        }
    }""",
"""    pub fn check_all_declars_serial(&self) {
        // DIAGNOSTIC VARIANT (2026-12-19): progress lines only; checking is unchanged.
        let t0 = std::time::Instant::now();
        let total = self.declars.len();
        for (i, declar) in self.declars.values().enumerate() {
            if i % 5000 == 0 {
                eprintln!("NANODA-DIAG progress {}/{} at {} s", i, total, t0.elapsed().as_secs());
            }
            self.check_declar(declar);
        }
        eprintln!("NANODA-DIAG progress {}/{} done at {} s", total, total, t0.elapsed().as_secs());
    }"""),
]
for old, new in reps:
    assert s.count(old) == 1, old[:60]
    s = s.replace(old, new)
open(p, "w", encoding="utf-8").write(s)
print("patched diag")
