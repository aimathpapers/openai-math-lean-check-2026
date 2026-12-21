#!/usr/bin/env python3
"""Turn a copy of nanoda_diag into nanoda_diag2 (diagnostics only; the checking logic is unchanged).

usage: python3 -I patch_diag2.py PATH/TO/nanoda_diag2/src/tc.rs

Changes:
 1. the three assert_def_eq call sites pass a site label (and the argument / let value);
 2. on failure: print the site, both sides, then walk the weak-head-normal application spines to the
    first argument pair that is not def_eq, printing each step and its types (output capped);
 3. NANODA_DIAG_ONLY=<substring>: check only declarations whose name contains it (all are still loaded).
Each replacement must match exactly once.
"""
import sys

path = sys.argv[1]
src = open(path, encoding="utf-8").read()


def rep(old, new):
    global src
    n = src.count(old)
    assert n == 1, (n, old[:80])
    src = src.replace(old, new)


rep("                    tc.assert_def_eq(inferred_type, d.info().ty);",
    '                    tc.assert_def_eq_site(inferred_type, d.info().ty, "value: inferred type vs declared type", None);')

rep("                        self.assert_def_eq(binder_type, arg_type);",
    '                        self.assert_def_eq_site(binder_type, arg_type, "application: binder type vs argument type", Some(arg));')

rep("            self.assert_def_eq(val_ty, binder_type);",
    '            self.assert_def_eq_site(val_ty, binder_type, "let: value type vs binder type", Some(val));')

OLD_ASSERT = '''    pub fn assert_def_eq(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>) {
        // DIAGNOSTIC VARIANT (2026-12-19): same check; on failure, name the declaration being checked.
        if !self.def_eq(u, v) {
            match self.declar_info {
                Some(info) => eprintln!("NANODA-DIAG def_eq failed while checking {:?}", self.ctx.debug_print(info.name)),
                None => eprintln!("NANODA-DIAG def_eq failed (no declaration info)"),
            }
            panic!("assertion failed: self.def_eq(u, v)")
        }
    }'''

NEW_ASSERT = '''    pub fn assert_def_eq(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>) {
        self.assert_def_eq_site(u, v, "unspecified", None)
    }

    // DIAGNOSTIC VARIANT 2 (2026-12-19): the same check. On failure: report the site, both sides, and the
    // first argument pair along the weak-head-normal application spines that is not def_eq. Output capped
    // (NANODA_DIAG_CAP characters per term, default 20000).
    pub fn assert_def_eq_site(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>, site: &str, term: Option<ExprPtr<'t>>) {
        if self.def_eq(u, v) {
            return
        }
        let cap: usize = std::env::var("NANODA_DIAG_CAP").ok().and_then(|s| s.parse().ok()).unwrap_or(20000);
        match self.declar_info {
            Some(info) => eprintln!("NANODA-DIAG def_eq failed while checking {:?}", self.ctx.debug_print(info.name)),
            None => eprintln!("NANODA-DIAG def_eq failed (no declaration info)"),
        }
        eprintln!("NANODA-DIAG site: {}", site);
        if let Some(e) = term {
            eprintln!("NANODA-DIAG term: {}", diag_cap(&self.ctx.debug_print(e), cap));
        }
        eprintln!("NANODA-DIAG lhs: {}", diag_cap(&self.ctx.debug_print(u), cap));
        eprintln!("NANODA-DIAG rhs: {}", diag_cap(&self.ctx.debug_print(v), cap));
        self.diag_descend(u, v, 0, cap);
        eprintln!("NANODA-DIAG end of report");
        panic!("assertion failed: self.def_eq(u, v)")
    }

    fn diag_descend(&mut self, u: ExprPtr<'t>, v: ExprPtr<'t>, depth: usize, cap: usize) {
        let wu = self.whnf(u);
        let wv = self.whnf(v);
        eprintln!("NANODA-DIAG [{}] whnf lhs: {}", depth, diag_cap(&self.ctx.debug_print(wu), cap));
        eprintln!("NANODA-DIAG [{}] whnf rhs: {}", depth, diag_cap(&self.ctx.debug_print(wv), cap));
        let tu = self.infer(wu, InferFlag::InferOnly);
        let tv = self.infer(wv, InferFlag::InferOnly);
        eprintln!("NANODA-DIAG [{}] type of lhs: {}", depth, diag_cap(&self.ctx.debug_print(tu), cap));
        eprintln!("NANODA-DIAG [{}] type of rhs: {}", depth, diag_cap(&self.ctx.debug_print(tv), cap));
        eprintln!("NANODA-DIAG [{}] types def_eq: {}", depth, self.def_eq(tu, tv));
        if depth >= 60 {
            eprintln!("NANODA-DIAG [{}] stop: depth limit", depth);
            return
        }
        let (fu, au) = self.ctx.unfold_apps(wu);
        let (fv, av) = self.ctx.unfold_apps(wv);
        if au.is_empty() || au.len() != av.len() {
            eprintln!("NANODA-DIAG [{}] stop: {} vs {} arguments", depth, au.len(), av.len());
            return
        }
        if !self.def_eq(fu, fv) {
            eprintln!("NANODA-DIAG [{}] stop: heads not def_eq: {} | {}", depth,
                diag_cap(&self.ctx.debug_print(fu), 4000), diag_cap(&self.ctx.debug_print(fv), 4000));
            return
        }
        for i in 0..au.len() {
            let (a, b) = (au[i], av[i]);
            if !self.def_eq(a, b) {
                eprintln!("NANODA-DIAG [{}] first argument not def_eq: index {} of {} (head {})", depth, i, au.len(),
                    diag_cap(&self.ctx.debug_print(fu), 400));
                return self.diag_descend(a, b, depth + 1, cap)
            }
        }
        eprintln!("NANODA-DIAG [{}] stop: same head and every argument def_eq one by one", depth);
    }'''

rep(OLD_ASSERT, NEW_ASSERT)

OLD_LOOP = '''        for (i, declar) in self.declars.values().enumerate() {
            if i % 5000 == 0 {
                eprintln!("NANODA-DIAG progress {}/{} at {} s", i, total, t0.elapsed().as_secs());
            }
            self.check_declar(declar);
        }'''

NEW_LOOP = '''        // DIAGNOSTIC VARIANT 2: NANODA_DIAG_ONLY=<substring> checks only declarations whose name contains it.
        let only = std::env::var("NANODA_DIAG_ONLY").ok();
        for (i, declar) in self.declars.values().enumerate() {
            if i % 5000 == 0 {
                eprintln!("NANODA-DIAG progress {}/{} at {} s", i, total, t0.elapsed().as_secs());
            }
            if let Some(ref pat) = only {
                let nm = self.with_ctx(|ctx| format!("{:?}", ctx.debug_print(declar.info().name)));
                if !nm.contains(pat.as_str()) {
                    continue
                }
                eprintln!("NANODA-DIAG checking only: {} at {} s", nm, t0.elapsed().as_secs());
            }
            self.check_declar(declar);
        }'''

rep(OLD_LOOP, NEW_LOOP)

src += '''

// DIAGNOSTIC VARIANT 2: a writer that stops formatting after `cap` bytes, so huge shared terms cannot blow up.
struct DiagCapWriter {
    s: String,
    cap: usize,
    hit: bool,
}

impl std::fmt::Write for DiagCapWriter {
    fn write_str(&mut self, x: &str) -> std::fmt::Result {
        if self.s.len() + x.len() > self.cap {
            let mut end = self.cap.saturating_sub(self.s.len()).min(x.len());
            while end > 0 && !x.is_char_boundary(end) {
                end -= 1;
            }
            self.s.push_str(&x[..end]);
            self.hit = true;
            return Err(std::fmt::Error)
        }
        self.s.push_str(x);
        Ok(())
    }
}

fn diag_cap<T: std::fmt::Debug>(t: &T, cap: usize) -> String {
    use std::fmt::Write;
    let mut w = DiagCapWriter { s: String::new(), cap, hit: false };
    let _ = write!(w, "{:?}", t);
    if w.hit {
        w.s.push_str(" ...[truncated]");
    }
    w.s
}
'''

open(path, "w", encoding="utf-8").write(src)
print("patched", path)
