"""Add NANODA_DIAG_TRACE_FROM=<n> to a copy of nanoda_diag2 (checking logic unchanged).

From declaration index n on, print each declaration's name, the elapsed time and the
process RSS before it is checked, and report any declaration whose check takes > 2 s.
usage: python3 -I patch_diag3_trace.py PATH/TO/src/tc.rs
"""
import sys

p = sys.argv[1]
s = open(p, encoding="utf-8").read()

old_decl = "        let mut skipped = 0usize;\n        for (i, declar) in self.declars.values().enumerate() {\n"
new_decl = (
    "        let mut skipped = 0usize;\n"
    "        // DIAGNOSTIC VARIANT 3: NANODA_DIAG_TRACE_FROM=<n> traces every declaration from index n on.\n"
    "        let trace_from: usize = std::env::var(\"NANODA_DIAG_TRACE_FROM\").ok()\n"
    "            .and_then(|v| v.parse().ok()).unwrap_or(usize::MAX);\n"
    "        let rss_gb = || -> f64 {\n"
    "            std::fs::read_to_string(\"/proc/self/statm\").ok()\n"
    "                .and_then(|t| t.split_whitespace().nth(1).and_then(|x| x.parse::<f64>().ok()))\n"
    "                .map(|pages| pages * 4096.0 / 1e9).unwrap_or(-1.0)\n"
    "        };\n"
    "        for (i, declar) in self.declars.values().enumerate() {\n"
)
assert s.count(old_decl) == 1, "loop header not found"
s = s.replace(old_decl, new_decl)

old_check = "            self.check_declar(declar);\n        }\n        eprintln!(\"NANODA-DIAG progress {}/{} done"
new_check = (
    "            if i >= trace_from {\n"
    "                let nm = self.with_ctx(|ctx| format!(\"{:?}\", ctx.debug_print(declar.info().name)));\n"
    "                eprintln!(\"NANODA-DIAG start {} {} at {} s rss {:.1} GB\", i, nm, t0.elapsed().as_secs(), rss_gb());\n"
    "                let t1 = std::time::Instant::now();\n"
    "                self.check_declar(declar);\n"
    "                let dt = t1.elapsed().as_secs_f64();\n"
    "                if dt > 2.0 {\n"
    "                    eprintln!(\"NANODA-DIAG slow {} {} took {:.1} s rss {:.1} GB\", i, nm, dt, rss_gb());\n"
    "                }\n"
    "                continue\n"
    "            }\n"
    "            self.check_declar(declar);\n        }\n        eprintln!(\"NANODA-DIAG progress {}/{} done"
)
assert s.count(old_check) == 1, "check call not found"
s = s.replace(old_check, new_check)
open(p, "w", encoding="utf-8").write(s)
print("patched", p)
