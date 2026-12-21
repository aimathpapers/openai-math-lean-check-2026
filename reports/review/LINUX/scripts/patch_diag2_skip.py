#!/usr/bin/env python3
"""Add NANODA_DIAG_SKIP=<substring> to nanoda_diag2: declarations whose name contains it are not checked (each skip is
printed, and the count at the end). Diagnostics only. usage: python3 -I patch_diag2_skip.py .../src/tc.rs"""
import sys
p = sys.argv[1]; s = open(p, encoding="utf-8").read()
def rep(old, new):
    global s
    assert s.count(old) == 1, (s.count(old), old[:70]); s = s.replace(old, new)
rep('''        let only = std::env::var("NANODA_DIAG_ONLY").ok();
''', '''        let only = std::env::var("NANODA_DIAG_ONLY").ok();
        // NANODA_DIAG_SKIP=<substring>: do not check declarations whose name contains it (each one is reported).
        let skip = std::env::var("NANODA_DIAG_SKIP").ok();
        let mut skipped = 0usize;
''')
rep('''                eprintln!("NANODA-DIAG checking only: {} at {} s", nm, t0.elapsed().as_secs());
            }
''', '''                eprintln!("NANODA-DIAG checking only: {} at {} s", nm, t0.elapsed().as_secs());
            }
            if let Some(ref pat) = skip {
                let nm = self.with_ctx(|ctx| format!("{:?}", ctx.debug_print(declar.info().name)));
                if nm.contains(pat.as_str()) {
                    eprintln!("NANODA-DIAG skipped, not checked: {}", nm);
                    skipped += 1;
                    continue
                }
            }
''')
rep('''        eprintln!("NANODA-DIAG progress {}/{} done at {} s", total, total, t0.elapsed().as_secs());''',
    '''        eprintln!("NANODA-DIAG progress {}/{} done at {} s; skipped {}", total, total, t0.elapsed().as_secs(), skipped);''')
open(p, "w", encoding="utf-8").write(s); print("patched", p)
