# Saponaria · Erdős 1052 research checkpoint

**First local pass, 23 December 2026.** Lean 4.33.1 checked ten modules with prebuilt dependencies. The saved audit covers 21 theorem declarations and reports only standard axioms. The final log includes cached module checks. A fresh replay and a replay against the original imports are pending. The [verified package through Ruellia](../../2026-12-22/) is unchanged.

These lemmas concern the restricted upper-side failure case. Under the hypotheses of [spn_start](SaponariaStart.lean), an exact lower prefix leaves four possible pairs of residues for `(t mod 4, e mod 4)` — (0, 1), (2, 3), (3, 1) and (3, 3). If that prefix extends to depth `t − 1`, [spn_late](SaponariaLate.lean) leaves (0, 1) and (3, 3). [spn_block](SaponariaPersist.lean) gives complementary four-bit blocks when both initial prefixes vanish modulo 15 and the full block lies in the proved range. The general problem remains open.

Run `sha256sum -c SHA256SUMS` and `python3 -B audit.py` here to check the files and saved reports. These commands do not invoke Lean. To recompile, use Lean 4.33.1 with the pinned Mathlib and built modules through `RuelliaUniform` on `LEAN_PATH`. Run `bash replay.sh "$(mktemp -d)"` from this directory. The module order is in [modules.txt](modules.txt).
