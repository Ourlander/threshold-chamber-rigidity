# Lean 4 / Mathlib sources — partial formalization

These are the latest available complete source files, kept byte-for-byte as previously delivered. Each is a standalone file importing Mathlib; check separately, not by concatenating them (some namespaces/definitions recur). The directory name `checked` denotes user-supplied online reports, not a fresh build in this package.

| File | Online axiom reports | Scope |
|---|---|---|
| `checked/ThresholdOnlineAudit_v2.lean` | 57 supporting theorems; one additional report for a proposition definition | admissible grading, inequalities, Euler and ordered presentation |
| `checked/ThresholdSignedEvaluation_v4_1.lean` | 38 theorem declarations | recursive facet evaluation model and noncancellation certificates |
| `checked/ThresholdAccessibility_v5_1.lean` | 26 theorem declarations | winning-pair path projection and buffered lifting |
| `candidate/ThresholdGeometry_v3.lean` | not confirmed | geometry and lattice lifting |
| `candidate/ThresholdReduction_v6.lean` | not confirmed for 30 new declarations; includes exact v5.1 prefix | dummy coordinates, permutations and winning-pair existence |

The 121 reported theorem declarations (not necessarily independent results) showed only subsets of `propext`, `Classical.choice`, `Quot.sound`. See `evidence/v2_user_report.md` for the supplied v2 transcript. For v4.1 and v5.1 the reports were supplied inline in the research conversation; the inventory is derived from the source and is NOT a raw compilation log. Full command-line exit codes and exact Mathlib commit were not recorded. The online editor displayed Lean v4.37.0-rc1 during the earlier v2 checks. The release environment has no Lean/Lake executable and has not rerun any module. Do not describe the full manuscript as formally verified.

## How to reproduce

- Online: open https://live.lean-lang.org/ and paste one file at a time. Check all error messages and all `#print axioms` outputs. Save the complete transcript and record the Lean and Mathlib versions. The target `ThresholdTarget.NaturalRigidityStatement : Prop` is only a definition, not a proof.
- Local: use a working Lean 4 project with Mathlib installed, with its own `lean-toolchain` and `lake-manifest.json`. From this repository, run `python3 lean/recheck.py /path/to/mathlib-project`. The script executes `lake env lean` for each reported module, records full logs and the environment, rejects failed builds, missing axiom reports and nonstandard axiom dependencies. Add `--include-candidates` to check the unverified files as well. A successful run is meaningful only for those declarations, not the whole manuscript. Retain the environment and logs for independent replication. An exact historic toolchain pin cannot be supplied because it was not captured; do not silently substitute a claimed historical pin.

No `sorry`, `admit`, custom axiom, `unsafe` or `native_decide` is intended in these sources. A lexical scan is not a proof of correctness, and errors during Lean elaboration can introduce `sorryAx` even when none is written. Review statements and hypotheses separately for fidelity to the manuscript. The full natural rigidity theorem, exact finite identification and exponential depth theorem are not proved in Lean here.
