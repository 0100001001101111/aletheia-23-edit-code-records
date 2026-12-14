# Statement Faithfulness Audit — `Pilot2_EditCodes_E2_12_4_Size56` (`PILOT2-EDIT2-12-4-SIZE56`)

- **Primary Source:** `https://abrahamyeung.com/edit-codes/` (updated `2026-12-05`: `E_2(11,4) = 33..42`, `E_2(12,4) = 55..84`) & Codex Pilot 2 design (`CODEX_LEAN_YOLO_DESIGN.md`).
- **Claim Authority:** `NONE` (pre-proof specification record; external novelty/priority still checked separately at adjudication).
- **Witness Hashes:**
  - `code56` (`n = 12, m = 56`, sorted codewords SHA-256): `5adffd4702d78c75cc2df759568520ea5cdf7fcfd9a0e5e44b856304d6592658`
  - `yeungCode33` (`n = 11, m = 33`, sorted codewords SHA-256): `ae414fe2fffabe7f018c5483a7ab6fcced7e1ff0f1e79c1cf5d33cac591f0dc7`

## 1. Symbol-by-Symbol Translation Check (`SOURCE.tex` <-> `Spec.lean`)

| Source Object (`SOURCE.tex`) | Lean 4.36.0 Encoding (`Spec.lean`) | Faithfulness Notes |
|---|---|---|
| Single unit-cost edit ($u \to_1 w$: sub, del, ins) | `AletheiaSpec.EditStep` | Exact inductive relation over arbitrary prefix/suffix splits `pre ++ ... ++ suf` on `List Bool`. |
| Reachable in $\le k$ edits ($d_L(u,v) \le k$) | `AletheiaSpec.EditLe k u v` | `refl` (0 steps, any `k`) and `step` (`EditStep` + `EditLe k` -> `EditLe (k+1)`). Thus `¬ EditLe 3 u v` means exact Levenshtein distance `≥ 4`. |
| Hamming distance $d_H(u,v)$ | `AletheiaSpec.hamming` / `hammingLe` | Exact bit-by-bit mismatch count; `hammingLe` is short-circuiting Bool check proved equivalent on equal-length words. |
| Single-deletion neighborhood $\mathrm{Del}_1(u)$ | `AletheiaSpec.delsOf` | Exact list of all single-character deletions of `u`. |
| Alignment predicate ($d_L \le 3$) | `AletheiaSpec.fastClose3` | Proved biconditionally equivalent to `EditLe 3 u v` for all equal-length words in `AlignmentEquivProp`. |
| Binary fixed-length edit code $E_2(n, 4) \ge m$ | `AletheiaSpec.ValidEdit4Code n m C` | Requires exact length `C.length = m`, every word has length `n`, and ALL ordered distinct index pairs `i ≠ j < C.length` satisfy `¬ EditLe 3 C[i] C[j]` (automatically ruling out duplicates and omitted pairs). |
| Impostor calibration (`0101` vs `1010`) | `AletheiaSpec.ImpostorControlProp` | Proves `hamming = 4` AND `EditLe 2` (so Hamming-only checkers fail while `EditLe` catches it). |
| Published calibration witness (`n=11, m=33`) | `AletheiaSpec.CalibrationYeungN11Size33Prop` | Proves `ValidEdit4Code 11 33 yeungCode33`; adjudication classifies `33` as `REDISCOVERY_NOT_NOVEL`. |
| Main lower-bound theorem (`n=12, m=56`) | `AletheiaSpec.RecordE2_12_4_Size56Prop` | Proves `ValidEdit4Code 12 56 code56`, certifying $E_2(12, 4) \ge 56$ with 0 axioms. |
| Symmetry & weight structure | `AletheiaSpec.Code56V4SymmetryProp` | Proves `code56` is closed under reversal, complement, and reverse-complement (`V_4`), and every word has even Hamming weight. |

## 2. Anti-Vacuity & Scope Boundary

- **Non-vacuity:** `ImpostorControlProp` exhibits a concrete `EditLe 2` derivation on `[false, true, false, true]` -> `[true, false, true, false]`, proving `EditStep` and `EditLe` are non-empty and faithfully distinguish edit distance from Hamming distance.
- **No hidden assumptions:** Every headline theorem is audited by `ProofAudit.lean` to use **0 axioms (`[]`)** — not even `propext`, `Classical.choice`, or `Quot.sound` — and zero `native_decide`.
- **Scope boundary:** Lean 4.36.0 certifies the mathematical inequality $E_2(12, 4) \ge 56$ (and the general alignment equivalence lemma for all lengths $n$). Whether `56` strictly beats every external public bound is adjudicated externally against live tables and literature (`abrahamyeung.com/edit-codes/` lists `55–84` as of `2026-12-05`).
