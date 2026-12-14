# Project Aletheia — 23 Edit-Distance Codebook Lower-Bound Candidates

Twenty-three explicit unit-cost Levenshtein (insertion, deletion, substitution) edit-distance codebooks improving lower bounds over Abraham Yeung's live public edit-code tables (`https://abrahamyeung.com/edit-codes/`, last updated `2026-12-05`, re-verified `2026-12-14` UTC) across binary (`q = 2`), ternary (`q = 3`), and quaternary (`q = 4`, DNA-sized alphabet `{0, 1, 2, 3}`) regimes.

- **23 distinct `(family, q, n, d)` targets** (`4` binary, `9` ternary, `10` quaternary)
- **+145 extra codewords gained** in aggregate over the `2026-12-05` public lower-bound table (largest single gain: **`E_4(10,5) >= 268`**, **+19** over `249`)
- **1,978 total codewords** and **142,374 unordered pairs** exhaustively verified with zero violations by standalone 2D Wagner-Fischer DP (`verify_all.py`) and Yeung's official `check.py` (`23/23 OK`)
- **13 / 23 formally certified** with **zero axioms (`[]`)** in standalone Lean 4.36.0 (`import Init` only — zero Mathlib, zero `sorry`, zero `native_decide`) AND independently replayed by the Rust kernel `nanoda_bin 0.4.17` (`permitted_axioms: []`, exit `0`)
- **10 / 23 exhaustively verified** by independent 2D Wagner-Fischer DP and `check.py` (no formal Lean proof is claimed for these 10)

## Scope & Honest Boundaries

- **What this repository proves:** Each of the 23 files in [`codes/`](codes/) is an explicit set of distinct strings over `{0, ..., q-1}` meeting its exact declared length constraint (`= n` for fixed-length codes `E_q(n,d)`, or `<= n` attaining `n` for variable-length codes `V_q(n,d)` / `E_q(n,d)` variable-length, with `-` denoting the empty word) such that every pair of distinct words has unit-cost Levenshtein edit distance `>= d`. Thus each size is a verified mathematical lower bound.
- **Public-table comparison date:** Every entry strictly exceeds the live `2026-12-05` `abrahamyeung.com/edit-codes/bounds.csv` lower bound (which incorporates Sheridan Houghten's Brock tables and recent 2025–2026 literature) and every comparable public lower bound located during independent cross-model audits on `2026-12-14` UTC.
- **What this repository does NOT claim:** No claim of optimality (closing upper bounds), guaranteed absolute historical priority against unindexed or unpublished sources, a novel symmetry-orbit search method, or wet-lab DNA synthesis/sequencing performance (for `q = 4`, strings are mathematical sequences over a 4-letter alphabet without biochemical constraints such as GC balance, homopolymer limits, or secondary structure).

## Complete Table of All 23 Lower-Bound Candidates

In the table below, `E_q(n,d)` denotes fixed-length codes (every word has length `n`), and `V_q(n,d)` denotes variable-length codes with maximum word length `n` (which Yeung's tables label `E_q(n,d)` with `# family = variable`).

| # | Code | Length Family | Public LB (`2026-12-05`) | Public UB | **Our Lower Bound** | **Gain** | Pairs Checked | Certification | Codebook File |
|---:|:---|:---|---:|---:|---:|---:|---:|:---|:---|
| 1 | `E_2(12,4)` | fixed | 55 | 84 | **56** | **+1** | 1,540 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit2_n12_d4_size56.txt`](codes/edit2_n12_d4_size56.txt) |
| 2 | `E_2(16,5)` | fixed | 70 | — | **80** | **+10** | 3,160 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit2_n16_d5_size80.txt`](codes/edit2_n16_d5_size80.txt) |
| 3 | `V_2(12,4)` | variable | 67 | 207 | **68** | **+1** | 2,278 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`editvar2_n12_d4_size68.txt`](codes/editvar2_n12_d4_size68.txt) |
| 4 | `V_2(12,5)` | variable | 20 | 47 | **21** | **+1** | 210 | Exhaustive 2D WF + `check.py` | [`editvar2_n12_d5_size21.txt`](codes/editvar2_n12_d5_size21.txt) |
| 5 | `E_3(8,4)` | fixed | 45 | 72 | **51** | **+6** | 1,275 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit3_n8_d4_size51.txt`](codes/edit3_n8_d4_size51.txt) |
| 6 | `E_3(9,4)` | fixed | 97 | 216 | **105** | **+8** | 5,460 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit3_n9_d4_size105.txt`](codes/edit3_n9_d4_size105.txt) |
| 7 | `E_3(9,5)` | fixed | 26 | 72 | **27** | **+1** | 351 | Exhaustive 2D WF + `check.py` | [`edit3_n9_d5_size27.txt`](codes/edit3_n9_d5_size27.txt) |
| 8 | `E_3(10,4)` | fixed | 214 | 648 | **231** | **+17** | 26,565 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit3_n10_d4_size231.txt`](codes/edit3_n10_d4_size231.txt) |
| 9 | `V_3(7,4)` | variable | 24 | 43 | **25** | **+1** | 300 | Exhaustive 2D WF + `check.py` | [`editvar3_n7_d4_size25.txt`](codes/editvar3_n7_d4_size25.txt) |
| 10 | `V_3(8,4)` | variable | 49 | 130 | **55** | **+6** | 1,485 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`editvar3_n8_d4_size55.txt`](codes/editvar3_n8_d4_size55.txt) |
| 11 | `V_3(9,4)` | variable | 103 | 391 | **111** | **+8** | 6,105 | Exhaustive 2D WF + `check.py` | [`editvar3_n9_d4_size111.txt`](codes/editvar3_n9_d4_size111.txt) |
| 12 | `V_3(9,5)` | variable | 28 | 85 | **29** | **+1** | 406 | Exhaustive 2D WF + `check.py` | [`editvar3_n9_d5_size29.txt`](codes/editvar3_n9_d5_size29.txt) |
| 13 | `V_3(10,4)` | variable | 228 | 1174 | **245** | **+17** | 29,890 | Exhaustive 2D WF + `check.py` | [`editvar3_n10_d4_size245.txt`](codes/editvar3_n10_d4_size245.txt) |
| 14 | `E_4(9,5)` | fixed | 100 | 384 | **112** | **+12** | 6,216 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit4_n9_d5_size112.txt`](codes/edit4_n9_d5_size112.txt) |
| 15 | `E_4(10,5)` | fixed | 249 | 1536 | **268** | **+19** | 35,778 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit4_n10_d5_size268.txt`](codes/edit4_n10_d5_size268.txt) |
| 16 | `E_4(11,6)` | fixed | 139 | — | **148** | **+9** | 10,878 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit4_n11_d6_size148.txt`](codes/edit4_n11_d6_size148.txt) |
| 17 | `E_4(12,7)` | fixed | 79 | — | **88** | **+9** | 3,828 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit4_n12_d7_size88.txt`](codes/edit4_n12_d7_size88.txt) |
| 18 | `E_4(12,8)` | fixed | 30 | — | **32** | **+2** | 496 | Exhaustive 2D WF + `check.py` | [`edit4_n12_d8_size32.txt`](codes/edit4_n12_d8_size32.txt) |
| 19 | `E_4(13,8)` | fixed | 54 | — | **64** | **+10** | 2,016 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit4_n13_d8_size64.txt`](codes/edit4_n13_d8_size64.txt) |
| 20 | `E_4(13,9)` | fixed | 21 | — | **22** | **+1** | 231 | Exhaustive 2D WF + `check.py` | [`edit4_n13_d9_size22.txt`](codes/edit4_n13_d9_size22.txt) |
| 21 | `E_4(14,9)` | fixed | 37 | — | **40** | **+3** | 780 | Lean 4.36.0 (`[]`) + `nanoda_bin 0.4.17` | [`edit4_n14_d9_size40.txt`](codes/edit4_n14_d9_size40.txt) |
| 22 | `E_4(15,9)` | fixed | 75 | — | **76** | **+1** | 2,850 | Exhaustive 2D WF + `check.py` | [`edit4_n15_d9_size76.txt`](codes/edit4_n15_d9_size76.txt) |
| 23 | `E_4(16,11)` | fixed | 23 | — | **24** | **+1** | 276 | Exhaustive 2D WF + `check.py` | [`edit4_n16_d11_size24.txt`](codes/edit4_n16_d11_size24.txt) |

### Notes on Formal Proofs & Symmetry

1. **Zero-axiom Lean 4.36.0 + `nanoda_bin 0.4.17` (13 records):**
   - `lean_proofs/pilot2_e2_12_4/` certifies `E_2(12,4) >= 56` (plus `V_4` symmetry closure and even Hamming weight).
   - `lean_proofs/pilot2b_binary_ternary/` certifies `E_3(10,4) >= 231`, `E_2(16,5) >= 80`, `E_3(9,4) >= 105`, `E_3(8,4) >= 51`, `V_3(8,4) >= 55`, and `V_2(12,4) >= 68` via a universal zero-axiom Wagner-Fischer equivalence theorem (`wf_equiv`).
   - `lean_proofs/pilot2c_quaternary_dna/` certifies `E_4(10,5) >= 268`, `E_4(9,5) >= 112`, `E_4(13,8) >= 64`, `E_4(11,6) >= 148`, `E_4(12,7) >= 88`, and `E_4(14,9) >= 40` via a universal quaternary Wagner-Fischer equivalence theorem (`wf_equiv`) and `S_4 x Z_2` subgroup orbit compression (`A_4`, `A_4 x Z_2`, `S_4^twist`).
2. **List ordering in Lean `Spec.lean`:** For the 10 orbit-certified ternary and quaternary records (`E_3(8,4)`, `E_3(9,4)`, `E_3(10,4)`, `V_3(8,4)`, and all 6 Lean-certified `E_4` records), the literal lists in `Spec.lean` are grouped by symmetry orbits rather than lexicographically sorted. Every certified list equals the corresponding `codes/*.txt` file as a sorted set with exact multiplicity (reordering a list preserves the pairwise Levenshtein predicate).
3. **Finished symmetry note:** `E_4(13,9) >= 22` used `D_4^twist(V_4)` orbit search followed by an unrestricted local polish step, so the finished 22-word code is not symmetry-closed.

## Quick Verification

### 1. Verify all 23 codebooks in Python (standard library only, ~2 seconds)

```bash
python3 verify_all.py
```

This runs an exact full 2D Wagner-Fischer Levenshtein check across all `142,374` unordered pairs and verifies every file's header, alphabet, length constraint, uniqueness, and pinned SHA-256 digest.

### 2. Verify with Abraham Yeung's official `check.py`

Every file in `codes/` carries the `# q = ...`, `# n = ...`, `# d = ...`, `# family = variable` (when variable-length), and `# sha256(codewords) = ...` headers expected by `https://abrahamyeung.com/edit-codes/check.py`:

```bash
for f in codes/*.txt; do python3 check.py "$f"; done
```

### 3. Replay the 13 zero-axiom Lean 4.36.0 proofs

Each subfolder under `lean_proofs/` is a standalone zero-Mathlib Lean 4.36.0 project (`import Init` only):

```bash
cd lean_proofs/pilot2c_quaternary_dna
lake build
unset LEAN_NUM_THREADS && lake env leanchecker Conjectures
```

*(On macOS arm64 Lean 4.36.0, unsetting `LEAN_NUM_THREADS` avoids an upstream `leanchecker` grouped-replay crash.)*

## Repository Layout

```text
.
├── README.md
├── LICENSE
├── verify_all.py                       # Standalone zero-dependency 2D WF + SHA-256 verifier
├── codes/                              # All 23 check.py-verified codebook files
└── lean_proofs/
    ├── pilot2_e2_12_4/                 # Zero-axiom Lean 4.36.0 proof for E_2(12,4) >= 56
    ├── pilot2b_binary_ternary/         # Zero-axiom Lean 4.36.0 proofs for 6 binary/ternary records
    └── pilot2c_quaternary_dna/         # Zero-axiom Lean 4.36.0 proofs for 6 quaternary records
```

## License

MIT License — see [`LICENSE`](LICENSE).
