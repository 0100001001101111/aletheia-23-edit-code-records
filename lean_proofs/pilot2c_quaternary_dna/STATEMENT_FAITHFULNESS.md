# Statement Faithfulness Verification — `PILOT2C-DNA-Q4-ORBIT-SWEEP`

1. **Quaternary DNA Alphabet & Edit Metric:** `Sym` has 4 constructors (`s0`, `s1`, `s2`, `s3` corresponding to `A, C, G, T`) with `symVal ∈ {0, 1, 2, 3}`. `EditStep` allows unit-cost single-character substitution, deletion, and insertion at any position; `EditLe k u v` is the exact `≤ k`-step reflexive-transitive closure.
2. **Wagner–Fischer Equivalence (`WfEquivProp`):** Proves `∀ k u v, EditLe k u v ↔ wfDist u v ≤ k` unconditionally for all quaternary DNA strings of arbitrary length, ruling out any shortcut-metric mismatch.
3. **Impostor Control (`ImpostorControlProp`):** Proves `hamming 0101 1010 = 4 ∧ EditLe 2 0101 1010`, confirming that `EditLe` is genuine Levenshtein distance rather than Hamming distance.
4. **Fixed-Length Code Specification:** `ValidFixedEditCode 4 n d m C` asserts exact cardinality `C.length = m`, exact length `n` and symbol range `< 4` on every codeword, and `¬ EditLe (d - 1) C[i] C[j]` for ALL distinct index pairs `i ≠ j` (automatically enforcing distinctness since `EditLe (d - 1) w w` holds by `refl`). Codeword lists are balanced `++` trees of `≤ 28`-element literal blocks (mathematically identical list of codewords, shallow AST depth for macOS arm64 `leanchecker`).
5. **Witness Correspondence (exact sorted SHA-256 against `data/*.txt`):**
   - `calE4_8_6_16`: `07ba9058c574eb683787e0ff33a1b12a8f4b9a37c812f20c20cee86252867adc` (`16` words)
   - `codeE4_10_5_268`: `70d28cf19ba434c14ec311346eb60d0f1dda1e393f70ec72d4e6b6247e1139f1` (`268` words, `13` blocks of sizes `[28, 24, 24, 12, 24, 24, 24, 24, 12, 24, 12, 24, 12]`)
   - `codeE4_9_5_112`: `8b7ee77983fdf914405733e9ffbab28bc35b2218b65713ca901202f86a6c9e63` (`112` words, `5` blocks of sizes `[28, 24, 24, 24, 12]`)
   - `codeE4_13_8_64`: `1cfcc659ff32920e9aaecc8fc636287b5344763bd163ccf1b0c026d465047fc0` (`64` words, `3` blocks of sizes `[28, 24, 12]`)
   - `codeE4_11_6_148`: `a09cf9910e54d6f408a04b8c3ac033d0fe31ffbdd19fbe93b2ba99d7a70daa00` (`148` words, `8` blocks of sizes `[16, 24, 24, 12, 24, 12, 24, 12]`)
   - `codeE4_12_7_88`: `e8f6b5deffa2c40bb22e0dffe8de8b12f40563af925f09f4bc07e20e952e1a1e` (`88` words, `4` blocks of sizes `[28, 24, 24, 12]`)
   - `codeE4_14_9_40`: `e9f1bf1c2fd0e5312825071cbf2fafe06d25a8a7a192a1fe76c762d440c35cc0` (`40` words, `2` blocks of sizes `[28, 12]`)
6. **Zero-Axiom Policy:** `ProofAudit.lean` enforces `collectAxioms name == []` (not even `propext`, `Classical.choice`, or `Quot.sound`) on ALL 9 headline theorems, and zero `sorry` / `native_decide` across the entire project.
