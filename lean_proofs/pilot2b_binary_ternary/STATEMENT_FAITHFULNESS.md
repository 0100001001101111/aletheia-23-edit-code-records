# Statement Faithfulness Verification — `PILOT2B-YEUNG-ORBIT-SWEEP`

1. **Alphabet & Edit Metric:** `Sym` has 3 constructors (`s0`, `s1`, `s2`) with `symVal ∈ {0, 1, 2}`. Binary codes enforce `∀ s ∈ w, symVal s < 2`; ternary codes enforce `∀ s ∈ w, symVal s < 3`. `EditStep` allows unit-cost single-character substitution, deletion, and insertion at any position; `EditLe k u v` is the exact `≤ k`-step reflexive-transitive closure.
2. **Wagner–Fischer Equivalence (`WfEquivProp`):** Proves `∀ k u v, EditLe k u v ↔ wfDist u v ≤ k` unconditionally for all strings of arbitrary length over `Sym`, ruling out any shortcut-metric mismatch.
3. **Impostor Control (`ImpostorControlProp`):** Proves `hamming 0101 1010 = 4 ∧ EditLe 2 0101 1010`, confirming that `EditLe` is genuine Levenshtein distance rather than Hamming distance.
4. **Fixed & Variable-Length Code Specs:** `ValidFixedEditCode q n d m C` and `ValidVarEditCode q n d m C` assert exact cardinality `C.length = m`, exact alphabet and length (`= n` or `≤ n`) on every member, and `¬ EditLe (d - 1) C[i] C[j]` for ALL distinct index pairs `i ≠ j` (automatically enforcing distinctness since `EditLe (d - 1) w w` holds by `refl`). Large codeword lists are defined as balanced `++` trees of `≤ 36`-element literal blocks (mathematically identical list of codewords, shallow kernel AST depth).
5. **Witness Correspondence (exact sorted SHA-256 against `data/*.txt`):**
   - `yeungE3_7_4_22`: `d12a99d782914093141867e5d7d4ff2079a833407fd7bbee4bcc8ed96b3add43` (`22` words)
   - `codeE3_8_4_51`: `4990c34593a76cac6a079990f3870155b0f1696c4b6329167186fab53ee9e354` (`51` words, 2 blocks)
   - `codeE3_9_4_105`: `50e1311bab3872dc277d5c65d6ba42f283c6a9a7eaf7f073b8b99a125655ada4` (`105` words, 4 blocks)
   - `codeE3_10_4_231`: `0ebb578eb77074a4b4ce7ab51a951a128faa1a75d375ed1241d8fe60853630fe` (`231` words, 7 blocks)
   - `codeE2_16_5_80`: `d44a23f531606755292828ba5cd6b96f47c2128ac5caa18bcd8caf7d49edac73` (`80` words, 3 blocks)
   - `codeV2_12_4_68`: `53500e7ff0ecf8b6480e67cc7b53bb1a29f63b56df6a28576db8052adce8ea01` (`68` words, 2 blocks)
   - `codeV3_8_4_55`: `9c446ed1b5569d25a294009f3df48fc4e18fae8f2902aa379d2139d6e9315beb` (`55` words, 2 blocks)
6. **Zero-Axiom Policy:** `ProofAudit.lean` enforces `collectAxioms name == []` (not even `propext`, `Classical.choice`, or `Quot.sound`) on ALL 9 headline theorems, and zero `sorry` / `native_decide` across the entire project.
