import Conjectures.E2_16_5_5

open AletheiaSpec Pilot2BCore Pilot2BOrbitMeta Pilot2BReps

private theorem e2_16_5_c01_b : farCross 5 (codeE2_16_5_80_b0.drop 15) codeE2_16_5_80_b1 = true := rfl
private theorem e2_16_5_b0_split : codeE2_16_5_80_b0 = codeE2_16_5_80_b0.take 15 ++ codeE2_16_5_80_b0.drop 15 := rfl
theorem e2_16_5_c01 : farCross 5 codeE2_16_5_80_b0 codeE2_16_5_80_b1 = true := by
  rw [e2_16_5_b0_split]
  exact farCross_append_left 5 e2_16_5_c01_a e2_16_5_c01_b
