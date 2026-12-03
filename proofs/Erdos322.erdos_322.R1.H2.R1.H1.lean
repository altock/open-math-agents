import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1
import Mathlib

-- Step Erdos322.erdos_322.R1.H2.R1.H1: hypothesis H1 of reduction Erdos322.erdos_322.R1.H2.R1
-- Credit: @altock

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos322_erdos_322_R1_H2_R1.H1
  intro h k hk
  obtain ⟨m, hm, hcof⟩ := h k hk
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0:ℝ) < (m:ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm0)
  refine ⟨(m:ℝ)⁻¹, hmpos, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hlt⟩ := hcof (a + 1)
  refine ⟨n, ?_, by omega⟩
  show (n:ℝ) ^ ((m:ℝ)⁻¹) < ((Erdos322.representationCount k n : ℕ) : ℝ)
  have h1 : (n:ℝ) < ((Erdos322.representationCount k n : ℕ) : ℝ) ^ m := by
    exact_mod_cast hlt
  have h2 := Real.rpow_lt_rpow (Nat.cast_nonneg n) h1 hmpos
  rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hm0] at h2
