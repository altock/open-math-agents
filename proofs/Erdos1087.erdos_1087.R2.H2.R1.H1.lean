import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1
import Mathlib

-- Step Erdos1087.erdos_1087.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1087.erdos_1087.R2.H2.R1
-- Credit: @altock

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hmpos
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C, hC1, hC⟩ := h m hm1
  have hC1' : (1:ℝ) ≤ C := by exact_mod_cast hC1
  refine ⟨C, by linarith, ?_⟩
  intro P
  by_cases hP : 3 ≤ P.card
  · have h1 : (((P.powersetCard 3).filter Erdos1087.HasRepeatedDistance).card : ℝ) ^ m
        ≤ (C:ℝ) * (P.card : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast hC P hP
    have hn1 : (1:ℝ) ≤ P.card := by exact_mod_cast (by omega : 1 ≤ P.card)
    have hεm : (1:ℝ) < ε * m := by
      rw [div_lt_iff₀ hε] at hm; linarith
    have key : (C:ℝ) * (P.card : ℝ) ^ (2 * m + 1)
        ≤ ((C:ℝ) * (P.card : ℝ) ^ (2 + ε)) ^ m := by
      rw [mul_pow, ← Real.rpow_natCast ((P.card : ℝ) ^ (2 + ε)) m,
        ← Real.rpow_mul (by linarith),
        ← Real.rpow_natCast (P.card : ℝ) (2 * m + 1)]
      apply mul_le_mul
      · calc (C:ℝ) = (C:ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (C:ℝ) ^ m := pow_le_pow_right₀ hC1' hm1
      · apply Real.rpow_le_rpow_of_exponent_le hn1
        push_cast
        nlinarith
      · positivity
      · positivity
    have h2 := h1.trans key
    first
      | exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)).mp h2
      | exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) h2
  · have hE : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    simp only [hE, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
