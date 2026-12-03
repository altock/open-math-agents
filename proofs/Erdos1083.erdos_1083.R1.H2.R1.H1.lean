import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1
import Mathlib

-- Step Erdos1083.erdos_1083.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1083.erdos_1083.R1.H2.R1
-- Credit: @altock

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1
  intro h d hd ε hε
  obtain ⟨m, hdm, hmε⟩ : ∃ m : ℕ, d ≤ m ∧ 1 / ε ≤ (m : ℝ) :=
    ⟨d + ⌈1 / ε⌉₊, by omega, by
      push_cast
      linarith [Nat.le_ceil (1 / ε), (Nat.cast_nonneg d : (0:ℝ) ≤ d)]⟩
  obtain ⟨N, hN⟩ := h d hd m hdm
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  set D := minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n with hD
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdne : (d:ℝ) ≠ 0 := hd0.ne'
  have hmne : (m:ℝ) ≠ 0 := hm0.ne'
  have hj : (0:ℝ) < ((m * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_pos hm0 hd0
  have hz : (0:ℝ) ≤ 1 / ((m * d : ℕ) : ℝ) := div_nonneg zero_le_one hj.le
  have hinv : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm0]
    rw [div_le_iff₀ hε] at hmε
    linarith
  have hexp : 2 / (d : ℝ) - ε ≤ ((2 * m - d : ℕ) : ℝ) * (1 / ((m * d : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : ((2:ℝ) * m - d) * (1 / (m * d)) = 2 / d - 1 / m := by
      field_simp
      try ring
    rw [this]; linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hreal : ((n:ℝ)) ^ (2 * m - d) ≤ ((D:ℝ)) ^ (m * d) := by exact_mod_cast h1
  have key := Real.rpow_le_rpow (by positivity) hreal hz
  have e1 : ((n:ℝ) ^ (2 * m - d)) ^ (1 / ((m * d : ℕ) : ℝ))
      = (n:ℝ) ^ (((2 * m - d : ℕ) : ℝ) * (1 / ((m * d : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have e2 : ((D:ℝ) ^ (m * d)) ^ (1 / ((m * d : ℕ) : ℝ)) = (D:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hj.ne', Real.rpow_one]
  calc (n:ℝ) ^ (2 / (d:ℝ) - ε)
      ≤ (n:ℝ) ^ (((2 * m - d : ℕ) : ℝ) * (1 / ((m * d : ℕ) : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp
    _ = ((n:ℝ) ^ (2 * m - d)) ^ (1 / ((m * d : ℕ) : ℝ)) := e1.symm
    _ ≤ ((D:ℝ) ^ (m * d)) ^ (1 / ((m * d : ℕ) : ℝ)) := key
    _ = (D:ℝ) := e2
