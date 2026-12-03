import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1
import Mathlib

-- Step Erdos323.erdos_323.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos323.erdos_323.parts.ii.R1.H2.R1
-- Credit: @altock

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1
  intro h k m hm hmk
  obtain ⟨C, X, hC, hX⟩ := h k m hm hmk
  apply Asymptotics.IsBigO.of_bound (C:ℝ)
  filter_upwards [Filter.eventually_ge_atTop X] with x hx
  have h1 := hX x hx
  have hk : k ≠ 0 := by omega
  have hkpos : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ (x:ℝ) ^ ((m:ℝ)/(k:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb0 : (0:ℝ) ≤ (Erdos323.f k m x : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]
  have hak : ((x:ℝ) ^ ((m:ℝ)/(k:ℝ))) ^ k = (x:ℝ)^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
  have hCk : (C:ℝ) ≤ (C:ℝ)^k := by
    have : (1:ℝ) ≤ C := by exact_mod_cast hC
    exact le_self_pow₀ this hk
  have hreal : (x:ℝ)^m ≤ (C:ℝ) * (Erdos323.f k m x : ℝ)^k := by exact_mod_cast h1
  have key : ((x:ℝ) ^ ((m:ℝ)/(k:ℝ))) ^ k ≤ ((C:ℝ) * (Erdos323.f k m x : ℝ))^k := by
    rw [hak, mul_pow]
    calc (x:ℝ)^m ≤ (C:ℝ) * (Erdos323.f k m x : ℝ)^k := hreal
      _ ≤ (C:ℝ)^k * (Erdos323.f k m x : ℝ)^k :=
          mul_le_mul_of_nonneg_right hCk (by positivity)
  exact (pow_le_pow_iff_left₀ ha0 (by positivity) hk).mp key
