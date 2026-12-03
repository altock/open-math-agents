import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1
import Mathlib

-- Step Erdos342.erdos_342.parts.iii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos342.erdos_342.parts.iii.R1.H2.R1
-- Credit: @altock

open OMA.R_Erdos342_erdos_342_parts_iii_R1 Erdos342 in
theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1
  intro h a ha M
  have hm : StrictMono a := by
    first
      | exact ulam_strictMono ha
      | exact ulam_strictMono a ha
      | exact ha.strictMono
      | exact ha.1
  obtain ⟨K, hK⟩ := h a ha (2 * M)
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hn0 : n ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hk : K ≤ Nat.log 2 n := by
    first
      | exact Nat.le_log_of_pow_le (by norm_num) hn
      | exact (Nat.pow_le_iff_le_log (by norm_num) hn0).mp hn
  have h3 := hK _ hk
  have h4 : a (2 ^ Nat.log 2 n) ≤ a n := hm.monotone h1
  calc M * n ≤ M * 2 ^ (Nat.log 2 n + 1) := Nat.mul_le_mul_left _ h2.le
    _ = 2 * M * 2 ^ Nat.log 2 n := by ring
    _ ≤ a (2 ^ Nat.log 2 n) := h3
    _ ≤ a n := h4
