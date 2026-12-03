import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1
import Mathlib

-- Step Erdos390.erdos_390.R1.H2.R1.H1: hypothesis H1 of reduction Erdos390.erdos_390.R1.H2.R1
-- Credit: @altock

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos390_erdos_390_R1_H2_R1.H1
  intro h
  have hc : CauchySeq (fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
    have hmpos : (0:ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by
      have : 0 < m := by exact_mod_cast hmpos
      exact this
    obtain ⟨N, hN2, hN⟩ := h m hm1
    refine ⟨N, fun n hn => ?_⟩
    have key := hN N n le_rfl hn
    have hN0 : (0:ℝ) < N := by
      have : (2:ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    have hn0 : (0:ℝ) < n := by
      have : (2:ℝ) ≤ n := by exact_mod_cast (le_trans hN2 hn)
      linarith
    have hnN : (0:ℝ) < (n:ℝ) * N := mul_pos hn0 hN0
    rw [Real.dist_eq, div_div_eq_mul_div, div_div_eq_mul_div,
      div_sub_div _ _ hn0.ne' hN0.ne', abs_div, abs_of_pos hnN, div_lt_iff₀ hnN]
    have key' : (m:ℝ) * |((Erdos390.f n : ℝ) - 2 * n) * Real.log n * N
        - n * (((Erdos390.f N : ℝ) - 2 * N) * Real.log N)| ≤ (N:ℝ) * n := by
      rw [show ((Erdos390.f n : ℝ) - 2 * n) * Real.log n * N
          - n * (((Erdos390.f N : ℝ) - 2 * N) * Real.log N)
          = -((((Erdos390.f N : ℝ) - 2 * (N:ℝ)) * Real.log (N:ℝ)) * (n:ℝ) -
            (((Erdos390.f n : ℝ) - 2 * (n:ℝ)) * Real.log (n:ℝ)) * (N:ℝ)) by ring, abs_neg]
      exact key
    have hme : 2 < (m:ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hm
      linarith
    have h3 := mul_lt_mul_of_pos_right hme hnN
    by_contra hcon
    push_neg at hcon
    have h4 := mul_le_mul_of_nonneg_left hcon hmpos.le
    nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L, hL⟩
