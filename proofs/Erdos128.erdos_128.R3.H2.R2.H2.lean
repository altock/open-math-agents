import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2
import Mathlib

-- Step Erdos128.erdos_128.R3.H2.R2.H2: hypothesis H2 of reduction Erdos128.erdos_128.R3.H2.R2
-- Credit: @altock

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R2.H2 := by
  unfold OMA.R_Erdos128_erdos_128_R3_H2_R2.H2
  intro V _ _ G _ S
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Eq.trans ?_ (Finset.sum_coe_sort S _)
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun x => Finset.mem_coe)) _ _ ?_
  intro v
  try dsimp only
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun w _ => w.1)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_filter]
    exact ⟨w.2, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨⟨b, hb.1⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hb.2, rfl⟩
