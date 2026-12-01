import Mathlib

open Finset

namespace PascalFiber

/-- Number of index subsets of the first k weights with prescribed total. -/
private def fiber (w : ℕ → ℕ) (k t : ℕ) : Finset (Finset ℕ) :=
  (range k).powerset.filter (fun S => ∑ i ∈ S, w i = t)

private theorem mem_fiber {w k t S} :
    S ∈ fiber w k t ↔ S ⊆ range k ∧ ∑ i ∈ S, w i = t := by
  simp [fiber]

private theorem next (w : ℕ → ℕ) (k t : ℕ) :
    (fiber w (k+1) t).card = (fiber w k t).card +
      (if w k ≤ t then (fiber w k (t-w k)).card else 0) := by
  let add := (fiber w k (t-w k)).image (insert k)
  have hk {s : Finset ℕ} (h : s ⊆ range k) : k ∉ s := by
    intro hmem
    have := mem_range.mp (h hmem)
    omega
  have eqn : fiber w (k+1) t = fiber w k t ∪ (if w k ≤ t then add else ∅) := by
    ext s
    rw [mem_union, mem_fiber, mem_fiber]
    constructor
    · rintro ⟨hs, ht⟩
      by_cases h : k ∈ s
      · right
        let a := s.erase k
        have ha : a ⊆ range k := by
          intro i hi
          have hh := mem_erase.mp hi
          have := mem_range.mp (hs hh.2)
          exact mem_range.mpr (by omega)
        have hb : insert k a = s := insert_erase h
        have he : w k + ∑ i ∈ a, w i = t := by
          rw [← ht, ← hb, sum_insert (hk ha)]
        have hle : w k ≤ t := by omega
        rw [if_pos hle]
        exact mem_image.mpr ⟨a, mem_fiber.mpr ⟨ha, by omega⟩, hb⟩
      · left
        refine ⟨?_, ht⟩
        intro i hi
        have := mem_range.mp (hs hi)
        have : i ≠ k := fun e => h (e ▸ hi)
        exact mem_range.mpr (by omega)
    · rintro (⟨hs, ht⟩ | h)
      · exact ⟨hs.trans (range_mono (by omega)), ht⟩
      · split_ifs at h with hle
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
          obtain ⟨ha, he⟩ := mem_fiber.mp ha
          refine ⟨?_, ?_⟩
          · rw [range_add_one]
            exact insert_subset_insert _ ha
          · rw [sum_insert (hk ha), he]
            omega
        · simp at h
  have dis : Disjoint (fiber w k t) add := by
    rw [disjoint_left]
    intro s hs hadd
    obtain ⟨a, _, rfl⟩ := mem_image.mp hadd
    exact hk (mem_fiber.mp hs).1 (mem_insert_self _ _)
  rw [eqn]
  split_ifs with h
  · rw [card_union_of_disjoint dis]
    congr 1
    apply card_image_of_injOn
    intro a ha b hb he
    have ha' := hk (mem_fiber.mp ha).1
    have hb' := hk (mem_fiber.mp hb).1
    simpa only [erase_insert ha', erase_insert hb'] using congrArg (fun s : Finset ℕ => s.erase k) he
  · simp

/-- Branch only when the residual coefficient sum can still reach the target. -/
private def ways : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => if t = 0 then 1 else 0
  | w::ws, b, t => if b < t then 0 else
      ways ws (b-w) t + if w ≤ t then ways ws (b-w) (t-w) else 0

private theorem ways_ok (w : ℕ → ℕ) (k t : ℕ) :
    ways (((List.range k).reverse).map w) (∑ i ∈ range k, w i) t = (fiber w k t).card := by
  induction k generalizing t with
  | zero =>
    by_cases h : t = 0
    · subst t
      simp [ways, fiber, filter_singleton]
    · simp [ways, fiber, filter_singleton, h, Ne.symm h]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [ways, sum_range_succ]
    split_ifs with h
    · have he : fiber w (k+1) t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨hs, ht⟩ := mem_fiber.mp hs
        have hle := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le (w i))
        rw [ht, sum_range_succ] at hle
        omega
      simp [he]
    all_goals simp_all [next]

private def fastRow (n : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 =>
    let xs := fastRow n k
    (xs.headD 0 * (n-k) / (k+1)) :: xs

private theorem fastRow_ok (n k : ℕ) :
    fastRow n k = (List.range (k+1)).reverse.map (Nat.choose n) := by
  induction k with
  | zero => simp [fastRow]
  | succ k ih =>
    have head : (fastRow n k).headD 0 = n.choose k := by
      rw [ih, List.range_succ, List.reverse_append]
      simp
    rw [fastRow, head, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k), ih]
    rw [List.range_succ (n := k+1), List.reverse_append]
    simp

private theorem total_ok (w : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range k, w i) = ((List.range k).reverse.map w).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, sum_range_succ, ih]
    simp [Nat.add_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem row713 :
    (((range 357).powerset).filter (fun S => ∑ i ∈ S, Nat.choose 713 i = Nat.choose 713 273)).card = 2 := by
  change (fiber (Nat.choose 713) 357 (Nat.choose 713 273)).card = 2
  rw [← ways_ok, ← fastRow_ok 713 356]
  have total : (∑ i ∈ range 357, Nat.choose 713 i) = (fastRow 713 356).sum := by
    rw [fastRow_ok]
    exact total_ok (Nat.choose 713) 357
  rw [total, Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 2048 in
theorem row713_hit : Nat.choose 713 271 + Nat.choose 713 272 = Nat.choose 713 273 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

#print axioms row713_hit
#print axioms row713
end PascalFiber
