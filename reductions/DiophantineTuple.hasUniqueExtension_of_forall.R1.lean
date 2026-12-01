import FormalConjectures.Wikipedia.DiophantineTuple

/-!
The first hypothesis is the Jones gap principle for triples. The second is the
height bound of He and Togbé, arXiv 2610.18912. The last two are finite
rigidity questions, for Euler triples and for triples beyond the gap.
-/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1

open DiophantineTuple

def H1 : Prop :=
  ∀ a b c : ℕ, a < b → b < c → IsIntegralDiophantineTuple {a, b, c} →
    c = a + b + 2 * Nat.sqrt (a * b + 1) ∨ a + b + 4 * a * b < c

def H2 : Prop :=
  ∀ a b c d : ℕ, a < b → b < c → c < d → IsIntegralDiophantineTuple {a, b, c, d} →
    d ≠ regularExtension a b c → c < 10 ^ 338 ∧ d < 10 ^ (10 ^ 24 : ℕ)

def H3 : Prop :=
  ∀ a b d : ℕ, a < b →
    let c := a + b + 2 * Nat.sqrt (a * b + 1)
    c < 10 ^ 338 → c < d → d < 10 ^ (10 ^ 24 : ℕ) →
    IsIntegralDiophantineTuple {a, b, c, d} → d = regularExtension a b c

def H4 : Prop :=
  ∀ a b c d : ℕ, a < b → a + b + 4 * a * b < c → c < 10 ^ 338 →
    c < d → d < 10 ^ (10 ^ 24 : ℕ) →
    IsIntegralDiophantineTuple {a, b, c, d} → d = regularExtension a b c

theorem main : H1 → H2 → H3 → H4 → type_of% @DiophantineTuple.hasUniqueExtension_of_forall := by
  intro hgap hbound heuler hlarge a b c hcard htr
  refine ⟨htr, ?_⟩
  intro d hquad hd
  obtain ⟨x, y, z, hxy, hyz, hset, hfour, hext, hmax⟩ :
      ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ ({x,y,z} : Finset ℕ) = {a,b,c} ∧
        ({x,y,z,d} : Finset ℕ) = {a,b,c,d} ∧
        regularExtension x y z = regularExtension a b c ∧ max x (max y z) = max a (max b c) := by
    rcases le_total a b with hab | hba <;>
      rcases le_total b c with hbc | hcb <;>
      rcases le_total a c with hac | hca
    all_goals first
      | refine ⟨a,b,c,hab,hbc,?_⟩
      | refine ⟨a,c,b,hac,hcb,?_⟩
      | refine ⟨b,a,c,hba,hac,?_⟩
      | refine ⟨b,c,a,hbc,hca,?_⟩
      | refine ⟨c,a,b,hca,hab,?_⟩
      | refine ⟨c,b,a,hcb,hba,?_⟩
    all_goals simp only [regularExtension, Finset.insert_eq, Finset.union_comm,
      Finset.union_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.mul_comm, Nat.mul_left_comm, max_comm, max_left_comm, and_self]
  have hc3 : ({x,y,z} : Finset ℕ).card = 3 := hset ▸ hcard
  have hxy' : x < y := by
    apply lt_of_le_of_ne hxy
    rintro rfl
    simp only [Finset.insert_idem] at hc3
    have := @Finset.card_le_two ℕ _ x z
    omega
  have hyz' : y < z := by
    apply lt_of_le_of_ne hyz
    rintro rfl
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self y)] at hc3
    have := @Finset.card_le_two ℕ _ x y
    omega
  have hzd : z < d := by simpa only [← hmax, max_eq_right hyz, max_eq_right (hxy.trans hyz)] using hd
  rw [← hext]
  have hQ : IsIntegralDiophantineTuple {x,y,z,d} := hfour ▸ hquad
  by_contra hirr
  obtain ⟨hc, hb⟩ := hbound x y z d hxy' hyz' hzd hQ hirr
  rcases hgap x y z hxy' hyz' (hset ▸ htr) with he | hl
  · subst z
    exact hirr (heuler x y d hxy' hc hzd hb hQ)
  · exact hirr (hlarge x y z d hxy' hl hc hzd hb hQ)

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1
