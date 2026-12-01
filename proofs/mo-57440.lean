import OMAStatements.S_mo_57440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  constructor
  · intro S hS
    by_contra hlt
    push_neg at hlt
    have h1 : (S.image Prod.fst).card < q := lt_of_le_of_lt Finset.card_image_le hlt
    have h2 : (S.image Prod.snd).card < q := lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨r, hr⟩ : ∃ r, r ∉ S.image Prod.fst := by
      by_contra h
      push_neg at h
      have e : S.image Prod.fst = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [e, Finset.card_univ, Fintype.card_fin] at h1
      exact lt_irrefl _ h1
    obtain ⟨c, hc⟩ : ∃ c, c ∉ S.image Prod.snd := by
      by_contra h
      push_neg at h
      have e : S.image Prod.snd = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [e, Finset.card_univ, Fintype.card_fin] at h2
      exact lt_irrefl _ h2
    obtain ⟨y, hy, h | h⟩ := hS (r, c)
    · exact hr (Finset.mem_image.2 ⟨y, hy, h.symm⟩)
    · exact hc (Finset.mem_image.2 ⟨y, hy, h.symm⟩)
  · refine ⟨Finset.univ.image (fun i : Fin q => (i, i)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      simp
    · intro x
      exact ⟨(x.1, x.1), Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩
