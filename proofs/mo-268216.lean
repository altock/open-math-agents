import OMAStatements.S_mo_268216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  refine ⟨(⊤ : SimpleGraph (Fin s)).comap Prod.fst,
    (Equiv.prodComm (Fin s) (Fin r)).trans finProdFinEquiv, ?_, ?_, ?_⟩
  · intro u v
    have key : ∀ w : Fin s × Fin r,
        (((Equiv.prodComm (Fin s) (Fin r)).trans finProdFinEquiv) w).val % s = w.1.val := by
      intro w
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.1.isLt]
    rw [key, key, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    exact not_congr Fin.ext_iff
  · refine ⟨fun u v => if u.1 = v.1 then 1 else 0, ?_, ?_, ?_⟩
    · intro u v
      simp only [eq_comm]
    · intro u v h
      have e : u.1 = v.1 := by
        by_contra hne
        exact h (by simpa using hne)
      simp [e]
    · intro x
      have hrow : ∀ u : Fin s × Fin r,
          ∑ v, (if u.1 = v.1 then (1:ℝ) else 0) * x v = ∑ j, x (u.1, j) := by
        intro u
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      simp only [hrow]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
        (f := fun j => x (i, j))
      simp only [Finset.card_univ, Fintype.card_fin] at h
      calc ∑ j, x (i, j) * ∑ j', x (i, j') = (∑ j, x (i, j)) ^ 2 := by
            rw [sq, Finset.sum_mul]
        _ ≤ (r:ℝ) * ∑ j, x (i, j) ^ 2 := h
  · rintro t ⟨M, -, hM, hq⟩
    let x : Fin s × Fin r → ℝ := fun u => if u.1 = (⟨0, hs⟩ : Fin s) then 1 else 0
    have hx : ∀ u v, x u * (M u v * x v) = x u * x v := by
      intro u v
      by_cases hu : u.1 = (⟨0, hs⟩ : Fin s)
      · by_cases hv : v.1 = (⟨0, hs⟩ : Fin s)
        · have h1 : M u v = 1 := hM u v (by simp [hu, hv])
          rw [h1, one_mul]
        · simp [x, hv]
      · simp [x, hu]
    have hsum : ∑ u, x u = r := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, hs⟩ : Fin s)]
      · simp [x]
      · intro b _ hb
        simp [x, hb]
      · simp
    have hsq : ∑ u, x u ^ 2 = r := by
      rw [← hsum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : u.1 = (⟨0, hs⟩ : Fin s) <;> simp [x, hu]
    have h := hq x
    have hL : ∑ u, x u * ∑ v, M u v * x v = (r:ℝ) * r := by
      simp only [Finset.mul_sum, hx]
      rw [← Finset.sum_mul_sum, hsum]
    rw [hL, hsq] at h
    exact le_of_mul_le_mul_right h (by exact_mod_cast hr)
