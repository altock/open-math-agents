import OMAStatements.S_mo_373158
import Mathlib

private lemma intJac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    refine le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_jacobson_iff] at hx
    obtain ⟨z, hz⟩ := hx (2 * x)
    rw [Ideal.mem_bot] at hz
    have h1 : (2 * x * x + 1) * z = 1 := by linear_combination hz
    have h2 : 2 * x * x + 1 ∣ 1 := Dvd.intro z h1
    have h3 : 2 * x * x + 1 ≤ 1 := Int.le_of_dvd one_pos h2
    have h4 : x * x = 0 := le_antisymm (by linarith) (mul_self_nonneg x)
    rw [Ideal.mem_bot]
    exact mul_self_eq_zero.1 h4
  · have hmax : P.IsMaximal := hP.isMaximal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem OMA.solution : type_of% @OMA.S_mo_373158.main := by
  intro K _ hfg
  classical
  haveI := intJac
  obtain ⟨S, hS⟩ := hfg.out
  let T : Set K := (fun u : Kˣ => (u : K)) '' (S : Set Kˣ) ∪
    (fun u : Kˣ => ((u⁻¹ : Kˣ) : K)) '' (S : Set Kˣ)
  have hTfin : T.Finite := (S.finite_toSet.image _).union (S.finite_toSet.image _)
  let H : Subgroup Kˣ :=
    { carrier := {u | (u : K) ∈ Algebra.adjoin ℤ T ∧ ((u⁻¹ : Kˣ) : K) ∈ Algebra.adjoin ℤ T}
      mul_mem' := by
        intro a b ha hb
        refine ⟨?_, ?_⟩
        · rw [Units.val_mul]
          exact mul_mem ha.1 hb.1
        · rw [mul_inv_rev, Units.val_mul]
          exact mul_mem hb.2 ha.2
      one_mem' := by
        refine ⟨?_, ?_⟩
        · rw [Units.val_one]
          exact one_mem _
        · rw [inv_one, Units.val_one]
          exact one_mem _
      inv_mem' := by
        intro a ha
        refine ⟨ha.2, ?_⟩
        rw [inv_inv]
        exact ha.1 }
  have hle : Subgroup.closure (S : Set Kˣ) ≤ H := by
    rw [Subgroup.closure_le]
    intro u hu
    exact ⟨Algebra.subset_adjoin (Or.inl ⟨u, hu, rfl⟩),
      Algebra.subset_adjoin (Or.inr ⟨u, hu, rfl⟩)⟩
  have htop : Algebra.adjoin ℤ T = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]
      exact zero_mem _
    · have hmem : Units.mk0 x hx ∈ H := hle (by rw [hS]; exact Subgroup.mem_top _)
      exact hmem.1
  haveI : Algebra.FiniteType ℤ K := ⟨Subalgebra.fg_def.2 ⟨T, hTfin, htop⟩⟩
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  by_cases hinj : Function.Injective (algebraMap ℤ K)
  · exfalso
    haveI : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
    exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField K))
  · rw [injective_iff_map_eq_zero] at hinj
    push_neg at hinj
    obtain ⟨n, hn, hn0⟩ := hinj
    refine Module.finite_of_fg_torsion K ?_
    intro x
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, ?_⟩
    show n • x = 0
    have hn' : ((n : ℤ) : K) = 0 := by simpa using hn
    rw [zsmul_eq_mul, hn', zero_mul]
