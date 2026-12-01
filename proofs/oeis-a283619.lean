import OMAStatements.S_oeis_a283619
import Mathlib

/-!
At base 7 the reported minimum is too large. For the positive sums, the
divisor depends only on the exponent modulo 24. For the differences, only
the first sixteen exponents can give a positive number.
-/

namespace A283619Counterexample

def witness : ℕ := 31787361191034

private def sumDivisor : Fin 24 → ℕ :=
  ![5, 181, 19, 43, 5, 19, 193, 13, 5, 43, 1201, 19,
    5, 181, 19, 43, 5, 19, 1201, 13, 5, 43, 409, 19]

private def differenceDivisor : Fin 16 → ℕ :=
  ![7, 13, 5, 17, 53, 67, 5, 181, 11, 33937, 5, 30469, 43, 13, 5, 8951]

private theorem sumCertificate : ∀ r : Fin 24,
    2 ≤ sumDivisor r ∧ sumDivisor r < witness ∧
    7 ^ 24 ≡ 1 [MOD sumDivisor r] ∧
    witness + 7 ^ r.val ≡ 0 [MOD sumDivisor r] := by decide

private theorem differenceCertificate : ∀ e : Fin 16,
    2 ≤ differenceDivisor e ∧ differenceDivisor e < witness - 7 ^ e.val ∧
    differenceDivisor e ∣ witness - 7 ^ e.val := by decide

private theorem sum_not_prime (e : ℕ) : ¬ (witness + 7 ^ e).Prime := by
  let r : Fin 24 := ⟨e % 24, Nat.mod_lt _ (by decide)⟩
  obtain ⟨htwo, hlt, hperiod, hzero⟩ := sumCertificate r
  have hpow : 7 ^ e ≡ 7 ^ r.val [MOD sumDivisor r] := calc
    7 ^ e = 7 ^ (r.val + 24 * (e / 24)) :=
      congrArg (fun n : ℕ => (7 : ℕ) ^ n) (Nat.mod_add_div e 24).symm
    _ = 7 ^ r.val * (7 ^ 24) ^ (e / 24) := by rw [pow_add, pow_mul]
    _ ≡ 7 ^ r.val * 1 ^ (e / 24) [MOD sumDivisor r] :=
      (hperiod.pow (e / 24)).mul_left _
    _ = 7 ^ r.val := by simp
  exact Nat.not_prime_of_dvd_of_lt
    (Nat.modEq_zero_iff_dvd.mp ((hpow.add_left witness).trans hzero))
    htwo (lt_of_lt_of_le hlt (Nat.le_add_right _ _))

theorem qualifies : witness ∈ OMA.S_oeis_a283619.candidates 7 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨p, e, hp, hadd | hsub⟩
  · have he : e < 16 := by
      by_contra! h
      have hpow : (7 : ℕ) ^ 16 ≤ 7 ^ e := Nat.pow_le_pow_right (by decide) h
      have hlarge : witness < 7 ^ 16 := by decide
      omega
    obtain ⟨htwo, hlt, hdvd⟩ := differenceCertificate ⟨e, he⟩
    have hdiff : witness - 7 ^ e = p := by omega
    exact Nat.not_prime_of_dvd_of_lt (hdiff ▸ hdvd) htwo (hdiff ▸ hlt) hp
  · exact sum_not_prime e (hsub ▸ hp)

end A283619Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283619.main) := by
  intro h
  have hle := (h ⟨5, by decide⟩).2 A283619Counterexample.qualifies
  exact (by decide : ¬ (40743218950116 ≤ A283619Counterexample.witness)) hle
