import OMAStatements.S_mo_390480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have hcop : Nat.Coprime g p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hg).symm
  have h1 : g ^ (p - 1) ≡ 1 [MOD p] := by
    have h := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at h
  have h2 : g ^ (n + (p - 1)) ≡ g ^ n [MOD p] := by
    rw [pow_add]
    simpa using Nat.ModEq.mul_left (g ^ n) h1
  have h3 : g ^ (n + (p - 1)) % p = g ^ n % p := h2
  unfold OMA.S_mo_390480.a
  rw [h3]
