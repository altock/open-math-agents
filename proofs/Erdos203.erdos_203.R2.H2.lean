import OMAReductions.R_Erdos203_erdos_203_R2
import Mathlib

-- Step Erdos203.erdos_203.R2.H2: hypothesis H2 of reduction Erdos203.erdos_203.R2
-- Credit: @altock

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R2.H2 := by
  unfold OMA.R_Erdos203_erdos_203_R2.H2
  intro D n p alpha beta r hD hp hp6 hinj hrdiv
  let s : Option (Fin n) → ℕ := fun o => Option.elim o 6 p
  let a : Option (Fin n) → ℕ := fun o => Option.elim o 1 r
  have hs : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), s o ≠ 0 := by
    intro o _
    cases o with
    | none => show (6:ℕ) ≠ 0; decide
    | some i => show p i ≠ 0; exact (hp i).ne_zero
  have pp : Set.Pairwise (↑(Finset.univ : Finset (Option (Fin n))))
      (Function.onFun Nat.Coprime s) := by
    intro o1 _ o2 _ hne
    cases o1 with
    | none =>
      cases o2 with
      | none => exact absurd rfl hne
      | some j =>
        show Nat.Coprime 6 (p j)
        exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (hp j)).2 (hp6 j))
    | some i =>
      cases o2 with
      | none =>
        show Nat.Coprime (p i) 6
        exact (Nat.Prime.coprime_iff_not_dvd (hp i)).2 (hp6 i)
      | some j =>
        show Nat.Coprime (p i) (p j)
        exact (Nat.coprime_primes (hp i) (hp j)).2 (fun h => hne (by rw [hinj h]))
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s Finset.univ hs pp
  have hk6 : k ≡ 1 [MOD 6] := hk none (Finset.mem_univ _)
  have hkp : ∀ i, k ≡ r i [MOD p i] := fun i => hk (some i) (Finset.mem_univ _)
  set P := ∏ i, p i with hP
  have hPpos : 0 < P := Finset.prod_pos (fun i _ => (hp i).pos)
  have hpP : ∀ i, p i ≤ P := fun i =>
    Nat.le_of_dvd hPpos (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  refine ⟨k + 6 * P, by omega, ?_, ?_, ?_⟩
  · have h1 : (k + 6 * P) % 6 = 1 := by
      have := hk6
      unfold Nat.ModEq at this
      omega
    have hg : Nat.gcd 6 (k + 6 * P) = Nat.gcd ((k + 6 * P) % 6) 6 := Nat.gcd_rec 6 _
    rw [h1, Nat.gcd_one_left] at hg
    show Nat.gcd (k + 6 * P) 6 = 1
    rw [Nat.gcd_comm]
    exact hg
  · intro i
    calc p i ≤ P := hpP i
      _ < k + 6 * P := by omega
      _ = (k + 6 * P) ^ 1 := (pow_one _).symm
      _ ≤ (k + 6 * P) ^ D := Nat.pow_le_pow_right (by omega) hD
  · intro i
    have hx : k + 6 * P ≡ r i [MOD p i] := by
      have h0 : 6 * P ≡ 0 [MOD p i] :=
        Nat.modEq_zero_iff_dvd.2
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) 6)
      have := Nat.ModEq.add_left k h0
      rw [add_zero] at this
      exact this.trans (hkp i)
    have hm : 2 ^ alpha i * 3 ^ beta i * (k + 6 * P) ^ D + 1
        ≡ 2 ^ alpha i * 3 ^ beta i * r i ^ D + 1 [MOD p i] :=
      ((hx.pow D).mul_left _).add_right 1
    exact (hm.dvd_iff dvd_rfl).2 (hrdiv i)
