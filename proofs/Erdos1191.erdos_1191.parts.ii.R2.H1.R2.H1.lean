import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2
import Mathlib

-- Step Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1191.erdos_1191.parts.ii.R2.H1.R2
-- Credit: @altock

lemma choose_p (j : ℕ) : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
    (6 ≤ j → 2^j < 8*p^2 ∧ 2*p^2 ≤ 2^j) := by
  by_cases hj : 6 ≤ j
  swap
  · exact ⟨3, Nat.prime_three, le_refl _, fun h => absurd h hj⟩
  have h64 : 2^6 ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨N, hN⟩ : ∃ N, N = 2^j := ⟨_, rfl⟩
  rw [← hN]
  rw [← hN] at h64
  norm_num at h64
  have hn2 : 2 ≤ Nat.sqrt (N/8) := Nat.le_sqrt.mpr (by omega)
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt (N/8)) (by omega)
  have h1 : Nat.sqrt (N/8) ^ 2 ≤ N/8 := Nat.sqrt_le' (N/8)
  have h2 : N/8 < (Nat.sqrt (N/8) + 1)^2 := Nat.lt_succ_sqrt' (N/8)
  refine ⟨p, hp, by omega, fun _ => ⟨?_, ?_⟩⟩
  · have : (Nat.sqrt (N/8)+1)^2 ≤ p^2 := Nat.pow_le_pow_left hlt 2
    omega
  · have : p^2 ≤ (2*Nat.sqrt (N/8))^2 := Nat.pow_le_pow_left hle 2
    have e : (2*Nat.sqrt (N/8))^2 = 4*(Nat.sqrt (N/8))^2 := by ring
    omega

lemma key (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (k1 k2 k3 k4 : ℕ)
    (ha : k1 < p) (_hb : k2 < p) (hc : k3 < p) (hd : k4 < p)
    (hs : k1 + k2 = k3 + k4)
    (hr : k1^2 % p + k2^2 % p = k3^2 % p + k4^2 % p) : k1 = k3 ∨ k1 = k4 := by
  have := Fact.mk hp
  have e : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = b → a = b := by
    intro a b ha hb h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  have hs' : (k1 : ZMod p) + k2 = k3 + k4 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have hr' : ((k1^2 % p : ℕ) : ZMod p) + ((k2^2 % p : ℕ) : ZMod p)
      = ((k3^2 % p : ℕ) : ZMod p) + ((k4^2 % p : ℕ) : ZMod p) := by
    rw [← Nat.cast_add, ← Nat.cast_add, hr]
  simp only [ZMod.natCast_mod] at hr'
  push_cast at hr'
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2:ℕ) : ZMod p) = ((0:ℕ) : ZMod p) := by exact_mod_cast h
    have := e 2 0 (by omega) (by omega) h'
    omega
  have hprod : (2:ZMod p) * (((k1:ZMod p) - k3) * ((k1:ZMod p) - k4)) = 0 := by
    linear_combination hr' - ((k2:ZMod p) + k3 + k4 - k1) * hs'
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd h two
  rcases mul_eq_zero.mp h with h | h
  · left; exact e _ _ ha hc (sub_eq_zero.mp h)
  · right; exact e _ _ ha hd (sub_eq_zero.mp h)

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2.H1
  classical
  choose P hP using fun j => choose_p j
  refine ⟨1, 6, fun j => if 6 ≤ j then (Finset.range (P j)).image
    (fun k => 2^j + 2*(P j)*k + k^2 % (P j)) else ∅, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : 6 ≤ j
    · simp only [hj, ↓reduceIte]
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      obtain ⟨_, h3, h⟩ := hP j
      obtain ⟨_, hb⟩ := h hj
      have hr : k^2 % P j < P j := Nat.mod_lt _ (by omega)
      have : 2 * P j * (k+1) ≤ 2 * P j * P j := Nat.mul_le_mul_left _ (by omega)
      have key2 : 2 * P j * k + k^2 % P j < 2^j := by nlinarith
      rw [Finset.mem_Ico, pow_succ 2 j, add_assoc]
      clear this hr hb h
      generalize 2 * P j * k + k^2 % P j = s at key2 ⊢
      generalize (2:ℕ)^j = t at key2 ⊢
      omega
    · simp [hj]
  · intro j a ha b hb u hu v hv hsum
    by_cases hj : 6 ≤ j
    · simp only [hj, ↓reduceIte, Finset.mem_image, Finset.mem_range] at ha hb hu hv
      obtain ⟨k1, h1, rfl⟩ := ha
      obtain ⟨k2, h2, rfl⟩ := hb
      obtain ⟨k3, h3, rfl⟩ := hu
      obtain ⟨k4, h4, rfl⟩ := hv
      obtain ⟨hp, hp3, -⟩ := hP j
      have r1 := Nat.mod_lt (k1^2) (show 0 < P j by omega)
      have r2 := Nat.mod_lt (k2^2) (show 0 < P j by omega)
      have r3 := Nat.mod_lt (k3^2) (show 0 < P j by omega)
      have r4 := Nat.mod_lt (k4^2) (show 0 < P j by omega)
      have hs : k1 + k2 = k3 + k4 := by
        generalize k1^2 % P j = m1 at *
        generalize k2^2 % P j = m2 at *
        generalize k3^2 % P j = m3 at *
        generalize k4^2 % P j = m4 at *
        generalize P j = p at *
        generalize (2:ℕ)^j = t at hsum
        have e : 2*p*(k1+k2) + (m1+m2) = 2*p*(k3+k4) + (m3+m4) := by
          first
            | linarith
            | (ring_nf; ring_nf at hsum ⊢; omega)
        clear hsum
        rcases lt_trichotomy (k1+k2) (k3+k4) with h | h | h
        · exfalso
          have h' := Nat.mul_le_mul_left (2*p) (show k1+k2+1 ≤ k3+k4 by omega)
          rw [mul_add, mul_one] at h'
          generalize 2*p*(k1+k2) = A at h' e
          generalize 2*p*(k3+k4) = B at h' e
          omega
        · exact h
        · exfalso
          have h' := Nat.mul_le_mul_left (2*p) (show k3+k4+1 ≤ k1+k2 by omega)
          rw [mul_add, mul_one] at h'
          generalize 2*p*(k1+k2) = A at h' e
          generalize 2*p*(k3+k4) = B at h' e
          omega
      have hr : k1^2 % P j + k2^2 % P j = k3^2 % P j + k4^2 % P j := by
        have : 2*P j*(k1+k2) = 2*P j*(k3+k4) := by rw [hs]
        nlinarith
      rcases key (P j) hp hp3 k1 k2 k3 k4 h1 h2 h3 h4 hs hr with e | e
      · left
        subst e
        have : k2 = k4 := by omega
        subst this
        exact ⟨rfl, rfl⟩
      · right
        subst e
        have : k2 = k3 := by omega
        subst this
        exact ⟨rfl, rfl⟩
    · simp [hj] at ha
  · intro j hj
    simp only [hj, ↓reduceIte]
    obtain ⟨hp, hp3, h⟩ := hP j
    obtain ⟨ha, -⟩ := h hj
    have inj : Function.Injective (fun k => 2^j + 2*(P j)*k + k^2 % (P j)) := by
      intro x y hxy
      simp only at hxy
      have rx := Nat.mod_lt (x^2) (show 0 < P j by omega)
      have ry := Nat.mod_lt (y^2) (show 0 < P j by omega)
      clear ha h
      generalize x^2 % P j = mx at *
      generalize y^2 % P j = my at *
      generalize P j = p at *
      generalize (2:ℕ)^j = t at hxy
      rcases lt_trichotomy x y with h | h | h
      · exfalso
        have h' := Nat.mul_le_mul_left (2*p) (show x+1 ≤ y by omega)
        rw [mul_add, mul_one] at h'
        generalize 2*p*x = A at h' hxy
        generalize 2*p*y = B at h' hxy
        omega
      · exact h
      · exfalso
        have h' := Nat.mul_le_mul_left (2*p) (show y+1 ≤ x by omega)
        rw [mul_add, mul_one] at h'
        generalize 2*p*x = A at h' hxy
        generalize 2*p*y = B at h' hxy
        omega
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
    have h16 : 16 ≤ (j+1)^4 := by
      calc (16:ℕ) = 2^4 := by norm_num
        _ ≤ (j+1)^4 := Nat.pow_le_pow_left (by omega) 4
    show 2^j ≤ P j ^ 2 * (j+1)^4
    nlinarith [Nat.mul_le_mul_left (P j ^ 2) h16]
