import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1

/-! The Jones gap principle via the integral conjugate of the regular extension. -/

namespace DiophantineGap

open DiophantineTuple

private theorem gap_int (a b c r s t : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r ^ 2 = a*b+1) (hs : s ^ 2 = a*c+1) (ht : t ^ 2 = b*c+1) :
    c = a+b+2*r ∨ a+b+4*a*b < c := by
  let M := a+b+c+2*a*b*c
  let w := r*s*t
  let e := M-2*w
  have hw : w^2 = (a*b+1)*(a*c+1)*(b*c+1) := by
    dsimp [w]
    rw [mul_pow, mul_pow, hr, hs, ht]
  have hbe : b*e+1 = (b*s-r*t)^2 := by
    dsimp [e,M,w]
    rw [sub_sq, mul_pow, mul_pow, hs, hr, ht]
    ring
  have he0 : 0 ≤ e := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show e ≤ -1 by omega) (show 0 ≤ b by omega)
    nlinarith [sq_nonneg (b*s-r*t)]
  have hprod : e*(M+2*w) = (c-a-b)^2-4*r^2 := by
    calc
      _ = M^2-4*w^2 := by dsimp [e]; ring
      _ = _ := by rw [hw, hr]; dsimp [M]; ring
  have hw0 : 0 ≤ w := mul_nonneg (mul_nonneg hr0 hs0) ht0
  have hbc0 : 0 ≤ b := by omega
  have hc0 : 0 ≤ c := by omega
  have hdiff : 0 < (2*w)^2 - (a+b+2*a*b*c)^2 := by
    calc
      0 < 4*a*b*c^2 + (a+b)*(4*c-a-b) + 4*a*b + 4 := by
        have := mul_nonneg (show 0 ≤ a+b by omega) (show 0 ≤ 4*c-a-b by omega)
        positivity
      _ = _ := by rw [mul_pow, hw]; ring
  have hec : e < c := by
    have hx := (sq_lt_sq₀ (show 0 ≤ a+b+2*a*b*c by positivity)
      (show 0 ≤ 2*w by positivity)).mp (sub_pos.mp hdiff)
    dsimp [e,M]
    omega
  have hconj : 4*a*b*c < M+2*w := by
    dsimp [e,M] at hec
    dsimp [M]
    linarith
  have hcj0 : 0 ≤ M+2*w := le_trans (by positivity) hconj.le
  have hsq : 4*r^2 ≤ (c-a-b)^2 := by nlinarith only [hprod, mul_nonneg he0 hcj0]
  have har : a ≤ r := by
    have hp := mul_le_mul_of_nonneg_left hab.le ha.le
    by_contra! h
    nlinarith only [hr, hp, mul_self_lt_mul_self hr0 h]
  have hsgn : 0 ≤ c-a-b := by
    by_contra! h
    have hl : -(c-a-b) < 2*r := by omega
    nlinarith only [hsq, mul_self_lt_mul_self (by omega : 0 ≤ -(c-a-b)) hl]
  by_cases hz : e = 0
  · left
    rw [hz, zero_mul] at hprod
    have heq : (c-a-b)^2 = (2*r)^2 := by nlinarith only [hprod]
    have := (sq_eq_sq₀ hsgn (by omega : 0 ≤ 2*r)).mp heq
    omega
  · right
    have he1 : 1 ≤ e := by omega
    have hp := mul_le_mul_of_nonneg_right he1 hcj0
    have hlt : 4*a*b*c < (c-a-b)*c := by
      have hu := mul_le_mul_of_nonneg_left (show c-a-b ≤ c by omega) hsgn
      nlinarith only [hconj, hp, hprod, hu, sq_nonneg r]
    have := lt_of_mul_lt_mul_right hlt (by omega : 0 ≤ c)
    omega

theorem gap (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (h : IsIntegralDiophantineTuple {a,b,c}) :
    c = a+b+2*Nat.sqrt (a*b+1) ∨ a+b+4*a*b < c := by
  have ha : 0 < a := Nat.pos_of_ne_zero (h.1 a (by simp))
  obtain ⟨r, hr⟩ := h.2 a (by simp) b (by simp) hab.ne
  obtain ⟨s, hs⟩ := h.2 a (by simp) c (by simp) (hab.trans hbc).ne
  obtain ⟨t, ht⟩ := h.2 b (by simp) c (by simp) hbc.ne
  have hroot : Nat.sqrt (a*b+1) = r := by rw [hr, Nat.sqrt_eq]
  rw [hroot]
  have hr' : r^2=a*b+1 := by simpa [pow_two] using hr.symm
  have hs' : s^2=a*c+1 := by simpa [pow_two] using hs.symm
  have ht' : t^2=b*c+1 := by simpa [pow_two] using ht.symm
  exact_mod_cast gap_int a b c r s t (by exact_mod_cast ha) (by exact_mod_cast hab)
    (by exact_mod_cast hbc) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hr') (by exact_mod_cast hs') (by exact_mod_cast ht')

end DiophantineGap

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1.H1 :=
  by exact DiophantineGap.gap
