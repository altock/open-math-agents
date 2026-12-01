import OMAStatements.S_oeis_a379753
import Mathlib

/-!
Proof that every record of A379752 lies in A126706 and is not powerful.

For a divisor `d` of `k` write `e = k / d` and consider three properties:
coprime `d e`, `rad d ∣ e`, `rad e ∣ d`. The count `cnt k` is half the number of divisors
with none of them. Each of the five counts used below is multiplicative over coprime factors
and is explicit on prime powers, so `cnt` can be compared on numbers that share a cofactor.
A powerful `k` with three prime factors is beaten or tied by a smaller member of A375055.
-/

open OMA.S_oeis_a379753

/-- `RD d e`: every prime dividing `d` divides `e`. -/
private def RD (d e : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ∣ e

open Classical in
/-- Number of elements of `s` with property `p`. -/
private noncomputable def cnt' (s : Finset ℕ) (p : ℕ → Prop) : ℕ := (s.filter p).card

private lemma card_eq_cnt' (s : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p]
    (h : ∀ x ∈ s, p x ↔ q x) : (s.filter p).card = cnt' s q := by
  classical
  unfold cnt'
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (h x hx).1 hp⟩
  · rintro ⟨hx, hq⟩
    exact ⟨hx, (h x hx).2 hq⟩

private lemma cnt'_congr (s : Finset ℕ) (p q : ℕ → Prop) (h : ∀ x ∈ s, p x ↔ q x) :
    cnt' s p = cnt' s q := by
  classical
  unfold cnt'
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (h x hx).1 hp⟩
  · rintro ⟨hx, hq⟩
    exact ⟨hx, (h x hx).2 hq⟩

private lemma cnt'_eq_card (s t : Finset ℕ) (p : ℕ → Prop) (h : ∀ x, x ∈ t ↔ x ∈ s ∧ p x) :
    cnt' s p = t.card := by
  classical
  unfold cnt'
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact (h x).symm

private lemma cnt'_split (s : Finset ℕ) (p q : ℕ → Prop) :
    cnt' s p = cnt' s (fun d => p d ∧ q d) + cnt' s (fun d => p d ∧ ¬ q d) := by
  classical
  unfold cnt'
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter] at hx hy
    exact hy.2.2 hx.2.2

private lemma cnt'_compl (s : Finset ℕ) (q : ℕ → Prop) :
    cnt' s (fun _ => True) = cnt' s q + cnt' s (fun d => ¬ q d) := by
  classical
  unfold cnt'
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter] at hx hy
    exact hy.2 hx.2

/-- Inclusion and exclusion for three properties, and the subset bounds. -/
private lemma incl_excl (s : Finset ℕ) (x1 x2 x3 : ℕ → Prop) :
    (cnt' s (fun d => ¬ x1 d ∧ ¬ x2 d ∧ ¬ x3 d) + cnt' s x1 + cnt' s x2 + cnt' s x3
      = cnt' s (fun _ => True) + cnt' s (fun d => x2 d ∧ x3 d)
        + cnt' s (fun d => x1 d ∧ (x2 d ∨ x3 d))) ∧
    cnt' s x2 + cnt' s x3 ≤ cnt' s (fun _ => True) + cnt' s (fun d => x2 d ∧ x3 d) ∧
    cnt' s (fun d => x2 d ∧ x3 d) ≤ cnt' s (fun _ => True) ∧
    cnt' s (fun d => x2 d ∧ x3 d) ≤ cnt' s x2 ∧
    cnt' s (fun d => x2 d ∧ x3 d) ≤ cnt' s x3 := by
  have hT := cnt'_compl s x2
  have h2 := cnt'_split s (fun d => ¬ x2 d) x3
  have h3 := cnt'_split s x3 x2
  have h3' := cnt'_split s x2 x3
  have e2 : cnt' s (fun d => ¬ x2 d ∧ x3 d) = cnt' s (fun d => x3 d ∧ ¬ x2 d) :=
    cnt'_congr s _ _ (fun _ _ => and_comm)
  have e3 : cnt' s (fun d => x3 d ∧ x2 d) = cnt' s (fun d => x2 d ∧ x3 d) :=
    cnt'_congr s _ _ (fun _ _ => and_comm)
  have h4 := cnt'_split s (fun d => ¬ x2 d ∧ ¬ x3 d) x1
  have h5 := cnt'_split s x1 (fun d => x2 d ∨ x3 d)
  have e5 : cnt' s (fun d => (¬ x2 d ∧ ¬ x3 d) ∧ x1 d)
      = cnt' s (fun d => x1 d ∧ ¬ (x2 d ∨ x3 d)) :=
    cnt'_congr s _ _ (fun _ _ => by tauto)
  have e4 : cnt' s (fun d => (¬ x2 d ∧ ¬ x3 d) ∧ ¬ x1 d)
      = cnt' s (fun d => ¬ x1 d ∧ ¬ x2 d ∧ ¬ x3 d) :=
    cnt'_congr s _ _ (fun _ _ => by tauto)
  omega

/-- Number of divisors `d` of `k` with `Q d (k / d)`. -/
private noncomputable def cQ (Q : ℕ → ℕ → Prop) (k : ℕ) : ℕ :=
  cnt' (Nat.divisors k) (fun d => Q d (k / d))

/-- `Q` splits over coprime products. -/
private def CM (Q : ℕ → ℕ → Prop) : Prop :=
  ∀ d1 e1 d2 e2 : ℕ, Nat.Coprime (d1 * e1) (d2 * e2) →
    (Q (d1 * d2) (e1 * e2) ↔ Q d1 e1 ∧ Q d2 e2)

private lemma cQ_mul {Q : ℕ → ℕ → Prop} (hQ : CM Q) {a b : ℕ} (hab : Nat.Coprime a b) :
    cQ Q (a * b) = cQ Q a * cQ Q b := by
  classical
  unfold cQ cnt'
  rw [← Finset.card_product]
  symm
  apply Finset.card_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2)
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy ⊢
    obtain ⟨⟨⟨hxa, ha0⟩, hQx⟩, ⟨hyb, hb0⟩, hQy⟩ := hxy
    refine ⟨⟨Nat.mul_dvd_mul hxa hyb, Nat.mul_ne_zero ha0 hb0⟩, ?_⟩
    rw [Nat.mul_div_mul_comm hxa hyb]
    refine (hQ x (a / x) y (b / y) ?_).2 ⟨hQx, hQy⟩
    rw [Nat.mul_div_cancel' hxa, Nat.mul_div_cancel' hyb]
    exact hab
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hxy hxy'
    obtain ⟨⟨⟨hxa, -⟩, -⟩, ⟨hyb, -⟩, -⟩ := hxy
    obtain ⟨⟨⟨hxa', -⟩, -⟩, ⟨hyb', -⟩, -⟩ := hxy'
    have h : x * y = x' * y' := h
    have c1 : Nat.Coprime y a := (hab.coprime_dvd_right hyb).symm
    have c1' : Nat.Coprime y' a := (hab.coprime_dvd_right hyb').symm
    have c2 : Nat.Coprime x b := hab.coprime_dvd_left hxa
    have c2' : Nat.Coprime x' b := hab.coprime_dvd_left hxa'
    have ex : x = x' := by
      have e1 : Nat.gcd (x * y) a = x := by
        rw [Nat.Coprime.gcd_mul_right_cancel x c1]
        exact Nat.gcd_eq_left hxa
      have e2 : Nat.gcd (x' * y') a = x' := by
        rw [Nat.Coprime.gcd_mul_right_cancel x' c1']
        exact Nat.gcd_eq_left hxa'
      rw [← e1, ← e2, h]
    have ey : y = y' := by
      have e1 : Nat.gcd (x * y) b = y := by
        rw [Nat.Coprime.gcd_mul_left_cancel y c2]
        exact Nat.gcd_eq_left hyb
      have e2 : Nat.gcd (x' * y') b = y' := by
        rw [Nat.Coprime.gcd_mul_left_cancel y' c2']
        exact Nat.gcd_eq_left hyb'
      rw [← e1, ← e2, h]
    rw [ex, ey]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdab, hab0⟩, hQd⟩ := hd
    have ha0 : a ≠ 0 := fun h => hab0 (by rw [h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hab0 (by rw [h, mul_zero])
    have hd' : Nat.gcd d a * Nat.gcd d b = d := by
      rw [← Nat.Coprime.gcd_mul d hab]
      exact Nat.gcd_eq_left hdab
    have h1 : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have h2 : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, hd'⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    have hQ' : Q (Nat.gcd d a * Nat.gcd d b) (a / Nat.gcd d a * (b / Nat.gcd d b)) := by
      rw [← Nat.mul_div_mul_comm h1 h2, hd']
      exact hQd
    have hc : Nat.Coprime (Nat.gcd d a * (a / Nat.gcd d a)) (Nat.gcd d b * (b / Nat.gcd d b)) := by
      rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
      exact hab
    have := (hQ _ _ _ _ hc).1 hQ'
    exact ⟨⟨⟨h1, ha0⟩, this.1⟩, ⟨h2, hb0⟩, this.2⟩

private lemma CM_true : CM (fun _ _ => True) := fun _ _ _ _ _ => by simp

private lemma CM_coprime : CM Nat.Coprime := by
  intro d1 e1 d2 e2 h
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨a, -⟩, -, b⟩
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨a, h2⟩, h3.symm, b⟩

private lemma CM_RD : CM RD := by
  intro d1 e1 d2 e2 h
  constructor
  · intro H
    constructor
    · intro p hp hpd
      rcases (Nat.Prime.dvd_mul hp).1 (H p hp (Dvd.dvd.mul_right hpd d2)) with h1 | h2
      · exact h1
      · exfalso
        have : p ∣ 1 := by
          rw [← Nat.Coprime.gcd_eq_one h]
          exact Nat.dvd_gcd (Dvd.dvd.mul_right hpd e1) (Dvd.dvd.mul_left h2 d2)
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · intro p hp hpd
      rcases (Nat.Prime.dvd_mul hp).1 (H p hp (Dvd.dvd.mul_left hpd d1)) with h1 | h2
      · exfalso
        have : p ∣ 1 := by
          rw [← Nat.Coprime.gcd_eq_one h]
          exact Nat.dvd_gcd (Dvd.dvd.mul_left h1 d1) (Dvd.dvd.mul_right hpd e2)
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      · exact h2
  · rintro ⟨H1, H2⟩ p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h2
    · exact Dvd.dvd.mul_right (H1 p hp h1) e2
    · exact Dvd.dvd.mul_left (H2 p hp h2) e1

private lemma CM_swap {Q : ℕ → ℕ → Prop} (hQ : CM Q) : CM (fun d e => Q e d) := by
  intro d1 e1 d2 e2 h
  exact hQ e1 d1 e2 d2 (by rwa [mul_comm e1 d1, mul_comm e2 d2])

private lemma CM_and {Q Q' : ℕ → ℕ → Prop} (hQ : CM Q) (hQ' : CM Q') :
    CM (fun d e => Q d e ∧ Q' d e) := by
  intro d1 e1 d2 e2 h
  have a := hQ d1 e1 d2 e2 h
  have b := hQ' d1 e1 d2 e2 h
  constructor
  · rintro ⟨x, y⟩
    exact ⟨⟨(a.1 x).1, (b.1 y).1⟩, (a.1 x).2, (b.1 y).2⟩
  · rintro ⟨⟨x1, y1⟩, x2, y2⟩
    exact ⟨a.2 ⟨x1, x2⟩, b.2 ⟨y1, y2⟩⟩

/-- The five counts. -/
private noncomputable def cT (k : ℕ) : ℕ := cQ (fun _ _ => True) k
private noncomputable def c1 (k : ℕ) : ℕ := cQ Nat.Coprime k
private noncomputable def c2 (k : ℕ) : ℕ := cQ RD k
private noncomputable def c3 (k : ℕ) : ℕ := cQ (fun d e => RD e d) k
private noncomputable def c23 (k : ℕ) : ℕ := cQ (fun d e => RD d e ∧ RD e d) k

private lemma cQ_prime_pow (Q : ℕ → ℕ → Prop) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    cQ Q (p ^ a) = cnt' (Finset.range (a + 1)) (fun i => Q (p ^ i) (p ^ (a - i))) := by
  classical
  unfold cQ cnt'
  symm
  apply Finset.card_bij (fun i _ => p ^ i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨pow_dvd_pow p (by omega), (pow_pos hp.pos a).ne'⟩, ?_⟩
    rw [Nat.pow_div (by omega) hp.pos]
    exact hi.2
  · intro i _ j _ h
    exact Nat.pow_right_injective hp.two_le h
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd.1.1
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have := hd.2
    rwa [Nat.pow_div hi hp.pos] at this

private lemma coprime_pp {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    Nat.Coprime (p ^ i) (p ^ j) ↔ i = 0 ∨ j = 0 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have h1 : Nat.Coprime p p :=
      (h.coprime_dvd_left (dvd_pow_self p hc.1)).coprime_dvd_right (dvd_pow_self p hc.2)
    exact hp.one_lt.ne' ((Nat.coprime_self p).1 h1)
  · rintro (h | h)
    · rw [h, pow_zero]
      exact Nat.coprime_one_left _
    · rw [h, pow_zero]
      exact Nat.coprime_one_right _

private lemma RD_pp {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    RD (p ^ i) (p ^ j) ↔ i = 0 ∨ j ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    have := h p hp (dvd_pow_self p hc.1)
    rw [not_not.1 hc.2, pow_zero] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · rintro (h | h) q hq hqd
    · rw [h, pow_zero] at hqd
      exact absurd (Nat.dvd_one.1 hqd) hq.one_lt.ne'
    · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
      rw [this]
      exact dvd_pow_self p h

private lemma cT_pp {p : ℕ} (hp : p.Prime) (a : ℕ) : cT (p ^ a) = a + 1 := by
  unfold cT
  rw [cQ_prime_pow _ hp]
  refine (cnt'_eq_card _ (Finset.range (a + 1)) _ ?_).trans (Finset.card_range _)
  intro i
  simp

private lemma c1_pp {p : ℕ} (hp : p.Prime) (a : ℕ) : c1 (p ^ (a + 1)) = 2 := by
  unfold c1
  rw [cQ_prime_pow _ hp]
  refine (cnt'_eq_card _ {0, a + 1} _ ?_).trans (Finset.card_pair (by omega))
  intro i
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, coprime_pp hp]
  omega

private lemma c2_pp {p : ℕ} (hp : p.Prime) (a : ℕ) : c2 (p ^ (a + 1)) = a + 1 := by
  unfold c2
  rw [cQ_prime_pow _ hp]
  refine (cnt'_eq_card _ (Finset.range (a + 1)) _ ?_).trans (Finset.card_range _)
  intro i
  simp only [Finset.mem_range, RD_pp hp]
  omega

private lemma c3_pp {p : ℕ} (hp : p.Prime) (a : ℕ) : c3 (p ^ (a + 1)) = a + 1 := by
  unfold c3
  rw [cQ_prime_pow _ hp]
  refine (cnt'_eq_card _ (Finset.Ico 1 (a + 2)) _ ?_).trans (by rw [Nat.card_Ico]; omega)
  intro i
  simp only [Finset.mem_range, Finset.mem_Ico, RD_pp hp]
  omega

private lemma c23_pp {p : ℕ} (hp : p.Prime) (a : ℕ) : c23 (p ^ (a + 1)) = a := by
  unfold c23
  rw [cQ_prime_pow _ hp]
  refine (cnt'_eq_card _ (Finset.Ico 1 (a + 1)) _ ?_).trans (by rw [Nat.card_Ico]; omega)
  intro i
  simp only [Finset.mem_range, Finset.mem_Ico, RD_pp hp]
  omega

/-- All five counts of `p ^ (x + 1) * m` for `m` coprime to `p`. -/
private lemma counts_pp_mul {p : ℕ} (hp : p.Prime) (x : ℕ) {m : ℕ}
    (h : Nat.Coprime (p ^ (x + 1)) m) :
    cT (p ^ (x + 1) * m) = (x + 2) * cT m ∧ c1 (p ^ (x + 1) * m) = 2 * c1 m ∧
    c2 (p ^ (x + 1) * m) = (x + 1) * c2 m ∧ c3 (p ^ (x + 1) * m) = (x + 1) * c3 m ∧
    c23 (p ^ (x + 1) * m) = x * c23 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : cT (p ^ (x + 1) * m) = cT (p ^ (x + 1)) * cT m := cQ_mul CM_true h
    rw [cT_pp hp (x + 1)] at e
    exact e
  · have e : c1 (p ^ (x + 1) * m) = c1 (p ^ (x + 1)) * c1 m := cQ_mul CM_coprime h
    rw [c1_pp hp x] at e
    exact e
  · have e : c2 (p ^ (x + 1) * m) = c2 (p ^ (x + 1)) * c2 m := cQ_mul CM_RD h
    rw [c2_pp hp x] at e
    exact e
  · have e : c3 (p ^ (x + 1) * m) = c3 (p ^ (x + 1)) * c3 m := cQ_mul (CM_swap CM_RD) h
    rw [c3_pp hp x] at e
    exact e
  · have e : c23 (p ^ (x + 1) * m) = c23 (p ^ (x + 1)) * c23 m :=
      cQ_mul (CM_and CM_RD (CM_swap CM_RD)) h
    rw [c23_pp hp x] at e
    exact e

private lemma RD_iff {d e : ℕ} (hd : d ≠ 0) : (∀ p ∈ d.primeFactors, p ∣ e) ↔ RD d e := by
  constructor
  · intro h p hp hpd
    exact h p (Nat.mem_primeFactors.2 ⟨hp, hpd, hd⟩)
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- For every `k`: `c2 + c3 ≤ cT + c23`, and the subset bounds. -/
private lemma count_ineq (k : ℕ) :
    c2 k + c3 k ≤ cT k + c23 k ∧ c23 k ≤ cT k ∧ c23 k ≤ c2 k ∧ c23 k ≤ c3 k :=
  (incl_excl k.divisors (fun d => Nat.Coprime d (k / d)) (fun d => RD d (k / d))
    (fun d => RD (k / d) d)).2

/-- The count formula. -/
private lemma count_formula {k : ℕ} (hk : 2 ≤ k) :
    2 * cnt k + c1 k + c2 k + c3 k = cT k + c23 k + 2 := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hie := (incl_excl k.divisors (fun d => Nat.Coprime d (k / d)) (fun d => RD d (k / d))
    (fun d => RD (k / d) d)).1
  -- the divisors with the first property and one of the others are `1` and `k`
  have e6 : cnt' k.divisors
      (fun d => Nat.Coprime d (k / d) ∧ (RD d (k / d) ∨ RD (k / d) d)) = 2 := by
    refine (cnt'_eq_card _ {1, k} _ ?_).trans (Finset.card_pair (by omega))
    intro d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · rw [h]
        refine ⟨⟨one_dvd k, hk0⟩, Nat.coprime_one_left _, Or.inl ?_⟩
        intro p hp hp1
        exact absurd (Nat.dvd_one.1 hp1) hp.one_lt.ne'
      · rw [h, Nat.div_self (by omega)]
        refine ⟨⟨dvd_refl k, hk0⟩, Nat.coprime_one_right _, Or.inr ?_⟩
        intro p hp hp1
        exact absurd (Nat.dvd_one.1 hp1) hp.one_lt.ne'
    · rintro ⟨⟨hd, -⟩, hc, h | h⟩
      · left
        by_contra hd1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        have : p ∣ 1 := by
          rw [← Nat.Coprime.gcd_eq_one hc]
          exact Nat.dvd_gcd hpd (h p hp hpd)
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)
      · right
        have he1 : k / d = 1 := by
          by_contra he1
          obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd he1
          have : p ∣ 1 := by
            rw [← Nat.Coprime.gcd_eq_one hc]
            exact Nat.dvd_gcd (h p hp hpe) hpe
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
        have := Nat.div_mul_cancel hd
        rw [he1, one_mul] at this
        exact this
  -- `cnt k` is the lower half of the divisors with none of the three properties
  have h6 := cnt'_split k.divisors
    (fun d => ¬ Nat.Coprime d (k / d) ∧ ¬ RD d (k / d) ∧ ¬ RD (k / d) d) (fun d => d < k / d)
  have hL : cnt k = cnt' k.divisors
      (fun d => (¬ Nat.Coprime d (k / d) ∧ ¬ RD d (k / d) ∧ ¬ RD (k / d) d) ∧ d < k / d) := by
    unfold cnt
    apply card_eq_cnt'
    intro d hd
    have hdk : d ∣ k := (Nat.mem_divisors.1 hd).1
    have hd0 : d ≠ 0 := fun h => hk0 (by rw [h] at hdk; exact zero_dvd_iff.1 hdk)
    have he0 : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdk) (by omega)).ne'
    have hg := Nat.gcd_pos_of_pos_left (k / d) (Nat.pos_of_ne_zero hd0)
    rw [RD_iff hd0, RD_iff he0]
    constructor
    · rintro ⟨hlt, hgc, h2, h3⟩
      refine ⟨⟨?_, h2, h3⟩, hlt⟩
      intro hc
      rw [Nat.Coprime] at hc
      omega
    · rintro ⟨⟨hgc, h2, h3⟩, hlt⟩
      refine ⟨hlt, ?_, h2, h3⟩
      rw [Nat.Coprime] at hgc
      omega
  have hbij : cnt' k.divisors
      (fun d => (¬ Nat.Coprime d (k / d) ∧ ¬ RD d (k / d) ∧ ¬ RD (k / d) d) ∧ ¬ d < k / d)
      = cnt' k.divisors
      (fun d => (¬ Nat.Coprime d (k / d) ∧ ¬ RD d (k / d) ∧ ¬ RD (k / d) d) ∧ d < k / d) := by
    unfold cnt'
    apply Finset.card_bij (fun d _ => k / d)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdk, -⟩, ⟨hg, h2, h3⟩, hlt⟩ := hd
      have hdd : k / (k / d) = d := Nat.div_div_self hdk hk0
      rw [hdd]
      refine ⟨⟨Nat.div_dvd_of_dvd hdk, hk0⟩, ⟨fun hc => hg hc.symm, h3, h2⟩, ?_⟩
      have hne : k / d ≠ d := by
        intro he
        apply h2
        rw [he]
        exact fun p _ hpd => hpd
      omega
    · intro d hd d' hd' h
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd hd'
      have e1 : k / (k / d) = d := Nat.div_div_self hd.1.1 hk0
      have e2 : k / (k / d') = d' := Nat.div_div_self hd'.1.1 hk0
      have h : k / d = k / d' := h
      rw [← e1, ← e2, h]
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he
      obtain ⟨⟨hek, -⟩, ⟨hg, h2, h3⟩, hlt⟩ := he
      have hee : k / (k / e) = e := Nat.div_div_self hek hk0
      refine ⟨k / e, ?_, hee⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      rw [hee]
      exact ⟨⟨Nat.div_dvd_of_dvd hek, hk0⟩, ⟨fun hc => hg hc.symm, h3, h2⟩, by omega⟩
  have hcT : cT k = cnt' k.divisors (fun _ => True) := rfl
  have hc1 : c1 k = cnt' k.divisors (fun d => Nat.Coprime d (k / d)) := rfl
  have hc2 : c2 k = cnt' k.divisors (fun d => RD d (k / d)) := rfl
  have hc3 : c3 k = cnt' k.divisors (fun d => RD (k / d) d) := rfl
  have hc23 : c23 k = cnt' k.divisors (fun d => RD d (k / d) ∧ RD (k / d) d) := rfl
  omega

private lemma cnt'_le_card (s : Finset ℕ) (p : ℕ → Prop) : cnt' s p ≤ s.card := by
  classical
  unfold cnt'
  exact Finset.card_filter_le _ _

private lemma powerful_split {a b : ℕ} (hab : Nat.Coprime a b) (h : Powerful (a * b)) :
    Powerful a ∧ Powerful b := by
  obtain ⟨h1, h2⟩ := h
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h1
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    omega
  refine ⟨⟨Nat.pos_of_ne_zero ha0, ?_⟩, ⟨Nat.pos_of_ne_zero hb0, ?_⟩⟩
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqa := Nat.dvd_of_mem_primeFactors hq
    have h3 : q ^ 2 ∣ a * b :=
      h2 q (Nat.mem_primeFactors.2 ⟨hqp, Dvd.dvd.mul_right hqa b, Nat.mul_ne_zero ha0 hb0⟩)
    exact (Nat.Coprime.pow_left 2 (hab.coprime_dvd_left hqa)).dvd_of_dvd_mul_right h3
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqb := Nat.dvd_of_mem_primeFactors hq
    have h3 : q ^ 2 ∣ a * b :=
      h2 q (Nat.mem_primeFactors.2 ⟨hqp, Dvd.dvd.mul_left hqb a, Nat.mul_ne_zero ha0 hb0⟩)
    exact (Nat.Coprime.pow_left 2 (hab.symm.coprime_dvd_left hqb)).dvd_of_dvd_mul_left h3

private lemma powerful_pp {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (h : Powerful (p ^ e)) :
    2 ≤ e := by
  have h1 : p ^ 2 ∣ p ^ e :=
    h.2 p (Nat.mem_primeFactors.2 ⟨hp, dvd_pow_self p he, (pow_pos hp.pos e).ne'⟩)
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1

/-- For powerful `m` the coprime count is at most each of the two radical counts. -/
private lemma powerful_counts (m : ℕ) : Powerful m → c1 m ≤ c2 m ∧ c1 m ≤ c3 m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro h
    have h2 := powerful_pp hp hn.ne' h
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [c1_pp hp, c2_pp hp, c3_pp hp]
    omega
  | zero =>
    intro h
    exact absurd h.1 (by norm_num)
  | one =>
    intro _
    have e2 : c2 1 = 1 := by
      unfold c2 cQ
      refine (cnt'_eq_card _ {1} _ ?_).trans (Finset.card_singleton 1)
      intro x
      simp only [Nat.divisors_one, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, fun p _ h => h⟩
      · exact fun h => h.1
    have e3 : c3 1 = 1 := by
      unfold c3 cQ
      refine (cnt'_eq_card _ {1} _ ?_).trans (Finset.card_singleton 1)
      intro x
      simp only [Nat.divisors_one, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, fun p _ h => h⟩
      · exact fun h => h.1
    have e1 : c1 1 ≤ (Nat.divisors 1).card := by
      unfold c1 cQ
      exact cnt'_le_card _ _
    rw [Nat.divisors_one, Finset.card_singleton] at e1
    omega
  | coprime a b ha hb hab iha ihb =>
    intro h
    obtain ⟨pa, pb⟩ := powerful_split hab h
    have e1 : c1 (a * b) = c1 a * c1 b := cQ_mul CM_coprime hab
    have e2 : c2 (a * b) = c2 a * c2 b := cQ_mul CM_RD hab
    have e3 : c3 (a * b) = c3 a * c3 b := cQ_mul (CM_swap CM_RD) hab
    rw [e1, e2, e3]
    exact ⟨Nat.mul_le_mul (iha pa).1 (ihb pb).1, Nat.mul_le_mul (iha pa).2 (ihb pb).2⟩

private lemma two_le_pp_mul {p : ℕ} (hp : p.Prime) (x : ℕ) {m : ℕ} (hm : m ≠ 0) :
    2 ≤ p ^ (x + 1) * m := by
  have h1 : 2 ≤ p ^ (x + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero x) p)
  exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm))

/-- The count formula on `p ^ X * m` with `X = x + 1`. -/
private lemma F1 {p : ℕ} (hp : p.Prime) (x X : ℕ) (hX : X = x + 1) {m : ℕ} (hm : m ≠ 0)
    (h : Nat.Coprime (p ^ X) m) :
    2 * cnt (p ^ X * m) + 2 * c1 m + X * c2 m + X * c3 m
      = (X + 1) * cT m + x * c23 m + 2 := by
  subst hX
  obtain ⟨e1, e2, e3, e4, e5⟩ := counts_pp_mul hp x h
  have f := count_formula (two_le_pp_mul hp x hm)
  rw [e1, e2, e3, e4, e5] at f
  exact f

/-- The count formula on `p ^ X * (P ^ Y * m)` with `X = x + 1`, `Y = y + 1`. -/
private lemma F2 {p P : ℕ} (hp : p.Prime) (hP : P.Prime) (x y X Y : ℕ) (hX : X = x + 1)
    (hY : Y = y + 1) {m : ℕ} (hm : m ≠ 0)
    (h1 : Nat.Coprime (p ^ X) (P ^ Y * m)) (h2 : Nat.Coprime (P ^ Y) m) :
    2 * cnt (p ^ X * (P ^ Y * m)) + 4 * c1 m + X * Y * c2 m + X * Y * c3 m
      = (X + 1) * (Y + 1) * cT m + x * y * c23 m + 2 := by
  subst hX hY
  obtain ⟨e1, e2, e3, e4, e5⟩ := counts_pp_mul hP y h2
  have f := F1 hp x (x + 1) rfl (Nat.mul_ne_zero (pow_pos hP.pos (y + 1)).ne' hm) h1
  rw [e1, e2, e3, e4, e5] at f
  generalize cnt (p ^ (x + 1) * (P ^ (y + 1) * m)) = a at f ⊢
  generalize cT m = A at f ⊢
  generalize c1 m = n1 at f ⊢
  generalize c2 m = B2 at f ⊢
  generalize c3 m = B3 at f ⊢
  generalize c23 m = C at f ⊢
  linarith

private lemma arith_i (a b s1 s2 s3 T : ℕ) (h1 : 2 * a + s1 + s2 + s3 = T)
    (h2 : 2 * b + s1 + s2 + s3 = T) : a ≤ b := by omega

private lemma arith_ii (x y A B2 B3 C n1 ck cj : ℕ) (hx : x < 2)
    (fk : 2 * ck + 4 * n1 + (x + 2) * (y + 2) * B2 + (x + 2) * (y + 2) * B3
      = (x + 2 + 1) * (y + 2 + 1) * A + (x + 1) * (y + 1) * C + 2)
    (fj : 2 * cj + 4 * n1 + (x + 4) * (y + 1) * B2 + (x + 4) * (y + 1) * B3
      = (x + 4 + 1) * (y + 1 + 1) * A + (x + 3) * y * C + 2)
    (hE : B2 + B3 ≤ A + C) (hCA : C ≤ A) (hCB2 : C ≤ B2) (hCB3 : C ≤ B3) : ck ≤ cj := by
  have hy := Nat.mul_le_mul_left y hE
  interval_cases x
  · nlinarith [fk, fj, hy, hCA]
  · nlinarith [fk, fj, hy, hCB2, hCB3]

private lemma arith_iii (c y A B2 B3 C n1 ck cj : ℕ)
    (fk : 2 * ck + 4 * n1 + (c + 2 + 2) * (y + 2) * B2 + (c + 2 + 2) * (y + 2) * B3
      = (c + 2 + 2 + 1) * (y + 2 + 1) * A + (c + 2 + 1) * (y + 1) * C + 2)
    (fj : 2 * cj + 4 * (2 * n1) + (c + 3) * (y + 1) * ((0 + 1) * B2)
      + (c + 3) * (y + 1) * ((0 + 1) * B3)
      = (c + 3 + 1) * (y + 1 + 1) * ((0 + 2) * A) + (c + 2) * y * (0 * C) + 2)
    (hCA : C ≤ A) (hCB2 : C ≤ B2) (hCB3 : C ≤ B3) (hn2 : n1 ≤ B2) (hn3 : n1 ≤ B3) :
    ck ≤ cj := by
  nlinarith [fk, fj, Nat.mul_le_mul_left (c * y + 3 * y + c) hCA, Nat.zero_le (c * B2),
    Nat.zero_le (y * B2), Nat.zero_le (c * B3), Nat.zero_le (y * B3), Nat.zero_le A]

private lemma not_sqf_of_four_dvd {j : ℕ} (h : 4 ∣ j) : ¬ Squarefree j := by
  intro hs
  have h2 : (2 : ℕ) * 2 ∣ j := h
  exact absurd (Nat.isUnit_iff.1 (hs 2 h2)) (by norm_num)

private lemma pf_card_mul {a b : ℕ} (hab : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hab.disjoint_primeFactors]

private lemma pf_card_pp {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    (p ^ e).primeFactors.card = 1 := by
  rw [Nat.primeFactors_prime_pow he hp, Finset.card_singleton]

/-- Split off the full power of a prime from a powerful number. -/
private lemma extract {k p : ℕ} (hp : p.Prime) (hpk : p ∣ k) (hk : Powerful k) :
    ∃ x m, k = p ^ (x + 2) * m ∧ Nat.Coprime p m ∧ Powerful m := by
  have hk0 : k ≠ 0 := by
    have := hk.1
    omega
  have hmul : p ^ k.factorization p * (k / p ^ k.factorization p) = k :=
    Nat.ordProj_mul_ordCompl_eq_self k p
  have hc : Nat.Coprime p (k / p ^ k.factorization p) := Nat.coprime_ordCompl hp hk0
  have hpos : 0 < k.factorization p := hp.factorization_pos_of_dvd hk0 hpk
  have hsplit := powerful_split (Nat.Coprime.pow_left (k.factorization p) hc)
    (by rw [hmul]; exact hk)
  have h2 : 2 ≤ k.factorization p := powerful_pp hp hpos.ne' hsplit.1
  refine ⟨k.factorization p - 2, k / p ^ k.factorization p, ?_, hc, hsplit.2⟩
  rw [Nat.sub_add_cancel h2]
  exact hmul.symm

private lemma cop3 {p P m : ℕ} (h1 : Nat.Coprime p P) (h2 : Nat.Coprime p m) (e f : ℕ) :
    Nat.Coprime (p ^ e) (P ^ f * m) :=
  Nat.Coprime.pow_left e (Nat.Coprime.mul_right (Nat.Coprime.pow_right f h1) h2)

private lemma omega3 {p P m : ℕ} (hp : p.Prime) (hP : P.Prime) (h1 : Nat.Coprime p P)
    (h2 : Nat.Coprime p m) (h3 : Nat.Coprime P m) (hm : m ≠ 0) (e f : ℕ) (he : e ≠ 0)
    (hf : f ≠ 0) : (p ^ e * (P ^ f * m)).primeFactors.card = 2 + m.primeFactors.card := by
  rw [pf_card_mul (cop3 h1 h2 _ _) (pow_pos hp.pos _).ne'
    (Nat.mul_ne_zero (pow_pos hP.pos _).ne' hm), pf_card_pp hp he,
    pf_card_mul (Nat.Coprime.pow_left _ h3) (pow_pos hP.pos _).ne' hm, pf_card_pp hP hf,
    ← Nat.add_assoc]

/-- Odd powerful `k`: move the power of one prime onto the prime two. -/
private lemma beat_odd {k : ℕ} (hk : Powerful k) (h3 : 3 ≤ k.primeFactors.card)
    (h2 : ¬ 2 ∣ k) : ∃ j, j < k ∧ InA375055 j ∧ cnt k ≤ cnt j := by
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp at h3
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨x, m, hkx, cpm, hm⟩ := extract hp hpk hk
  have hm0 : m ≠ 0 := by
    have := hm.1
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h2 hpk
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have c2m : Nat.Coprime 2 m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (fun h => h2 (dvd_trans h ⟨p ^ (x + 2), by rw [hkx]; ring⟩))
  have w1 : (2 ^ (x + 2) * m).primeFactors.card = 1 + m.primeFactors.card := by
    rw [pf_card_mul (Nat.Coprime.pow_left _ c2m) (pow_pos (by norm_num) _).ne' hm0,
      pf_card_pp Nat.prime_two (Nat.succ_ne_zero _)]
  have w2 : k.primeFactors.card = 1 + m.primeFactors.card := by
    rw [hkx, pf_card_mul (Nat.Coprime.pow_left _ cpm) (pow_pos hp.pos _).ne' hm0,
      pf_card_pp hp (Nat.succ_ne_zero _)]
  have w3 : 3 ≤ (2 ^ (x + 2) * m).primeFactors.card := by
    rw [w1, ← w2]
    exact h3
  have fk := F1 hp (x + 1) (x + 2) rfl hm0 (Nat.Coprime.pow_left _ cpm)
  have fj := F1 Nat.prime_two (x + 1) (x + 2) rfl hm0 (Nat.Coprime.pow_left _ c2m)
  refine ⟨2 ^ (x + 2) * m, ?_, ⟨?_, w3⟩, ?_⟩
  · rw [hkx]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp3 (Nat.succ_ne_zero _))
      (Nat.pos_of_ne_zero hm0)
  · exact not_sqf_of_four_dvd (Dvd.intro (2 ^ x * m) (by ring))
  · rw [hkx]
    exact arith_i _ _ _ _ _ _ fk fj

/-- Even powerful `k` with three prime factors. -/
private lemma beat_even {k : ℕ} (hk : Powerful k) (h3 : 3 ≤ k.primeFactors.card)
    (h2 : 2 ∣ k) : ∃ j, j < k ∧ InA375055 j ∧ cnt k ≤ cnt j := by
  have hk0 : k ≠ 0 := by
    have := hk.1
    omega
  obtain ⟨x, k1, hkx, hc2, hk1⟩ := extract Nat.prime_two h2 hk
  have hne : k.primeFactors.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨P, hPmem, hPmax⟩ : ∃ P ∈ k.primeFactors, ∀ q ∈ k.primeFactors, q ≤ P :=
    ⟨k.primeFactors.max' hne, Finset.max'_mem _ _, fun q hq => Finset.le_max' _ q hq⟩
  have hP : P.Prime := Nat.prime_of_mem_primeFactors hPmem
  have hPk : P ∣ k := Nat.dvd_of_mem_primeFactors hPmem
  have hP5 : 5 ≤ P := by
    by_contra hlt
    have hsub : k.primeFactors ⊆ {2, 3} := by
      intro q hq
      have hq' := hPmax q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq4 : q ≤ 4 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases q
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
      · left; rfl
      · right; rfl
      · exact absurd hqp (by norm_num)
    have h1 := Finset.card_le_card hsub
    have h2' : ({2, 3} : Finset ℕ).card = 2 := Finset.card_pair (by norm_num)
    omega
  have hP2 : P ≠ 2 := by omega
  have hP4 : 4 < P := by omega
  have c2P : Nat.Coprime 2 P := (Nat.coprime_primes Nat.prime_two hP).2 (Ne.symm hP2)
  have hPk1 : P ∣ k1 := by
    have h : P ∣ 2 ^ (x + 2) * k1 := by
      rw [← hkx]
      exact hPk
    exact (Nat.Coprime.pow_right (x + 2) c2P.symm).dvd_of_dvd_mul_left h
  obtain ⟨y, m, hk1y, cPm, hm⟩ := extract hP hPk1 hk1
  have hm0 : m ≠ 0 := by
    have := hm.1
    omega
  have c2m : Nat.Coprime 2 m := by
    rw [hk1y] at hc2
    exact Nat.Coprime.coprime_mul_left_right hc2
  have hk' : k = 2 ^ (x + 2) * (P ^ (y + 2) * m) := by rw [hkx, hk1y]
  have hwk : k.primeFactors.card = 2 + m.primeFactors.card := by
    rw [hk']
    exact omega3 Nat.prime_two hP c2P c2m cPm hm0 _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
  have h3m : 3 ≤ 2 + m.primeFactors.card := by
    rw [← hwk]
    exact h3
  obtain ⟨hE, hCA, hCB2, hCB3⟩ := count_ineq m
  obtain ⟨hn2, hn3⟩ := powerful_counts m hm
  have hPpos : 0 < P := hP.pos
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  rcases Nat.lt_or_ge x 2 with hx | hx
  · -- the exponent of two is 2 or 3: move two factors of two in, one factor of `P` out
    have fk := F2 Nat.prime_two hP (x + 1) (y + 1) (x + 2) (y + 2) rfl rfl hm0
      (cop3 c2P c2m _ _) (Nat.Coprime.pow_left _ cPm)
    have fj := F2 Nat.prime_two hP (x + 3) y (x + 4) (y + 1) rfl rfl hm0
      (cop3 c2P c2m _ _) (Nat.Coprime.pow_left _ cPm)
    have hw : 3 ≤ (2 ^ (x + 4) * (P ^ (y + 1) * m)).primeFactors.card := by
      rw [omega3 Nat.prime_two hP c2P c2m cPm hm0 _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
      exact h3m
    refine ⟨2 ^ (x + 4) * (P ^ (y + 1) * m), ?_, ⟨?_, hw⟩, ?_⟩
    · have hc : 0 < 2 ^ (x + 2) * P ^ (y + 1) * m := by positivity
      have e1 : 2 ^ (x + 4) * (P ^ (y + 1) * m) = 4 * (2 ^ (x + 2) * P ^ (y + 1) * m) := by
        ring
      have e2 : k = P * (2 ^ (x + 2) * P ^ (y + 1) * m) := by
        rw [hk']
        ring
      rw [e1, e2]
      exact Nat.mul_lt_mul_of_pos_right hP4 hc
    · exact not_sqf_of_four_dvd (Dvd.intro (2 ^ (x + 2) * (P ^ (y + 1) * m)) (by ring))
    · rw [hk']
      exact arith_ii x y _ _ _ _ _ _ _ hx fk fj hE hCA hCB2 hCB3
  · -- the exponent of two is at least 4: trade one two and one `P` for a new prime `q`
    obtain ⟨c, rfl⟩ : ∃ c, x = c + 2 := ⟨x - 2, by omega⟩
    obtain ⟨q, hq, hPq, hq2P⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
    have hqk : ¬ q ∣ k := by
      intro h
      have := hPmax q (Nat.mem_primeFactors.2 ⟨hq, h, hk0⟩)
      omega
    have cqk : Nat.Coprime q k := (Nat.Prime.coprime_iff_not_dvd hq).2 hqk
    have cqm : Nat.Coprime q m :=
      Nat.Coprime.coprime_dvd_right ⟨2 ^ (c + 2 + 2) * P ^ (y + 2), by rw [hk']; ring⟩ cqk
    have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
    have cPq : Nat.Coprime P q := (Nat.coprime_primes hP hq).2 (by omega)
    have hq2 : q < 2 * P := by
      rcases Nat.lt_or_ge q (2 * P) with h | h
      · exact h
      · exfalso
        have e : q = 2 * P := le_antisymm hq2P h
        have h2q : 2 ∣ q := ⟨P, e⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2q
        omega
    have hm'0 : q ^ (0 + 1) * m ≠ 0 := Nat.mul_ne_zero (pow_pos hq.pos _).ne' hm0
    have c2m' : Nat.Coprime 2 (q ^ (0 + 1) * m) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ c2q) c2m
    have cPm' : Nat.Coprime P (q ^ (0 + 1) * m) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ cPq) cPm
    obtain ⟨e1, e2, e3, e4, e5⟩ := counts_pp_mul hq 0 (Nat.Coprime.pow_left (0 + 1) cqm)
    have fk := F2 Nat.prime_two hP (c + 2 + 1) (y + 1) (c + 2 + 2) (y + 2) rfl rfl hm0
      (cop3 c2P c2m _ _) (Nat.Coprime.pow_left _ cPm)
    have fj := F2 Nat.prime_two hP (c + 2) y (c + 3) (y + 1) rfl rfl hm'0
      (cop3 c2P c2m' _ _) (Nat.Coprime.pow_left _ cPm')
    rw [e1, e2, e3, e4, e5] at fj
    have hw : 3 ≤ (2 ^ (c + 3) * (P ^ (y + 1) * (q ^ (0 + 1) * m))).primeFactors.card := by
      rw [omega3 Nat.prime_two hP c2P c2m' cPm' hm'0 _ _ (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _), pf_card_mul (Nat.Coprime.pow_left _ cqm) (pow_pos hq.pos _).ne' hm0]
      omega
    refine ⟨2 ^ (c + 3) * (P ^ (y + 1) * (q ^ (0 + 1) * m)), ?_, ⟨?_, hw⟩, ?_⟩
    · have hc : 0 < 2 ^ (c + 3) * P ^ (y + 1) * m := by positivity
      have e1' : 2 ^ (c + 3) * (P ^ (y + 1) * (q ^ (0 + 1) * m))
          = q * (2 ^ (c + 3) * P ^ (y + 1) * m) := by ring
      have e2' : k = 2 * P * (2 ^ (c + 3) * P ^ (y + 1) * m) := by
        rw [hk']
        ring
      rw [e1', e2']
      exact Nat.mul_lt_mul_of_pos_right hq2 hc
    · exact not_sqf_of_four_dvd
        (Dvd.intro (2 ^ (c + 1) * (P ^ (y + 1) * (q ^ (0 + 1) * m))) (by ring))
    · rw [hk']
      exact arith_iii c y _ _ _ _ _ _ _ fk fj hCA hCB2 hCB3 hn2 hn3

theorem OMA.solution : type_of% @OMA.S_oeis_a379753.main := by
  intro k hk
  obtain ⟨⟨hsq, h3⟩, hrec⟩ := hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at h3
  have hpp : ¬ IsPrimePow k := by
    intro h
    have := isPrimePow_iff_card_primeFactors_eq_one.1 h
    omega
  refine ⟨⟨Nat.pos_of_ne_zero hk0, hsq, hpp⟩, ?_⟩
  rintro ⟨hpow, -⟩
  obtain ⟨j, hj, hjA, hle⟩ : ∃ j, j < k ∧ InA375055 j ∧ cnt k ≤ cnt j := by
    by_cases h2 : 2 ∣ k
    · exact beat_even hpow h3 h2
    · exact beat_odd hpow h3 h2
  have := hrec j hj hjA
  omega
