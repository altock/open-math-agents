import OMAReductions.R_mo_450685_R1
import Mathlib

/-!
# The determinant inequality for a Diophantine K₃,₃ (step H1 of mo-450685.R1)

Credit: @altock

Let `a₁ < a₂ < a₃` and `b₁ < b₂ < b₃` be positive and let `mᵢⱼ > 0` with `mᵢⱼ² = aᵢ bⱼ + 1`.
Write `D = det (mᵢⱼ)`, `Π = a₁a₂a₃b₁b₂b₃` and `Δ` for the product of the six differences.

* `core`: divide column `j` by `m₃ⱼ`. The rows become `pⱼ = √(α + β τⱼ)`, `qⱼ = √(γ + δ τⱼ)`
  and `1`, with `τⱼ = 1 / m₃ⱼ²`. Rationalizing differences of square roots writes the
  determinant as an explicit negative quantity and bounds it.
* `real_bound`: over the reals, `D < 0` and `256 Π³ D² < Δ²`.
* `even_det`: over the integers `D` is even, because modulo 2 the matrix is `aᵢ bⱼ + 1`.
* Hence `D ≤ -2` and `1024 Π³ < Δ²`.
-/

namespace MO450685Det

private theorem lt_of_sq_lt {x z : ℝ} (hx : 0 < x) (h : z ^ 2 < x ^ 2) : z < x := by
  by_contra hcon
  have hxz : x ≤ z := not_lt.mp hcon
  have h2 := mul_self_le_mul_self hx.le hxz
  nlinarith

private theorem pos_of_mul_eq {x e r : ℝ} (he : 0 < e) (hr : 0 < r) (h : x * e = r) : 0 < x := by
  by_contra hcon
  have hx : x ≤ 0 := not_lt.mp hcon
  have h2 := mul_nonpos_of_nonpos_of_nonneg hx he.le
  linarith

/-- The normalized determinant: rows `p`, `q`, `1` with `pⱼ² = α + β τⱼ`, `qⱼ² = γ + δ τⱼ`. -/
theorem core (p1 p2 p3 q1 q2 q3 α β γ δ τ1 τ2 τ3 : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hτ3 : 0 < τ3) (hτ23 : τ3 < τ2) (hτ12 : τ2 < τ1)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (ep1 : p1 ^ 2 = α + β * τ1) (ep2 : p2 ^ 2 = α + β * τ2) (ep3 : p3 ^ 2 = α + β * τ3)
    (eq1 : q1 ^ 2 = γ + δ * τ1) (eq2 : q2 ^ 2 = γ + δ * τ2) (eq3 : q3 ^ 2 = γ + δ * τ3)
    (hc : 0 < γ * β - α * δ) :
    (p1 - p2) * (q2 - q3) - (p2 - p3) * (q1 - q2) < 0 ∧
    256 * α ^ 3 * γ ^ 3 * ((p1 - p2) * (q2 - q3) - (p2 - p3) * (q1 - q2)) ^ 2 <
      (β * δ * (γ * β - α * δ) * ((τ1 - τ2) * (τ2 - τ3) * (τ1 - τ3))) ^ 2 := by
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = α :=
    ⟨Real.sqrt α, Real.sqrt_pos.mpr hα, Real.sq_sqrt hα.le⟩
  obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = γ :=
    ⟨Real.sqrt γ, Real.sqrt_pos.mpr hγ, Real.sq_sqrt hγ.le⟩
  have hτ2 : 0 < τ2 := hτ3.trans hτ23
  have hτ1 : 0 < τ1 := hτ2.trans hτ12
  have hτ13 : τ3 < τ1 := hτ23.trans hτ12
  -- every entry exceeds the square root of its constant term
  have sp1 : s < p1 := lt_of_sq_lt hp1 (by rw [ep1, hs2]; linarith [mul_pos hβ hτ1])
  have sp2 : s < p2 := lt_of_sq_lt hp2 (by rw [ep2, hs2]; linarith [mul_pos hβ hτ2])
  have sp3 : s < p3 := lt_of_sq_lt hp3 (by rw [ep3, hs2]; linarith [mul_pos hβ hτ3])
  have tq1 : t < q1 := lt_of_sq_lt hq1 (by rw [eq1, ht2]; linarith [mul_pos hδ hτ1])
  have tq2 : t < q2 := lt_of_sq_lt hq2 (by rw [eq2, ht2]; linarith [mul_pos hδ hτ2])
  have tq3 : t < q3 := lt_of_sq_lt hq3 (by rw [eq3, ht2]; linarith [mul_pos hδ hτ3])
  have hst : 0 < s * t := mul_pos hs ht
  -- the three 2 × 2 minors of the rows p, q
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = γ * β - α * δ := ⟨_, rfl⟩
  rw [← hcdef] at hc ⊢
  obtain ⟨x12, hx12⟩ : ∃ x : ℝ, x = p1 * q2 - p2 * q1 := ⟨_, rfl⟩
  obtain ⟨x13, hx13⟩ : ∃ x : ℝ, x = p1 * q3 - p3 * q1 := ⟨_, rfl⟩
  obtain ⟨x23, hx23⟩ : ∃ x : ℝ, x = p2 * q3 - p3 * q2 := ⟨_, rfl⟩
  have m12 : x12 * (p1 * q2 + p2 * q1) = c * (τ1 - τ2) := by
    rw [hx12, hcdef]
    linear_combination q2 ^ 2 * ep1 + (α + β * τ1) * eq2 - q1 ^ 2 * ep2 - (α + β * τ2) * eq1
  have m13 : x13 * (p1 * q3 + p3 * q1) = c * (τ1 - τ3) := by
    rw [hx13, hcdef]
    linear_combination q3 ^ 2 * ep1 + (α + β * τ1) * eq3 - q1 ^ 2 * ep3 - (α + β * τ3) * eq1
  have m23 : x23 * (p2 * q3 + p3 * q2) = c * (τ2 - τ3) := by
    rw [hx23, hcdef]
    linear_combination q3 ^ 2 * ep2 + (α + β * τ2) * eq3 - q2 ^ 2 * ep3 - (α + β * τ3) * eq2
  have r12 : 0 < c * (τ1 - τ2) := mul_pos hc (sub_pos.mpr hτ12)
  have r13 : 0 < c * (τ1 - τ3) := mul_pos hc (sub_pos.mpr hτ13)
  have r23 : 0 < c * (τ2 - τ3) := mul_pos hc (sub_pos.mpr hτ23)
  have e12 : 2 * (s * t) < p1 * q2 + p2 * q1 := by
    have h1 := mul_lt_mul'' sp1 tq2 hs.le ht.le
    have h2 := mul_lt_mul'' sp2 tq1 hs.le ht.le
    linarith
  have e13 : 2 * (s * t) < p1 * q3 + p3 * q1 := by
    have h1 := mul_lt_mul'' sp1 tq3 hs.le ht.le
    have h2 := mul_lt_mul'' sp3 tq1 hs.le ht.le
    linarith
  have e23 : 2 * (s * t) < p2 * q3 + p3 * q2 := by
    have h1 := mul_lt_mul'' sp2 tq3 hs.le ht.le
    have h2 := mul_lt_mul'' sp3 tq2 hs.le ht.le
    linarith
  have x12pos : 0 < x12 := pos_of_mul_eq (by linarith) r12 m12
  have x13pos : 0 < x13 := pos_of_mul_eq (by linarith) r13 m13
  have x23pos : 0 < x23 := pos_of_mul_eq (by linarith) r23 m23
  have b12 : x12 * (2 * (s * t)) < c * (τ1 - τ2) := by
    rw [← m12]; exact mul_lt_mul_of_pos_left e12 x12pos
  have b13 : x13 * (2 * (s * t)) < c * (τ1 - τ3) := by
    rw [← m13]; exact mul_lt_mul_of_pos_left e13 x13pos
  have b23 : x23 * (2 * (s * t)) < c * (τ2 - τ3) := by
    rw [← m23]; exact mul_lt_mul_of_pos_left e23 x23pos
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = x12 + x13 + x23 := ⟨_, rfl⟩
  have Wpos : 0 < W := by rw [hW]; linarith
  have Wbd : W * (s * t) < c * (τ1 - τ3) := by rw [hW]; linarith only [b12, b13, b23]
  -- the denominator
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (p1 + p2) * (p2 + p3) * ((q1 + q2) * (q2 + q3)) := ⟨_, rfl⟩
  have Pbd : 16 * (s * t) ^ 2 < P := by
    have h1 : (2 * s) * (2 * s) < (p1 + p2) * (p2 + p3) :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (2 * t) * (2 * t) < (q1 + q2) * (q2 + q3) :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    have h3 := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    rw [hP]
    calc 16 * (s * t) ^ 2 = (2 * s) * (2 * s) * ((2 * t) * (2 * t)) := by ring
      _ < _ := h3
  have Ppos : 0 < P := lt_trans (by positivity) Pbd
  -- the determinant times the denominator
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = β * δ * ((τ1 - τ2) * (τ2 - τ3)) := ⟨_, rfl⟩
  have Rpos : 0 < R := by
    rw [hR]
    exact mul_pos (mul_pos hβ hδ) (mul_pos (sub_pos.mpr hτ12) (sub_pos.mpr hτ23))
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (p1 - p2) * (q2 - q3) - (p2 - p3) * (q1 - q2) := ⟨_, rfl⟩
  rw [← hd]
  have key : -d * P = R * W := by
    rw [hd, hP, hR, hW, hx12, hx13, hx23]
    linear_combination
      (-((p2 + p3) * (q1 + q2))) * ((q2 ^ 2 - q3 ^ 2) * (ep1 - ep2) + β * (τ1 - τ2) * (eq2 - eq3)) +
      ((p1 + p2) * (q2 + q3)) * ((q1 ^ 2 - q2 ^ 2) * (ep2 - ep3) + β * (τ2 - τ3) * (eq1 - eq2))
  have RW : 0 < R * W := mul_pos Rpos Wpos
  have ndpos : 0 < -d := pos_of_mul_eq Ppos RW key
  refine ⟨by linarith, ?_⟩
  have step1 : -d * (16 * (s * t) ^ 2) < R * W := by
    rw [← key]; exact mul_lt_mul_of_pos_left Pbd ndpos
  have step2 : -d * (16 * (s * t) ^ 3) < R * (c * (τ1 - τ3)) := by
    have h1 := mul_lt_mul_of_pos_right step1 hst
    have h2 := mul_lt_mul_of_pos_left Wbd Rpos
    calc -d * (16 * (s * t) ^ 3) = -d * (16 * (s * t) ^ 2) * (s * t) := by ring
      _ < R * W * (s * t) := h1
      _ = R * (W * (s * t)) := by ring
      _ < R * (c * (τ1 - τ3)) := h2
  have step3 : 0 < -d * (16 * (s * t) ^ 3) := by positivity
  have step4 := sq_lt_sq' (by linarith) step2
  calc 256 * α ^ 3 * γ ^ 3 * d ^ 2 = (-d * (16 * (s * t) ^ 3)) ^ 2 := by
        rw [← hs2, ← ht2]; ring
    _ < (R * (c * (τ1 - τ3))) ^ 2 := step4
    _ = (β * δ * c * ((τ1 - τ2) * (τ2 - τ3) * (τ1 - τ3))) ^ 2 := by rw [hR]; ring

/-- Over the reals: the determinant of `mᵢⱼ = √(aᵢ bⱼ + 1)` is negative and
`256 Π³ D² < Δ²`. -/
theorem real_bound (a1 a2 a3 b1 b2 b3 m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℝ)
    (ha1 : 0 < a1) (ha12 : a1 < a2) (ha23 : a2 < a3)
    (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (p11 : 0 < m11) (p12 : 0 < m12) (p13 : 0 < m13)
    (p21 : 0 < m21) (p22 : 0 < m22) (p23 : 0 < m23)
    (p31 : 0 < m31) (p32 : 0 < m32) (p33 : 0 < m33)
    (h11 : m11 ^ 2 = a1 * b1 + 1) (h12 : m12 ^ 2 = a1 * b2 + 1) (h13 : m13 ^ 2 = a1 * b3 + 1)
    (h21 : m21 ^ 2 = a2 * b1 + 1) (h22 : m22 ^ 2 = a2 * b2 + 1) (h23 : m23 ^ 2 = a2 * b3 + 1)
    (h31 : m31 ^ 2 = a3 * b1 + 1) (h32 : m32 ^ 2 = a3 * b2 + 1) (h33 : m33 ^ 2 = a3 * b3 + 1) :
    m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31)
        + m13 * (m21 * m32 - m22 * m31) < 0 ∧
    256 * (a1 * a2 * a3 * b1 * b2 * b3) ^ 3 *
        (m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31)
          + m13 * (m21 * m32 - m22 * m31)) ^ 2 <
      ((a2 - a1) * (a3 - a1) * (a3 - a2) * ((b2 - b1) * (b3 - b1) * (b3 - b2))) ^ 2 := by
  have ha2 : 0 < a2 := ha1.trans ha12
  have ha3 : 0 < a3 := ha2.trans ha23
  have hb2 : 0 < b2 := hb1.trans hb12
  have hb3 : 0 < b3 := hb2.trans hb23
  have n1 : a3 * b1 + 1 ≠ 0 := by positivity
  have n2 : a3 * b2 + 1 ≠ 0 := by positivity
  have n3 : a3 * b3 + 1 ≠ 0 := by positivity
  have na3 : a3 ≠ 0 := ha3.ne'
  have k1 : (0 : ℝ) < a3 * b1 + 1 := by positivity
  have k2 : (0 : ℝ) < a3 * b2 + 1 := by positivity
  have k3 : (0 : ℝ) < a3 * b3 + 1 := by positivity
  have hc : a2 / a3 * ((a3 - a1) / a3) - a1 / a3 * ((a3 - a2) / a3) = (a2 - a1) / a3 := by
    field_simp
    ring
  have C := core (m11 / m31) (m12 / m32) (m13 / m33) (m21 / m31) (m22 / m32) (m23 / m33)
    (a1 / a3) ((a3 - a1) / a3) (a2 / a3) ((a3 - a2) / a3)
    (1 / m31 ^ 2) (1 / m32 ^ 2) (1 / m33 ^ 2)
    (div_pos ha1 ha3) (div_pos (by linarith) ha3) (div_pos ha2 ha3) (div_pos (by linarith) ha3)
    (by positivity)
    (one_div_lt_one_div_of_lt (by positivity)
      (by rw [h32, h33]; linarith [mul_lt_mul_of_pos_left hb23 ha3]))
    (one_div_lt_one_div_of_lt (by positivity)
      (by rw [h31, h32]; linarith [mul_lt_mul_of_pos_left hb12 ha3]))
    (div_pos p11 p31) (div_pos p12 p32) (div_pos p13 p33)
    (div_pos p21 p31) (div_pos p22 p32) (div_pos p23 p33)
    (by rw [div_pow, h11, h31]; field_simp; ring)
    (by rw [div_pow, h12, h32]; field_simp; ring)
    (by rw [div_pow, h13, h33]; field_simp; ring)
    (by rw [div_pow, h21, h31]; field_simp; ring)
    (by rw [div_pow, h22, h32]; field_simp; ring)
    (by rw [div_pow, h23, h33]; field_simp; ring)
    (by rw [hc]; exact div_pos (by linarith) ha3)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31)
      + m13 * (m21 * m32 - m22 * m31) := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m31 * m32 * m33 := ⟨_, rfl⟩
  have Mpos : 0 < M := by rw [hM]; positivity
  have hM2 : M ^ 2 = (a3 * b1 + 1) * (a3 * b2 + 1) * (a3 * b3 + 1) := by
    rw [hM, ← h31, ← h32, ← h33]; ring
  have dn : (m11 / m31 - m12 / m32) * (m22 / m32 - m23 / m33)
      - (m12 / m32 - m13 / m33) * (m21 / m31 - m22 / m32) = D / M := by
    rw [hD, hM]
    field_simp
    ring
  have bn : (a3 - a1) / a3 * ((a3 - a2) / a3) *
      (a2 / a3 * ((a3 - a1) / a3) - a1 / a3 * ((a3 - a2) / a3)) *
      ((1 / m31 ^ 2 - 1 / m32 ^ 2) * (1 / m32 ^ 2 - 1 / m33 ^ 2) * (1 / m31 ^ 2 - 1 / m33 ^ 2)) =
      (a2 - a1) * (a3 - a1) * (a3 - a2) * ((b2 - b1) * (b3 - b1) * (b3 - b2)) / (M ^ 2) ^ 2 := by
    rw [hc, hM2, h31, h32, h33]
    field_simp
    ring
  rw [dn, bn] at C
  obtain ⟨Cneg, Cbd⟩ := C
  have Dneg : D < 0 := by
    by_contra hcon
    have h0 : 0 ≤ D := not_lt.mp hcon
    have h1 : 0 ≤ D / M := div_nonneg h0 Mpos.le
    linarith
  refine ⟨Dneg, ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ,
      Δ = (a2 - a1) * (a3 - a1) * (a3 - a2) * ((b2 - b1) * (b3 - b1) * (b3 - b2)) := ⟨_, rfl⟩
  rw [← hΔ] at Cbd ⊢
  -- clear denominators
  have big : 256 * (a1 * a2) ^ 3 * D ^ 2 * (M ^ 2) ^ 3 < Δ ^ 2 * a3 ^ 6 := by
    have h1 := mul_lt_mul_of_pos_right Cbd (by positivity : 0 < a3 ^ 6 * (M ^ 2) ^ 4)
    have e1 : 256 * (a1 / a3) ^ 3 * (a2 / a3) ^ 3 * (D / M) ^ 2 * (a3 ^ 6 * (M ^ 2) ^ 4) =
        256 * (a1 * a2) ^ 3 * D ^ 2 * (M ^ 2) ^ 3 := by
      field_simp
    have e2 : (Δ / (M ^ 2) ^ 2) ^ 2 * (a3 ^ 6 * (M ^ 2) ^ 4) = Δ ^ 2 * a3 ^ 6 := by
      field_simp
    rw [e1, e2] at h1
    exact h1
  have low : a3 ^ 3 * (b1 * b2 * b3) < M ^ 2 := by
    rw [hM2]
    have h1 : 0 < a3 ^ 2 * (b1 * b2 + b1 * b3 + b2 * b3) + a3 * (b1 + b2 + b3) + 1 := by positivity
    have h2 : (a3 * b1 + 1) * (a3 * b2 + 1) * (a3 * b3 + 1) = a3 ^ 3 * (b1 * b2 * b3) +
        (a3 ^ 2 * (b1 * b2 + b1 * b3 + b2 * b3) + a3 * (b1 + b2 + b3) + 1) := by ring
    linarith
  have low3 : (a3 ^ 3 * (b1 * b2 * b3)) ^ 3 < (M ^ 2) ^ 3 :=
    pow_lt_pow_left₀ low (by positivity) (by norm_num)
  have Dsq : 0 < D ^ 2 := by
    rw [sq]
    exact mul_pos_of_neg_of_neg Dneg Dneg
  have fin : 256 * (a1 * a2 * a3 * b1 * b2 * b3) ^ 3 * D ^ 2 * a3 ^ 6 < Δ ^ 2 * a3 ^ 6 := by
    have h1 : 0 < 256 * (a1 * a2) ^ 3 * D ^ 2 := mul_pos (by positivity) Dsq
    have h2 := mul_lt_mul_of_pos_left low3 h1
    calc 256 * (a1 * a2 * a3 * b1 * b2 * b3) ^ 3 * D ^ 2 * a3 ^ 6
        = 256 * (a1 * a2) ^ 3 * D ^ 2 * (a3 ^ 3 * (b1 * b2 * b3)) ^ 3 := by ring
      _ < 256 * (a1 * a2) ^ 3 * D ^ 2 * (M ^ 2) ^ 3 := h2
      _ < Δ ^ 2 * a3 ^ 6 := big
  exact lt_of_mul_lt_mul_right fin (by positivity)

/-- Modulo 2 the matrix is `aᵢ bⱼ + 1`, a sum of two matrices of rank one. -/
theorem even_det (a1 a2 a3 b1 b2 b3 m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
    (h11 : m11 ^ 2 = a1 * b1 + 1) (h12 : m12 ^ 2 = a1 * b2 + 1) (h13 : m13 ^ 2 = a1 * b3 + 1)
    (h21 : m21 ^ 2 = a2 * b1 + 1) (h22 : m22 ^ 2 = a2 * b2 + 1) (h23 : m23 ^ 2 = a2 * b3 + 1)
    (h31 : m31 ^ 2 = a3 * b1 + 1) (h32 : m32 ^ 2 = a3 * b2 + 1) (h33 : m33 ^ 2 = a3 * b3 + 1) :
    (2 : ℤ) ∣ m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31)
        + m13 * (m21 * m32 - m22 * m31) := by
  have idem : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have red : ∀ m a b : ℤ, m ^ 2 = a * b + 1 → (m : ZMod 2) = (a : ZMod 2) * (b : ZMod 2) + 1 := by
    intro m a b h
    have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
    push_cast at h2
    rw [idem] at h2
    exact h2
  have key : ((m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31)
        + m13 * (m21 * m32 - m22 * m31) : ℤ) : ZMod 2) = 0 := by
    push_cast
    rw [red _ _ _ h11, red _ _ _ h12, red _ _ _ h13, red _ _ _ h21, red _ _ _ h22, red _ _ _ h23,
      red _ _ _ h31, red _ _ _ h32, red _ _ _ h33]
    ring
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp key

/-- The integer test: `1024 Π³ < Δ²`. -/
theorem int_bound (a1 a2 a3 b1 b2 b3 m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℕ)
    (ha1 : 0 < a1) (ha12 : a1 < a2) (ha23 : a2 < a3)
    (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (h11 : a1 * b1 + 1 = m11 * m11) (h12 : a1 * b2 + 1 = m12 * m12)
    (h13 : a1 * b3 + 1 = m13 * m13)
    (h21 : a2 * b1 + 1 = m21 * m21) (h22 : a2 * b2 + 1 = m22 * m22)
    (h23 : a2 * b3 + 1 = m23 * m23)
    (h31 : a3 * b1 + 1 = m31 * m31) (h32 : a3 * b2 + 1 = m32 * m32)
    (h33 : a3 * b3 + 1 = m33 * m33) :
    (1024 : ℤ) * ((a1 : ℤ) * (a2 : ℤ) * (a3 : ℤ) * (b1 : ℤ) * (b2 : ℤ) * (b3 : ℤ)) ^ 3 <
      (((a2 : ℤ) - (a1 : ℤ)) * ((a3 : ℤ) - (a1 : ℤ)) * ((a3 : ℤ) - (a2 : ℤ)) *
        (((b2 : ℤ) - (b1 : ℤ)) * ((b3 : ℤ) - (b1 : ℤ)) * ((b3 : ℤ) - (b2 : ℤ)))) ^ 2 := by
  have pos : ∀ m a b : ℕ, a * b + 1 = m * m → (0 : ℝ) < (m : ℝ) := by
    intro m a b h
    have hm : m ≠ 0 := by
      rintro rfl
      simp at h
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have sqR : ∀ m a b : ℕ, a * b + 1 = m * m → (m : ℝ) ^ 2 = (a : ℝ) * (b : ℝ) + 1 := by
    intro m a b h
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h2
    rw [sq]
    exact h2.symm
  have sqZ : ∀ m a b : ℕ, a * b + 1 = m * m → (m : ℤ) ^ 2 = (a : ℤ) * (b : ℤ) + 1 := by
    intro m a b h
    have h2 := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h2
    rw [sq]
    exact h2.symm
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (m11 : ℤ) * ((m22 : ℤ) * (m33 : ℤ) - (m23 : ℤ) * (m32 : ℤ))
      - (m12 : ℤ) * ((m21 : ℤ) * (m33 : ℤ) - (m23 : ℤ) * (m31 : ℤ))
      + (m13 : ℤ) * ((m21 : ℤ) * (m32 : ℤ) - (m22 : ℤ) * (m31 : ℤ)) := ⟨_, rfl⟩
  have hev : (2 : ℤ) ∣ D := by
    rw [hD]
    exact even_det a1 a2 a3 b1 b2 b3 m11 m12 m13 m21 m22 m23 m31 m32 m33
      (sqZ _ _ _ h11) (sqZ _ _ _ h12) (sqZ _ _ _ h13) (sqZ _ _ _ h21) (sqZ _ _ _ h22)
      (sqZ _ _ _ h23) (sqZ _ _ _ h31) (sqZ _ _ _ h32) (sqZ _ _ _ h33)
  have RB := real_bound (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) (b1 : ℝ) (b2 : ℝ) (b3 : ℝ)
    (m11 : ℝ) (m12 : ℝ) (m13 : ℝ) (m21 : ℝ) (m22 : ℝ) (m23 : ℝ) (m31 : ℝ) (m32 : ℝ) (m33 : ℝ)
    (by exact_mod_cast ha1) (by exact_mod_cast ha12) (by exact_mod_cast ha23)
    (by exact_mod_cast hb1) (by exact_mod_cast hb12) (by exact_mod_cast hb23)
    (pos _ _ _ h11) (pos _ _ _ h12) (pos _ _ _ h13) (pos _ _ _ h21) (pos _ _ _ h22)
    (pos _ _ _ h23) (pos _ _ _ h31) (pos _ _ _ h32) (pos _ _ _ h33)
    (sqR _ _ _ h11) (sqR _ _ _ h12) (sqR _ _ _ h13) (sqR _ _ _ h21) (sqR _ _ _ h22)
    (sqR _ _ _ h23) (sqR _ _ _ h31) (sqR _ _ _ h32) (sqR _ _ _ h33)
  have hDR : (m11 : ℝ) * ((m22 : ℝ) * (m33 : ℝ) - (m23 : ℝ) * (m32 : ℝ))
      - (m12 : ℝ) * ((m21 : ℝ) * (m33 : ℝ) - (m23 : ℝ) * (m31 : ℝ))
      + (m13 : ℝ) * ((m21 : ℝ) * (m32 : ℝ) - (m22 : ℝ) * (m31 : ℝ)) = (D : ℝ) := by
    rw [hD]
    push_cast
    ring
  rw [hDR] at RB
  obtain ⟨Dneg, Dbd⟩ := RB
  have Dneg' : D < 0 := by exact_mod_cast Dneg
  have Dle : D ≤ -2 := by
    obtain ⟨k, hk⟩ := hev
    omega
  have D4 : (4 : ℤ) ≤ D ^ 2 := by nlinarith only [Dle, sq_nonneg (D + 2)]
  have D4R : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast D4
  have Ppos : (0 : ℝ) < ((a1 : ℝ) * (a2 : ℝ) * (a3 : ℝ) * (b1 : ℝ) * (b2 : ℝ) * (b3 : ℝ)) ^ 3 := by
    have q1 : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast ha1
    have q2 : (0 : ℝ) < (a2 : ℝ) := by exact_mod_cast ha1.trans ha12
    have q3 : (0 : ℝ) < (a3 : ℝ) := by exact_mod_cast (ha1.trans ha12).trans ha23
    have q4 : (0 : ℝ) < (b1 : ℝ) := by exact_mod_cast hb1
    have q5 : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast hb1.trans hb12
    have q6 : (0 : ℝ) < (b3 : ℝ) := by exact_mod_cast (hb1.trans hb12).trans hb23
    positivity
  have fin : (1024 : ℝ) * ((a1 : ℝ) * (a2 : ℝ) * (a3 : ℝ) * (b1 : ℝ) * (b2 : ℝ) * (b3 : ℝ)) ^ 3 <
      (((a2 : ℝ) - (a1 : ℝ)) * ((a3 : ℝ) - (a1 : ℝ)) * ((a3 : ℝ) - (a2 : ℝ)) *
        (((b2 : ℝ) - (b1 : ℝ)) * ((b3 : ℝ) - (b1 : ℝ)) * ((b3 : ℝ) - (b2 : ℝ)))) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left D4R (by positivity :
      (0 : ℝ) ≤ 256 * ((a1 : ℝ) * (a2 : ℝ) * (a3 : ℝ) * (b1 : ℝ) * (b2 : ℝ) * (b3 : ℝ)) ^ 3)
    linarith
  exact_mod_cast fin

/-- Size bound: the integer test forces `46656 (a₁ b₁)⁴ < a₃ b₃`. Not needed for `H1`; it is
the form used to cut a box search down to finitely many minimal pairs. -/
theorem size_bound (a1 a2 a3 b1 b2 b3 : ℤ) (ha1 : 0 < a1) (ha12 : a1 < a2) (ha23 : a2 < a3)
    (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (h : 1024 * (a1 * a2 * a3 * b1 * b2 * b3) ^ 3 <
      ((a2 - a1) * (a3 - a1) * (a3 - a2) * ((b2 - b1) * (b3 - b1) * (b3 - b2))) ^ 2) :
    46656 * (a1 * b1) ^ 4 < a3 * b3 := by
  have side : ∀ x y z : ℤ, 0 < x → x < y → y < z →
      27 * x * ((y - x) * (z - x) * (z - y)) ^ 2 < 4 * y ^ 3 * z ^ 4 := by
    intro x y z hx hxy hyz
    have hy : 0 < y := hx.trans hxy
    have hz : 0 < z := hy.trans hyz
    have e : 4 * y ^ 3 - 27 * x * (y - x) ^ 2 = (y - 3 * x) ^ 2 * (4 * y - 3 * x) := by ring
    have h0 : 0 ≤ 4 * y ^ 3 - 27 * x * (y - x) ^ 2 := by
      rw [e]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have h1 : 27 * x * (y - x) ^ 2 ≤ 4 * y ^ 3 := by linarith
    have p1 : 0 < z - x := by linarith
    have p2 : 0 < z - y := by linarith
    have q : (z - x) * (z - y) < z * z := mul_lt_mul'' (by linarith) (by linarith) p1.le p2.le
    have q0 : 0 < (z - x) * (z - y) := mul_pos p1 p2
    have h2 : ((z - x) * (z - y)) ^ 2 < z ^ 4 := by
      calc ((z - x) * (z - y)) ^ 2 < (z * z) ^ 2 := pow_lt_pow_left₀ q q0.le (by norm_num)
        _ = z ^ 4 := by ring
    have y3 : 0 < 4 * y ^ 3 := by positivity
    calc 27 * x * ((y - x) * (z - x) * (z - y)) ^ 2
        = (27 * x * (y - x) ^ 2) * ((z - x) * (z - y)) ^ 2 := by ring
      _ ≤ (4 * y ^ 3) * ((z - x) * (z - y)) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ < 4 * y ^ 3 * z ^ 4 := mul_lt_mul_of_pos_left h2 y3
  have hA := side a1 a2 a3 ha1 ha12 ha23
  have hB := side b1 b2 b3 hb1 hb12 hb23
  have ha2 : 0 < a2 := ha1.trans ha12
  have ha3 : 0 < a3 := ha2.trans ha23
  have hb2 : 0 < b2 := hb1.trans hb12
  have hb3 : 0 < b3 := hb2.trans hb23
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = (a2 - a1) * (a3 - a1) * (a3 - a2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = (b2 - b1) * (b3 - b1) * (b3 - b2) := ⟨_, rfl⟩
  rw [← hX] at hA h
  rw [← hY] at hB h
  have nA : 0 ≤ 27 * a1 * X ^ 2 := by positivity
  have nB : 0 ≤ 27 * b1 * Y ^ 2 := by positivity
  have hAB : (27 * a1 * X ^ 2) * (27 * b1 * Y ^ 2) <
      (4 * a2 ^ 3 * a3 ^ 4) * (4 * b2 ^ 3 * b3 ^ 4) := mul_lt_mul'' hA hB nA nB
  have k : 0 < 729 * (a1 * b1) := by positivity
  have h3 := mul_lt_mul_of_pos_left h k
  have fin : (16 * a2 ^ 3 * a3 ^ 3 * b2 ^ 3 * b3 ^ 3) * (46656 * (a1 * b1) ^ 4) <
      (16 * a2 ^ 3 * a3 ^ 3 * b2 ^ 3 * b3 ^ 3) * (a3 * b3) := by
    calc (16 * a2 ^ 3 * a3 ^ 3 * b2 ^ 3 * b3 ^ 3) * (46656 * (a1 * b1) ^ 4)
        = 729 * (a1 * b1) * (1024 * (a1 * a2 * a3 * b1 * b2 * b3) ^ 3) := by ring
      _ < 729 * (a1 * b1) * (X * Y) ^ 2 := h3
      _ = (27 * a1 * X ^ 2) * (27 * b1 * Y ^ 2) := by ring
      _ < (4 * a2 ^ 3 * a3 ^ 4) * (4 * b2 ^ 3 * b3 ^ 4) := hAB
      _ = (16 * a2 ^ 3 * a3 ^ 3 * b2 ^ 3 * b3 ^ 3) * (a3 * b3) := by ring
  have c : 0 < 16 * a2 ^ 3 * a3 ^ 3 * b2 ^ 3 * b3 ^ 3 := by positivity
  exact lt_of_mul_lt_mul_left fin c.le

end MO450685Det

theorem OMA.solution : OMA.R_mo_450685_R1.H1 := by
  intro a b ha hb ha0 hb0 hsq
  obtain ⟨m11, h11⟩ := hsq 0 0
  obtain ⟨m12, h12⟩ := hsq 0 1
  obtain ⟨m13, h13⟩ := hsq 0 2
  obtain ⟨m21, h21⟩ := hsq 1 0
  obtain ⟨m22, h22⟩ := hsq 1 1
  obtain ⟨m23, h23⟩ := hsq 1 2
  obtain ⟨m31, h31⟩ := hsq 2 0
  obtain ⟨m32, h32⟩ := hsq 2 1
  obtain ⟨m33, h33⟩ := hsq 2 2
  exact MO450685Det.int_bound (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    m11 m12 m13 m21 m22 m23 m31 m32 m33
    ha0 (ha (by decide)) (ha (by decide)) hb0 (hb (by decide)) (hb (by decide))
    h11 h12 h13 h21 h22 h23 h31 h32 h33
