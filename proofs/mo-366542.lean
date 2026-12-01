import OMAStatements.S_mo_366542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hn : 0 < ‖y‖ ^ 2 := by positivity
  have hyy : inner 𝕜 y y = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hyy0 : inner 𝕜 y y ≠ 0 := fun h => hy (inner_self_eq_zero.1 h)
  have hre : RCLike.re (inner 𝕜 (inner 𝕜 y x • y) (inner 𝕜 y y • x))
      = ‖inner 𝕜 y x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_right, hyy, mul_left_comm, RCLike.conj_mul]
    norm_cast
    ring
  have key : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2
      = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2) := by
    rw [@norm_sub_sq 𝕜, hre, norm_smul, norm_smul, hyy]
    have e : ‖((‖y‖ ^ 2 : ℝ) : 𝕜)‖ = ‖y‖ ^ 2 := by
      rw [RCLike.norm_ofReal, abs_of_pos hn]
    rw [e]
    ring
  have hvanish : (inner 𝕜 y x) • y - (inner 𝕜 y y) • x = 0 ↔ ∃ c : 𝕜, x = c • y := by
    constructor
    · intro h
      refine ⟨(inner 𝕜 y y)⁻¹ * inner 𝕜 y x, ?_⟩
      have h2 : (inner 𝕜 y y) • x = (inner 𝕜 y x) • y := (sub_eq_zero.1 h).symm
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hyy0, one_smul]
    · rintro ⟨c, rfl⟩
      rw [inner_smul_right, smul_smul, mul_comm, sub_self]
  intro gap
  have hgap : gap = ‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2 := by
    show ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 = _
    rw [key]
    field_simp
  refine ⟨by rw [hgap]; ring, div_nonneg (by positivity) hn.le, ?_⟩
  rw [← hvanish]
  show 0 < ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2 / ‖y‖ ^ 2 ↔ _
  constructor
  · intro h h0
    rw [h0] at h
    simp at h
  · intro h
    have : 0 < ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ := norm_pos_iff.2 h
    positivity
