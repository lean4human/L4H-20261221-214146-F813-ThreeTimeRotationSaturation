import Target
import Mathlib

open scoped Matrix

private theorem validRotation (θ : ℝ) : tt_Valid (tt_angleModel θ) := by
  have identity := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tt_angleModel, tt_normSq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tt_angleModel, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith
  · simp [tt_angleModel, Matrix.det_fin_three]
    nlinarith
  · simp [tt_angleModel, tt_normSq]
  · simp [tt_angleModel]
  · simp [tt_angleModel]

private theorem rotationMarginalA (θ : ℝ) : tt_A (tt_angleModel θ) := by
  intro s
  cases s <;>
    simp [tt_p23, tt_p2, tt_p3, tt_transition23, tt_dot3, tt_r, tt_t,
      tt_angleModel, tt_sign] <;> ring

private theorem rotationMarginalB (θ : ℝ) : tt_B (tt_angleModel θ) := by
  intro s t
  cases s <;> cases t <;>
    simp [tt_p123, tt_p12, tt_p1, tt_p23, tt_p2, tt_transition12, tt_transition23,
      tt_r, tt_t, tt_u, tt_angleModel, tt_sign] <;> ring

private theorem rotationMarginalD (θ : ℝ) : tt_D (tt_angleModel θ) := by
  intro s
  cases s <;>
    simp [tt_p13, tt_p1, tt_p3, tt_dot3, tt_r, tt_t, tt_u, tt_angleModel, tt_sign] <;> ring

private theorem rotationTriple (θ : ℝ) (s₁ s₂ s₃ : Bool) :
    tt_p123 (tt_angleModel θ) s₁ s₂ s₃ =
      (1+tt_sign s₁*tt_sign s₂*Real.cos θ)*(1+tt_sign s₂*tt_sign s₃*Real.cos θ)/8 := by
  simp [tt_p123, tt_p12, tt_p1, tt_transition12, tt_transition23, tt_u, tt_angleModel]
  ring

private theorem rotationViolation (θ : ℝ) :
    tt_violation (tt_angleModel θ) = (Real.sin θ)^2/4 := by
  have h₁ : 0 ≤ (Real.sin θ)^2/4 := by positivity
  have delta (s t : Bool) :
      tt_delta (tt_angleModel θ) s t = tt_sign s * tt_sign t * ((Real.sin θ)^2/4) := by
    cases s <;> cases t <;>
      simp [tt_delta, tt_p123, tt_p12, tt_p13, tt_p1, tt_transition12, tt_transition23,
        tt_dot3, tt_u, tt_angleModel, tt_sign] <;> ring
  simp [tt_violation, delta, tt_sign, abs_of_nonneg h₁]

private theorem rotationGuess (θ : ℝ) :
    tt_guess (tt_angleModel θ) = (1+|Real.cos θ|)^2/8 := by
  have factor (s t : Bool) : 1 + tt_sign s * tt_sign t * Real.cos θ ≤ 1 + |Real.cos θ| := by
    cases s <;> cases t <;> simp [tt_sign, le_abs_self, neg_le_abs]
  have nonneg (s t : Bool) : 0 ≤ 1 + tt_sign s * tt_sign t * Real.cos θ := by
    have lo := Real.neg_one_le_cos θ
    have hi := Real.cos_le_one θ
    cases s <;> cases t <;> simp [tt_sign] <;> linarith
  unfold tt_guess
  apply le_antisymm
  · apply Finset.sup'_le
    intro s _
    rw [tt_probability, rotationTriple, pow_two]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (factor _ _) (factor _ _) (nonneg _ _) (by positivity)) (by norm_num)
  · by_cases hc : 0 ≤ Real.cos θ
    · have h := Finset.le_sup' (tt_probability (tt_angleModel θ))
        (by simp : (true, true, true) ∈ (Finset.univ : Finset tt_String3))
      simp [tt_probability, rotationTriple, tt_sign, abs_of_nonneg hc, pow_two] at h ⊢
    · have h := Finset.le_sup' (tt_probability (tt_angleModel θ))
        (by simp : (true, false, true) ∈ (Finset.univ : Finset tt_String3))
      simp [tt_probability, rotationTriple, tt_sign, abs_of_neg (lt_of_not_ge hc), pow_two] at h ⊢

theorem wishpool_solution : wishpool_target_prop := by
  intro θ
  refine ⟨validRotation θ, rotationMarginalA θ, rotationMarginalB θ, rotationMarginalD θ,
    rotationViolation θ, rotationTriple θ, rotationGuess θ, ?_⟩
  rw [rotationGuess, rotationViolation, tt_optimalGuess]
  have h : 1 - 4 * (Real.sin θ ^ 2 / 4) = Real.cos θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h, Real.sqrt_sq_eq_abs]
