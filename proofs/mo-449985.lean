import OMAStatements.S_mo_449985
import Mathlib
theorem hq2aux_449985_d (x : ℝ) : HasDerivAt OMA.S_mo_449985.f
    (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  have hf : OMA.S_mo_449985.f = fun y => (1 + Real.exp (-y))⁻¹ := by
    funext y; simp [OMA.S_mo_449985.f]
  rw [hf]
  have h1 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (Real.exp (-x) * -1) x :=
    ((hasDerivAt_neg x).exp).const_add 1
  have h2 := h1.inv (by positivity)
  exact h2.congr_deriv (by ring)

open OMA.S_mo_449985 in
theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  have hden : ∀ x : ℝ, (1 + Real.exp (-x)) ≠ 0 := fun x => by positivity
  refine ⟨fun x => by unfold h; positivity, ?_, ?_, ?_, hq2aux_449985_d, ?_⟩
  · have : h = fun x => Real.exp (-x) / (1 + Real.exp (-x)) ^ 4 := rfl
    rw [this]
    exact (Real.contDiff_exp.comp contDiff_neg).div
      ((contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).pow 4)
      (fun x => pow_ne_zero _ (hden x))
  · have : f = fun x => 1 / (1 + Real.exp (-x)) := rfl
    rw [this]
    exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)) hden
  · refine ⟨0, 1, fun hc => ?_⟩
    simp only [f, one_div] at hc
    have := inv_injective hc
    have h2 : Real.exp (-0) = Real.exp (-1) := by linarith
    have := Real.exp_injective h2
    norm_num at this
  · intro x
    rw [(hq2aux_449985_d x).deriv]
    simp only [f, h]
    have hE : 0 < Real.exp (-x) := Real.exp_pos _
    field_simp
