import OMAStatements.S_arxiv_2501_01976
import Mathlib
theorem hq2aux_2501_deriv (α γ t : ℝ) (hγ : 0 < γ) (ht : 0 < 1 + t / γ) :
    HasDerivAt (OMA.S_arxiv_2501_01976.cumulative α γ) (OMA.S_arxiv_2501_01976.density α γ t) t := by
  have hu : HasDerivAt (fun t : ℝ => 1 + t / γ) (1 / γ) t :=
    ((hasDerivAt_id t).div_const γ).const_add 1
  have hp := hu.rpow_const (p := α) (Or.inl ht.ne')
  have hPpos : 0 < (1 + t / γ) ^ α := Real.rpow_pos_of_pos ht α
  have hi := (hp.inv hPpos.ne').const_sub 1
  have hf : OMA.S_arxiv_2501_01976.cumulative α γ = fun t => 1 - ((1 + t / γ) ^ α)⁻¹ := by
    funext s; simp [OMA.S_arxiv_2501_01976.cumulative, one_div]
  rw [hf]
  refine hi.congr_deriv ?_
  unfold OMA.S_arxiv_2501_01976.density
  set B := 1 + t / γ with hB
  have key : B ^ (α - 1) * B ^ (1 + α) = (B ^ α) ^ 2 := by
    rw [← Real.rpow_add ht, sq, ← Real.rpow_add ht]; ring_nf
  have h1 : 0 < B ^ (α - 1) := Real.rpow_pos_of_pos ht _
  have h2 : 0 < B ^ (1 + α) := Real.rpow_pos_of_pos ht _
  rw [← key]
  field_simp

open OMA.S_arxiv_2501_01976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα0 hα1 hγ
  have hB : ∀ t : ℝ, 0 ≤ t → 0 < 1 + t / γ := fun t ht => by positivity
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (cumulative α γ) (density α γ t) t :=
    fun t ht => hq2aux_2501_deriv α γ t hγ (hB t (le_of_lt ht))
  have hcont : ContinuousWithinAt (cumulative α γ) (Set.Ici 0) 0 :=
    (hq2aux_2501_deriv α γ 0 hγ (hB 0 le_rfl)).continuousAt.continuousWithinAt
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ density α γ t := by
    intro t ht
    have := hB t (le_of_lt ht)
    unfold density
    have : 0 < (1 + t / γ) ^ (1 + α) := Real.rpow_pos_of_pos this _
    positivity
  have hlim : Filter.Tendsto (cumulative α γ) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + t / γ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atTop_div_const hγ)
    have h2 := (tendsto_rpow_atTop hα0).comp h1
    have h3 := (tendsto_inv_atTop_zero.comp h2).const_sub 1
    simp only [sub_zero] at h3
    refine h3.congr (fun t => ?_)
    simp [cumulative, one_div]
  have h0 : cumulative α γ 0 = 0 := by simp [cumulative]
  refine ⟨h0, fun t ht => hderiv t ht, ?_, ?_⟩
  · exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim
  · rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim, h0, sub_zero]
