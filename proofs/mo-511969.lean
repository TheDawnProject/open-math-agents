import OMAStatements.S_mo_511969
import Mathlib
namespace OMA.P511969

open MeasureTheory Set Filter Topology

theorem no_kernel (c : ℝ) (hc : c ≠ 0) : ¬ OMA.S_mo_511969.hasKernel c := by
  rintro ⟨G, hG⟩
  set μ := OMA.S_mo_511969.unitMeasure with hμ
  have hμ0 : μ ≠ 0 := by
    intro h0
    have h1 : μ (Icc 0 1) = 0 := by rw [h0]; rfl
    rw [hμ, OMA.S_mo_511969.unitMeasure, Measure.restrict_apply measurableSet_Icc, inter_self,
      Real.volume_Icc] at h1
    norm_num at h1
  have h1 := hG (fun _ => 1) measurable_const (by simp)
  have h2 : ∀ p : ℚ × ℚ, ∀ᵐ x ∂μ,
      (∫ y, G x y * (Ioc (p.1 : ℝ) p.2).indicator 1 y ∂μ) =
        c * (Ioc (p.1 : ℝ) p.2).indicator 1 x := by
    intro p
    apply hG _ (measurable_const.indicator measurableSet_Ioc)
    intro x
    by_cases hx : x ∈ Ioc (p.1 : ℝ) p.2
    · rw [indicator_of_mem hx]; exact (abs_one (α := ℝ)).le
    · rw [indicator_of_notMem hx, abs_zero]; norm_num
  have h3 := ae_all_iff.2 h2
  haveI : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨x, hx1, hx3⟩ := (h1.and h3).exists
  have hint : Integrable (fun y => G x y) μ := by
    by_contra hni
    have hni' : ¬ Integrable (fun y => G x y * 1) μ := by simpa using hni
    rw [integral_undef hni'] at hx1
    exact hc (by linarith)
  have hq : ∀ n : ℕ, ∃ p : ℚ × ℚ, x - 1 / ((n : ℝ) + 1) < p.1 ∧ (p.1 : ℝ) < x ∧
      x < p.2 ∧ (p.2 : ℝ) < x + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - 1 / ((n : ℝ) + 1) < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + 1 / ((n : ℝ) + 1) by linarith)
    exact ⟨(a, b), ha1, ha2, hb1, hb2⟩
  choose p hp using hq
  let s : ℕ → Set ℝ := fun n => Ioc ((p n).1 : ℝ) (p n).2
  have hval : ∀ n, (∫ y in s n, G x y ∂μ) = c := by
    intro n
    have e := hx3 (p n)
    have hxs : x ∈ Ioc ((p n).1 : ℝ) (p n).2 := ⟨(hp n).2.1, (hp n).2.2.1.le⟩
    rw [indicator_of_mem hxs, Pi.one_apply, mul_one] at e
    rw [← e, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ioc ((p n).1 : ℝ) (p n).2 <;> simp [hy]
  have hs : Tendsto (μ ∘ s) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply (ENNReal.continuous_ofReal.tendsto 0).comp
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    · intro n; exact zero_le
    · intro n
      simp only [Function.comp]
      calc μ (s n) ≤ volume (s n) := Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal ((p n).2 - (p n).1) := Real.volume_Ioc
        _ ≤ ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1))) := by
          apply ENNReal.ofReal_le_ofReal
          have := hp n
          linarith [this.1, this.2.2.2]
  have ht := hint.tendsto_setIntegral_nhds_zero hs
  have hconst : Tendsto (fun n => ∫ y in s n, G x y ∂μ) atTop (𝓝 c) := by
    simp only [hval]; exact tendsto_const_nhds
  exact hc (tendsto_nhds_unique hconst ht)

end OMA.P511969

open MeasureTheory Set OMA.P511969 in
theorem OMA.solution : type_of% @OMA.S_mo_511969.main := by
  intro α hα0 hα1
  refine ⟨fun t => t ^ (α - 1) / Real.Gamma α, ?_, ?_⟩
  · intro r hr
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hα0 hr
    have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    have e : (fun t : ℝ => Real.exp (-(r * t)) * (t ^ (α - 1) / Real.Gamma α)) =
        fun t => (Real.Gamma α)⁻¹ * (t ^ (α - 1) * Real.exp (-(r * t))) := by
      funext t; field_simp
    rw [e, integral_const_mul, h, one_div, Real.inv_rpow hr.le]
    field_simp
  · intro t ht
    apply no_kernel
    exact (div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hα0)).ne'
