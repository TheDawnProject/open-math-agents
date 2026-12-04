import OMAStatements.S_arxiv_2503_11847
import Mathlib

open OMA.S_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  set r := Real.sqrt (t / (2 * Real.pi)) with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  set r' := (1 / (2 * Real.pi)) / (2 * r) with hr'
  have hdr : HasDerivAt rearRadius r' t := by
    have h1 : HasDerivAt (fun y : ℝ => y / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    exact h1.sqrt (by positivity)
  have hdx : HasDerivAt rearX (r' * Real.cos t + r * -Real.sin t) t := by
    exact hdr.mul (Real.hasDerivAt_cos t)
  have hdy : HasDerivAt rearY (r' * Real.sin t + r * Real.cos t) t := by
    exact hdr.mul (Real.hasDerivAt_sin t)
  have hX : rearX t = r * Real.cos t := by simp [rearX, rearRadius, hr]
  have hY : rearY t = r * Real.sin t := by simp [rearY, rearRadius, hr]
  unfold frontRadius
  simp only
  rw [hdx.deriv, hdy.deriv, hX, hY]
  have hsc := Real.sin_sq_add_cos_sq t
  set s := Real.sqrt ((r' * Real.cos t + r * -Real.sin t) ^ 2 + (r' * Real.sin t + r * Real.cos t) ^ 2)
    with hs
  have hs2' : (r' * Real.cos t + r * -Real.sin t) ^ 2 + (r' * Real.sin t + r * Real.cos t) ^ 2 =
      r' ^ 2 + r ^ 2 := by
    have : (r' * Real.cos t + r * -Real.sin t) ^ 2 + (r' * Real.sin t + r * Real.cos t) ^ 2 =
        (r' ^ 2 + r ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [this, hsc, mul_one]
  have hspos : 0 < s := by rw [hs, hs2']; exact Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = r' ^ 2 + r ^ 2 := by rw [hs, hs2']; exact Real.sq_sqrt (by positivity)
  have hrr' : r * r' = 1 / (4 * Real.pi) := by
    rw [hr']; field_simp; ring
  have hinner : (r * Real.cos t + (r' * Real.cos t + r * -Real.sin t) / s) ^ 2 +
      (r * Real.sin t + (r' * Real.sin t + r * Real.cos t) / s) ^ 2 =
      r ^ 2 + 2 * (r * r') / s + 1 := by
    have e : (r * Real.cos t + (r' * Real.cos t + r * -Real.sin t) / s) ^ 2 +
        (r * Real.sin t + (r' * Real.sin t + r * Real.cos t) / s) ^ 2 =
        (r ^ 2 + 2 * (r * r') / s + (r' ^ 2 + r ^ 2) / s ^ 2) *
          (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      field_simp; ring
    rw [e, hsc, mul_one, ← hs2, div_self (by positivity)]
  rw [hinner, hr2, hrr']
  have hr'2 : r' ^ 2 = 1 / (8 * Real.pi * t) := by
    rw [hr', div_pow, mul_pow, hr2]; field_simp; ring
  have h4 : 0 < 1 + 4 * t ^ 2 := by positivity
  have key : 2 * (1 / (4 * Real.pi)) / s = Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by
    rw [← Real.sqrt_div (by positivity)]
    have hlhs : 2 * (1 / (4 * Real.pi)) / s = Real.sqrt ((2 * (1 / (4 * Real.pi)) / s) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    rw [hlhs]
    congr 1
    rw [div_pow, hs2, hr'2, hr2]
    field_simp
    ring
  rw [key]
  ring_nf
