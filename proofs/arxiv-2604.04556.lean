import OMAStatements.S_arxiv_2604_04556
import Mathlib

open OMA.S_arxiv_2604_04556

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k _
  have hR : 0 < ringChar (ZMod k) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne k)
  have hk : (0 : ℝ) < k := by
    have := NeZero.ne k
    positivity
  have hsq : ((Real.sqrt k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  have hsq2 : ((Real.sqrt k : ℝ) : ℂ) * ((Real.sqrt k : ℝ) : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
    simp
  rw [Matrix.mem_unitaryGroup_iff]
  ext a a'
  simp only [Matrix.mul_apply, Matrix.star_apply, modularS, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  have hconj : ∀ x : ZMod k, (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    intro x
    rw [AddChar.starComp_apply hR, AddChar.inv_apply]
  simp_rw [hconj]
  have hsum : ∑ b : ZMod k, ZMod.stdAddChar (a * b) / ((Real.sqrt k : ℝ) : ℂ) *
      (ZMod.stdAddChar (-(a' * b)) / ((Real.sqrt k : ℝ) : ℂ)) =
      (∑ b : ZMod k, ZMod.stdAddChar (b * (a - a'))) / (k : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [div_mul_div_comm, hsq2, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hsum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k), Matrix.one_apply]
  by_cases h : a = a'
  · subst h
    simp only [sub_self, if_true, ZMod.card]
    have : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
    exact div_self this
  · have : a - a' ≠ 0 := sub_ne_zero.mpr h
    simp [this, h]
