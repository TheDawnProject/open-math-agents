import OMAStatements.S_arxiv_2406_05067
import Mathlib
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_05067.main := by
  intro L _ _ e f T s r hs hr hS hR
  have h : ⁅(⟨OMA.S_arxiv_2406_05067.mode e f s, hS⟩ : T),
      (⟨OMA.S_arxiv_2406_05067.mode e f r, hR⟩ : T)⁆ = 0 := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket, OMA.S_arxiv_2406_05067.mode, hs.neg_one_pow,
      hr.neg_one_pow, one_smul, LieAlgebra.ExtendScalars.bracket_tmul, lie_self,
      TensorProduct.tmul_zero, ZeroMemClass.coe_zero]
  letI : LieRing (UniversalEnvelopingAlgebra ℂ T) := LieRing.ofAssociativeRing
  have h2 := (UniversalEnvelopingAlgebra.ι ℂ (L := T)).map_lie
    (⟨OMA.S_arxiv_2406_05067.mode e f s, hS⟩ : T) (⟨OMA.S_arxiv_2406_05067.mode e f r, hR⟩ : T)
  rw [h, map_zero] at h2
  exact h2.symm
