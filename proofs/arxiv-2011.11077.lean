import OMAStatements.S_arxiv_2011_11077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11077.main := by
  intro R W _ _ _ B V
  dsimp only
  constructor
  · refine ⟨Submodule.mapQ _ _ V.subtype le_rfl, ?_⟩
    intro a b hab
    induction a using Submodule.Quotient.induction_on with
    | H x =>
      induction b using Submodule.Quotient.induction_on with
      | H y =>
        rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hab
        rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
        exact hab
  · refine ⟨Submodule.mapQ _ _ LinearMap.id ?_, ?_⟩
    · intro v hv
      rw [Submodule.mem_comap, LinearMap.mem_ker] at hv
      rw [Submodule.mem_comap, LinearMap.id_apply, LinearMap.mem_ker]
      ext w
      have hv' : B (v : W) = 0 := hv
      simp [LinearMap.compl₁₂_apply, hv']
    · intro y
      induction y using Submodule.Quotient.induction_on with
      | H v => exact ⟨Submodule.Quotient.mk v, rfl⟩
