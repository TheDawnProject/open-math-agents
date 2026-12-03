import OMAStatements.S_arxiv_2201_09216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216.main := by
  intro K C _ _ _ d hd C' hC' n z hz y
  set N := LinearMap.range d ⊔ C'
  let f0 := (Finsupp.linearCombination K y) ∘ₗ hz.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f0
  refine ⟨g ∘ₗ N.mkQ, ?_, ?_, ?_⟩
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_sup_left (LinearMap.mem_range_self d x)),
      map_zero]
  · intro x hx
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_sup_right hx), map_zero]
  · intro i
    have := LinearMap.congr_fun hg ⟨N.mkQ (z i : C), Submodule.subset_span (Set.mem_range_self i)⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [LinearMap.comp_apply, this]
    show (Finsupp.linearCombination K y) (hz.repr ⟨N.mkQ (z i : C), _⟩) = y i
    rw [hz.repr_eq_single i _ rfl]; simp
