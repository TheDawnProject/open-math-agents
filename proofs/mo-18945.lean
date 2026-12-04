import OMAStatements.S_mo_18945
import Mathlib
namespace OMA.P18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem key {S A B : Scheme} (f : A ⟶ S) (g : B ⟶ S) [IsOpenImmersion f] [IsOpenImmersion g] :
    Nonempty (IsInitial (pullback f g)) ↔ Set.range f ∩ Set.range g = ∅ := by
  rw [isInitial_iff_isEmpty, ← IsOpenImmersion.range_pullback_to_base_of_left,
    Set.range_eq_empty_iff]

theorem empty_iff {S A : Scheme} (f : A ⟶ S) : Nonempty (IsInitial A) ↔ Set.range f = ∅ := by
  rw [isInitial_iff_isEmpty, Set.range_eq_empty_iff]

end OMA.P18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.P18945 in
theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  constructor
  · intro hS A B f g _ _ _ _
    haveI := IsOpenImmersion.of_flat_of_mono f
    haveI := IsOpenImmersion.of_flat_of_mono g
    rw [key f g, empty_iff f, empty_iff g]
    constructor
    · intro h
      by_contra hne
      push Not at hne
      obtain ⟨h1, h2⟩ := hne
      have := PreirreducibleSpace.isPreirreducible_univ (X := S) _ _
        f.isOpenEmbedding.isOpen_range g.isOpenEmbedding.isOpen_range
        (by rw [Set.univ_inter]; exact h1)
        (by rw [Set.univ_inter]; exact h2)
      rw [Set.univ_inter, h] at this
      exact Set.not_nonempty_empty this
    · rintro (h | h) <;> simp [h]
  · intro H
    refine ⟨fun u v hu hv hu' hv' => ?_⟩
    by_contra hemp
    let U : S.Opens := ⟨u, hu⟩
    let V : S.Opens := ⟨v, hv⟩
    have hUV : Set.range U.ι ∩ Set.range V.ι = ∅ := by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      rw [Set.univ_inter] at hemp
      exact Set.not_nonempty_iff_eq_empty.1 hemp
    rcases (H _ _ U.ι V.ι).1 ((key U.ι V.ι).2 hUV) with hA | hB
    · rw [empty_iff U.ι, Scheme.Opens.range_ι] at hA
      rw [Set.univ_inter] at hu'
      exact Set.nonempty_iff_ne_empty.1 hu' hA
    · rw [empty_iff V.ι, Scheme.Opens.range_ι] at hB
      rw [Set.univ_inter] at hv'
      exact Set.nonempty_iff_ne_empty.1 hv' hB
