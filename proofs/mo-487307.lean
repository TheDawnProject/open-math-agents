import OMAStatements.S_mo_487307
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  letI m : MeasurableSpace Bool := ⊥
  refine ⟨Bool, m, ?_⟩
  have mbot : ∀ s : Set Bool, MeasurableSet s ↔ s = ∅ ∨ s = univ :=
    fun s => MeasurableSpace.measurableSet_bot_iff
  have hmeas : Measurable (fun b : Bool => !b) := by
    intro s hs
    rcases (mbot s).1 hs with rfl | rfl
    · simp
    · rw [Set.preimage_univ]; exact MeasurableSet.univ
  let T : Bool ≃ᵐ Bool :=
    { toFun := fun b => !b
      invFun := fun b => !b
      left_inv := fun b => Bool.not_not b
      right_inv := fun b => Bool.not_not b
      measurable_toFun := hmeas
      measurable_invFun := hmeas }
  let μ : Measure Bool := Measure.dirac true
  have huniv : μ univ = 1 := by simp [μ]
  have null : ∀ s : Set Bool, μ s = 0 → s = ∅ := by
    intro s hs
    by_contra hne
    have h1 : toMeasurable μ s = univ := by
      rcases (mbot _).1 (measurableSet_toMeasurable μ s) with h | h
      · exfalso
        have := subset_toMeasurable μ s
        rw [h] at this
        exact hne (Set.subset_empty_iff.mp this)
      · exact h
    rw [← measure_toMeasurable, h1, huniv] at hs
    exact one_ne_zero hs
  have ae_all : ∀ p : Bool → Prop, (∀ᵐ ω ∂μ, p ω) → ∀ ω, p ω := by
    intro p hp ω
    rw [ae_iff] at hp
    have := null _ hp
    by_contra hω
    have : ω ∈ ({a | ¬p a} : Set Bool) := hω
    simp_all
  refine ⟨μ, T, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨S, -, hSm, hsep⟩ := h.countably_separated.exists_countable_separating
    have := hsep true (mem_univ true) false (mem_univ false) (fun s hs => by
      rcases (mbot s).1 (hSm s hs) with rfl | rfl <;> simp)
    exact Bool.noConfusion this
  · intro s hs
    rcases (mbot s).1 hs with rfl | rfl
    · simp
    · rw [Set.preimage_univ]
  · have : {ω : Bool | T ω = ω} = ∅ := by
      ext b; cases b <;> simp [T]
    rw [this]; exact MeasurableSet.empty
  · have : {ω : Bool | T ω = ω} = ∅ := by
      ext b; cases b <;> simp [T]
    rw [this]; exact measure_empty
  · refine ⟨Lp.const ⊤ μ (1 : ℂ), ?_, ?_⟩
    · intro h0
      have h1 := ae_all _ (Lp.coeFn_const (p := ⊤) (μ := μ) (c := (1 : ℂ)))
      have h2 := ae_all _ ((Lp.coeFn_zero ℂ ⊤ μ))
      rw [h0] at h1
      have := (h1 true).symm.trans (h2 true)
      simp at this
    · intro g
      have hf := ae_all _ (Lp.coeFn_const (p := ⊤) (μ := μ) (c := (1 : ℂ)))
      obtain ⟨g', hg'm, hg'⟩ := Lp.aestronglyMeasurable g
      obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.mp hg'm
      have hg := ae_all _ hg'
      refine Filter.Eventually.of_forall (fun ω => ?_)
      simp only [hf ω, hg ω, hg (T.symm ω), Function.const_apply]
      ring
