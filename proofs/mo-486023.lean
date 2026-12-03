import OMAStatements.S_mo_486023
import Mathlib

open CategoryTheory Limits

theorem OMA.L486023.inj_of_mono {T : CategoryTheory.Monad (Type _)} {A B : T.Algebra}
    (f : A ⟶ B) [Mono f] : Function.Injective f.f := by
  have : Mono (T.forget.map f) := inferInstance
  exact (mono_iff_injective _).1 this

theorem OMA.L486023.mono_of_inj {T : CategoryTheory.Monad (Type _)} {A B : T.Algebra}
    (f : A ⟶ B) (h : Function.Injective f.f) : Mono f := by
  have : Mono (T.forget.map f) := (mono_iff_injective _).2 h
  exact T.forget.mono_of_mono_map this

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T _
  constructor
  · intro hB A B f hinj hns
    by_contra hall
    push Not at hall
    have heq : pushout.inl f f = pushout.inr f f := by
      apply Monad.Algebra.Hom.ext
      ext b
      exact hall b
    haveI : Mono f := OMA.L486023.mono_of_inj f hinj
    haveI : Epi f := by
      constructor
      intro C g h hgh
      have h1 : pushout.inl f f ≫ pushout.desc g h hgh = g := pushout.inl_desc _ _ _
      have h2 : pushout.inr f f ≫ pushout.desc g h hgh = h := pushout.inr_desc _ _ _
      exact h1.symm.trans ((congrArg (· ≫ pushout.desc g h hgh) heq).trans h2)
    haveI : IsIso f := Balanced.isIso_of_mono_of_epi f
    have : IsIso (T.forget.map f) := inferInstance
    exact hns ((isIso_iff_bijective _).1 this).2
  · intro h
    constructor
    intro A B f _ _
    have hinj := OMA.L486023.inj_of_mono f
    have hsurj : Function.Surjective f.f := by
      by_contra hns
      obtain ⟨b, hb⟩ := h f hinj hns
      have : pushout.inl f f = pushout.inr f f := (cancel_epi f).1 pushout.condition
      exact hb (by rw [this])
    have : IsIso (T.forget.map f) := (isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
    exact isIso_of_reflects_iso f T.forget
