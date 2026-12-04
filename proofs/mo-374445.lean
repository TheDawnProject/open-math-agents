import OMAStatements.S_mo_374445
import Mathlib

/-!
Example: `C = D = FGModuleCat (ZMod 2)` (finite-dimensional spaces over the field with two
elements, an abelian category) and `F X = X ⊞ X`. Since biproducts are both products and
coproducts, `F` is left and right adjoint to itself; it is faithful, and not full because the
swap of the two summands of `k ⊞ k` is not of the form `f ⊞ f`. The category has finite hom-sets
and a nonzero object, while in a category of modules a nonzero module `M` has infinitely many
maps `M ⟶ (ℕ →₀ M)`, so `C` is equivalent to no category of modules, in any universes.
-/

open CategoryTheory Limits

namespace OMA.S_mo_374445.Pf

universe u v

abbrev Cat := FGModuleCat.{0} (ZMod 2)

noncomputable def dbl : Cat ⥤ Cat where
  obj X := X ⊞ X
  map f := biprod.map f f
  map_id X := by apply biprod.hom_ext' <;> simp
  map_comp f g := by apply biprod.hom_ext' <;> simp

noncomputable def hE (X Y : Cat) : (X ⊞ X ⟶ Y) ≃ (X ⟶ Y ⊞ Y) where
  toFun f := biprod.lift (biprod.inl ≫ f) (biprod.inr ≫ f)
  invFun g := biprod.desc (g ≫ biprod.fst) (g ≫ biprod.snd)
  left_inv f := by apply biprod.hom_ext' <;> simp
  right_inv g := by apply biprod.hom_ext <;> simp

theorem hE_apply (X Y : Cat) (f : X ⊞ X ⟶ Y) :
    hE X Y f = biprod.lift (biprod.inl ≫ f) (biprod.inr ≫ f) := rfl

theorem hE_symm_apply (X Y : Cat) (g : X ⟶ Y ⊞ Y) :
    (hE X Y).symm g = biprod.desc (g ≫ biprod.fst) (g ≫ biprod.snd) := rfl

theorem natL {X' X Y : Cat} (f : X' ⟶ X) (g : X ⟶ Y ⊞ Y) :
    (hE X' Y).symm (f ≫ g) = biprod.map f f ≫ (hE X Y).symm g := by
  rw [hE_symm_apply, hE_symm_apply]
  apply biprod.hom_ext' <;> simp

theorem natR {X Y Y' : Cat} (f : X ⊞ X ⟶ Y) (g : Y ⟶ Y') :
    hE X Y' (f ≫ g) = hE X Y f ≫ biprod.map g g := by
  rw [hE_apply, hE_apply]
  apply biprod.hom_ext <;> simp

noncomputable def core : Adjunction.CoreHomEquiv dbl dbl where
  homEquiv X Y := hE X Y
  homEquiv_naturality_left_symm f g := natL f g
  homEquiv_naturality_right f g := natR f g

noncomputable def adj : dbl ⊣ dbl := Adjunction.mkOfHomEquiv core

noncomputable abbrev X0 : Cat := FGModuleCat.of (ZMod 2) (ZMod 2)

theorem id_ne_zero : (𝟙 X0 : X0 ⟶ X0) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : X0 ⟶ X0 => f.hom.hom (1 : ZMod 2)) h
  simp at h1

theorem faithful : dbl.Faithful where
  map_injective {X Y} f g h := by
    have h1 := congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) h
    simpa [dbl] using h1

theorem not_full : ¬ dbl.Full := by
  intro hF
  obtain ⟨f, hf⟩ := hF.map_surjective (X := X0) (Y := X0)
    (biprod.lift biprod.snd biprod.fst)
  have h1 := congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) hf
  have h2 := congrArg (fun k => biprod.inl ≫ k ≫ biprod.snd) hf
  simp [dbl] at h1 h2
  apply id_ne_zero
  rw [← h2]

theorem finite_hom (X Y : Cat) : Finite (X ⟶ Y) := by
  haveI : Finite X := Module.finite_of_finite (ZMod 2)
  haveI : Finite Y := Module.finite_of_finite (ZMod 2)
  refine Finite.of_injective (fun f : X ⟶ Y => (fun x : X => f.hom.hom x : X → Y)) ?_
  intro f g h
  ext x
  exact congrFun h x

theorem not_module (R : Type u) [Ring R] (e : Cat ≌ ModuleCat.{v} R) : False := by
  set M := e.functor.obj X0 with hM
  have hne : ∃ m : M, m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    haveI : Subsingleton M := ⟨fun a b => by rw [hcon a, hcon b]⟩
    apply id_ne_zero
    apply e.functor.map_injective
    ext x
    exact Subsingleton.elim _ _
  obtain ⟨m0, hm0⟩ := hne
  let N : ModuleCat.{v} R := ModuleCat.of R (ULift.{v} ℕ →₀ M)
  let φ : ℕ → (M ⟶ N) := fun n => ModuleCat.ofHom (Finsupp.lsingle (ULift.up n))
  have hφ : Function.Injective φ := by
    intro a b h
    have h1 := congrArg (fun k : M ⟶ N => k.hom m0) h
    simp only [φ, ModuleCat.hom_ofHom, Finsupp.lsingle_apply] at h1
    have := (Finsupp.single_left_inj hm0).1 h1
    exact congrArg ULift.down this
  haveI := finite_hom X0 (e.inverse.obj N)
  haveI : Finite (M ⟶ N) := Finite.of_equiv _ (e.toAdjunction.homEquiv X0 N).symm
  haveI := Finite.of_injective φ hφ
  exact not_finite ℕ

end OMA.S_mo_374445.Pf

theorem OMA.solution : type_of% @OMA.S_mo_374445.main := by
  refine ⟨OMA.S_mo_374445.Pf.Cat, OMA.S_mo_374445.Pf.Cat, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.S_mo_374445.Pf.dbl, OMA.S_mo_374445.Pf.faithful,
    OMA.S_mo_374445.Pf.not_full, OMA.S_mo_374445.Pf.adj.isRightAdjoint,
    OMA.S_mo_374445.Pf.adj.isLeftAdjoint, ?_⟩
  rintro ⟨⟨R, _, ⟨e⟩⟩, _⟩
  exact OMA.S_mo_374445.Pf.not_module R e
