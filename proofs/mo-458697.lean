import OMAStatements.S_mo_458697
import Mathlib

open CategoryTheory

theorem OMA.L458697.key (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (h : AlgebraicClosure (ZMod 2) →+* R) : Subsingleton R := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let h' : AlgebraicClosure (ZMod 2) →+* R ⧸ m := (Ideal.Quotient.mk m).comp h
  let : Algebra (ZMod 2) (R ⧸ m) :=
    (h'.comp (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))).toAlgebra
  have : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m)
      (Ideal.Quotient.mkₐ_surjective ℤ m)
  have : Algebra.FiniteType (ZMod 2) (R ⧸ m) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod 2) (R ⧸ m)
  have : Module.Finite (ZMod 2) (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing (ZMod 2) (R ⧸ m)
  have : Finite (R ⧸ m) := Module.finite_of_finite (ZMod 2)
  have : Finite (AlgebraicClosure (ZMod 2)) := Finite.of_injective h' h'.injective
  exact not_finite (AlgebraicClosure (ZMod 2))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458697.main) := by
  rintro ⟨_, hfaith⟩
  let K := CommRingCat.of (AlgebraicClosure (ZMod 2))
  let B := CommRingCat.of (Polynomial ℤ)
  let u : B ⟶ K := CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) 0)
  let v : B ⟶ K := CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) 1)
  have hne : u ≠ v := by
    intro huv
    have := congrArg (fun w => w.hom Polynomial.X) huv
    simp only [u, v, CommRingCat.hom_ofHom] at this
    have h0 : (Polynomial.eval₂RingHom (Int.castRingHom (AlgebraicClosure (ZMod 2)))
      (0 : AlgebraicClosure (ZMod 2))) Polynomial.X = 0 := Polynomial.eval₂_X _ _
    have h1 : (Polynomial.eval₂RingHom (Int.castRingHom (AlgebraicClosure (ZMod 2)))
      (1 : AlgebraicClosure (ZMod 2))) Polynomial.X = 1 := Polynomial.eval₂_X _ _
    exact zero_ne_one (h0.symm.trans (this.trans h1))
  apply hne
  apply Quiver.Hom.op_inj
  apply hfaith.map_injective (F := OMA.S_mo_458697.F)
  ext R h
  change u ≫ h = v ≫ h
  have : Algebra.FiniteType ℤ R.obj := by have := R.property; infer_instance
  have := OMA.L458697.key R.obj h.hom
  exact CommRingCat.hom_ext (RingHom.ext fun x => @Subsingleton.elim R.obj this _ _)
