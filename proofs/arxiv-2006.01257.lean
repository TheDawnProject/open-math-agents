import OMAStatements.S_arxiv_2006_01257
import Mathlib
open NumberField in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_01257.main := by
  intro E _ _ _ hE η N _ a
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 E)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hE]
  set M := Algebra.leftMulMatrix b (η : 𝓞 E) with hM
  have hcp : (Algebra.lmul ℤ (𝓞 E) (η : 𝓞 E)).charpoly =
      Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
    rw [← LinearMap.charpoly_toMatrix _ b, ← Algebra.leftMulMatrix_apply,
      Matrix.charpoly_of_card_eq_two (M := M) hcard]
  have htr : Algebra.trace ℤ (𝓞 E) (η : 𝓞 E) = M.trace := Algebra.trace_eq_matrix_trace b _
  have hnm : Algebra.norm ℤ (η : 𝓞 E) = M.det := Algebra.norm_eq_matrix_det b _
  rw [hcp, htr, hnm]
  simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Int.coe_castRingHom]
  have hu : (a : ZMod N) * ↑a⁻¹ = 1 := Units.mul_inv a
  constructor
  · intro h
    linear_combination (↑a⁻¹ : ZMod N) * h + ((M.trace : ZMod N) - a) * hu
  · intro h
    linear_combination (a : ZMod N) * h - (M.det : ZMod N) * hu
