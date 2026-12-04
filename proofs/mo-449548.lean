import OMAStatements.S_mo_449548
import Mathlib

open scoped InnerProductSpace ComplexConjugate

namespace X449548

theorem ptol (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    ‖v 0 - v 2‖ * ‖v 1 - v 3‖ ≤ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ + ‖v 0 + v 3‖ * ‖v 1 + v 2‖ := by
  have := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (v 0) (-v 1) (v 2) (-v 3)
  simp only [dist_eq_norm] at this
  have e1 : ‖-v 1 - -v 3‖ = ‖v 1 - v 3‖ := by rw [← norm_neg]; congr 1; abel
  have e4 : ‖-v 1 - v 2‖ = ‖v 1 + v 2‖ := by rw [← norm_neg]; congr 1; abel
  rw [e1, e4, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add] at this
  linarith

def T2 (M : Fin 4 → Fin 2 → Fin 2 → ℂ) (a b : Fin 4) : ℂ :=
  ∑ i, ∑ j, M a j i * M b i j

def T4 (M : Fin 4 → Fin 2 → Fin 2 → ℂ) (a b c d : Fin 4) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, M a l i * M b i j * M c j k * M d k l

theorem expand (ψ : Fin 4 → EuclideanSpace ℂ (Fin 2)) :
    let M : Fin 4 → Fin 2 → Fin 2 → ℂ := fun a i j => ψ a i * conj (ψ a j)
    let w := ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ
    w * conj w = T2 M 0 1 * T2 M 2 3 + T2 M 0 3 * T2 M 2 1 + T4 M 0 1 2 3 + T4 M 0 3 2 1 := by
  intro M w
  simp only [w, M, T2, T4, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, map_add, map_mul,
    Complex.conj_conj]
  ring

theorem part1 (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ψ : Fin 4 → EuclideanSpace ℂ (Fin 2))
    (hψ : ∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) :
    4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 =
      2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) := by
  have hE := expand ψ
  simp only at hE
  set M : Fin 4 → Fin 2 → Fin 2 → ℂ := fun a i j => ψ a i * conj (ψ a j) with hMdef
  have hM : M = fun a => (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2] := by
    funext a
    rw [← hψ a]
    rfl
  rw [hM] at hE
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj', hE]
  simp only [T2, T4, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
    conj_trivial]
  push_cast
  have I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have I4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  ring_nf
  simp only [Complex.I_sq, I3, I4]
  ring

end X449548

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := by
  intro v hv f hf
  refine ⟨fun ψ hψ => hf ▸ X449548.part1 v ψ hψ, ?_⟩
  have h01 : ‖v 0 + v 1‖ ^ 2 = 2 + 2 * ⟪v 0, v 1⟫_ℝ := by rw [norm_add_sq_real, hv 0, hv 1]; ring
  have h23 : ‖v 2 + v 3‖ ^ 2 = 2 + 2 * ⟪v 2, v 3⟫_ℝ := by rw [norm_add_sq_real, hv 2, hv 3]; ring
  have h03 : ‖v 0 + v 3‖ ^ 2 = 2 + 2 * ⟪v 0, v 3⟫_ℝ := by rw [norm_add_sq_real, hv 0, hv 3]; ring
  have h12 : ‖v 1 + v 2‖ ^ 2 = 2 + 2 * ⟪v 1, v 2⟫_ℝ := by rw [norm_add_sq_real, hv 1, hv 2]; ring
  have h02 : ‖v 0 - v 2‖ ^ 2 = 2 - 2 * ⟪v 0, v 2⟫_ℝ := by rw [norm_sub_sq_real, hv 0, hv 2]; ring
  have h13 : ‖v 1 - v 3‖ ^ 2 = 2 - 2 * ⟪v 1, v 3⟫_ℝ := by rw [norm_sub_sq_real, hv 1, hv 3]; ring
  have hf' : 4 * f = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖) ^ 2 + 2 * (‖v 0 + v 3‖ * ‖v 1 + v 2‖) ^ 2
      - (‖v 0 - v 2‖ * ‖v 1 - v 3‖) ^ 2 := by
    rw [hf, mul_pow, mul_pow, mul_pow, h01, h23, h03, h12, h02, h13]; ring
  have hP := X449548.ptol v
  have n1 : 0 ≤ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ := by positivity
  have n2 : 0 ≤ ‖v 0 + v 3‖ * ‖v 1 + v 2‖ := by positivity
  have n3 : 0 ≤ ‖v 0 - v 2‖ * ‖v 1 - v 3‖ := by positivity
  set N1 := ‖v 0 + v 1‖ * ‖v 2 + v 3‖
  set N2 := ‖v 0 + v 3‖ * ‖v 1 + v 2‖
  set N3 := ‖v 0 - v 2‖ * ‖v 1 - v 3‖
  have hsq : N3 ^ 2 ≤ (N1 + N2) ^ 2 := pow_le_pow_left₀ n3 hP 2
  refine ⟨by nlinarith [sq_nonneg (N1 - N2)], ?_⟩
  constructor
  · intro h0
    have e1 : N1 = N2 := by nlinarith [sq_nonneg (N1 - N2)]
    refine ⟨e1, ?_⟩
    have h4 : N3 ^ 2 = 4 * N1 ^ 2 := by rw [← e1] at hf'; nlinarith
    apply le_antisymm
    · nlinarith
    · nlinarith
  · rintro ⟨e1, e2⟩
    have : 4 * f = 0 := by rw [hf', e2, ← e1]; ring
    linarith
