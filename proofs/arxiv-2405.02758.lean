import OMAStatements.S_arxiv_2405_02758
import Mathlib
open OMA.S_arxiv_2405_02758 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α hα q g n hq hn pb hgen hdim e θ he D P
  have hang : ∀ t : ℝ, angularPart t ^ n = angularPart (n * t) := by
    intro t
    have h1 : ∀ u : ℝ, angularPart u = Complex.exp (u * Complex.I) := by
      intro u
      unfold angularPart
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [h1, h1, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  have hfac : ∀ i j, (e i α ^ n - e j α ^ n) ^ 2 =
      (q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2 := by
    intro i j
    rw [he i, he j, mul_pow, mul_pow, hang (θ i), hang (θ j), ← hsq]
    ring
  have hsum : ∀ m : ℕ, ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) / 2 := by
    intro m
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m]
    rw [Finset.sum_range_reflect (fun i => i) m, Finset.sum_range_id]
  refine ⟨?_, ?_⟩
  · show algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) = P
    rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [hgen, map_pow, map_pow]
    ring
  · show (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (e i α ^ n - e j α ^ n) ^ 2) = _
    simp only [hfac]
    simp only [Finset.prod_mul_distrib, Finset.prod_const]
    have hS : ∑ i : Fin pb.dim, (Finset.Ioi i).card = g * (2 * g - 1) := by
      rw [hsum, hdim, mul_assoc]; exact Nat.mul_div_cancel_left _ two_pos
    rw [Finset.prod_pow_eq_pow_sum, hS, ← pow_mul, mul_assoc n g]
