import OMAStatements.S_arxiv_2512_16500
import Mathlib

open OMA.S_arxiv_2512_16500 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  simp only [filtration, Set.mem_preimage, Set.mem_setOf_eq]
  have key : ∀ (n : ℕ) (p' : Fin n → X'),
      (Finsupp.mapDomain (precompose k) v).mapDomain (fun f i => f.val (p' i)) =
        v.mapDomain (fun (f : BasedMap x₀ y₀) i => f.val (k.val (p' i))) := by
    intro n p'
    rw [← Finsupp.mapDomain_comp]
    rfl
  constructor
  · intro h n hn p'
    rw [key]
    exact h n hn (fun i => k.val (p' i))
  · intro h n hn p
    obtain ⟨p', hp'⟩ : ∃ p' : Fin n → X', ∀ i, k.val (p' i) = p i :=
      ⟨fun i => (hk (p i)).choose, fun i => (hk (p i)).choose_spec⟩
    have h2 := h n hn p'
    rw [key] at h2
    have hfun : (fun (f : BasedMap x₀ y₀) (i : Fin n) => f.val (k.val (p' i))) =
        fun f i => f.val (p i) := by
      funext f i
      rw [hp']
    rwa [hfun] at h2
