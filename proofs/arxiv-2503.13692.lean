import OMAStatements.S_arxiv_2503_13692
import Mathlib

open OMA.S_arxiv_2503_13692

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13692.main := by
  intro A B _ M hminor
  funext n
  ext f
  constructor
  · intro hf k r hr
    choose α hα using hr
    have hfun : (fun y => f (fun i => r i y)) = fun x => f (x ∘ α) := by
      funext y
      congr 1
      funext i
      rw [← hα i]
      rfl
    rw [hfun]
    exact hminor n k f hf α
  · intro hf
    have := hf n (fun i x => x i) (fun i => ⟨i, rfl⟩)
    simpa using this
