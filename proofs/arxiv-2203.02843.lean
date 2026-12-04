import OMAStatements.S_arxiv_2203_02843
import Mathlib

open OMA.S_arxiv_2203_02843
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02843.main := by
  intro n r p hp j
  set F := (range (j : ℕ)).filter (fun i => (p (j : ℕ) : ℤ) - p i < r) with hF
  apply le_antisymm
  · -- exhibit the start of the positive suffix
    by_cases hne : F.Nonempty
    · set i0 := F.min' hne
      have hi0 : i0 ∈ F := F.min'_mem hne
      have hFI : F = Ico i0 j := by
        ext l
        simp only [hF, mem_filter, mem_range, mem_Ico]
        constructor
        · intro hl
          exact ⟨F.min'_le l (by simp [hF, hl.1, hl.2]), hl.1⟩
        · rintro ⟨h1, h2⟩
          have hi0' := hi0
          simp only [hF, mem_filter, mem_range] at hi0'
          refine ⟨h2, ?_⟩
          have : p i0 ≤ p l := hp (by simp; omega) (by simp; omega) h1
          have : (p i0 : ℤ) ≤ p l := by exact_mod_cast this
          linarith [hi0'.2]
      rw [hFI]
      exact Finset.le_sup' (f := suffixSum p r j) (b := i0) (by
        have := (mem_filter.mp hi0).1; simp at this ⊢; omega)
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      have : suffixSum p r j j = 0 := by simp [suffixSum]
      rw [← this]
      exact Finset.le_sup' (f := suffixSum p r j) (b := (j : ℕ)) (by simp)
  · apply Finset.sup'_le
    intro i hi
    simp only [suffixSum]
    calc ∑ l ∈ Ico i j, ((r : ℤ) - p j + p l)
        ≤ ∑ l ∈ (Ico i j).filter (fun l => (p (j : ℕ) : ℤ) - p l < r), ((r : ℤ) - p j + p l) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Ico i j) (fun l => (p (j : ℕ) : ℤ) - p l < r)]
          have : ∑ l ∈ (Ico i j).filter (fun l => ¬ ((p (j : ℕ) : ℤ) - p l < r)), ((r : ℤ) - p j + p l) ≤ 0 := by
            apply Finset.sum_nonpos
            intro l hl
            have := (mem_filter.mp hl).2
            linarith
          linarith
      _ ≤ ∑ l ∈ F, ((r : ℤ) - p j + p l) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            simp only [mem_filter, mem_Ico] at hl
            simp only [hF, mem_filter, mem_range]
            exact ⟨hl.1.2, hl.2⟩
          · intro l hl _
            have := (mem_filter.mp hl).2
            linarith
