import OMAStatements.S_arxiv_2111_08812
import Mathlib

open OMA.S_arxiv_2111_08812

lemma oma2111_key (M : ℕ) (k : ℤ) : chooseInt M k + chooseInt M (k - 1) = chooseInt (M + 1) k := by
  rcases lt_trichotomy k 0 with h | h | h
  · simp [chooseInt, show ¬ (0 : ℤ) ≤ k by omega]
    intro
    omega
  · subst h
    simp [chooseInt]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have e1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have e2 : ((j : ℤ) + 1 - 1).toNat = j := by omega
    simp only [chooseInt, if_pos (show (0 : ℤ) ≤ (j : ℤ) + 1 by omega),
      if_pos (show (0 : ℤ) ≤ (j : ℤ) + 1 - 1 by omega), e1, e2, Nat.choose_succ_succ']
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08812.main := by
  intro n l d
  unfold predictedRank
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hM : 2 ^ (n + 1) - 0 = (2 ^ (n + 1) - 1) + 1 := by
    have := Nat.one_le_two_pow (n := n + 1)
    omega
  rw [hM, ← oma2111_key (2 ^ (n + 1) - 1) ((d : ℤ) - 2 * (i : ℤ)),
    show (d : ℤ) - 1 - 2 * (i : ℤ) = (d : ℤ) - 2 * (i : ℤ) - 1 by ring]
  ring
