import OMAStatements.S_arxiv_2302_10129
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10129.main := by
  intro δ w₁ w₂ hδ h1 h2 hco d
  have hA : ∀ m, d ∣ (m + 1) * w₁ ↔ δ * w₂ ∣ m + 1 := by
    intro m
    rw [show d = δ * w₂ * w₁ by simp only [d]; ring]
    exact Nat.mul_dvd_mul_iff_right h1
  have hB : ∀ m, d ∣ (m + 1) * w₂ ↔ δ * w₁ ∣ m + 1 := by
    intro m
    exact Nat.mul_dvd_mul_iff_right h2
  have hfilt : ((range (d - 1)).filter fun m ↦ ¬(d ∣ (m + 1) * w₁) ∧ ¬(d ∣ (m + 1) * w₂)) =
      (range (d - 1)).filter (fun m ↦ ¬(δ * w₂ ∣ m + 1 ∨ δ * w₁ ∣ m + 1)) := by
    apply Finset.filter_congr
    intro m _
    rw [hA, hB, not_or]
  rw [hfilt]
  have hsum := Finset.card_filter_add_card_filter_not (s := range (d - 1))
    (p := fun m ↦ δ * w₂ ∣ m + 1 ∨ δ * w₁ ∣ m + 1)
  rw [Finset.filter_or, Finset.card_union_of_disjoint, Nat.card_multiples, Nat.card_multiples,
    card_range] at hsum
  · have divlem : ∀ c w : ℕ, 0 < c → 0 < w → (c * w - 1) / c = w - 1 := by
      intro c w hc hw
      apply Nat.div_eq_of_lt_le
      · have k : (w - 1) * c + c = c * w := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hw, mul_comm]
        omega
      · rw [Nat.sub_add_cancel hw, mul_comm w c]; exact Nat.sub_lt (Nat.mul_pos hc hw) one_pos
    have e1 : (d - 1) / (δ * w₂) = w₁ - 1 := by
      rw [show d = δ * w₂ * w₁ by simp only [d]; ring]; exact divlem _ _ (Nat.mul_pos hδ h2) h1
    have e2 : (d - 1) / (δ * w₁) = w₂ - 1 := by
      rw [show d = δ * w₁ * w₂ from rfl]; exact divlem _ _ (Nat.mul_pos hδ h1) h2
    rw [e1, e2] at hsum
    have hw : w₁ + w₂ ≤ w₁ * w₂ + 1 := by nlinarith
    have hd : w₁ * w₂ ≤ d := by
      simp only [d]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hδ
    omega
  · rw [Finset.disjoint_filter]
    intro m hm hx hy
    have hm' := Finset.mem_range.mp hm
    obtain ⟨t, ht⟩ : δ ∣ m + 1 := (Dvd.intro _ rfl).trans hx
    rw [ht] at hx hy
    have hx' : w₂ ∣ t := (Nat.mul_dvd_mul_iff_left hδ).mp hx
    have hy' : w₁ ∣ t := (Nat.mul_dvd_mul_iff_left hδ).mp hy
    have : w₁ * w₂ ∣ t := hco.mul_dvd_of_dvd_of_dvd hy' hx'
    have hdd : d ∣ m + 1 := by
      rw [ht]; simp only [d]; rw [mul_assoc]; exact Nat.mul_dvd_mul_left δ this
    have := Nat.le_of_dvd (by omega) hdd
    omega
