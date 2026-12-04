import OMAStatements.S_arxiv_2610_30415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30415.main := by
  intro N n _ _ p s hp hs hsp κ κmax Q
  have hκpos : ∀ i, 0 < κ i := by
    intro i
    have h1 := hp i
    have h2 := hsp i
    exact div_pos (by linarith) (by linarith)
  have hle : ∀ i, κ i ≤ κmax := fun i => Finset.le_sup' κ (Finset.mem_univ i)
  have hmax0 : 0 < κmax := lt_of_lt_of_le (hκpos ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) (hle _)
  have hkey : ∀ i, κmax * Q i - N = (p i - 1) * (κmax - κ i) := by
    intro i
    have h1 := hp i
    have hpi : p i - 1 ≠ 0 := by linarith
    simp only [Q, κ]
    field_simp
    ring
  have hQ : ∀ i, Q i = (N : ℝ) / κmax ↔ κ i = κmax := by
    intro i
    rw [eq_div_iff hmax0.ne']
    have := hkey i
    have h1 := hp i
    constructor
    · intro h
      have : (p i - 1) * (κmax - κ i) = 0 := by rw [← hkey i]; linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · linarith
      · linarith
    · intro h
      rw [h, sub_self, mul_zero] at this
      linarith
  refine ⟨fun i => ⟨hkey i, ?_, ?_⟩, ⟨?_, ?_⟩, hQ⟩
  · rw [hkey i]
    exact mul_nonneg (by linarith [hp i]) (by linarith [hle i])
  · rw [hkey i]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h2 | h2
      · linarith [hp i]
      · linarith
    · intro h
      rw [h, sub_self, mul_zero]
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty κ
    exact ⟨i, (hQ i).2 hi.symm⟩
  · rintro _ ⟨i, rfl⟩
    rw [div_le_iff₀ hmax0, mul_comm]
    have := hkey i
    have : 0 ≤ (p i - 1) * (κmax - κ i) := mul_nonneg (by linarith [hp i]) (by linarith [hle i])
    linarith
