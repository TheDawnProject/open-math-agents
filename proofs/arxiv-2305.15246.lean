import OMAStatements.S_arxiv_2305_15246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_15246.main := by
  intro f hf y
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hc2' : c' < f y := by exact_mod_cast hc2
    have hev := hf y c' hc2'
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    let I : {I : Set ℝ // I.OrdConnected ∧ y ∈ I} :=
      ⟨Set.Ioo (y - δ) (y + δ), Set.ordConnected_Ioo, ⟨by linarith, by linarith⟩⟩
    refine lt_of_lt_of_le hc1 (le_trans ?_ (le_iSup _ I))
    refine le_iInf (fun x => ?_)
    have hx := x.2
    have : dist (x : ℝ) y < δ := by
      rw [Real.dist_eq, abs_lt]
      simp only [I, Set.mem_Ioo] at hx
      constructor <;> linarith [hx.1, hx.2]
    exact_mod_cast (hball this).le
  · refine iSup_le (fun I => ?_)
    exact iInf_le_of_le ⟨y, I.2.2⟩ le_rfl
