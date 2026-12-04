import OMAStatements.S_arxiv_2610_12169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12169.main := by
  intro r A B U V f d _ _ _ hUAV hAB
  have hd : Matrix.diagonal (fun _ : Fin (r + 1) => d) = d • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have key : Matrix.diagonal f * ((V⁻¹).val * B * (U⁻¹).val) =
      Matrix.diagonal (fun _ => d) := by
    rw [← hUAV]
    calc U.val * A * V.val * ((V⁻¹).val * B * (U⁻¹).val)
        = U.val * (A * (V.val * (V⁻¹).val) * B) * (U⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = U.val * (A * B) * (U⁻¹).val := by rw [Units.mul_inv, Matrix.mul_one]
      _ = Matrix.diagonal (fun _ => d) := by
          rw [hAB, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
  have h00 := congrFun (congrFun key 0) 0
  rw [Matrix.diagonal_mul] at h00
  simp only [Matrix.diagonal_apply_eq] at h00
  exact ⟨_, h00.symm⟩
