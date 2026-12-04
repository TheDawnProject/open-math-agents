import OMAStatements.S_arxiv_2606_26802
import Mathlib

open Finset

namespace OMA.P2606

variable {r d : ℕ}

lemma ne_filter (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) (a : Fin r) :
    (univ.filter (fun i => u i = a)).Nonempty := by
  obtain ⟨i, hi⟩ := hu a
  exact ⟨i, by simp [hi]⟩

/-- First occurrence of the value `a`. -/
noncomputable def fo (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) (a : Fin r) :
    Fin (r + d) :=
  (univ.filter (fun i => u i = a)).min' (ne_filter u hu a)

lemma fo_spec (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) (a : Fin r) :
    u (fo u hu a) = a := by
  have h := Finset.min'_mem (univ.filter (fun i => u i = a)) (ne_filter u hu a)
  simp only [mem_filter, mem_univ, true_and] at h
  exact h

lemma fo_le (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) (a : Fin r) (i : Fin (r + d))
    (hi : u i = a) : fo u hu a ≤ i :=
  Finset.min'_le _ _ (by simp [hi])

lemma fo_inj (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) :
    Function.Injective (fo u hu) := fun a b h => by
  rw [← fo_spec u hu a, h, fo_spec u hu b]

lemma card_S (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) :
    (univ.image (fo u hu)).card = r := by
  rw [card_image_of_injective _ (fo_inj u hu)]
  simp

lemma fo_e (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) (c : Fin r) :
    fo u hu (u ((univ.image (fo u hu)).orderEmbOfFin (card_S u hu) c)) =
      (univ.image (fo u hu)).orderEmbOfFin (card_S u hu) c := by
  obtain ⟨a, _, ha⟩ := mem_image.mp (orderEmbOfFin_mem _ (card_S u hu) c)
  rw [← ha, fo_spec u hu a]

lemma g_inj (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) :
    Function.Injective (fun c => u ((univ.image (fo u hu)).orderEmbOfFin (card_S u hu) c)) := by
  intro c c' h
  have h2 := congrArg (fo u hu) h
  simp only at h2
  rw [fo_e, fo_e] at h2
  exact ((univ.image (fo u hu)).orderEmbOfFin (card_S u hu)).injective h2

end OMA.P2606

open OMA.P2606 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hu hnd
  set e := (univ.image (fo u hu)).orderEmbOfFin (card_S u hu) with he
  set g : Fin r → Fin r := fun c => u (e c) with hg
  have hgb : Function.Bijective g := Finite.injective_iff_bijective.mp (g_inj u hu)
  set σ : Equiv.Perm (Fin r) := (Equiv.ofBijective g hgb).symm with hσ
  have hσg : ∀ c, σ (g c) = c := fun c => Equiv.ofBijective_symm_apply_apply g hgb c
  have hgσ : ∀ a, g (σ a) = a := fun a => Equiv.ofBijective_apply_symm_apply g hgb a
  refine ⟨σ, ⟨⟨e, e.strictMono, fun c => hσg c, fun c i hi => ?_⟩, ?_⟩, ?_⟩
  · have hui : u i = g c := by
      have := congrArg g hi
      simp only [Function.comp_apply] at this
      rw [hgσ] at this
      exact this
    have h1 : e c = fo u hu (u i) := by rw [hui]; exact (fo_e u hu c).symm
    rw [h1]
    exact fo_le u hu _ i rfl
  · intro i j hij heq
    exact hnd i j hij (σ.injective heq)
  · rintro σ' ⟨⟨first, hmono, hfirst, hmin⟩, _⟩
    have hmem : ∀ c, first c ∈ univ.image (fo u hu) := by
      intro c
      refine mem_image.mpr ⟨u (first c), mem_univ _, ?_⟩
      apply le_antisymm (fo_le u hu _ _ rfl)
      apply hmin c
      simp only [Function.comp_apply]
      rw [fo_spec u hu]
      exact hfirst c
    have hfe : first = e := orderEmbOfFin_unique (card_S u hu) hmem hmono
    ext a
    have h1 : σ' (g (σ a)) = σ a := by
      have := hfirst (σ a)
      rw [hfe] at this
      exact this
    rw [hgσ] at h1
    rw [h1]
