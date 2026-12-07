module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_09302.DeductionBase
public import «Papers».arxiv_2505_09302.Semantics
import «Papers».arxiv_2505_09302.RoughBridge

/-!
# Soundness of $\mathbf{ID}_3$ Relative to Two-Node Kripke Models and Rough Sets (Section 5)

This module proves unconditional soundness of the first-order Gentzen calculus $\mathbf{ID}_3$
with respect to both constant-domain two-node Kripke models (`kripke_soundness`) and Pawlak
rough-set semantics (`rough_soundness`, combining `kripke_soundness` with Theorem 2 `thm_BT`).

## Main declarations

- `Papers.arxiv_2505_09302.kripke_soundness`: $\Gamma \vdash_{\mathbf{ID}_3} \alpha \implies
  \Gamma \Vdash \alpha$.
- `Papers.arxiv_2505_09302.rough_soundness`: $\Gamma \vdash_{\mathbf{ID}_3} \alpha \implies
  \Gamma \vDash \alpha$.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v w

private lemma notMem_freeVars_of_notMem_foldr {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] (Δ : List (Formula Rel Var)) {y : Var}
    (hy : y ∉ Δ.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅) {φ : Formula Rel Var}
    (hφ : φ ∈ Δ) : y ∉ φ.freeVars := by
  induction Δ with
  | nil => simp at hφ
  | cons ψ Δ'' ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hy
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact fun hm ↦ hy (Or.inl hm)
    · exact ih (fun hm ↦ hy (Or.inr hm)) hφ'

private theorem finDerives_sound {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] [Infinite Var]
    {Δ : List (Formula Rel Var)} {α : Formula Rel Var} (h : FinDerives Δ α)
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode)
    (hΔ : ∀ φ ∈ Δ, M.forces k φ) : M.forces k α := by
  induction h generalizing M k with
  | hyp hm => exact hΔ _ hm
  | andIntro _ _ ih₁ ih₂ => exact ⟨ih₁ M k hΔ, ih₂ M k hΔ⟩
  | andElimLeft _ ih => exact (ih M k hΔ).1
  | andElimRight _ ih => exact (ih M k hΔ).2
  | orIntroLeft _ ih => exact Or.inl (ih M k hΔ)
  | orIntroRight _ ih => exact Or.inr (ih M k hΔ)
  | orElim _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ M k hΔ with hα | hβ
    · refine ih₂ M k fun φ hφ ↦ ?_
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hα
      · exact hΔ φ hφ'
    · refine ih₃ M k fun φ hφ ↦ ?_
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hβ
      · exact hΔ φ hφ'
  | negIntro _ ih =>
    intro k' hkk' hα
    refine ih M k' fun φ hφ ↦ ?_
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact hα
    · exact TwoNodeKripkeModel.forces_mono hkk' (hΔ φ hφ')
  | negElim _ _ ih₁ ih₂ =>
    exact ih₂ M k hΔ k le_rfl (ih₁ M k hΔ)
  | easq _ ih =>
    exact False.elim (ih M k hΔ)
  | @dualNegIntro Δ' α' =>
    by_cases hα : M.forces k α'
    · exact Or.inl hα
    · exact Or.inr ⟨k, le_rfl, hα⟩
  | dualNegElim _ _ ih ih₀ =>
    rcases ih M k hΔ with ⟨k', hk'k, hk'α⟩
    rcases ih₀ M k' (fun _ h ↦ absurd h (List.not_mem_nil)) with hα | hβ
    · exact absurd hα hk'α
    · exact TwoNodeKripkeModel.forces_mono hk'k hβ
  | @stone Δ' α' =>
    by_cases hh : M.forces .half α'
    · right
      intro k' _ hneg
      exact hneg .half (TwoNode.le_half k') hh
    · left
      intro k' _ hk'
      exact hh (TwoNodeKripkeModel.forces_mono (TwoNode.le_half k') hk')
  | @coStone Δ' α' _ _ ih₁ ih₂ =>
    rcases ih₁ M k hΔ with ⟨k₁, _, hk₁⟩
    rcases ih₂ M k hΔ with ⟨k₂, _, hk₂⟩
    have h1 : M.forces .one α' := by
      by_contra h1
      exact hk₂ ⟨.one, TwoNode.one_le k₂, h1⟩
    exact hk₁ (TwoNodeKripkeModel.forces_mono (TwoNode.one_le k₁) h1)
  | @reg Δ' α' β' _ _ ih₁ ih₂ =>
    have hα := ih₁ M k hΔ
    rcases ih₂ M k hΔ with ⟨k', hk'k, hk'α⟩
    cases k
    · have hk1 : k' = .one := le_antisymm hk'k (TwoNode.one_le k')
      exact absurd (hk1 ▸ hα) hk'α
    · by_cases hβ : M.forces .half β'
      · exact Or.inl hβ
      · right
        intro k'' hk'' hβ''
        have hk''h : k'' = .half := le_antisymm (TwoNode.le_half k'') hk''
        exact hβ (hk''h ▸ hβ'')
  | @allIntro Δ' x α' S _ ih =>
    intro k' hkk' u
    let S_all : Finset Var := S ∪ α'.freeVars ∪ Δ'.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅
    let y := freshVar S_all
    have hy : y ∉ S_all := freshVar_notMem S_all
    have hyS : y ∉ S := fun hm ↦ hy (by simp [S_all, hm])
    have hyα : y ∉ α'.freeVars := fun hm ↦ hy (by simp [S_all, hm])
    have hyΔ : ∀ φ ∈ Δ', y ∉ φ.freeVars := fun φ hφ ↦
      notMem_freeVars_of_notMem_foldr Δ' (fun hm ↦ by
        simp only [S_all, Finset.mem_union] at hy
        exact hy (Or.inr hm)) hφ
    have hΔ' : ∀ φ ∈ Δ', (M.update y u).forces k' φ := by
      intro φ hφ
      refine (TwoNodeKripkeModel.forces_congr_assign M.toTwoNodeKripkeStructure
        (fun v hv ↦ ?_) k').mpr (TwoNodeKripkeModel.forces_mono hkk' (hΔ φ hφ))
      have hvy : v ≠ y := fun h ↦ hyΔ φ hφ (h ▸ hv)
      simp [hvy]
    have hsub := ih y hyS (M.update y u) k' hΔ'
    rw [← TwoNodeKripkeModel.forces_subst] at hsub
    refine (TwoNodeKripkeModel.forces_congr_assign M.toTwoNodeKripkeStructure
      (fun v hv ↦ ?_) k').mp hsub
    by_cases hvx : v = x
    · subst hvx; simp [TwoNodeKripkeModel.update]
    · have hvy : v ≠ y := fun h ↦ hyα (h ▸ hv)
      simp [TwoNodeKripkeModel.update, hvx, hvy]
  | allElim _ ih =>
    exact (TwoNodeKripkeModel.forces_subst M _ _ k _).mp (ih M k hΔ k le_rfl (M.assign _))
  | exIntro _ ih =>
    exact ⟨M.assign _, (TwoNodeKripkeModel.forces_subst M _ _ k _).mpr (ih M k hΔ)⟩
  | @exElim Δ' x α' γ' S _ _ ih₁ ih₂ =>
    rcases ih₁ M k hΔ with ⟨u, hu⟩
    let S_all : Finset Var :=
      S ∪ α'.freeVars ∪ γ'.freeVars ∪ Δ'.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅
    let y := freshVar S_all
    have hy : y ∉ S_all := freshVar_notMem S_all
    have hyS : y ∉ S := fun hm ↦ hy (by simp [S_all, hm])
    have hyα : y ∉ α'.freeVars := fun hm ↦ hy (by simp [S_all, hm])
    have hyγ : y ∉ γ'.freeVars := fun hm ↦ hy (by simp [S_all, hm])
    have hyΔ : ∀ φ ∈ Δ', y ∉ φ.freeVars := fun φ hφ ↦
      notMem_freeVars_of_notMem_foldr Δ' (fun hm ↦ by
        simp only [S_all, Finset.mem_union] at hy
        exact hy (Or.inr hm)) hφ
    have hαy : (M.update y u).forces k (α'.subst x y) := by
      rw [← TwoNodeKripkeModel.forces_subst]
      refine (TwoNodeKripkeModel.forces_congr_assign M.toTwoNodeKripkeStructure
        (fun v hv ↦ ?_) k).mpr hu
      by_cases hvx : v = x
      · subst hvx; simp [TwoNodeKripkeModel.update]
      · have hvy : v ≠ y := fun h ↦ hyα (h ▸ hv)
        simp [TwoNodeKripkeModel.update, hvx, hvy]
    have hγy : (M.update y u).forces k γ' := by
      refine ih₂ y hyS (M.update y u) k fun φ hφ ↦ ?_
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact hαy
      · refine (TwoNodeKripkeModel.forces_congr_assign M.toTwoNodeKripkeStructure
          (fun v hv ↦ ?_) k).mpr (hΔ φ hφ')
        have hvy : v ≠ y := fun h ↦ hyΔ φ hφ' (h ▸ hv)
        simp [hvy]
    refine (TwoNodeKripkeModel.forces_congr_assign M.toTwoNodeKripkeStructure
      (fun v hv ↦ ?_) k).mp hγy
    have hvy : v ≠ y := fun h ↦ hyγ (h ▸ hv)
    simp [hvy]

/-- Soundness of $\mathbf{ID}_3$ relative to constant-domain two-node Kripke models
(Section 5, lines 830 & 1000): `Γ ⊢_{ID_3} α → Γ ⊩ α`. -/
theorem kripke_soundness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] [Infinite Var]
    {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ α) : KripkeConsequence Γ α := by
  rcases h with ⟨Δ, hΔ, hd⟩
  intro M k hΓ
  exact finDerives_sound hd M k fun φ hφ ↦ hΓ φ (hΔ φ hφ)

/-- Soundness of $\mathbf{ID}_3$ relative to rough-set semantics
(Section 5, Corollary, line 995): `Γ ⊢_{ID_3} α → Γ ⊨ α`. -/
theorem rough_soundness {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] [Infinite Var]
    {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ α) : RoughConsequence Γ α :=
  (thm_BT Γ α).mp (kripke_soundness h)

end Papers.arxiv_2505_09302
