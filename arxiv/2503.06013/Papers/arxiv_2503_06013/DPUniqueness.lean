module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Solutions to an
   autonomous discrete KdV equation via Painlevé-type ordinary difference equations",
   arXiv:2503.06013 (v4), https://arxiv.org/abs/2503.06013v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06013.Equations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness of Discrete Painlevé Transcendents on $\mathbb{Z}^2$

This module formalizes the lattice-wide uniqueness part of Lemma 2.1 from Nobutaka Nakazono's
paper (`arXiv:2503.06013v4`), showing
that any two generic solutions $(F, G, H)$ of the $A_6^{(1)}$- or $A_5^{(1)}$-surface type
$q$-Painlevé systems in the $l$- and $m$-directions that agree at $(0, 0)$ coincide at every site
$(l, m) \in \mathbb{Z}^2$. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `lemma_dPtranscendents_i_unique`: uniqueness on $\mathbb{Z}^2$ of $A_6^{(1)}$-surface type
  discrete Painlevé transcendents determined by $(F_{0,0}, G_{0,0})$.
- `lemma_dPtranscendents_ii_unique`: uniqueness on $\mathbb{Z}^2$ of $A_5^{(1)}$-surface type
  discrete Painlevé transcendents determined by $(F_{0,0}, G_{0,0})$.

## Source correspondence

- `\label{lemma:dPtranscendents}` (i): `lemma_dPtranscendents_i_unique`
- `\label{lemma:dPtranscendents}` (ii): `lemma_dPtranscendents_ii_unique`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06013

section Uniqueness

variable {K : Type*} [Field K]

private theorem a6_step_l_forward {ε α₀ β₀ : K}
    {F₁ G₁ F₂ G₂ : ℤ → ℤ → K}
    (hF₁ : ∀ l m : ℤ, F₁ l m ≠ 0) (hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0)
    (hsys₁ : IsA6SystemL ε α₀ β₀ F₁ G₁) (hsys₂ : IsA6SystemL ε α₀ β₀ F₂ G₂)
    (l m : ℤ) (hFl : F₁ l m = F₂ l m) (hGl : G₁ l m = G₂ l m) :
    F₁ (l + 1) m = F₂ (l + 1) m ∧ G₁ (l + 1) m = G₂ (l + 1) m := by
  have hs1 := (isA6SystemL_iff ε α₀ β₀ F₁ G₁).mp hsys₁ l m
  have hs2 := (isA6SystemL_iff ε α₀ β₀ F₂ G₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hG_next : G₁ (l + 1) m = G₂ (l + 1) m := by
    have hmul : G₁ (l + 1) m * G₁ l m = G₂ (l + 1) m * G₂ l m := by
      rw [hs1.2, hs2.2, hFl]
    rw [hGl] at hmul
    exact mul_right_cancel₀ (hG₂ l m) hmul
  have hF_next : F₁ (l + 1) m = F₂ (l + 1) m := by
    have hmul : F₁ (l + 1) m * F₁ l m = F₂ (l + 1) m * F₂ l m := by
      rw [hs1.1, hs2.1, hG_next]
    rw [hFl] at hmul
    exact mul_right_cancel₀ (hFl ▸ hF₁ l m) hmul
  exact ⟨hF_next, hG_next⟩

private theorem a6_step_l_backward {ε α₀ β₀ : K}
    {F₁ G₁ F₂ G₂ : ℤ → ℤ → K}
    (hF₂ : ∀ l m : ℤ, F₂ l m ≠ 0) (hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0)
    (hsys₁ : IsA6SystemL ε α₀ β₀ F₁ G₁) (hsys₂ : IsA6SystemL ε α₀ β₀ F₂ G₂)
    (l m : ℤ) (hFl1 : F₁ (l + 1) m = F₂ (l + 1) m) (hGl1 : G₁ (l + 1) m = G₂ (l + 1) m) :
    F₁ l m = F₂ l m ∧ G₁ l m = G₂ l m := by
  have hs1 := (isA6SystemL_iff ε α₀ β₀ F₁ G₁).mp hsys₁ l m
  have hs2 := (isA6SystemL_iff ε α₀ β₀ F₂ G₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hF_prev : F₁ l m = F₂ l m := by
    have hmul : F₁ (l + 1) m * F₁ l m = F₂ (l + 1) m * F₂ l m := by
      rw [hs1.1, hs2.1, hGl1]
    rw [hFl1] at hmul
    exact mul_left_cancel₀ (hF₂ (l + 1) m) hmul
  have hG_prev : G₁ l m = G₂ l m := by
    have hmul : G₁ (l + 1) m * G₁ l m = G₂ (l + 1) m * G₂ l m := by
      rw [hs1.2, hs2.2, hF_prev]
    rw [hGl1] at hmul
    exact mul_left_cancel₀ (hG₂ (l + 1) m) hmul
  exact ⟨hF_prev, hG_prev⟩

private theorem a6_step_m_forward {ε α₀ β₀ : K}
    {G₁ H₁ G₂ H₂ : ℤ → ℤ → K}
    (hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0) (hH₂ : ∀ l m : ℤ, H₂ l m ≠ 0)
    (hsys₁ : IsA6SystemM ε α₀ β₀ G₁ H₁) (hsys₂ : IsA6SystemM ε α₀ β₀ G₂ H₂)
    (l m : ℤ) (hGm : G₁ l m = G₂ l m) (hHm : H₁ l m = H₂ l m) :
    G₁ l (m + 1) = G₂ l (m + 1) ∧ H₁ l (m + 1) = H₂ l (m + 1) := by
  have hs1 := (isA6SystemM_iff ε α₀ β₀ G₁ H₁).mp hsys₁ l m
  have hs2 := (isA6SystemM_iff ε α₀ β₀ G₂ H₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hH_next : H₁ l (m + 1) = H₂ l (m + 1) := by
    have hmul : H₁ l (m + 1) * H₁ l m = H₂ l (m + 1) * H₂ l m := by
      rw [hs1.2, hs2.2, hGm]
    rw [hHm] at hmul
    exact mul_right_cancel₀ (hH₂ l m) hmul
  have hG_next : G₁ l (m + 1) = G₂ l (m + 1) := by
    have hmul : G₁ l (m + 1) * G₁ l m = G₂ l (m + 1) * G₂ l m := by
      rw [hs1.1, hs2.1, hH_next]
    rw [hGm] at hmul
    exact mul_right_cancel₀ (hG₂ l m) hmul
  exact ⟨hG_next, hH_next⟩

private theorem a6_step_m_backward {ε α₀ β₀ : K}
    {G₁ H₁ G₂ H₂ : ℤ → ℤ → K}
    (hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0) (hH₂ : ∀ l m : ℤ, H₂ l m ≠ 0)
    (hsys₁ : IsA6SystemM ε α₀ β₀ G₁ H₁) (hsys₂ : IsA6SystemM ε α₀ β₀ G₂ H₂)
    (l m : ℤ) (hGm1 : G₁ l (m + 1) = G₂ l (m + 1)) (hHm1 : H₁ l (m + 1) = H₂ l (m + 1)) :
    G₁ l m = G₂ l m ∧ H₁ l m = H₂ l m := by
  have hs1 := (isA6SystemM_iff ε α₀ β₀ G₁ H₁).mp hsys₁ l m
  have hs2 := (isA6SystemM_iff ε α₀ β₀ G₂ H₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hG_prev : G₁ l m = G₂ l m := by
    have hmul : G₁ l (m + 1) * G₁ l m = G₂ l (m + 1) * G₂ l m := by
      rw [hs1.1, hs2.1, hHm1]
    rw [hGm1] at hmul
    exact mul_left_cancel₀ (hG₂ l (m + 1)) hmul
  have hH_prev : H₁ l m = H₂ l m := by
    have hmul : H₁ l (m + 1) * H₁ l m = H₂ l (m + 1) * H₂ l m := by
      rw [hs1.2, hs2.2, hG_prev]
    rw [hHm1] at hmul
    exact mul_left_cancel₀ (hH₂ l (m + 1)) hmul
  exact ⟨hG_prev, hH_prev⟩

/-- **Lemma 2.1 (i) (uniqueness)**: Two nowhere-vanishing solutions $(F_1, G_1, H_1)$ and
$(F_2, G_2, H_2)$ of `IsA6TranscendentSystem ε α₀ β₀` that agree at $(0, 0)$ coincide at every
lattice site $(l, m) \in \mathbb{Z}^2$. -/
theorem lemma_dPtranscendents_i_unique {ε α₀ β₀ : K}
    {F₁ G₁ H₁ F₂ G₂ H₂ : ℤ → ℤ → K}
    (hF₁ : ∀ l m : ℤ, F₁ l m ≠ 0) (hG₁ : ∀ l m : ℤ, G₁ l m ≠ 0)
    (hF₂ : ∀ l m : ℤ, F₂ l m ≠ 0) (hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0)
    (hsys₁ : IsA6TranscendentSystem ε α₀ β₀ F₁ G₁ H₁)
    (hsys₂ : IsA6TranscendentSystem ε α₀ β₀ F₂ G₂ H₂)
    (hF0 : F₁ 0 0 = F₂ 0 0) (hG0 : G₁ 0 0 = G₂ 0 0) :
    ∀ l m : ℤ, F₁ l m = F₂ l m ∧ G₁ l m = G₂ l m ∧ H₁ l m = H₂ l m := by
  have hH₂ : ∀ l m : ℤ, H₂ l m ≠ 0 := fun l m ↦ by
    rw [hsys₂.relH l m]
    exact div_ne_zero one_ne_zero (mul_ne_zero (hF₂ l m) (hG₂ l m))
  have hline0 : ∀ l : ℤ, F₁ l 0 = F₂ l 0 ∧ G₁ l 0 = G₂ l 0 := by
    intro l
    induction l using Int.induction_on with
    | zero => exact ⟨hF0, hG0⟩
    | succ k ih =>
      exact a6_step_l_forward hF₁ hG₂ hsys₁.sysL hsys₂.sysL k 0 ih.1 ih.2
    | pred k ih =>
      have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := sub_add_cancel (-(k : ℤ)) 1
      apply a6_step_l_backward hF₂ hG₂ hsys₁.sysL hsys₂.sysL (-(k : ℤ) - 1) 0
      · rw [hk]
        exact ih.1
      · rw [hk]
        exact ih.2
  have hH_line0 : ∀ l : ℤ, H₁ l 0 = H₂ l 0 := by
    intro l
    rw [hsys₁.relH l 0, hsys₂.relH l 0, (hline0 l).1, (hline0 l).2]
  intro l m
  have hcol : G₁ l m = G₂ l m ∧ H₁ l m = H₂ l m := by
    induction m using Int.induction_on with
    | zero => exact ⟨(hline0 l).2, hH_line0 l⟩
    | succ k ih =>
      exact a6_step_m_forward hG₂ hH₂ hsys₁.sysM hsys₂.sysM l k ih.1 ih.2
    | pred k ih =>
      have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := sub_add_cancel (-(k : ℤ)) 1
      apply a6_step_m_backward hG₂ hH₂ hsys₁.sysM hsys₂.sysM l (-(k : ℤ) - 1)
      · rw [hk]
        exact ih.1
      · rw [hk]
        exact ih.2
  have hFlm : F₁ l m = F₂ l m := by
    have hF1_eq : F₁ l m = 1 / (G₁ l m * H₁ l m) := by
      rw [hsys₁.relH l m]
      field_simp [hF₁ l m, hG₁ l m]
    have hF2_eq : F₂ l m = 1 / (G₂ l m * H₂ l m) := by
      rw [hsys₂.relH l m]
      field_simp [hF₂ l m, hG₂ l m]
    rw [hF1_eq, hF2_eq, hcol.1, hcol.2]
  exact ⟨hFlm, hcol.1, hcol.2⟩

private theorem a5_l_backward_formula {ε β₀ γ : K} (hε : ε ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ : γ ≠ 0)
    {F G H : ℤ → ℤ → K}
    (hF : ∀ l m : ℤ, F l m ≠ 0) (hG : ∀ l m : ℤ, G l m ≠ 0) (hH : ∀ l m : ℤ, H l m ≠ 0)
    (hcycF : ∀ l m : ℤ, 1 + F l m + F l m * G l m ≠ 0)
    (hcycG : ∀ l m : ℤ, 1 + G l m + G l m * H l m ≠ 0)
    (hcycH : ∀ l m : ℤ, 1 + H l m + H l m * F l m ≠ 0)
    (hsys : IsA5SystemL ε β₀ γ F G H) (l m : ℤ) :
    let bm : K := ε ^ m * β₀
    let F' : K := bm ^ 2 / F (l + 1) m
    let G' : K := 1 / (γ ^ 2 * G (l + 1) m)
    let H' : K := (ε * γ / bm) ^ 2 / H (l + 1) m
    F l m = (1 + F' + F' * G') / (G' * (1 + H' + H' * F')) ∧
      G l m = (1 + G' + G' * H') / (H' * (1 + F' + F' * G')) ∧
      H l m = (1 + H' + H' * F') / (F' * (1 + G' + G' * H')) := by
  intro bm F' G' H'
  have hbm : bm ≠ 0 := mul_ne_zero (zpow_ne_zero m hε) hβ₀
  have hs := (isA5SystemL_iff ε β₀ γ F G H).mp hsys l m
  dsimp only at hs
  set f : K := F l m
  set g : K := G l m
  set h : K := H l m
  set cf : K := 1 + f + f * g
  set cg : K := 1 + g + g * h
  set ch : K := 1 + h + h * f
  have hf : f ≠ 0 := hF l m
  have hg : g ≠ 0 := hG l m
  have hh : h ≠ 0 := hH l m
  have hcf : cf ≠ 0 := hcycF l m
  have hcg : cg ≠ 0 := hcycG l m
  have hch : ch ≠ 0 := hcycH l m
  have hs1 : F (l + 1) m / g = (bm ^ 2 * ch) / cf := hs.1
  have hs2 : G (l + 1) m / h = cf / (γ ^ 2 * cg) := hs.2.1
  have hs3 : H (l + 1) m / f = (ε ^ 2 * γ ^ 2 * cg) / (bm ^ 2 * ch) := hs.2.2
  have hF1 : F (l + 1) m = (g * bm ^ 2 * ch) / cf := by
    calc
      F (l + 1) m = (F (l + 1) m / g) * g := by field_simp [hg]
      _ = ((bm ^ 2 * ch) / cf) * g := by rw [hs1]
      _ = (g * bm ^ 2 * ch) / cf := by ring
  have hG1 : G (l + 1) m = (h * cf) / (γ ^ 2 * cg) := by
    calc
      G (l + 1) m = (G (l + 1) m / h) * h := by field_simp [hh]
      _ = (cf / (γ ^ 2 * cg)) * h := by rw [hs2]
      _ = (h * cf) / (γ ^ 2 * cg) := by ring
  have hH1 : H (l + 1) m = (f * ε ^ 2 * γ ^ 2 * cg) / (bm ^ 2 * ch) := by
    calc
      H (l + 1) m = (H (l + 1) m / f) * f := by field_simp [hf]
      _ = ((ε ^ 2 * γ ^ 2 * cg) / (bm ^ 2 * ch)) * f := by rw [hs3]
      _ = (f * ε ^ 2 * γ ^ 2 * cg) / (bm ^ 2 * ch) := by ring
  have hF'_eq : F' = cf / (g * ch) := by
    dsimp [F']
    rw [hF1]
    field_simp [hbm, hg, hch, hcf]
  have hG'_eq : G' = cg / (h * cf) := by
    dsimp [G']
    rw [hG1]
    field_simp [hγ, hh, hcf, hcg]
  have hH'_eq : H' = ch / (f * cg) := by
    dsimp [H']
    rw [hH1]
    field_simp [hε, hγ, hbm, hf, hcg, hch]
  have hcycF' : 1 + F' + F' * G' = cg / (g * h) := by
    rw [hF'_eq, hG'_eq]
    have hnum : g * h * ch + h * cf + cg = cg * ch := by
      dsimp [cf, cg, ch]
      ring
    calc
      1 + cf / (g * ch) + cf / (g * ch) * (cg / (h * cf))
          = (g * h * ch + h * cf + cg) / (g * h * ch) := by field_simp [hg, hh, hch, hcf]
      _ = (cg * ch) / (g * h * ch) := by rw [hnum]
      _ = cg / (g * h) := by field_simp [hg, hh, hch]
  have hcycG' : 1 + G' + G' * H' = ch / (h * f) := by
    rw [hG'_eq, hH'_eq]
    have hnum : h * f * cf + f * cg + ch = ch * cf := by
      dsimp [cf, cg, ch]
      ring
    calc
      1 + cg / (h * cf) + cg / (h * cf) * (ch / (f * cg))
          = (h * f * cf + f * cg + ch) / (h * f * cf) := by field_simp [hh, hf, hcf, hcg]
      _ = (ch * cf) / (h * f * cf) := by rw [hnum]
      _ = ch / (h * f) := by field_simp [hh, hf, hcf]
  have hcycH' : 1 + H' + H' * F' = cf / (f * g) := by
    rw [hH'_eq, hF'_eq]
    have hnum : f * g * cg + g * ch + cf = cf * cg := by
      dsimp [cf, cg, ch]
      ring
    calc
      1 + ch / (f * cg) + ch / (f * cg) * (cf / (g * ch))
          = (f * g * cg + g * ch + cf) / (f * g * cg) := by field_simp [hf, hg, hcg, hch]
      _ = (cf * cg) / (f * g * cg) := by rw [hnum]
      _ = cf / (f * g) := by field_simp [hf, hg, hcg]
  rw [hcycF', hcycG', hcycH', hF'_eq, hG'_eq, hH'_eq]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hf, hg, hh, hcf, hcg, hch]
  · field_simp [hf, hg, hh, hcf, hcg, hch]
  · field_simp [hf, hg, hh, hcf, hcg, hch]

private theorem a5_step_l_forward {ε β₀ γ : K}
    {F₁ G₁ H₁ F₂ G₂ H₂ : ℤ → ℤ → K}
    (hG₁ : ∀ l m : ℤ, G₁ l m ≠ 0) (hH₁ : ∀ l m : ℤ, H₁ l m ≠ 0) (hF₁ : ∀ l m : ℤ, F₁ l m ≠ 0)
    (hsys₁ : IsA5SystemL ε β₀ γ F₁ G₁ H₁) (hsys₂ : IsA5SystemL ε β₀ γ F₂ G₂ H₂)
    (l m : ℤ) (hFl : F₁ l m = F₂ l m) (hGl : G₁ l m = G₂ l m) (hHl : H₁ l m = H₂ l m) :
    F₁ (l + 1) m = F₂ (l + 1) m ∧ G₁ (l + 1) m = G₂ (l + 1) m ∧ H₁ (l + 1) m = H₂ (l + 1) m := by
  have hs1 := (isA5SystemL_iff ε β₀ γ F₁ G₁ H₁).mp hsys₁ l m
  have hs2 := (isA5SystemL_iff ε β₀ γ F₂ G₂ H₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hF_next : F₁ (l + 1) m = F₂ (l + 1) m := by
    have hdiv : F₁ (l + 1) m / G₁ l m = F₂ (l + 1) m / G₂ l m := by
      rw [hs1.1, hs2.1, hFl, hGl, hHl]
    rw [hGl] at hdiv
    exact (div_left_inj₀ (hGl ▸ hG₁ l m)).mp hdiv
  have hG_next : G₁ (l + 1) m = G₂ (l + 1) m := by
    have hdiv : G₁ (l + 1) m / H₁ l m = G₂ (l + 1) m / H₂ l m := by
      rw [hs1.2.1, hs2.2.1, hFl, hGl, hHl]
    rw [hHl] at hdiv
    exact (div_left_inj₀ (hHl ▸ hH₁ l m)).mp hdiv
  have hH_next : H₁ (l + 1) m = H₂ (l + 1) m := by
    have hdiv : H₁ (l + 1) m / F₁ l m = H₂ (l + 1) m / F₂ l m := by
      rw [hs1.2.2, hs2.2.2, hFl, hGl, hHl]
    rw [hFl] at hdiv
    exact (div_left_inj₀ (hFl ▸ hF₁ l m)).mp hdiv
  exact ⟨hF_next, hG_next, hH_next⟩

private theorem a5_step_m_forward {ε α₀ β₀ γ : K}
    {F₁ H₁ F₂ H₂ : ℤ → ℤ → K}
    (hF₁ : ∀ l m : ℤ, F₁ l m ≠ 0) (hH₁ : ∀ l m : ℤ, H₁ l m ≠ 0)
    (hsys₁ : IsA5SystemM ε α₀ β₀ γ F₁ H₁) (hsys₂ : IsA5SystemM ε α₀ β₀ γ F₂ H₂)
    (l m : ℤ) (hFm : F₁ l m = F₂ l m) (hHm : H₁ l m = H₂ l m) :
    F₁ l (m + 1) = F₂ l (m + 1) ∧ H₁ l (m + 1) = H₂ l (m + 1) := by
  have hs1 := (isA5SystemM_iff ε α₀ β₀ γ F₁ H₁).mp hsys₁ l m
  have hs2 := (isA5SystemM_iff ε α₀ β₀ γ F₂ H₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hH_next : H₁ l (m + 1) = H₂ l (m + 1) := by
    have hmul : H₁ l (m + 1) * H₁ l m = H₂ l (m + 1) * H₂ l m := by
      rw [hs1.2, hs2.2, hFm]
    rw [hHm] at hmul
    exact mul_right_cancel₀ (hHm ▸ hH₁ l m) hmul
  have hF_next : F₁ l (m + 1) = F₂ l (m + 1) := by
    have hmul : F₁ l (m + 1) * F₁ l m = F₂ l (m + 1) * F₂ l m := by
      rw [hs1.1, hs2.1, hH_next]
    rw [hFm] at hmul
    exact mul_right_cancel₀ (hFm ▸ hF₁ l m) hmul
  exact ⟨hF_next, hH_next⟩

private theorem a5_step_m_backward {ε α₀ β₀ γ : K}
    {F₁ H₁ F₂ H₂ : ℤ → ℤ → K}
    (hF₁ : ∀ l m : ℤ, F₁ l m ≠ 0) (hH₁ : ∀ l m : ℤ, H₁ l m ≠ 0)
    (hsys₁ : IsA5SystemM ε α₀ β₀ γ F₁ H₁) (hsys₂ : IsA5SystemM ε α₀ β₀ γ F₂ H₂)
    (l m : ℤ) (hFm1 : F₁ l (m + 1) = F₂ l (m + 1)) (hHm1 : H₁ l (m + 1) = H₂ l (m + 1)) :
    F₁ l m = F₂ l m ∧ H₁ l m = H₂ l m := by
  have hs1 := (isA5SystemM_iff ε α₀ β₀ γ F₁ H₁).mp hsys₁ l m
  have hs2 := (isA5SystemM_iff ε α₀ β₀ γ F₂ H₂).mp hsys₂ l m
  dsimp only at hs1 hs2
  have hF_prev : F₁ l m = F₂ l m := by
    have hmul : F₁ l (m + 1) * F₁ l m = F₂ l (m + 1) * F₂ l m := by
      rw [hs1.1, hs2.1, hHm1]
    rw [hFm1] at hmul
    exact mul_left_cancel₀ (hFm1 ▸ hF₁ l (m + 1)) hmul
  have hH_prev : H₁ l m = H₂ l m := by
    have hmul : H₁ l (m + 1) * H₁ l m = H₂ l (m + 1) * H₂ l m := by
      rw [hs1.2, hs2.2, hF_prev]
    rw [hHm1] at hmul
    exact mul_left_cancel₀ (hHm1 ▸ hH₁ l (m + 1)) hmul
  exact ⟨hF_prev, hH_prev⟩

/-- **Lemma 2.1 (ii) (uniqueness)**: Two nowhere-vanishing solutions $(F_1, G_1, H_1)$ and
$(F_2, G_2, H_2)$ of `IsA5TranscendentSystem ε α₀ β₀ γ` that agree at $(0, 0)$ coincide at
every lattice site $(l, m) \in \mathbb{Z}^2$. -/
theorem lemma_dPtranscendents_ii_unique {ε α₀ β₀ γ : K}
    (hε : ε ≠ 0) (hβ₀ : β₀ ≠ 0) (hγ : γ ≠ 0)
    {F₁ G₁ H₁ F₂ G₂ H₂ : ℤ → ℤ → K}
    (hF₁ : ∀ l m : ℤ, F₁ l m ≠ 0) (hG₁ : ∀ l m : ℤ, G₁ l m ≠ 0) (hH₁ : ∀ l m : ℤ, H₁ l m ≠ 0)
    (hcycF₁ : ∀ l m : ℤ, 1 + F₁ l m + F₁ l m * G₁ l m ≠ 0)
    (hcycG₁ : ∀ l m : ℤ, 1 + G₁ l m + G₁ l m * H₁ l m ≠ 0)
    (hcycH₁ : ∀ l m : ℤ, 1 + H₁ l m + H₁ l m * F₁ l m ≠ 0)
    (hF₂ : ∀ l m : ℤ, F₂ l m ≠ 0) (hG₂ : ∀ l m : ℤ, G₂ l m ≠ 0) (hH₂ : ∀ l m : ℤ, H₂ l m ≠ 0)
    (hcycF₂ : ∀ l m : ℤ, 1 + F₂ l m + F₂ l m * G₂ l m ≠ 0)
    (hcycG₂ : ∀ l m : ℤ, 1 + G₂ l m + G₂ l m * H₂ l m ≠ 0)
    (hcycH₂ : ∀ l m : ℤ, 1 + H₂ l m + H₂ l m * F₂ l m ≠ 0)
    (hsys₁ : IsA5TranscendentSystem ε α₀ β₀ γ F₁ G₁ H₁)
    (hsys₂ : IsA5TranscendentSystem ε α₀ β₀ γ F₂ G₂ H₂)
    (hF0 : F₁ 0 0 = F₂ 0 0) (hG0 : G₁ 0 0 = G₂ 0 0) :
    ∀ l m : ℤ, F₁ l m = F₂ l m ∧ G₁ l m = G₂ l m ∧ H₁ l m = H₂ l m := by
  have hH0 : H₁ 0 0 = H₂ 0 0 := by
    rw [hsys₁.relH 0 0, hsys₂.relH 0 0, hF0, hG0]
  have hline0 : ∀ l : ℤ, F₁ l 0 = F₂ l 0 ∧ G₁ l 0 = G₂ l 0 ∧ H₁ l 0 = H₂ l 0 := by
    intro l
    induction l using Int.induction_on with
    | zero => exact ⟨hF0, hG0, hH0⟩
    | succ k ih =>
      exact a5_step_l_forward hG₁ hH₁ hF₁ hsys₁.sysL hsys₂.sysL k 0 ih.1 ih.2.1 ih.2.2
    | pred k ih =>
      have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := sub_add_cancel (-(k : ℤ)) 1
      have hb1 := a5_l_backward_formula hε hβ₀ hγ hF₁ hG₁ hH₁
        hcycF₁ hcycG₁ hcycH₁ hsys₁.sysL (-(k : ℤ) - 1) 0
      have hb2 := a5_l_backward_formula hε hβ₀ hγ hF₂ hG₂ hH₂
        hcycF₂ hcycG₂ hcycH₂ hsys₂.sysL (-(k : ℤ) - 1) 0
      dsimp only at hb1 hb2
      rw [hk] at hb1 hb2
      rw [hb1.1, hb1.2.1, hb1.2.2, hb2.1, hb2.2.1, hb2.2.2, ih.1, ih.2.1, ih.2.2]
      exact ⟨rfl, rfl, rfl⟩
  intro l m
  have hcol : F₁ l m = F₂ l m ∧ H₁ l m = H₂ l m := by
    induction m using Int.induction_on with
    | zero => exact ⟨(hline0 l).1, (hline0 l).2.2⟩
    | succ k ih =>
      exact a5_step_m_forward hF₁ hH₁ hsys₁.sysM hsys₂.sysM l k ih.1 ih.2
    | pred k ih =>
      have hk : -(k : ℤ) - 1 + 1 = -(k : ℤ) := sub_add_cancel (-(k : ℤ)) 1
      apply a5_step_m_backward hF₁ hH₁ hsys₁.sysM hsys₂.sysM l (-(k : ℤ) - 1)
      · rw [hk]
        exact ih.1
      · rw [hk]
        exact ih.2
  have hα₀ : α₀ ≠ 0 := fun hz ↦ hH₁ 0 0 (by rw [hsys₁.relH 0 0, hz]; simp)
  have hGlm : G₁ l m = G₂ l m := by
    have hG1_eq : G₁ l m = (ε ^ l * α₀) ^ 2 / (F₁ l m * H₁ l m) := by
      rw [hsys₁.relH l m]
      field_simp [hε, hα₀, hF₁ l m, hG₁ l m]
    have hG2_eq : G₂ l m = (ε ^ l * α₀) ^ 2 / (F₂ l m * H₂ l m) := by
      rw [hsys₂.relH l m]
      field_simp [hε, hα₀, hF₂ l m, hG₂ l m]
    rw [hG1_eq, hG2_eq, hcol.1, hcol.2]
  exact ⟨hcol.1, hGlm, hcol.2⟩

end Uniqueness

end Papers.arxiv_2503_06013
