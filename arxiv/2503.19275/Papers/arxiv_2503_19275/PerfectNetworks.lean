module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.PerfectCollarOps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trivalent Perfect Join Collar and `Lemma 2.7`

This module completes `HasPerfectCollarNetwork.colJoin` and proves `Lemma 2.7`
(`main.tex`, lines 191–195) of David Whiting,
*Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`), for all cylindrical networks without isolated boundary vertices.
-/

public section

namespace Papers.arxiv_2503_19275

section PerfectCollarJoin

/-- Edge embedding of inherited edges `N.E` in `colJoinNet`. -/
noncomputable abbrev colJoinEmbedEFInl {n : ℕ} (N : CylindricalNetwork)
    (snks : Fin (n + 2) ↪ N.V) (i : Fin (n + 1)) (θ : ℝ)
    (hsnk : ∀ j : Fin (n + 2), N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks) :
    N.E → C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a (N.b + 1)) :=
  let i₀ : Fin (n + 2) := ⟨i.val, by omega⟩
  let i₁ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  let α : Fin (n + 2) → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  let μ : ℝ := (α i₀ + α i₁) / 2
  fun e ↦
    if h0 : N.dst e = snks i₀ then
      extendSinkEdgeArc N e (θ + α i₀) (θ + μ) (N.b + 1 / 2)
        (by rw [h0]; exact hsnk i₀) (by linarith) (by linarith)
    else if h1 : N.dst e = snks i₁ then
      extendSinkEdgeArc N e (θ + α i₁) (θ + μ) (N.b + 1 / 2)
        (by rw [h1]; exact hsnk i₁) (by linarith) (by linarith)
    else if hs : N.IsSink (N.dst e) then
      let j := (hsnk_surj (N.dst e) hs).choose
      extendSinkEdgeArc N e (θ + α j) (θ + α j) (N.b + 1) hs (by linarith) le_rfl
    else
      liftCylinderArc N e

/-- Full edge embedding `N.E ⊕ Unit → C([0, 1], S¹ × [N.a, N.b + 1])` in `colJoinNet`. -/
noncomputable abbrev colJoinEmbedEF {n : ℕ} (N : CylindricalNetwork)
    (snks : Fin (n + 2) ↪ N.V) (i : Fin (n + 1)) (θ : ℝ)
    (hsnk : ∀ j : Fin (n + 2), N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks) :
    N.E ⊕ Unit → C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a (N.b + 1)) :=
  let i₀ : Fin (n + 2) := ⟨i.val, by omega⟩
  let i₁ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  let α : Fin (n + 2) → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  let μ : ℝ := (α i₀ + α i₁) / 2
  fun e ↦ match e with
  | Sum.inl e => colJoinEmbedEFInl N snks i θ hsnk hsnk_surj e
  | Sum.inr _ =>
      straightCylinderArc (by linarith [N.hab]) (θ + μ) (θ + μ)
        ⟨N.b + 1 / 2, by linarith [N.hab], by linarith⟩
        ⟨N.b + 1, by linarith [N.hab], le_rfl⟩

/-- Open-interior disjointness of `colJoinEmbedEF` arcs in `colJoinNet`. -/
theorem colJoin_embedE_disjoint {n : ℕ} (N : CylindricalNetwork)
    (snks : Fin (n + 2) ↪ N.V) (i : Fin (n + 1)) (θ δ : ℝ) (hperf : N.IsPerfect)
    (hsnk : ∀ j : Fin (n + 2), N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks) (hδ : 0 < δ)
    (hbnd : ∀ a : Fin (n + 2),
      -Real.pi + δ < Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a)).1 : Circle) : ℂ) ∧
        Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a)).1 : Circle) : ℂ) < Real.pi - δ)
    (hsep : ∀ a₁ a₂ : Fin (n + 2), a₁ < a₂ →
      Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a₁)).1 : Circle) : ℂ) + δ ≤
        Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a₂)).1 : Circle) : ℂ) - δ)
    {e₁ e₂ : N.E ⊕ Unit} (hne : e₁ ≠ e₂) (s₁ s₂ : Set.Icc (0 : ℝ) 1)
    (hs₁0 : 0 < (s₁ : ℝ)) (hs₁1 : (s₁ : ℝ) < 1) (hs₂0 : 0 < (s₂ : ℝ)) (hs₂1 : (s₂ : ℝ) < 1) :
    colJoinEmbedEF N snks i θ hsnk hsnk_surj e₁ s₁ ≠
      colJoinEmbedEF N snks i θ hsnk hsnk_surj e₂ s₂ := by
  intro hEq
  let i₀ : Fin (n + 2) := ⟨i.val, by omega⟩
  let i₁ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  have hi01_lt : i₀ < i₁ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  let α : Fin (n + 2) → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  have hexp_α : ∀ j : Fin (n + 2), Circle.exp (θ + α j) = (N.embedV (snks j)).1 := by
    intro j
    change Circle.exp (θ + Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)) =
      (N.embedV (snks j)).1
    rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, one_mul]
  have hs_of_eq0 : ∀ {v : N.V}, v = snks i₀ → ((N.embedV v).2 : ℝ) = N.b :=
    fun h ↦ by rw [h]; exact hsnk i₀
  have hs_of_eq1 : ∀ {v : N.V}, v = snks i₁ → ((N.embedV v).2 : ℝ) = N.b :=
    fun h ↦ by rw [h]; exact hsnk i₁
  let μ : ℝ := (α i₀ + α i₁) / 2
  have hsep_α : ∀ a₁ a₂ : Fin (n + 2), a₁ < a₂ → α a₁ + δ ≤ α a₂ - δ := hsep
  have hμ_sep : α i₀ + δ ≤ μ ∧ μ ≤ α i₁ - δ := by
    have hs01 := hsep_α i₀ i₁ hi01_lt
    exact ⟨by dsimp only [μ]; linarith, by dsimp only [μ]; linarith⟩
  have hμ_bounds : -Real.pi + δ < μ ∧ μ < Real.pi - δ :=
    ⟨by dsimp [μ]; linarith [(hbnd i₀).1, (hbnd i₁).1],
     by dsimp [μ]; linarith [(hbnd i₀).2, (hbnd i₁).2]⟩
  let θStart (x : N.E) (hx : N.IsSink (N.dst x)) : ℝ :=
    θ + α (if N.dst x = snks i₀ then i₀
           else if N.dst x = snks i₁ then i₁
           else (hsnk_surj (N.dst x) hx).choose)
  let θEnd (x : N.E) (hx : N.IsSink (N.dst x)) : ℝ :=
    if N.dst x = snks i₀ then θ + μ
    else if N.dst x = snks i₁ then θ + μ
    else θ + α (hsnk_surj (N.dst x) hx).choose
  let zEnd (x : N.E) : ℝ :=
    if N.dst x = snks i₀ then N.b + 1 / 2
    else if N.dst x = snks i₁ then N.b + 1 / 2
    else N.b + 1
  have harc_eq : ∀ (x : N.E) (hx : N.IsSink (N.dst x)),
      colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x =
        extendSinkEdgeArc N x (θStart x hx) (θEnd x hx) (zEnd x) hx
          (by dsimp [zEnd]; split_ifs <;> linarith)
          (by dsimp [zEnd]; split_ifs <;> linarith) := by
    intro x hx
    dsimp only [colJoinEmbedEFInl, θStart, θEnd, zEnd]
    split_ifs with h0 h1 <;> rfl
  have harc_nonsink : ∀ (x : N.E), ¬ N.IsSink (N.dst x) →
      colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x = liftCylinderArc N x := by
    intro x hx; dsimp only [colJoinEmbedEFInl]
    split_ifs with h0 h1
    · exact absurd (hs_of_eq0 h0) hx
    · exact absurd (hs_of_eq1 h1) hx
    · rfl
  have inl_inl_sink_nonsink : ∀ {x₁ x₂ : N.E}, x₁ ≠ x₂ →
      N.IsSink (N.dst x₁) → ¬ N.IsSink (N.dst x₂) →
      ∀ (t₁ t₂ : Set.Icc (0 : ℝ) 1),
        0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → 0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 →
        colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x₁ t₁ ≠
          colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x₂ t₂ := by
    intro x₁ x₂ hxne hs1 hs2 t₁ t₂ _ht₁0 _ht₁1 ht₂0 ht₂1 heq
    rw [harc_eq x₁ hs1, harc_nonsink x₂ hs2] at heq
    have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq; rw [liftCylinderArc_apply_snd] at hz_eq
    have hc_eq := congrArg Prod.fst heq; rw [liftCylinderArc_apply_fst] at hc_eq
    have hx2_lt : ((N.embedE x₂ t₂).2 : ℝ) < N.b := by
      have hlt := N.embedE_strictMono x₂ t₂ ⟨1, zero_le_one, le_rfl⟩ (Subtype.mk_lt_mk.mpr ht₂1)
      rw [N.embedE_one x₂] at hlt
      exact lt_of_lt_of_le hlt (N.embedV (N.dst x₂)).2.2.2
    rcases lt_trichotomy (t₁ : ℝ) (1 / 2) with h1lt | h1eq | h1gt
    · obtain ⟨hf1, hsn1, _⟩ :=
        extendSinkEdgeArc_lt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1lt
      apply N.embedE_disjoint hxne (halfParam1 t₁) t₂
      · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
      · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
      · exact ht₂0
      · exact ht₂1
      · exact Prod.ext (hf1.symm.trans hc_eq) (Subtype.ext (hsn1.symm.trans hz_eq))
    · obtain ⟨_, hsn1⟩ :=
        extendSinkEdgeArc_eq_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1eq
      linarith
    · let j₁ : Fin (n + 2) :=
        if N.dst x₁ = snks i₀ then i₀
        else if N.dst x₁ = snks i₁ then i₁
        else (hsnk_surj (N.dst x₁) hs1).choose
      have hj₁_snk : snks j₁ = N.dst x₁ := by
        dsimp [j₁]; split_ifs with a0 a1
        · exact a0.symm
        · exact a1.symm
        · exact (hsnk_surj (N.dst x₁) hs1).choose_spec
      have hc₁ : Circle.exp (θStart x₁ hs1) = (N.embedV (N.dst x₁)).1 := by
        change Circle.exp (θ + α j₁) = _; rw [hexp_α j₁, hj₁_snk]
      obtain ⟨_, hsn1, hgt_b⟩ :=
        extendSinkEdgeArc_gt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁)
          hc₁ hs1 _ _ t₁ h1gt
      linarith
  have inl_inl : ∀ {x₁ x₂ : N.E}, x₁ ≠ x₂ →
      ∀ (t₁ t₂ : Set.Icc (0 : ℝ) 1),
        0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → 0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 →
        colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x₁ t₁ ≠
          colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x₂ t₂ := by
    intro x₁ x₂ hxne t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 heq
    by_cases hs1 : N.IsSink (N.dst x₁) <;> by_cases hs2 : N.IsSink (N.dst x₂)
    · rw [harc_eq x₁ hs1, harc_eq x₂ hs2] at heq
      have hdst_ne : N.dst x₁ ≠ N.dst x₂ := fun hd ↦ hxne (by
        obtain ⟨e₀, _, huniq⟩ := perfect_sink_unique_inEdge N hperf (N.dst x₁) hs1
        exact (huniq x₁ rfl).trans (huniq x₂ hd.symm).symm)
      let j₁ : Fin (n + 2) :=
        if N.dst x₁ = snks i₀ then i₀
        else if N.dst x₁ = snks i₁ then i₁
        else (hsnk_surj (N.dst x₁) hs1).choose
      let j₂ : Fin (n + 2) :=
        if N.dst x₂ = snks i₀ then i₀
        else if N.dst x₂ = snks i₁ then i₁
        else (hsnk_surj (N.dst x₂) hs2).choose
      have hj₁_snk : snks j₁ = N.dst x₁ := by
        dsimp [j₁]; split_ifs with h0 h1
        · exact h0.symm
        · exact h1.symm
        · exact (hsnk_surj (N.dst x₁) hs1).choose_spec
      have hj₂_snk : snks j₂ = N.dst x₂ := by
        dsimp [j₂]; split_ifs with h0 h1
        · exact h0.symm
        · exact h1.symm
        · exact (hsnk_surj (N.dst x₂) hs2).choose_spec
      have hj_ne : j₁ ≠ j₂ := fun h ↦
        hdst_ne (hj₁_snk.symm.trans (congrArg snks h |>.trans hj₂_snk))
      have hc₁ : Circle.exp (θStart x₁ hs1) = (N.embedV (N.dst x₁)).1 := by
        change Circle.exp (θ + α j₁) = _; rw [hexp_α j₁, hj₁_snk]
      have hc₂ : Circle.exp (θStart x₂ hs2) = (N.embedV (N.dst x₂)).1 := by
        change Circle.exp (θ + α j₂) = _; rw [hexp_α j₂, hj₂_snk]
      have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
      have hc_eq := congrArg Prod.fst heq
      rcases lt_trichotomy (t₁ : ℝ) (1 / 2) with h1lt | h1eq | h1gt <;>
        rcases lt_trichotomy (t₂ : ℝ) (1 / 2) with h2lt | h2eq | h2gt
      · obtain ⟨hf1, hsn1, _⟩ :=
          extendSinkEdgeArc_lt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1lt
        obtain ⟨hf2, hsn2, _⟩ :=
          extendSinkEdgeArc_lt_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂) hs2 _ _ t₂ h2lt
        apply N.embedE_disjoint hxne (halfParam1 t₁) (halfParam1 t₂)
        · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
        · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
        · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
        · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
        · exact Prod.ext (hf1.symm.trans (hc_eq.trans hf2))
            (Subtype.ext (hsn1.symm.trans (hz_eq.trans hsn2)))
      · obtain ⟨_, _, _⟩ :=
          extendSinkEdgeArc_lt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1lt
        obtain ⟨_, _⟩ :=
          extendSinkEdgeArc_eq_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂) hs2 _ _ t₂ h2eq
        linarith
      · obtain ⟨_, _, _⟩ :=
          extendSinkEdgeArc_lt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1lt
        obtain ⟨_, _, _⟩ := extendSinkEdgeArc_gt_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2)
          (zEnd x₂) hc₂ hs2 _ _ t₂ h2gt
        linarith
      · obtain ⟨_, _⟩ :=
          extendSinkEdgeArc_eq_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1eq
        obtain ⟨_, _, _⟩ :=
          extendSinkEdgeArc_lt_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂) hs2 _ _ t₂ h2lt
        linarith
      · obtain ⟨hf1, _⟩ :=
          extendSinkEdgeArc_eq_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1eq
        obtain ⟨hf2, _⟩ :=
          extendSinkEdgeArc_eq_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂) hs2 _ _ t₂ h2eq
        exact hdst_ne (N.embedV.injective
          (Prod.ext (hf1.symm.trans (hc_eq.trans hf2)) (Subtype.ext (hs1.trans hs2.symm))))
      · obtain ⟨_, _⟩ :=
          extendSinkEdgeArc_eq_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁) hs1 _ _ t₁ h1eq
        obtain ⟨_, _, _⟩ := extendSinkEdgeArc_gt_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2)
          (zEnd x₂) hc₂ hs2 _ _ t₂ h2gt
        linarith
      · obtain ⟨_, _, _⟩ := extendSinkEdgeArc_gt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1)
          (zEnd x₁) hc₁ hs1 _ _ t₁ h1gt
        obtain ⟨_, _, _⟩ :=
          extendSinkEdgeArc_lt_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂) hs2 _ _ t₂ h2lt
        linarith
      · obtain ⟨_, _, _⟩ := extendSinkEdgeArc_gt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1)
          (zEnd x₁) hc₁ hs1 _ _ t₁ h1gt
        obtain ⟨_, _⟩ :=
          extendSinkEdgeArc_eq_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂) hs2 _ _ t₂ h2eq
        linarith
      · obtain ⟨hf1, _, _⟩ :=
          extendSinkEdgeArc_gt_half N x₁ (θStart x₁ hs1) (θEnd x₁ hs1) (zEnd x₁)
            hc₁ hs1 _ _ t₁ h1gt
        obtain ⟨hf2, _, _⟩ :=
          extendSinkEdgeArc_gt_half N x₂ (θStart x₂ hs2) (θEnd x₂ hs2) (zEnd x₂)
            hc₂ hs2 _ _ t₂ h2gt
        let τ₁ := halfParam2 t₁
        let τ₂ := halfParam2 t₂
        have hτ₁ : 0 < τ₁ ∧ τ₁ < 1 :=
          ⟨lt_max_of_lt_right (by linarith),
           max_lt (by norm_num) (by linarith [show (t₁ : ℝ) < 1 from ht₁1])⟩
        have hτ₂ : 0 < τ₂ ∧ τ₂ < 1 :=
          ⟨lt_max_of_lt_right (by linarith),
           max_lt (by norm_num) (by linarith [show (t₂ : ℝ) < 1 from ht₂1])⟩
        let angEnd (j : Fin (n + 2)) : ℝ :=
          if j = i₀ then μ else if j = i₁ then μ else α j
        have hθEnd1 : θEnd x₁ hs1 = θ + angEnd j₁ := by
          have hch : (hsnk_surj (N.dst x₁) hs1).choose = j₁ :=
            snks.injective ((hsnk_surj (N.dst x₁) hs1).choose_spec.trans hj₁_snk.symm)
          dsimp only [θEnd, angEnd]
          rw [hch, ← hj₁_snk]; simp only [snks.injective.eq_iff]
          split_ifs <;> rfl
        have hθEnd2 : θEnd x₂ hs2 = θ + angEnd j₂ := by
          have hch : (hsnk_surj (N.dst x₂) hs2).choose = j₂ :=
            snks.injective ((hsnk_surj (N.dst x₂) hs2).choose_spec.trans hj₂_snk.symm)
          dsimp only [θEnd, angEnd]
          rw [hch, ← hj₂_snk]; simp only [snks.injective.eq_iff]
          split_ifs <;> rfl
        let φ₁ := (1 - τ₁) * α j₁ + τ₁ * angEnd j₁
        let φ₂ := (1 - τ₂) * α j₂ + τ₂ * angEnd j₂
        have hc_comb : Circle.exp (θ + φ₁) = Circle.exp (θ + φ₂) := by
          have h1 : Circle.exp (θ + φ₁) =
              Circle.exp ((1 - halfParam2 t₁) * θStart x₁ hs1 + halfParam2 t₁ * θEnd x₁ hs1) := by
            rw [hθEnd1]; change _ = Circle.exp (_ * (θ + α j₁) + _)
            congr 1; dsimp [φ₁, τ₁]; ring
          have h2 : Circle.exp ((1 - halfParam2 t₂) * θStart x₂ hs2 +
              halfParam2 t₂ * θEnd x₂ hs2) = Circle.exp (θ + φ₂) := by
            rw [hθEnd2]; change Circle.exp (_ * (θ + α j₂) + _) = _
            congr 1; dsimp [φ₂, τ₂]; ring
          exact h1.trans (hf1.symm.trans (hc_eq.trans (hf2.trans h2)))
        have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc_comb
        rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left] at hmul
        have hφ_ioc : ∀ (j : Fin (n + 2)) (τ : ℝ), 0 < τ → τ < 1 →
            -Real.pi < (1 - τ) * α j + τ * angEnd j ∧
              (1 - τ) * α j + τ * angEnd j ≤ Real.pi := by
          intro j τ h0 h1; dsimp [angEnd]
          split_ifs <;>
            exact convex_open_interval (by linarith [(hbnd j).1] : -Real.pi < α j)
              (by linarith [(hbnd j).2] : α j < Real.pi)
              (by linarith [(hbnd j).1, hμ_bounds.1])
              (by linarith [(hbnd j).2, hμ_bounds.2]) h0 h1
        have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
        rw [Circle.arg_exp (hφ_ioc j₁ τ₁ hτ₁.1 hτ₁.2).1 (hφ_ioc j₁ τ₁ hτ₁.1 hτ₁.2).2,
          Circle.arg_exp (hφ_ioc j₂ τ₂ hτ₂.1 hτ₂.2).1 (hφ_ioc j₂ τ₂ hτ₂.1 hτ₂.2).2] at harg_eq
        have hφ_ord : ∀ (ja jb : Fin (n + 2)) (τa τb : ℝ),
            ja < jb → 0 < τa → τa < 1 → 0 < τb → τb < 1 →
            (1 - τa) * α ja + τa * angEnd ja < (1 - τb) * α jb + τb * angEnd jb := by
          intro ja jb τa τb hjab h0a h1a h0b h1b
          have hs01 := hsep_α i₀ i₁ hi01_lt
          have hs_ab := hsep_α ja jb hjab
          dsimp only [angEnd]
          by_cases ha0 : ja = i₀
          · rw [ite_eq_left ha0]; subst ha0
            by_cases hb0 : jb = i₀
            · subst hb0; exact absurd hjab (lt_irrefl _)
            · rw [ite_eq_right hb0]
              by_cases hb1 : jb = i₁
              · rw [ite_eq_left hb1]; subst hb1
                exact convex_combo_lt_of_endpoints_lt (by linarith) (by linarith)
                  (by linarith) le_rfl h0a h1a h0b h1b
              · rw [ite_eq_right hb1]
                have hgt1 : i₁ < jb := Fin.lt_def.mpr (by
                  have hne1 : jb.val ≠ i.val + 1 := fun h ↦ hb1 (Fin.ext h)
                  have hgt0 : i.val < jb.val := hjab; dsimp [i₁]; omega)
                have hs := hsep_α i₁ jb hgt1
                exact convex_combo_lt_of_endpoints_lt (by linarith) (by linarith)
                  (by linarith) (by linarith) h0a h1a h0b h1b
          · rw [ite_eq_right ha0]
            by_cases ha1 : ja = i₁
            · rw [ite_eq_left ha1]; subst ha1
              have hb0 : jb ≠ i₀ := (hi01_lt.trans hjab).ne'
              have hb1 : jb ≠ i₁ := hjab.ne'
              rw [ite_eq_right hb0, ite_eq_right hb1]
              exact convex_combo_lt_of_endpoints_lt (by linarith) (by linarith)
                (by linarith) (by linarith) h0a h1a h0b h1b
            · rw [ite_eq_right ha1]
              by_cases hb0 : jb = i₀
              · rw [ite_eq_left hb0]; subst hb0
                exact convex_combo_lt_of_endpoints_lt (by linarith) (by linarith)
                  (by linarith) (by linarith) h0a h1a h0b h1b
              · rw [ite_eq_right hb0]
                by_cases hb1 : jb = i₁
                · rw [ite_eq_left hb1]; subst hb1
                  have hlt0 : ja < i₀ := Fin.lt_def.mpr (by
                    have hne0 : ja.val ≠ i.val := fun h ↦ ha0 (Fin.ext h)
                    have hlt1 : ja.val < i.val + 1 := hjab; dsimp [i₀]; omega)
                  have hs := hsep_α ja i₀ hlt0
                  exact convex_combo_lt_of_endpoints_lt (by linarith) (by linarith)
                    (by linarith) (by linarith) h0a h1a h0b h1b
                · rw [ite_eq_right hb1]
                  exact convex_combo_lt_of_endpoints_lt (by linarith) (by linarith)
                    (by linarith) (by linarith) h0a h1a h0b h1b
        rcases lt_or_gt_of_ne hj_ne with hlt | hgt
        · linarith [hφ_ord j₁ j₂ τ₁ τ₂ hlt hτ₁.1 hτ₁.2 hτ₂.1 hτ₂.2]
        · linarith [hφ_ord j₂ j₁ τ₂ τ₁ hgt hτ₂.1 hτ₂.2 hτ₁.1 hτ₁.2]
    · exact inl_inl_sink_nonsink hxne hs1 hs2 t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 heq
    · exact inl_inl_sink_nonsink hxne.symm hs2 hs1 t₂ t₁ ht₂0 ht₂1 ht₁0 ht₁1 heq.symm
    · rw [harc_nonsink x₁ hs1, harc_nonsink x₂ hs2] at heq
      have hc_eq := congrArg Prod.fst heq
      rw [liftCylinderArc_apply_fst, liftCylinderArc_apply_fst] at hc_eq
      have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
      rw [liftCylinderArc_apply_snd, liftCylinderArc_apply_snd] at hz_eq
      exact N.embedE_disjoint hxne t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 (Prod.ext hc_eq (Subtype.ext hz_eq))
  have inl_inr : ∀ (x : N.E) (t₁ t₂ : Set.Icc (0 : ℝ) 1),
      0 < (t₁ : ℝ) → (t₁ : ℝ) < 1 → 0 < (t₂ : ℝ) → (t₂ : ℝ) < 1 →
      colJoinEmbedEFInl N snks i θ hsnk hsnk_surj x t₁ ≠
        colJoinEmbedEF N snks i θ hsnk hsnk_surj (Sum.inr ()) t₂ := by
    intro x t₁ t₂ ht₁0 ht₁1 ht₂0 _ht₂1 heq
    dsimp only [colJoinEmbedEFInl, colJoinEmbedEF] at heq
    have ht₂0' : 0 < (t₂ : ℝ) := ht₂0
    by_cases h0 : N.dst x = snks i₀
    · rw [dite_eq_left h0] at heq
      have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
      have hc0 : Circle.exp (θ + α i₀) = (N.embedV (N.dst x)).1 := by rw [hexp_α i₀, h0]
      have hlt := extendSinkEdgeArc_strictMono N x (θ + α i₀) (θ + μ) (N.b + 1 / 2)
        (hs_of_eq0 h0) (by linarith) (by linarith) t₁ ⟨1, zero_le_one, le_rfl⟩
        (Subtype.mk_lt_mk.mpr ht₁1)
      rw [extendSinkEdgeArc_one N x (θ + α i₀) (θ + μ) (N.b + 1 / 2) hc0] at hlt
      dsimp only [straightCylinderArc_apply_snd] at hz_eq hlt; linarith
    · rw [dite_eq_right h0] at heq
      by_cases h1 : N.dst x = snks i₁
      · rw [dite_eq_left h1] at heq
        have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
        have hc1 : Circle.exp (θ + α i₁) = (N.embedV (N.dst x)).1 := by rw [hexp_α i₁, h1]
        have hlt := extendSinkEdgeArc_strictMono N x (θ + α i₁) (θ + μ) (N.b + 1 / 2)
          (hs_of_eq1 h1) (by linarith) (by linarith) t₁ ⟨1, zero_le_one, le_rfl⟩
          (Subtype.mk_lt_mk.mpr ht₁1)
        rw [extendSinkEdgeArc_one N x (θ + α i₁) (θ + μ) (N.b + 1 / 2) hc1] at hlt
        dsimp only [straightCylinderArc_apply_snd] at hz_eq hlt; linarith
      · rw [dite_eq_right h1] at heq
        by_cases hs_x : N.IsSink (N.dst x)
        · rw [dite_eq_left hs_x] at heq
          have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
          have hc_eq := congrArg Prod.fst heq
          let j := (hsnk_surj (N.dst x) hs_x).choose
          have hj_eq := (hsnk_surj (N.dst x) hs_x).choose_spec
          have hcj : Circle.exp (θ + α j) = (N.embedV (N.dst x)).1 := by rw [hexp_α j, hj_eq]
          have ht₁_gt : 1 / 2 < (t₁ : ℝ) := by
            by_contra hle; push Not at hle
            rcases lt_or_eq_of_le hle with hlt | heq'
            · obtain ⟨_, hsn, hlt_b⟩ :=
                extendSinkEdgeArc_lt_half N x (θ + α j) (θ + α j) (N.b + 1) hs_x
                  (by linarith) le_rfl t₁ hlt
              dsimp only [straightCylinderArc_apply_snd] at hz_eq; linarith
            · obtain ⟨_, hsn⟩ :=
                extendSinkEdgeArc_eq_half N x (θ + α j) (θ + α j) (N.b + 1) hs_x
                  (by linarith) le_rfl t₁ heq'
              dsimp only [straightCylinderArc_apply_snd] at hz_eq; linarith
          obtain ⟨hf, _, _⟩ :=
            extendSinkEdgeArc_gt_half N x (θ + α j) (θ + α j) (N.b + 1) hcj hs_x
              (by linarith) le_rfl t₁ ht₁_gt
          have hsimp1 : (1 - halfParam2 t₁) * (θ + α j) + halfParam2 t₁ * (θ + α j) =
              θ + α j := by ring
          have hsimp2 : (1 - (t₂ : ℝ)) * (θ + μ) + (t₂ : ℝ) * (θ + μ) = θ + μ := by ring
          rw [hsimp1] at hf
          dsimp only [straightCylinderArc_apply_fst] at hc_eq
          rw [hsimp2] at hc_eq
          have hc_comb : Circle.exp (θ + α j) = Circle.exp (θ + μ) := hf.symm.trans hc_eq
          have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc_comb
          rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left]
            at hmul
          have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
          rw [Circle.arg_exp (by linarith [(hbnd j).1]) (by linarith [(hbnd j).2]),
            Circle.arg_exp (by linarith [hμ_bounds.1]) (by linarith [hμ_bounds.2])] at harg_eq
          have hj0 : j ≠ i₀ := fun h ↦ h0 (hj_eq.symm.trans (congrArg snks h))
          have hj1 : j ≠ i₁ := fun h ↦ h1 (hj_eq.symm.trans (congrArg snks h))
          rcases lt_or_gt_of_ne hj0 with hlt0 | hgt0
          · have hs_sep := hsep_α j i₀ hlt0; linarith
          · have hgt1 : i₁ < j := Fin.lt_def.mpr (by
              have hne_v : j.val ≠ i.val + 1 := fun h ↦ hj1 (Fin.ext h)
              have hgt_v : i.val < j.val := hgt0
              dsimp [i₁]; omega)
            have hs_sep := hsep_α i₁ j hgt1; linarith
        · rw [dite_eq_right hs_x] at heq
          have hz_eq := congrArg (fun p ↦ (p.2 : ℝ)) heq
          rw [liftCylinderArc_apply_snd, straightCylinderArc_apply_snd] at hz_eq
          linarith [(N.embedE x t₁).2.2.2]
  rcases e₁ with x₁ | u₁ <;> rcases e₂ with x₂ | u₂
  · exact inl_inl (fun h ↦ hne (congrArg Sum.inl h)) s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hEq
  · cases u₂; exact inl_inr x₁ s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hEq
  · cases u₁; exact inl_inr x₂ s₂ s₁ hs₂0 hs₂1 hs₁0 hs₁1 hEq.symm
  · exact hne (congrArg Sum.inr (Subsingleton.elim u₁ u₂))

/-- Auxiliary collar network for `colJoin`, merging adjacent sinks `snks i₀, snks i₁` into an
interior vertex `v_join` (`deg = 3`) and a degree-`1` sink `s_join` on `S¹ × {N.b + 1}`. -/
noncomputable abbrev colJoinNet {n : ℕ} (N : CylindricalNetwork) (snks : Fin (n + 2) ↪ N.V)
    (i : Fin (n + 1)) (θ δ : ℝ) (hperf : N.IsPerfect)
    (hsnk : ∀ j : Fin (n + 2), N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks) (hδ : 0 < δ)
    (hbnd : ∀ a : Fin (n + 2),
      -Real.pi + δ < Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a)).1 : Circle) : ℂ) ∧
        Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a)).1 : Circle) : ℂ) < Real.pi - δ)
    (hsep : ∀ a₁ a₂ : Fin (n + 2), a₁ < a₂ →
      Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a₁)).1 : Circle) : ℂ) + δ ≤
        Complex.arg ((Circle.exp (-θ) * (N.embedV (snks a₂)).1 : Circle) : ℂ) - δ) :
    CylindricalNetwork :=
  let i₀ : Fin (n + 2) := ⟨i.val, by omega⟩
  let i₁ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  have hi01_lt : i₀ < i₁ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  let α : Fin (n + 2) → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  have hexp_α : ∀ j : Fin (n + 2), Circle.exp (θ + α j) = (N.embedV (snks j)).1 := by
    intro j
    change Circle.exp (θ + Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)) =
      (N.embedV (snks j)).1
    rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, one_mul]
  have hs_of_eq0 : ∀ {v : N.V}, v = snks i₀ → ((N.embedV v).2 : ℝ) = N.b :=
    fun h ↦ by rw [h]; exact hsnk i₀
  have hs_of_eq1 : ∀ {v : N.V}, v = snks i₁ → ((N.embedV v).2 : ℝ) = N.b :=
    fun h ↦ by rw [h]; exact hsnk i₁
  let μ : ℝ := (α i₀ + α i₁) / 2
  have hsep_α : ∀ a₁ a₂ : Fin (n + 2), a₁ < a₂ → α a₁ + δ ≤ α a₂ - δ := hsep
  have hμ_sep : α i₀ + δ ≤ μ ∧ μ ≤ α i₁ - δ := by
    have hs01 := hsep_α i₀ i₁ hi01_lt
    exact ⟨by dsimp only [μ]; linarith, by dsimp only [μ]; linarith⟩
  have hμ_bounds : -Real.pi + δ < μ ∧ μ < Real.pi - δ :=
    ⟨by dsimp [μ]; linarith [(hbnd i₀).1, (hbnd i₁).1],
     by dsimp [μ]; linarith [(hbnd i₀).2, (hbnd i₁).2]⟩
  let V_keep := { v : N.V // v ≠ snks i₀ ∧ v ≠ snks i₁ }
  have hsrc_keep : ∀ e : N.E, N.src e ≠ snks i₀ ∧ N.src e ≠ snks i₁ :=
    fun e ↦ ⟨N.boundary_out _ (hsnk i₀) e, N.boundary_out _ (hsnk i₁) e⟩
  let isOtherSink : V_keep → Prop := fun u ↦ N.IsSink u.1
  let srcF : N.E ⊕ Unit → V_keep ⊕ Bool := fun e ↦ match e with
    | Sum.inl e => Sum.inl ⟨N.src e, hsrc_keep e⟩
    | Sum.inr _ => Sum.inr false
  let dstF : N.E ⊕ Unit → V_keep ⊕ Bool := fun e ↦ match e with
    | Sum.inl e =>
        if h0 : N.dst e = snks i₀ then Sum.inr false
        else if h1 : N.dst e = snks i₁ then Sum.inr false
        else Sum.inl ⟨N.dst e, ⟨h0, h1⟩⟩
    | Sum.inr _ => Sum.inr true
  let weightF : N.E ⊕ Unit → { w : ℝ // 0 < w } := fun e ↦ match e with
    | Sum.inl e => N.weight e
    | Sum.inr _ => ⟨1, zero_lt_one⟩
  let embedVF_raw : V_keep ⊕ Bool → Circle × Set.Icc N.a (N.b + 1) := fun v ↦ match v with
    | Sum.inl u =>
        if N.IsSink u.1 then
          ((N.embedV u.1).1, ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
        else
          ((N.embedV u.1).1, ⟨((N.embedV u.1).2 : ℝ), (N.embedV u.1).2.2.1,
            by linarith [(N.embedV u.1).2.2.2]⟩)
    | Sum.inr false =>
        (Circle.exp (θ + μ), ⟨N.b + 1 / 2, by linarith [N.hab], by linarith⟩)
    | Sum.inr true =>
        (Circle.exp (θ + μ), ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
  have hembedVF_inj : Function.Injective embedVF_raw := by
    have inl_ne_inr : ∀ (u : V_keep) (b : Bool),
        embedVF_raw (Sum.inl u) ≠ embedVF_raw (Sum.inr b) := by
      rintro u (_ | _) heq
      · dsimp only [embedVF_raw] at heq
        by_cases hm1 : isOtherSink u
        · rw [ite_eq_left hm1] at heq
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz; linarith
        · rw [ite_eq_right hm1] at heq
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
          linarith [(N.embedV u.1).2.2.2]
      · dsimp only [embedVF_raw] at heq
        by_cases hm1 : isOtherSink u
        · rw [ite_eq_left hm1] at heq
          have hc := congrArg Prod.fst heq; dsimp only at hc
          obtain ⟨j, hj⟩ := hsnk_surj u.1 hm1
          have hj0 : j ≠ i₀ := fun h ↦ u.2.1 (hj.symm.trans (congrArg snks h))
          have hj1 : j ≠ i₁ := fun h ↦ u.2.2 (hj.symm.trans (congrArg snks h))
          rw [← hj, ← hexp_α j] at hc
          have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc
          rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left] at hmul
          have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
          rw [Circle.arg_exp (by linarith [(hbnd j).1]) (by linarith [(hbnd j).2]),
            Circle.arg_exp (by linarith [hμ_bounds.1]) (by linarith [hμ_bounds.2])] at harg_eq
          rcases lt_or_gt_of_ne hj0 with hlt0 | hgt0
          · have hs := hsep_α j i₀ hlt0; linarith
          · have hgt1 : i₁ < j := Fin.lt_def.mpr (by
              have hne_val : j.val ≠ i.val + 1 := fun h ↦ hj1 (Fin.ext h)
              have hgt_val : i.val < j.val := hgt0
              dsimp [i₁]; omega)
            have hs := hsep_α i₁ j hgt1; linarith
        · rw [ite_eq_right hm1] at heq
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
          linarith [(N.embedV u.1).2.2.2]
    intro v₁ v₂ heq
    rcases v₁ with u₁ | b₁ <;> rcases v₂ with u₂ | b₂
    · dsimp only [embedVF_raw] at heq
      by_cases hm1 : isOtherSink u₁ <;> by_cases hm2 : isOtherSink u₂
      · rw [ite_eq_left hm1, ite_eq_left hm2] at heq
        have hc := congrArg Prod.fst heq; dsimp only at hc
        exact congrArg Sum.inl (Subtype.ext
          (N.embedV.injective (Prod.ext hc (Subtype.ext (hm1.trans hm2.symm)))))
      · rw [ite_eq_left hm1, ite_eq_right hm2] at heq
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        linarith [(N.embedV u₂.1).2.2.2]
      · rw [ite_eq_right hm1, ite_eq_left hm2] at heq
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        linarith [(N.embedV u₁.1).2.2.2]
      · rw [ite_eq_right hm1, ite_eq_right hm2] at heq
        have hc := congrArg Prod.fst heq; dsimp only at hc
        have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq; dsimp only at hz
        exact congrArg Sum.inl (Subtype.ext (N.embedV.injective (Prod.ext hc (Subtype.ext hz))))
    · exact False.elim (inl_ne_inr u₁ b₂ heq)
    · exact False.elim (inl_ne_inr u₂ b₁ heq.symm)
    · rcases b₁ with _ | _ <;> rcases b₂ with _ | _
      · rfl
      · have hz_val := congrArg (fun p ↦ (p.2 : ℝ)) heq
        dsimp only [embedVF_raw] at hz_val; linarith
      · have hz_val := congrArg (fun p ↦ (p.2 : ℝ)) heq
        dsimp only [embedVF_raw] at hz_val; linarith
      · rfl
  let embedEF := colJoinEmbedEF N snks i θ hsnk hsnk_surj
  have hemb_zero : ∀ e : N.E ⊕ Unit,
      embedEF e ⟨0, le_rfl, zero_le_one⟩ = embedVF_raw (srcF e) := by
    intro e
    cases e with
    | inl e =>
        have hns : ¬ isOtherSink ⟨N.src e, hsrc_keep e⟩ :=
          fun hs ↦ N.boundary_out (N.src e) hs e rfl
        dsimp only [embedEF, colJoinEmbedEF, colJoinEmbedEFInl, embedVF_raw, srcF]
        rw [ite_eq_right hns]
        split_ifs with h0 h1 hs
        · exact extendSinkEdgeArc_zero N e _ _ _ _ _ _
        · exact extendSinkEdgeArc_zero N e _ _ _ _ _ _
        · exact extendSinkEdgeArc_zero N e _ _ _ _ _ _
        · have hc := congrArg Prod.fst (N.embedE_zero e)
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) (N.embedE_zero e)
          exact Prod.ext hc (Subtype.ext hz)
    | inr _ =>
        dsimp only [embedEF, colJoinEmbedEF, embedVF_raw, srcF]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · rw [straightCylinderArc_apply_fst]; dsimp only
          rw [sub_zero, one_mul, zero_mul, add_zero]
        · rw [straightCylinderArc_apply_snd]; dsimp only; ring
  have hemb_one : ∀ e : N.E ⊕ Unit,
      embedEF e ⟨1, zero_le_one, le_rfl⟩ = embedVF_raw (dstF e) := by
    intro e
    cases e with
    | inl e =>
        dsimp only [embedEF, colJoinEmbedEF, colJoinEmbedEFInl, dstF]
        by_cases h0 : N.dst e = snks i₀
        · rw [dite_eq_left h0, dite_eq_left h0]
          have hc : Circle.exp (θ + α i₀) = (N.embedV (N.dst e)).1 := by rw [hexp_α i₀, h0]
          exact extendSinkEdgeArc_one N e (θ + α i₀) (θ + μ) (N.b + 1 / 2) hc (hs_of_eq0 h0) _ _
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h1 : N.dst e = snks i₁
          · rw [dite_eq_left h1, dite_eq_left h1]
            have hc : Circle.exp (θ + α i₁) = (N.embedV (N.dst e)).1 := by rw [hexp_α i₁, h1]
            exact extendSinkEdgeArc_one N e (θ + α i₁) (θ + μ) (N.b + 1 / 2) hc (hs_of_eq1 h1) _ _
          · rw [dite_eq_right h1, dite_eq_right h1]
            dsimp only [embedVF_raw]
            by_cases hs : N.IsSink (N.dst e)
            · rw [dite_eq_left hs]
              have hs' : isOtherSink ⟨N.dst e, ⟨h0, h1⟩⟩ := hs
              rw [ite_eq_left hs']
              let j := (hsnk_surj (N.dst e) hs).choose
              have hj_eq := (hsnk_surj (N.dst e) hs).choose_spec
              have hc : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by rw [hexp_α j, hj_eq]
              rw [extendSinkEdgeArc_one N e (θ + α j) (θ + α j) (N.b + 1) hc hs]
              exact Prod.ext hc rfl
            · rw [dite_eq_right hs]
              have hs' : ¬ isOtherSink ⟨N.dst e, ⟨h0, h1⟩⟩ := hs
              rw [ite_eq_right hs']
              have hc := congrArg Prod.fst (N.embedE_one e)
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) (N.embedE_one e)
              exact Prod.ext hc (Subtype.ext hz)
    | inr _ =>
        dsimp only [embedEF, colJoinEmbedEF, embedVF_raw, dstF]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · rw [straightCylinderArc_apply_fst]; dsimp only
          rw [sub_self, zero_mul, one_mul, zero_add]
        · rw [straightCylinderArc_apply_snd]; dsimp only; ring
  have hemb_mono : ∀ (e : N.E ⊕ Unit) (s₁ s₂ : Set.Icc (0 : ℝ) 1),
      s₁ < s₂ → ((embedEF e s₁).2 : ℝ) < ((embedEF e s₂).2 : ℝ) := by
    rintro (e | _) s₁ s₂ hlt
    · dsimp only [embedEF, colJoinEmbedEF, colJoinEmbedEFInl]; split_ifs with h0 h1 hs_e
      · exact extendSinkEdgeArc_strictMono N e _ _ _ _ _ _ s₁ s₂ hlt
      · exact extendSinkEdgeArc_strictMono N e _ _ _ _ _ _ s₁ s₂ hlt
      · exact extendSinkEdgeArc_strictMono N e _ _ _ _ _ _ s₁ s₂ hlt
      · exact N.embedE_strictMono e s₁ s₂ hlt
    · dsimp only [embedEF, colJoinEmbedEF, straightCylinderArc_apply_snd]
      have hs : (s₁ : ℝ) < (s₂ : ℝ) := hlt; linarith
  have hemb_int : ∀ (e : N.E ⊕ Unit) (s : Set.Icc (0 : ℝ) 1),
      0 < (s : ℝ) → (s : ℝ) < 1 → ¬ ∃ v : V_keep ⊕ Bool, embedVF_raw v = embedEF e s := by
    rintro e s hs0 hs1 ⟨u | (_ | _), huv⟩
    · have htop : ((embedEF e s).2 : ℝ) < N.b + 1 :=
        lt_of_lt_of_le (hemb_mono e s ⟨1, zero_le_one, le_rfl⟩ (Subtype.mk_lt_mk.mpr hs1))
          (embedEF e ⟨1, zero_le_one, le_rfl⟩).2.2.2
      by_cases hm_u : isOtherSink u
      · have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
        dsimp only [embedVF_raw] at hz; rw [ite_eq_left hm_u] at hz; dsimp only at hz; linarith
      · cases e with
        | inl e =>
            dsimp only [embedVF_raw, embedEF, colJoinEmbedEF, colJoinEmbedEFInl] at huv
            rw [ite_eq_right hm_u] at huv
            by_cases h0 : N.dst e = snks i₀
            · rw [dite_eq_left h0] at huv
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
              have hc := congrArg Prod.fst huv
              rcases lt_trichotomy (s : ℝ) (1 / 2) with hslt | hseq | hsgt
              · obtain ⟨hf, hsn, _⟩ :=
                  extendSinkEdgeArc_lt_half N e (θ + α i₀) (θ + μ) (N.b + 1 / 2)
                    (hs_of_eq0 h0) (by linarith) (by linarith) s hslt
                apply N.embedE_interior e (halfParam1 s)
                · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
                · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
                · exact ⟨u.1, Prod.ext (hc.trans hf) (Subtype.ext (hz.trans hsn))⟩
              · obtain ⟨hf, hsn⟩ :=
                  extendSinkEdgeArc_eq_half N e (θ + α i₀) (θ + μ) (N.b + 1 / 2)
                    (hs_of_eq0 h0) (by linarith) (by linarith) s hseq
                have hu_eq : u.1 = N.dst e := N.embedV.injective
                  (Prod.ext (hc.trans hf)
                    (Subtype.ext ((hz.trans hsn).trans (hs_of_eq0 h0).symm)))
                exact u.2.1 (hu_eq.trans h0)
              · have hc0 : Circle.exp (θ + α i₀) = (N.embedV (N.dst e)).1 := by rw [hexp_α i₀, h0]
                obtain ⟨_, hsn, hgt_b⟩ :=
                  extendSinkEdgeArc_gt_half N e (θ + α i₀) (θ + μ) (N.b + 1 / 2) hc0
                    (hs_of_eq0 h0) (by linarith) (by linarith) s hsgt
                dsimp only at hz; linarith [(N.embedV u.1).2.2.2]
            · rw [dite_eq_right h0] at huv
              by_cases h1 : N.dst e = snks i₁
              · rw [dite_eq_left h1] at huv
                have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
                have hc := congrArg Prod.fst huv
                rcases lt_trichotomy (s : ℝ) (1 / 2) with hslt | hseq | hsgt
                · obtain ⟨hf, hsn, _⟩ :=
                    extendSinkEdgeArc_lt_half N e (θ + α i₁) (θ + μ) (N.b + 1 / 2)
                      (hs_of_eq1 h1) (by linarith) (by linarith) s hslt
                  apply N.embedE_interior e (halfParam1 s)
                  · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
                  · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
                  · exact ⟨u.1, Prod.ext (hc.trans hf) (Subtype.ext (hz.trans hsn))⟩
                · obtain ⟨hf, hsn⟩ :=
                    extendSinkEdgeArc_eq_half N e (θ + α i₁) (θ + μ) (N.b + 1 / 2)
                      (hs_of_eq1 h1) (by linarith) (by linarith) s hseq
                  have hu_eq : u.1 = N.dst e := N.embedV.injective
                    (Prod.ext (hc.trans hf)
                      (Subtype.ext ((hz.trans hsn).trans (hs_of_eq1 h1).symm)))
                  exact u.2.2 (hu_eq.trans h1)
                · have hc1 : Circle.exp (θ + α i₁) = (N.embedV (N.dst e)).1 := by
                    rw [hexp_α i₁, h1]
                  obtain ⟨_, hsn, hgt_b⟩ :=
                    extendSinkEdgeArc_gt_half N e (θ + α i₁) (θ + μ) (N.b + 1 / 2) hc1
                      (hs_of_eq1 h1) (by linarith) (by linarith) s hsgt
                  dsimp only at hz; linarith [(N.embedV u.1).2.2.2]
              · rw [dite_eq_right h1] at huv
                by_cases hs_e : N.IsSink (N.dst e)
                · rw [dite_eq_left hs_e] at huv
                  have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
                  have hc := congrArg Prod.fst huv
                  let j := (hsnk_surj (N.dst e) hs_e).choose
                  have hu_lt_b : ((N.embedV u.1).2 : ℝ) < N.b :=
                    lt_of_le_of_ne (N.embedV u.1).2.2.2 hm_u
                  rcases lt_trichotomy (s : ℝ) (1 / 2) with hslt | hseq | hsgt
                  · obtain ⟨hf, hsn, _⟩ :=
                      extendSinkEdgeArc_lt_half N e (θ + α j) (θ + α j) (N.b + 1) hs_e
                        (by linarith) le_rfl s hslt
                    apply N.embedE_interior e (halfParam1 s)
                    · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
                    · rw [halfParam1_coe, min_eq_right (by linarith)]; linarith
                    · exact ⟨u.1, Prod.ext (hc.trans hf) (Subtype.ext (hz.trans hsn))⟩
                  · obtain ⟨_, hsn⟩ :=
                      extendSinkEdgeArc_eq_half N e (θ + α j) (θ + α j) (N.b + 1) hs_e
                        (by linarith) le_rfl s hseq
                    dsimp only at hz; linarith
                  · have hcj : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by
                      rw [hexp_α j, (hsnk_surj (N.dst e) hs_e).choose_spec]
                    obtain ⟨_, hsn, hgt_b⟩ :=
                      extendSinkEdgeArc_gt_half N e (θ + α j) (θ + α j) (N.b + 1) hcj hs_e
                        (by linarith) le_rfl s hsgt
                    dsimp only at hz; linarith
                · rw [dite_eq_right hs_e] at huv
                  have hc_uv := congrArg Prod.fst huv
                  rw [liftCylinderArc_apply_fst] at hc_uv; dsimp only at hc_uv
                  have hz_uv := congrArg (fun p ↦ (p.2 : ℝ)) huv
                  rw [liftCylinderArc_apply_snd] at hz_uv; dsimp only at hz_uv
                  exact N.embedE_interior e s hs0 hs1 ⟨u.1, Prod.ext hc_uv (Subtype.ext hz_uv)⟩
        | inr _ =>
            dsimp only [embedVF_raw, embedEF, colJoinEmbedEF] at huv
            rw [ite_eq_right hm_u] at huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            dsimp only [straightCylinderArc_apply_snd] at hz
            have hs0' : 0 < (s : ℝ) := hs0
            linarith [(N.embedV u.1).2.2.2]
    · cases e with
      | inl e =>
          dsimp only [embedVF_raw, embedEF, colJoinEmbedEF, colJoinEmbedEFInl] at huv
          by_cases h0 : N.dst e = snks i₀
          · rw [dite_eq_left h0] at huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            have hc0 : Circle.exp (θ + α i₀) = (N.embedV (N.dst e)).1 := by rw [hexp_α i₀, h0]
            have hlt := extendSinkEdgeArc_strictMono N e (θ + α i₀) (θ + μ) (N.b + 1 / 2)
              (hs_of_eq0 h0) (by linarith) (by linarith) s ⟨1, zero_le_one, le_rfl⟩
              (Subtype.mk_lt_mk.mpr hs1)
            rw [extendSinkEdgeArc_one N e (θ + α i₀) (θ + μ) (N.b + 1 / 2) hc0] at hlt
            dsimp only at hz hlt; linarith
          · rw [dite_eq_right h0] at huv
            by_cases h1 : N.dst e = snks i₁
            · rw [dite_eq_left h1] at huv
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
              have hc1 : Circle.exp (θ + α i₁) = (N.embedV (N.dst e)).1 := by rw [hexp_α i₁, h1]
              have hlt := extendSinkEdgeArc_strictMono N e (θ + α i₁) (θ + μ) (N.b + 1 / 2)
                (hs_of_eq1 h1) (by linarith) (by linarith) s ⟨1, zero_le_one, le_rfl⟩
                (Subtype.mk_lt_mk.mpr hs1)
              rw [extendSinkEdgeArc_one N e (θ + α i₁) (θ + μ) (N.b + 1 / 2) hc1] at hlt
              dsimp only at hz hlt; linarith
            · rw [dite_eq_right h1] at huv
              by_cases hs_e : N.IsSink (N.dst e)
              · rw [dite_eq_left hs_e] at huv
                have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
                have hc := congrArg Prod.fst huv
                let j := (hsnk_surj (N.dst e) hs_e).choose
                have hj_eq := (hsnk_surj (N.dst e) hs_e).choose_spec
                have hcj : Circle.exp (θ + α j) = (N.embedV (N.dst e)).1 := by rw [hexp_α j, hj_eq]
                have hs_gt : 1 / 2 < (s : ℝ) := by
                  by_contra hle; push Not at hle
                  rcases lt_or_eq_of_le hle with hlt | heq
                  · obtain ⟨_, hsn, hlt_b⟩ :=
                      extendSinkEdgeArc_lt_half N e (θ + α j) (θ + α j) (N.b + 1) hs_e
                        (by linarith) le_rfl s hlt
                    dsimp only at hz; linarith
                  · obtain ⟨_, hsn⟩ :=
                      extendSinkEdgeArc_eq_half N e (θ + α j) (θ + α j) (N.b + 1) hs_e
                        (by linarith) le_rfl s heq
                    dsimp only at hz; linarith
                obtain ⟨hf, _, _⟩ :=
                  extendSinkEdgeArc_gt_half N e (θ + α j) (θ + α j) (N.b + 1) hcj hs_e
                    (by linarith) le_rfl s hs_gt
                have hsimp : (1 - halfParam2 s) * (θ + α j) + halfParam2 s * (θ + α j) =
                    θ + α j := by ring
                rw [hsimp] at hf
                have hc_comb : Circle.exp (θ + μ) = Circle.exp (θ + α j) := hc.trans hf
                have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ) * c) hc_comb
                rw [← Circle.exp_add, ← Circle.exp_add, neg_add_cancel_left, neg_add_cancel_left]
                  at hmul
                have harg_eq := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) hmul
                rw [Circle.arg_exp (by linarith [hμ_bounds.1]) (by linarith [hμ_bounds.2]),
                  Circle.arg_exp (by linarith [(hbnd j).1]) (by linarith [(hbnd j).2])] at harg_eq
                have hj0 : j ≠ i₀ := fun h ↦ h0 (hj_eq.symm.trans (congrArg snks h))
                have hj1 : j ≠ i₁ := fun h ↦ h1 (hj_eq.symm.trans (congrArg snks h))
                rcases lt_or_gt_of_ne hj0 with hlt0 | hgt0
                · have hs_sep := hsep_α j i₀ hlt0; linarith
                · have hgt1 : i₁ < j := Fin.lt_def.mpr (by
                    have hne_v : j.val ≠ i.val + 1 := fun h ↦ hj1 (Fin.ext h)
                    have hgt_v : i.val < j.val := hgt0
                    dsimp [i₁]; omega)
                  have hs_sep := hsep_α i₁ j hgt1; linarith
              · rw [dite_eq_right hs_e] at huv
                have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
                rw [liftCylinderArc_apply_snd] at hz; dsimp only at hz
                linarith [(N.embedE e s).2.2.2]
      | inr _ =>
          dsimp only [embedVF_raw, embedEF, colJoinEmbedEF] at huv
          have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
          dsimp only [straightCylinderArc_apply_snd] at hz
          have hs0' : 0 < (s : ℝ) := hs0
          linarith
    · have htop : ((embedEF e s).2 : ℝ) < N.b + 1 :=
        lt_of_lt_of_le (hemb_mono e s ⟨1, zero_le_one, le_rfl⟩ (Subtype.mk_lt_mk.mpr hs1))
          (embedEF e ⟨1, zero_le_one, le_rfl⟩).2.2.2
      have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
      dsimp only [embedVF_raw] at hz; linarith
  have hemb_disj : ∀ {e₁ e₂ : N.E ⊕ Unit}, e₁ ≠ e₂ →
      ∀ (s₁ s₂ : Set.Icc (0 : ℝ) 1),
        0 < (s₁ : ℝ) → (s₁ : ℝ) < 1 → 0 < (s₂ : ℝ) → (s₂ : ℝ) < 1 →
        embedEF e₁ s₁ ≠ embedEF e₂ s₂ :=
    fun hne s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 ↦
      colJoin_embedE_disjoint N snks i θ δ hperf hsnk hsnk_surj hδ hbnd hsep
        hne s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1
  have hbnd_in : ∀ v, ((embedVF_raw v).2 : ℝ) = N.a → ∀ e, dstF e ≠ v := by
    rintro (u | (_ | _)) hv e
    · dsimp only [embedVF_raw] at hv
      by_cases hm : isOtherSink u
      · rw [ite_eq_left hm] at hv; dsimp only at hv; linarith [N.hab]
      · rw [ite_eq_right hm] at hv; dsimp only at hv
        cases e with
        | inl e =>
            dsimp only [dstF]; split_ifs with h0 h1
            · exact fun h ↦ nomatch h
            · exact fun h ↦ nomatch h
            · exact fun h ↦ N.boundary_in u.1 hv e (congrArg Subtype.val (Sum.inl.inj h))
        | inr _ => exact fun h ↦ nomatch h
    · change N.b + 1 / 2 = N.a at hv; linarith [N.hab]
    · change N.b + 1 = N.a at hv; linarith [N.hab]
  have hbnd_out : ∀ v, ((embedVF_raw v).2 : ℝ) = N.b + 1 → ∀ e, srcF e ≠ v := by
    rintro (u | (_ | _)) hv e
    · dsimp only [embedVF_raw] at hv
      by_cases hm : isOtherSink u
      · cases e with
        | inl e => exact fun h ↦ N.boundary_out u.1 hm e (congrArg Subtype.val (Sum.inl.inj h))
        | inr _ => exact fun h ↦ nomatch h
      · rw [ite_eq_right hm] at hv; dsimp only at hv; linarith [(N.embedV u.1).2.2.2]
    · change N.b + 1 / 2 = N.b + 1 at hv; linarith
    · cases e <;> exact fun h ↦ nomatch h
  have hint_in : ∀ v, N.a < ((embedVF_raw v).2 : ℝ) → ((embedVF_raw v).2 : ℝ) < N.b + 1 →
      ∃ e, dstF e = v := by
    rintro (u | (_ | _)) hva hvb
    · dsimp only [embedVF_raw] at hva hvb
      by_cases hm : isOtherSink u
      · rw [ite_eq_left hm] at hvb; dsimp only at hvb; linarith
      · rw [ite_eq_right hm] at hva hvb; dsimp only at hva hvb
        obtain ⟨e, he⟩ := N.interior_in u.1 hva (lt_of_le_of_ne (N.embedV u.1).2.2.2 hm)
        refine ⟨Sum.inl e, ?_⟩; dsimp only [dstF]
        rw [dite_eq_right (he ▸ u.2.1), dite_eq_right (he ▸ u.2.2)]
        exact congrArg Sum.inl (Subtype.ext he)
    · obtain ⟨e₀, he₀, _⟩ := perfect_sink_unique_inEdge N hperf (snks i₀) (hsnk i₀)
      exact ⟨Sum.inl e₀, by dsimp only [dstF]; rw [dite_eq_left he₀]⟩
    · change N.b + 1 < N.b + 1 at hvb; linarith
  have hint_out : ∀ v, N.a < ((embedVF_raw v).2 : ℝ) → ((embedVF_raw v).2 : ℝ) < N.b + 1 →
      ∃ e, srcF e = v := by
    rintro (u | (_ | _)) hva hvb
    · dsimp only [embedVF_raw] at hva hvb
      by_cases hm : isOtherSink u
      · rw [ite_eq_left hm] at hvb; dsimp only at hvb; linarith
      · rw [ite_eq_right hm] at hva hvb; dsimp only at hva hvb
        obtain ⟨e, he⟩ := N.interior_out u.1 hva (lt_of_le_of_ne (N.embedV u.1).2.2.2 hm)
        exact ⟨Sum.inl e, congrArg Sum.inl (Subtype.ext he)⟩
    · exact ⟨Sum.inr (), rfl⟩
    · change N.b + 1 < N.b + 1 at hvb; linarith
  have hacyc : ∀ (v : V_keep ⊕ Bool) (p : DirectedWalk srcF dstF v v), p = .nil := by
    intro v p
    have no_from_inr : ∀ {x y : V_keep ⊕ Bool},
        DirectedWalk srcF dstF x y → ∀ (b : Bool) (u : V_keep),
          x = Sum.inr b → y = Sum.inl u → False := by
      intro x y w; induction w with
      | nil => intro b u hx hy; nomatch hx.symm.trans hy
      | cons e q ih =>
          intro b u hx hy; cases e with
          | inl _ => nomatch hx
          | inr _ => exact ih true u rfl hy
    have no_true : ∀ {x y : V_keep ⊕ Bool},
        DirectedWalk srcF dstF x y → x = Sum.inr true → y = Sum.inr false → False := by
      intro x y w; induction w with
      | nil => intro hx hy; nomatch hx.symm.trans hy
      | cons e _ _ => intro hx _; cases e <;> nomatch hx
    have lift_inl : ∀ {x y : V_keep ⊕ Bool},
        DirectedWalk srcF dstF x y → ∀ (u₁ u₂ : V_keep),
          x = Sum.inl u₁ → y = Sum.inl u₂ → DirectedWalk N.src N.dst u₁.1 u₂.1 := by
      intro x y w; induction w with
      | nil => intro u₁ u₂ hx hy; obtain rfl := Sum.inl.inj (hx.symm.trans hy); exact .nil
      | cons e q ih =>
          intro u₁ u₂ hx hy; cases e with
          | inl e =>
              obtain rfl := Sum.inl.inj hx
              by_cases h0 : N.dst e = snks i₀
              · exact False.elim (no_from_inr q false u₂
                  (by dsimp only [dstF]; rw [dite_eq_left h0]) hy)
              · by_cases h1 : N.dst e = snks i₁
                · exact False.elim (no_from_inr q false u₂
                    (by dsimp only [dstF]; rw [dite_eq_right h0, dite_eq_left h1]) hy)
                · exact .cons e (ih ⟨N.dst e, ⟨h0, h1⟩⟩ u₂
                    (by dsimp only [dstF]; rw [dite_eq_right h0, dite_eq_right h1]) hy)
          | inr _ => nomatch hx
    cases p with
    | nil => rfl
    | cons e q =>
        exfalso; cases e with
        | inl e =>
            by_cases h0 : N.dst e = snks i₀
            · exact no_from_inr q false ⟨N.src e, hsrc_keep e⟩
                (by dsimp only [dstF]; rw [dite_eq_left h0]) rfl
            · by_cases h1 : N.dst e = snks i₁
              · exact no_from_inr q false ⟨N.src e, hsrc_keep e⟩
                  (by dsimp only [dstF]; rw [dite_eq_right h0, dite_eq_left h1]) rfl
              · have hnil := N.acyclic (N.src e)
                  (.cons e (lift_inl q ⟨N.dst e, ⟨h0, h1⟩⟩ ⟨N.src e, hsrc_keep e⟩
                    (by dsimp only [dstF]; rw [dite_eq_right h0, dite_eq_right h1]) rfl))
                cases hnil
        | inr _ => exact no_true q rfl rfl
  { V := V_keep ⊕ Bool
    E := N.E ⊕ Unit
    src := srcF
    dst := dstF
    weight := weightF
    a := N.a
    b := N.b + 1
    hab := by linarith [N.hab]
    embedV := ⟨embedVF_raw, hembedVF_inj⟩
    embedE := embedEF
    embedE_zero := hemb_zero
    embedE_one := hemb_one
    embedE_interior := hemb_int
    embedE_disjoint := hemb_disj
    embedE_strictMono := hemb_mono
    boundary_in := hbnd_in
    boundary_out := hbnd_out
    interior_in := hint_in
    interior_out := hint_out
    acyclic := hacyc }

/-- **Join** preserves `HasPerfectCollarNetwork`: `snks i` and `snks (i + 1)` merge at an interior
vertex `v_join` at height `N.b + 1 / 2` (`deg = 3`) followed by one edge to a sink `s_join` at
height `N.b + 1` (`deg = 1`), while all other sinks extend vertically. -/
theorem HasPerfectCollarNetwork.colJoin {m n : ℕ} {M : Matrix (Fin m) (Fin (n + 2)) ℝ}
    (hM : HasPerfectCollarNetwork M) (i : Fin (n + 1)) :
    HasPerfectCollarNetwork (colJoin M i) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hperf, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let i₀ : Fin (n + 2) := ⟨i.val, by omega⟩
  let i₁ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
  have hi01_lt : i₀ < i₁ := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  have hsnk01_ne : snks i₀ ≠ snks i₁ := fun h ↦ hi01_lt.ne (snks.injective h)
  obtain ⟨θ, δ, hδ, hbnd, hsep⟩ :=
    exists_branch_free_shift (by omega : 0 < n + 2)
      (fun j : Fin (n + 2) ↦ (N.embedV (snks j)).1) θ_snk hinc_t
  let α : Fin (n + 2) → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ) * (N.embedV (snks j)).1 : Circle) : ℂ)
  let μ : ℝ := (α i₀ + α i₁) / 2
  have hsep_α : ∀ a₁ a₂ : Fin (n + 2), a₁ < a₂ → α a₁ + δ ≤ α a₂ - δ := hsep
  have hμ_sep : α i₀ + δ ≤ μ ∧ μ ≤ α i₁ - δ := by
    have hs01 := hsep_α i₀ i₁ hi01_lt
    exact ⟨by dsimp only [μ]; linarith, by dsimp only [μ]; linarith⟩
  have hμ_bounds : -Real.pi + δ < μ ∧ μ < Real.pi - δ :=
    ⟨by dsimp [μ]; linarith [(hbnd i₀).1, (hbnd i₁).1],
     by dsimp [μ]; linarith [(hbnd i₀).2, (hbnd i₁).2]⟩
  let V_keep := { v : N.V // v ≠ snks i₀ ∧ v ≠ snks i₁ }
  have hvkeep_ext : ∀ a b : V_keep, a = b ↔ a.1 = b.1 := fun _ _ ↦ Subtype.ext_iff
  have hsrc_keep : ∀ e : N.E, N.src e ≠ snks i₀ ∧ N.src e ≠ snks i₁ :=
    fun e ↦ ⟨N.boundary_out _ (hsnk i₀) e, N.boundary_out _ (hsnk i₁) e⟩
  let isOtherSink : V_keep → Prop := fun u ↦ N.IsSink u.1
  let srcF : N.E ⊕ Unit → V_keep ⊕ Bool := fun e ↦ match e with
    | Sum.inl e => Sum.inl ⟨N.src e, hsrc_keep e⟩ | Sum.inr _ => Sum.inr false
  let dstF : N.E ⊕ Unit → V_keep ⊕ Bool := fun e ↦ match e with
    | Sum.inl e =>
        if h0 : N.dst e = snks i₀ then Sum.inr false
        else if h1 : N.dst e = snks i₁ then Sum.inr false
        else Sum.inl ⟨N.dst e, ⟨h0, h1⟩⟩
    | Sum.inr _ => Sum.inr true
  let embedVF_raw : V_keep ⊕ Bool → Circle × Set.Icc N.a (N.b + 1) := fun v ↦ match v with
    | Sum.inl u =>
        if N.IsSink u.1 then ((N.embedV u.1).1, ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
        else ((N.embedV u.1).1, ⟨((N.embedV u.1).2 : ℝ), (N.embedV u.1).2.2.1,
          by linarith [(N.embedV u.1).2.2.2]⟩)
    | Sum.inr false => (Circle.exp (θ + μ), ⟨N.b + 1 / 2, by linarith [N.hab], by linarith⟩)
    | Sum.inr true => (Circle.exp (θ + μ), ⟨N.b + 1, by linarith [N.hab], le_rfl⟩)
  let N' : CylindricalNetwork := colJoinNet N snks i θ δ hperf hsnk hsnk_surj hδ hbnd hsep
  have hsrc_iff : ∀ (x : N.E ⊕ Unit) (v : V_keep ⊕ Bool), N'.src x = v ↔ srcF x = v :=
    fun _ _ ↦ Iff.rfl
  have hdst_iff : ∀ (x : N.E ⊕ Unit) (v : V_keep ⊕ Bool), N'.dst x = v ↔ dstF x = v :=
    fun _ _ ↦ Iff.rfl
  have hN'_embedV : ∀ v : V_keep ⊕ Bool, N'.embedV v = embedVF_raw v := fun _ ↦ rfl
  classical
  have hN'_embedV_fst_inl : ∀ u : V_keep, (N'.embedV (Sum.inl u)).1 = (N.embedV u.1).1 := by
    intro u; rw [hN'_embedV]; dsimp only [embedVF_raw]; split_ifs <;> rfl
  obtain ⟨e₀_in, he₀_dst, he₀_uniq⟩ := perfect_sink_unique_inEdge N hperf (snks i₀) (hsnk i₀)
  obtain ⟨e₁_in, he₁_dst, he₁_uniq⟩ := perfect_sink_unique_inEdge N hperf (snks i₁) (hsnk i₁)
  have he01_ne : e₀_in ≠ e₁_in := fun h ↦ hsnk01_ne (he₀_dst.symm.trans (h ▸ he₁_dst))
  have hin_keep : ∀ u : V_keep, N'.inDegree (Sum.inl u) = N.inDegree u.1 := by
    intro u; rw [CylindricalNetwork.inDegree_def, CylindricalNetwork.inDegree_def]
    have hbij : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.dst e = Sum.inl u) =
        (Finset.univ.filter fun e : N.E ↦ N.dst e = u.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x with
      | inl e =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, hdst_iff, dstF]
          split_ifs with h0 h1
          · simp [h0, u.2.1.symm]
          · simp [h1, u.2.2.symm]
          · simp [hvkeep_ext]
      | inr _ => simp [hdst_iff, dstF]
    rw [hbij, Finset.card_map]
  have hout_keep : ∀ u : V_keep, N'.outDegree (Sum.inl u) = N.outDegree u.1 := by
    intro u; rw [CylindricalNetwork.outDegree_def, CylindricalNetwork.outDegree_def]
    have hbij : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.src e = Sum.inl u) =
        (Finset.univ.filter fun e : N.E ↦ N.src e = u.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [hsrc_iff, srcF, hvkeep_ext]
    rw [hbij, Finset.card_map]
  have hdeg_vjoin : N'.degree (Sum.inr false) = 3 := by
    have hin : N'.inDegree (Sum.inr false) = 2 := by
      rw [CylindricalNetwork.inDegree_def]
      have heq : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.dst e = Sum.inr false) =
          {Sum.inl e₀_in, Sum.inl e₁_in} := by
        ext x; cases x with
        | inl e =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Sum.inl.injEq, hdst_iff, dstF]
            split_ifs with h0 h1
            · exact ⟨fun _ ↦ Or.inl (he₀_uniq e h0), fun _ ↦ rfl⟩
            · exact ⟨fun _ ↦ Or.inr (he₁_uniq e h1), fun _ ↦ rfl⟩
            · simp only [false_iff, not_or]
              exact ⟨fun h ↦ h0 (h ▸ he₀_dst), fun h ↦ h1 (h ▸ he₁_dst)⟩
        | inr _ => simp [hdst_iff, dstF]
      rw [heq, Finset.card_pair (fun h ↦ he01_ne (Sum.inl.inj h))]
    have hout : N'.outDegree (Sum.inr false) = 1 := by
      rw [CylindricalNetwork.outDegree_def]
      have heq : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.src e = Sum.inr false) =
          {Sum.inr ()} := by ext x; cases x <;> simp [hsrc_iff, srcF]
      rw [heq, Finset.card_singleton]
    rw [CylindricalNetwork.degree_def, hin, hout]
  have hdeg_sjoin : N'.degree (Sum.inr true) = 1 := by
    have hin : N'.inDegree (Sum.inr true) = 1 := by
      rw [CylindricalNetwork.inDegree_def]
      have heq : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.dst e = Sum.inr true) =
          {Sum.inr ()} := by
        ext x; cases x with
        | inl e =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              reduceCtorEq, iff_false, hdst_iff, dstF]
            split_ifs <;> simp
        | inr u => cases u; simp [hdst_iff, dstF]
      rw [heq, Finset.card_singleton]
    have hout : N'.outDegree (Sum.inr true) = 0 := by
      rw [CylindricalNetwork.outDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; cases x <;> simp [hsrc_iff, srcF]
    rw [CylindricalNetwork.degree_def, hin, hout]
  have hperf' : N'.IsPerfect := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv; rw [CylindricalNetwork.IsSource_def, hN'_embedV] at hv
      rcases v with u | (_ | _)
      · dsimp only [embedVF_raw] at hv
        by_cases hm : isOtherSink u
        · rw [ite_eq_left hm] at hv; linarith [N.hab]
        · rw [ite_eq_right hm] at hv
          rw [CylindricalNetwork.degree_def, hin_keep u, hout_keep u,
            ← CylindricalNetwork.degree_def]
          exact hperf.1 u.1 hv
      · change N.b + 1 / 2 = N.a at hv; linarith [N.hab]
      · change N.b + 1 = N.a at hv; linarith [N.hab]
    · intro v hv; rw [CylindricalNetwork.IsSink_def, hN'_embedV] at hv
      rcases v with u | (_ | _)
      · dsimp only [embedVF_raw] at hv
        by_cases hm : isOtherSink u
        · rw [CylindricalNetwork.degree_def, hin_keep u, hout_keep u,
            ← CylindricalNetwork.degree_def]
          exact hperf.2.1 u.1 hm
        · rw [ite_eq_right hm] at hv; linarith [(N.embedV u.1).2.2.2]
      · change N.b + 1 / 2 = N.b + 1 at hv; linarith
      · exact hdeg_sjoin
    · intro v ⟨hva, hvb⟩; rw [hN'_embedV] at hva hvb
      rcases v with u | (_ | _)
      · dsimp only [embedVF_raw] at hva hvb
        by_cases hm : isOtherSink u
        · rw [ite_eq_left hm] at hvb; linarith
        · rw [ite_eq_right hm] at hva hvb
          have hlt_b : ((N.embedV u.1).2 : ℝ) < N.b := lt_of_le_of_ne (N.embedV u.1).2.2.2 hm
          rw [CylindricalNetwork.degree_def, hin_keep u, hout_keep u,
            ← CylindricalNetwork.degree_def]
          exact hperf.2.2 u.1 ⟨hva, hlt_b⟩
      · exact hdeg_vjoin
      · change N.b + 1 < N.b + 1 at hvb; linarith
  have hwalk_keep : ∀ (L : ℕ) (u w : V_keep),
      N'.walkWeightSumOfLen L (Sum.inl u) (Sum.inl w) = N.walkWeightSumOfLen L u.1 w.1 := by
    intro L; induction L with
    | zero =>
        intro u w
        rw [CylindricalNetwork.walkWeightSumOfLen_zero, CylindricalNetwork.walkWeightSumOfLen_zero]
        change (if (Sum.inl u : V_keep ⊕ Bool) = Sum.inl w then (1 : ℝ) else 0) = _
        by_cases h : u = w
        · subst h; simp
        · have h1 : u.1 ≠ w.1 := fun heq ↦ h (Subtype.ext heq); simp [h, h1]
    | succ L ih =>
        intro u w
        rw [CylindricalNetwork.walkWeightSumOfLen_succ_dst,
          CylindricalNetwork.walkWeightSumOfLen_succ_dst]
        have hfilt : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.dst e = Sum.inl w) =
            (Finset.univ.filter fun e : N.E ↦ N.dst e = w.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext x; cases x with
          | inl e =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, hdst_iff, dstF]
              split_ifs with h0 h1
              · simp [h0, w.2.1.symm]
              · simp [h1, w.2.2.symm]
              · simp [hvkeep_ext]
          | inr _ => simp [hdst_iff, dstF]
        rw [hfilt, Finset.sum_map]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        change N'.walkWeightSumOfLen L (Sum.inl u) (Sum.inl ⟨N.src e, hsrc_keep e⟩) *
            (N.weight e : ℝ) = _
        rw [ih u ⟨N.src e, hsrc_keep e⟩]
  have hbm_keep : ∀ (u w : V_keep),
      N'.boundaryMeasurement (Sum.inl u) (Sum.inl w) = N.boundaryMeasurement u.1 w.1 := by
    intro u w
    have hcard_eq : Fintype.card N'.V = Fintype.card N.V := by
      have hsub : Fintype.card V_keep + 2 = Fintype.card N.V := by
        have h1 : Fintype.card V_keep =
            (Finset.univ.filter fun v : N.V ↦ v ≠ snks i₀ ∧ v ≠ snks i₁).card :=
          Fintype.card_of_subtype _ (fun _ ↦ by simp)
        have hf : (Finset.univ.filter fun v : N.V ↦ v ≠ snks i₀ ∧ v ≠ snks i₁) =
            (Finset.univ.erase (snks i₀)).erase (snks i₁) := by ext v; simp [and_comm]
        rw [h1, hf,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsnk01_ne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have h2 : 2 ≤ Fintype.card N.V := by
          have := Fintype.card_le_of_injective snks snks.injective; simp at this; omega
        omega
      change Fintype.card (V_keep ⊕ Bool) = Fintype.card N.V; simp [hsub]
    rw [CylindricalNetwork.boundaryMeasurement_def,
      CylindricalNetwork.boundaryMeasurement_def, hcard_eq]
    exact Finset.sum_congr rfl fun L _ ↦ hwalk_keep L u w
  have hsrcs_keep : ∀ r : Fin m, srcs r ≠ snks i₀ ∧ srcs r ≠ snks i₁ := fun r ↦
    ⟨fun h ↦ N.hab.ne ((hsrc r).symm.trans (h ▸ hsnk i₀)),
     fun h ↦ N.hab.ne ((hsrc r).symm.trans (h ▸ hsnk i₁))⟩
  let srcs' : Fin m ↪ N'.V :=
    ⟨fun r ↦ Sum.inl ⟨srcs r, hsrcs_keep r⟩,
     fun _ _ h ↦ srcs.injective (congrArg Subtype.val (Sum.inl.inj h))⟩
  let snksFun : Fin (n + 1) → V_keep ⊕ Bool := fun j ↦
    if hlt : j.val < i.val then
      Sum.inl ⟨snks ⟨j.val, by omega⟩,
        ⟨fun h ↦ by have hv := congrArg Fin.val (snks.injective h); dsimp [i₀] at hv; omega,
         fun h ↦ by have hv := congrArg Fin.val (snks.injective h); dsimp [i₁] at hv; omega⟩⟩
    else if heq : j.val = i.val then Sum.inr true
    else
      Sum.inl ⟨snks ⟨j.val + 1, by omega⟩,
        ⟨fun h ↦ by have hv := congrArg Fin.val (snks.injective h); dsimp [i₀] at hv; omega,
         fun h ↦ by have hv := congrArg Fin.val (snks.injective h); dsimp [i₁] at hv; omega⟩⟩
  have hsnksFun_inj : Function.Injective snksFun := by
    intro j₁ j₂ heq; dsimp only [snksFun] at heq
    split_ifs at heq
    all_goals first
      | exact Fin.ext (by omega)
      | (have hv := congrArg Fin.val (snks.injective (congrArg Subtype.val (Sum.inl.inj heq)))
         dsimp only at hv; exact Fin.ext (by omega))
  let snks' : Fin (n + 1) ↪ N'.V := ⟨snksFun, hsnksFun_inj⟩
  have hsrcs' : ∀ r : Fin m, srcs' r = Sum.inl ⟨srcs r, hsrcs_keep r⟩ := fun _ ↦ rfl
  have hsnks' : ∀ j : Fin (n + 1), snks' j = snksFun j := fun _ ↦ rfl
  have hsrc' : ∀ r : Fin m, N'.IsSource (srcs' r) := by
    intro r
    have hns : ¬ isOtherSink ⟨srcs r, hsrcs_keep r⟩ :=
      fun hs ↦ N.hab.ne ((hsrc r).symm.trans hs)
    rw [CylindricalNetwork.IsSource_def, hsrcs', hN'_embedV]
    dsimp only [embedVF_raw]; rw [ite_eq_right hns]; exact hsrc r
  have hsnk' : ∀ j : Fin (n + 1), N'.IsSink (snks' j) := by
    intro j; rw [CylindricalNetwork.IsSink_def, hsnks']; dsimp only [snksFun]
    split_ifs with h1 h2
    · rw [hN'_embedV]; dsimp only [embedVF_raw]
      split_ifs with hs
      · rfl
      · exact absurd (hsnk _) hs
    · rfl
    · rw [hN'_embedV]; dsimp only [embedVF_raw]
      split_ifs with hs
      · rfl
      · exact absurd (hsnk _) hs
  have hsnk'_arg : ∀ j : Fin (n + 1),
      Complex.arg ((Circle.exp (-θ) * (N'.embedV (snks' j)).1 : Circle) : ℂ) =
        if j.val < i.val then α ⟨j.val, by omega⟩
        else if j.val = i.val then μ
        else α ⟨j.val + 1, by omega⟩ := by
    intro j; rw [hsnks']; dsimp only [snksFun]
    split_ifs with h1 h2
    · rw [hN'_embedV_fst_inl]
    · rw [hN'_embedV]; dsimp only [embedVF_raw]
      rw [← Circle.exp_add, neg_add_cancel_left]
      exact Circle.arg_exp (by linarith [hμ_bounds.1]) (by linarith [hμ_bounds.2])
    · rw [hN'_embedV_fst_inl]
  refine ⟨N', srcs', snks', θ_src, θ, hperf', hsrc', hsnk', ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [CylindricalNetwork.IsSource_def, hN'_embedV] at hv
    rcases v with u | (_ | _)
    · dsimp only [embedVF_raw] at hv
      by_cases hm : isOtherSink u
      · rw [ite_eq_left hm] at hv; linarith [N.hab]
      · rw [ite_eq_right hm] at hv
        obtain ⟨r, hr⟩ := hsrc_surj u.1 hv
        exact ⟨r, (hsrcs' r).trans (congrArg Sum.inl (Subtype.ext hr))⟩
    · change N.b + 1 / 2 = N.a at hv; linarith [N.hab]
    · change N.b + 1 = N.a at hv; linarith [N.hab]
  · intro v hv; rw [CylindricalNetwork.IsSink_def, hN'_embedV] at hv
    rcases v with u | (_ | _)
    · dsimp only [embedVF_raw] at hv
      by_cases hm : isOtherSink u
      · obtain ⟨j, hj⟩ := hsnk_surj u.1 hm
        have hj0 : j.val ≠ i.val := fun h ↦ u.2.1 (hj.symm.trans (congrArg snks (Fin.ext h)))
        have hj1 : j.val ≠ i.val + 1 :=
          fun h ↦ u.2.2 (hj.symm.trans (congrArg snks (Fin.ext h)))
        by_cases hlt : j.val < i.val
        · refine ⟨⟨j.val, by omega⟩, ?_⟩
          rw [hsnks']; dsimp only [snksFun]; rw [dite_eq_left hlt]
          exact congrArg Sum.inl (Subtype.ext hj)
        · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          rw [hsnks']; dsimp only [snksFun]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          apply congrArg Sum.inl; apply Subtype.ext; dsimp only
          rw [show (⟨j.val - 1 + 1, _⟩ : Fin (n + 2)) = j from Fin.ext (by dsimp only; omega)]
          exact hj
      · rw [ite_eq_right hm] at hv; linarith [(N.embedV u.1).2.2.2]
    · change N.b + 1 / 2 = N.b + 1 at hv; linarith
    · refine ⟨i, ?_⟩
      rw [hsnks']; dsimp only [snksFun]; rw [dite_eq_right (by omega), dite_eq_left rfl]
  · intro r₁ r₂ hlt
    rw [hsrcs', hsrcs', hN'_embedV_fst_inl, hN'_embedV_fst_inl]
    exact hinc_s r₁ r₂ hlt
  · intro j₁ j₂ hlt
    rw [hsnk'_arg j₁, hsnk'_arg j₂]
    have hjlt : j₁.val < j₂.val := hlt
    rcases lt_trichotomy j₁.val i.val with h1lt | h1eq | h1gt <;>
      rcases lt_trichotomy j₂.val i.val with h2lt | h2eq | h2gt <;> try omega
    · rw [ite_eq_left h1lt, ite_eq_left h2lt]
      have hs := hsep_α ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩ (Fin.lt_def.mpr hjlt); linarith
    · rw [ite_eq_left h1lt, ite_eq_right (by omega), ite_eq_left h2eq]
      have hs := hsep_α ⟨j₁.val, by omega⟩ i₀ (Fin.lt_def.mpr h1lt); linarith
    · rw [ite_eq_left h1lt, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hs := hsep_α ⟨j₁.val, by omega⟩ ⟨j₂.val + 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega))
      linarith
    · rw [ite_eq_right (by omega), ite_eq_left h1eq, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      have hs := hsep_α i₁ ⟨j₂.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only [i₁]; omega))
      linarith
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      have hs := hsep_α ⟨j₁.val + 1, by omega⟩ ⟨j₂.val + 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega))
      linarith
  · refine Matrix.ext fun r j ↦ ?_
    rw [colJoin_apply, hmat]
    simp only [CylindricalNetwork.boundaryMatrix_apply]
    rw [hsnks']; dsimp only [snksFun]
    rcases lt_trichotomy j.val i.val with hlt | heq_i | hgt
    · rw [ite_eq_left hlt, dite_eq_left hlt, hsrcs', hbm_keep]
    · rw [ite_eq_right (by omega), ite_eq_left heq_i, dite_eq_right (by omega),
          dite_eq_left heq_i]
      have hsjoin_ns : ¬ N'.IsSource (Sum.inr true) := by
        rw [CylindricalNetwork.IsSource_def, hN'_embedV]; change ¬ (N.b + 1 = N.a); linarith [N.hab]
      have hvjoin_ns : ¬ N'.IsSource (Sum.inr false) := by
        rw [CylindricalNetwork.IsSource_def, hN'_embedV]; change ¬ (N.b + 1 / 2 = N.a)
        linarith [N.hab]
      rw [boundaryMeasurement_eq_sum_inEdges N' (srcs' r) (Sum.inr true) (hsrc' r) hsjoin_ns]
      have hfilt_s : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.dst e = Sum.inr true) =
          {Sum.inr ()} := by
        ext x; cases x with
        | inl e =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              reduceCtorEq, iff_false, hdst_iff, dstF]
            split_ifs <;> simp
        | inr u => cases u; simp [hdst_iff, dstF]
      rw [hfilt_s, Finset.sum_singleton]
      change _ = N'.boundaryMeasurement (srcs' r) (Sum.inr false) * (1 : ℝ)
      rw [mul_one,
        boundaryMeasurement_eq_sum_inEdges N' (srcs' r) (Sum.inr false) (hsrc' r) hvjoin_ns]
      have hfilt_v : (Finset.univ.filter fun e : N.E ⊕ Unit ↦ N'.dst e = Sum.inr false) =
          {Sum.inl e₀_in, Sum.inl e₁_in} := by
        ext x; cases x with
        | inl e =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Sum.inl.injEq, hdst_iff, dstF]
            split_ifs with h0 h1
            · exact ⟨fun _ ↦ Or.inl (he₀_uniq e h0), fun _ ↦ rfl⟩
            · exact ⟨fun _ ↦ Or.inr (he₁_uniq e h1), fun _ ↦ rfl⟩
            · simp only [false_iff, not_or]
              exact ⟨fun h ↦ h0 (h ▸ he₀_dst), fun h ↦ h1 (h ▸ he₁_dst)⟩
        | inr _ => simp [hdst_iff, dstF]
      rw [hfilt_v, Finset.sum_pair (fun h ↦ he01_ne (Sum.inl.inj h)), hsrcs']
      change _ =
        N'.boundaryMeasurement (Sum.inl ⟨srcs r, hsrcs_keep r⟩)
            (Sum.inl ⟨N.src e₀_in, hsrc_keep e₀_in⟩) * (N.weight e₀_in : ℝ) +
          N'.boundaryMeasurement (Sum.inl ⟨srcs r, hsrcs_keep r⟩)
            (Sum.inl ⟨N.src e₁_in, hsrc_keep e₁_in⟩) * (N.weight e₁_in : ℝ)
      rw [hbm_keep, hbm_keep]
      have h0_ns : ¬ N.IsSource (snks i₀) := fun hs ↦ N.hab.ne (hs.symm.trans (hsnk i₀))
      have h1_ns : ¬ N.IsSource (snks i₁) := fun hs ↦ N.hab.ne (hs.symm.trans (hsnk i₁))
      have hbm0 : N.boundaryMeasurement (srcs r) (snks i₀) =
          N.boundaryMeasurement (srcs r) (N.src e₀_in) * (N.weight e₀_in : ℝ) := by
        rw [boundaryMeasurement_eq_sum_inEdges N (srcs r) (snks i₀) (hsrc r) h0_ns]
        have hf0 : (Finset.univ.filter fun e : N.E ↦ N.dst e = snks i₀) = {e₀_in} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ he₀_uniq e h, fun h ↦ h ▸ he₀_dst⟩
        rw [hf0, Finset.sum_singleton]
      have hbm1 : N.boundaryMeasurement (srcs r) (snks i₁) =
          N.boundaryMeasurement (srcs r) (N.src e₁_in) * (N.weight e₁_in : ℝ) := by
        rw [boundaryMeasurement_eq_sum_inEdges N (srcs r) (snks i₁) (hsrc r) h1_ns]
        have hf1 : (Finset.univ.filter fun e : N.E ↦ N.dst e = snks i₁) = {e₁_in} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ he₁_uniq e h, fun h ↦ h ▸ he₁_dst⟩
        rw [hf1, Finset.sum_singleton]
      rw [← hbm0, ← hbm1]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), hsrcs', hbm_keep]

/-- Every matrix positively constructible from `I_m` (`IsPosConstructibleFrom`, `0 < a`) is
realized by a perfect cylindrical network (`HasPerfectCollarNetwork`). -/
theorem hasPerfectCollarNetwork_of_isPosConstructibleFrom_one {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hcons : IsPosConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ)) :
    HasPerfectCollarNetwork M := by
  have hstep_pres : ∀ {n₁ n₂ : ℕ} {A : Matrix (Fin m) (Fin n₁) ℝ}
      {B : Matrix (Fin m) (Fin n₂) ℝ},
      IsPosConstructibleFrom B A → HasPerfectCollarNetwork A → HasPerfectCollarNetwork B := by
    intro n₁ n₂ A B hAB hA
    induction hAB with
    | refl => exact hA
    | step hstep _ ih =>
        apply ih
        cases hstep with
        | join M' i => exact hA.colJoin i
        | double M' i => exact hA.colDouble i
        | shift M' => exact hA.shift
        | rescale M' i ha => exact hA.colRescale_pos i ha
  exact hstep_pres hcons (hasPerfectCollarNetwork_one m)

/-- **Lemma 2.7 (repaired for isolated boundary vertices)**:
Every cylindrical network `N` without isolated boundary vertices
(`∀ v, (N.IsSource v ∨ N.IsSink v) → 0 < N.degree v`), together with any coherent ordering
`(srcs, snks)` of all its sources and sinks, can be represented by a perfect cylindrical network
`N'` (`N'.IsPerfect`) on a cylinder such that `N` and `N'` have the exact same boundary measurement
matrix (`N'.boundaryMatrix srcs' snks' = N.boundaryMatrix srcs snks`). -/
theorem lem_perfect_networks {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (hsnk : ∀ j : Fin n, N.IsSink (snks j))
    (hsrc_surj : ∀ v : N.V, N.IsSource v → v ∈ Set.range srcs)
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (hcoh : N.IsCoherentBoundaryOrder srcs snks)
    (hnoniso : ∀ v : N.V, (N.IsSource v ∨ N.IsSink v) → 0 < N.degree v) :
    ∃ (N' : CylindricalNetwork) (srcs' : Fin m ↪ N'.V) (snks' : Fin n ↪ N'.V),
      N'.IsPerfect ∧
      (∀ i : Fin m, N'.IsSource (srcs' i)) ∧
      (∀ j : Fin n, N'.IsSink (snks' j)) ∧
      (∀ v : N'.V, N'.IsSource v → v ∈ Set.range srcs') ∧
      (∀ v : N'.V, N'.IsSink v → v ∈ Set.range snks') ∧
      N'.IsCoherentBoundaryOrder srcs' snks' ∧
      N'.boundaryMatrix srcs' snks' = N.boundaryMatrix srcs snks := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `m = 0`: non-isolation forces `IsEmpty N.E`, `IsEmpty N.V`, and `n = 0`
    have hE_emp : IsEmpty N.E := by
      refine ⟨fun e₀ ↦ ?_⟩
      obtain ⟨⟨u, hu_src, _⟩, _⟩ := exists_live_source_and_sink_of_edge N e₀
      obtain ⟨i, _⟩ := hsrc_surj u hu_src
      exact i.elim0
    have hn0 : n = 0 := by
      by_contra hne
      have hj0 : Fin n := ⟨0, Nat.pos_of_ne_zero hne⟩
      have hd := hnoniso (snks hj0) (Or.inr (hsnk hj0))
      have hin0 : N.inDegree (snks hj0) = 0 := by
        rw [CylindricalNetwork.inDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e; exact isEmptyElim e
      have hout0 : N.outDegree (snks hj0) = 0 := by
        rw [CylindricalNetwork.outDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e; exact isEmptyElim e
      rw [CylindricalNetwork.degree_def, hin0, hout0] at hd
      omega
    subst hn0
    let N' := identityNetwork 0
    let srcs' : Fin 0 ↪ N'.V := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    let snks' : Fin 0 ↪ N'.V := ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    refine ⟨N', srcs', snks', identityNetwork_isPerfect 0,
      fun i ↦ i.elim0, fun j ↦ j.elim0,
      fun v _ ↦ by cases v with | inl r => exact r.elim0 | inr r => exact r.elim0,
      fun v _ ↦ by cases v with | inl r => exact r.elim0 | inr r => exact r.elim0,
      ⟨0, 0, Or.inl ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩⟩,
      Matrix.ext fun i ↦ i.elim0⟩
  · have hpos := isPosConstructibleFrom_one_of_nonIsolated hm N srcs snks
      hsrc hsnk hsrc_surj hsnk_surj hcoh hnoniso
    obtain ⟨N', srcs', snks', θ_s, θ_t, hperf', hsrc', hsnk', hsrc'_surj, hsnk'_surj,
      hinc_s, hinc_t, hmat'⟩ :=
      hasPerfectCollarNetwork_of_isPosConstructibleFrom_one hpos
    exact ⟨N', srcs', snks', hperf', hsrc', hsnk', hsrc'_surj, hsnk'_surj,
      ⟨θ_s, θ_t, Or.inl ⟨hinc_s, hinc_t⟩⟩, hmat'.symm⟩

end PerfectCollarJoin

end Papers.arxiv_2503_19275
