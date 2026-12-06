module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Czaja, Stefanie Sonner, "A
   panoramic view of exponential attractors", arXiv:2506.10388,
   https://arxiv.org/abs/2506.10388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure
public import PaperLib.Dynamics.Semigroup.PrecompactPseudometric
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2506_10388.DiscreteCriteria

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Quasi-Stable Semigroups, Fundamental Covering Lemma, and $\alpha$-Contractions

This module formalizes Section 3 and Section 10 (`\label{sec:FC}`,
lines 1800–1805) of R. Czaja and S. Sonner, *A panoramic view of exponential attractors*
(arXiv:2506.10388), uniformly over general additive time monoids `𝒯` and scalar fields
`{𝕜 : Type*} [RCLike 𝕜]` (`ℝ` or `ℂ`):
1. Total-boundedness equivalence for sequentially precompact pseudometrics, maximal
   $\varepsilon$-distinguishable cardinalities $m_\rho(F, \varepsilon)$, and Remark 3.1 finiteness,
   positivity, monotonicity, and maximal-net attainment.
2. Conditional capacity $c_\rho(A, \varepsilon, \mu)$, internal-subset characterization of
   `Metric.HasDiamCover`, two-scale diameter-cover refinement, the Chueshov–Lasiecka covering
   inequality, and the iterative `HasIteratedBallCover` engine.
3. Compact seminorms, closed-unit-ball capacity $\mathfrak{m}_Z(\delta)$, quasi-stable
semigroups, Lipschitz iterate estimates, the
   iterated ball-covering theorem, downstream discrete-attractor assembly
   helpers, and $T$-discrete exponential attractors for quasi-stable semigroups.
4. Kuratowski $\alpha$-contraction and asymptotic compactness of quasi-stable semigroups, together
   with `[Nontrivial]` positive and infinite-dimensional `ℓ^∞(ℕ, ℝ)` negative witnesses.

## Main declarations

* `Papers.arxiv_2506_10388.isPrecompactPseudometricOn_iff_finite_ball_cover`,
  `Papers.arxiv_2506_10388.eDistinguishableCard`,
  `Papers.arxiv_2506_10388.distinguishableCard`,
  `Papers.arxiv_2506_10388.exists_finset_card_eq_distinguishableCard`: total-boundedness
  equivalence and maximal $\varepsilon$-distinguishable subsets.
* `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup`,
  `Papers.arxiv_2506_10388.diamCoveringNumber_image_le_of_diam_image_le`,
  `Papers.arxiv_2506_10388.diamCoveringNumber_image_le_mul_diamRestrictedDistinguishableSup`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_step_diamCoveringNumber`: conditional capacity
  $c_\rho(A, \varepsilon, \mu)$, two-scale refinement, covering inequality, and iterative engine.
* `Papers.arxiv_2506_10388.IsCompactSeminorm`,
  `Papers.arxiv_2506_10388.seminormUnitBallCapacity`,
  `Papers.arxiv_2506_10388.IsQuasiStableWith`, `Papers.arxiv_2506_10388.IsQuasiStableOn`,
  `Papers.arxiv_2506_10388.hasIteratedBallCover_of_isQuasiStableOn`,
  `exists_isDiscreteExponentialAttractor_of_asymptoticallyClosed_or_isClosed`,
  `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isQuasiStableOn`: compact
  seminorms, quasi-stability, iterated ball covers, and $T$-discrete exponential attractors.
* `Papers.arxiv_2506_10388.IsQuasiStableOn.eKuratowskiMeasure_image_le`,
  `Papers.arxiv_2506_10388.IsQuasiStableOn.kuratowskiMeasure_image_le`,
  `Papers.arxiv_2506_10388.IsQuasiStableOn.isAlphaContractionOn`,
  `Papers.arxiv_2506_10388.IsQuasiStableOn.tendsto_kuratowskiMeasure_zero`,
  `Papers.arxiv_2506_10388.IsQuasiStableOn.isAsymptoticallyCompactSemigroup`: Kuratowski
  $\alpha$-contraction and asymptotic compactness of quasi-stable semigroups.

## Source correspondence

* `Czaja-Sonner.tex`:
  * Section 3 (`\label{sec:QS}`, lines 606–639):
    `Papers.arxiv_2506_10388.isPrecompactPseudometricOn_iff_finite_ball_cover`,
    `Papers.arxiv_2506_10388.eDistinguishableCard`,
    `Papers.arxiv_2506_10388.distinguishableCard`,
    `Papers.arxiv_2506_10388.eDistinguishableCard_lt_top`,
    `Papers.arxiv_2506_10388.one_le_distinguishableCard`,
    `Papers.arxiv_2506_10388.distinguishableCard_mono`,
    `Papers.arxiv_2506_10388.exists_finset_card_eq_distinguishableCard`.
  * Section 3, Lemma 3.2 (`\label{lem:FUNDAMENTAL}`, lines 643–689):
    `Papers.arxiv_2506_10388.hasDiamCover_iff_subsets`,
    `Papers.arxiv_2506_10388.hasDiamCover_two_mul_iff_nonempty_subsets`,
    `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup`,
    `Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup_le_distinguishableCard`,
    `Papers.arxiv_2506_10388.diamCoveringNumber_image_le_of_diam_image_le`,
    `Papers.arxiv_2506_10388.diamCoveringNumber_image_le_mul_diamRestrictedDistinguishableSup`.
  * Section 3, Definition 3.3 (`\label{defn:QUASISTABILITY}`, lines 691–707) and Section 9
    (`\label{e:LIPTSEMK}`, lines 1740–1758):
    `Papers.arxiv_2506_10388.IsCompactSeminorm`,
    `Papers.arxiv_2506_10388.seminormUnitBallCapacity`,
    `Papers.arxiv_2506_10388.IsQuasiStableWith`, `Papers.arxiv_2506_10388.IsQuasiStableOn`,
    `Papers.arxiv_2506_10388.IsQuasiStableOn.exists_lipschitzOn`,
    `Papers.arxiv_2506_10388.IsQuasiStableOn.exists_dist_nsmul_le`.
  * Section 3, Theorem 3.4 (`\label{thm:QUASI}`, lines 709–765) and
    Theorem 3.5 (lines 769–775):
    `Papers.arxiv_2506_10388.hasIteratedBallCover_of_step_diamCoveringNumber`,
    `Papers.arxiv_2506_10388.hasIteratedBallCover_of_isQuasiStableOn`,
    `exists_isDiscreteExponentialAttractor_of_asymptoticallyClosed_or_isClosed`,
    `Papers.arxiv_2506_10388.exists_isDiscreteExponentialAttractor_of_isQuasiStableOn`.
  * Section 10 (`\label{sec:FC}`, lines 1800–1805):
    `Papers.arxiv_2506_10388.IsQuasiStableOn.eKuratowskiMeasure_image_le`,
    `Papers.arxiv_2506_10388.IsQuasiStableOn.kuratowskiMeasure_image_le`,
    `Papers.arxiv_2506_10388.IsQuasiStableOn.isAlphaContractionOn`,
    `Papers.arxiv_2506_10388.IsQuasiStableOn.tendsto_kuratowskiMeasure_zero`,
    `Papers.arxiv_2506_10388.IsQuasiStableOn.isAsymptoticallyCompactSemigroup`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology Bornology
open scoped NNReal ENNReal

namespace Papers.arxiv_2506_10388

open Metric Dynamics.Semigroup

/-! ### Precompact pseudometrics and $\varepsilon$-distinguishable subsets -/

section PrecompactAndDistinguishable

/-- A two-point functional `ρ : V → V → ℝ` is a sequentially precompact pseudometric on `A ⊆ V` if
and only if `ρ` satisfies the pseudometric axioms on `A` and `A` is totally bounded with respect to
`ρ`, i.e., for every `ε > 0` there is a finite subset `W ⊆ A` whose open `ρ`-balls cover `A`. -/
theorem isPrecompactPseudometricOn_iff_finite_ball_cover {V : Type*} {ρ : V → V → ℝ}
    {A : Set V} :
    IsPrecompactPseudometricOn ρ A ↔
      (∀ x ∈ A, ρ x x = 0) ∧ (∀ x ∈ A, ∀ y ∈ A, 0 ≤ ρ x y) ∧
        (∀ x ∈ A, ∀ y ∈ A, ρ x y = ρ y x) ∧
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ρ x z ≤ ρ x y + ρ y z) ∧
        ∀ ε > 0, ∃ W : Finset V, (W : Set V) ⊆ A ∧
          A ⊆ ⋃ x ∈ W, {y ∈ A | ρ y x < ε} := by
  rw [isPrecompactPseudometricOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hsymm ↦ and_congr_right fun htri ↦ ⟨fun hseq ε hε ↦ ?_, fun hcov u hu ↦ ?_⟩
  · classical
    by_contra hnot
    have hstep : ∀ W : {W : Finset V // (W : Set V) ⊆ A},
        ∃ y ∈ A, ∀ x ∈ W.1, ε ≤ ρ y x := fun W ↦ by
      by_contra hall; push Not at hall
      exact hnot ⟨W.1, W.2, fun y hyA ↦ let ⟨x, hxW, hyx⟩ := hall y hyA
        mem_iUnion₂.mpr ⟨x, hxW, hyA, hyx⟩⟩
    let Wseq : ℕ → {W : Finset V // (W : Set V) ⊆ A} :=
      Nat.rec ⟨∅, by simp⟩ fun _ W ↦
        ⟨insert (hstep W).choose W.1, by
          rw [Finset.coe_insert, insert_subset_iff]; exact ⟨(hstep W).choose_spec.1, W.2⟩⟩
    let u : ℕ → V := fun n ↦ (hstep (Wseq n)).choose
    have hu_mem : ∀ {k n : ℕ}, k < n → u k ∈ (Wseq n).1 := by
      intro k n hkn
      induction n with
      | zero => omega
      | succ n ih =>
        change u k ∈ insert (u n) (Wseq n).1
        exact (Nat.lt_succ_iff_lt_or_eq.mp hkn).elim
          (fun hlt ↦ Finset.mem_insert_of_mem (ih hlt)) (fun h ↦ h ▸ Finset.mem_insert_self _ _)
    rcases hseq u (fun n ↦ (hstep (Wseq n)).choose_spec.1) with ⟨φ, hφ, hcauchy⟩
    rcases hcauchy ε hε with ⟨N, hN⟩
    linarith [hN (N + 1) (Nat.le_succ N) N le_rfl,
      (hstep (Wseq (φ (N + 1)))).choose_spec.2 (u (φ N)) (hu_mem (hφ (Nat.lt_succ_self N)))]
  · classical
    have hrefine : ∀ (I : Set ℕ), I.Infinite → ∀ δ > 0,
        ∃ J : Set ℕ, J ⊆ I ∧ J.Infinite ∧ ∀ m ∈ J, ∀ n ∈ J, ρ (u m) (u n) < δ := by
      intro I hI δ hδ
      rcases hcov (δ / 2) (half_pos hδ) with ⟨W, hWA, hWcov⟩
      have hex_inf : ∃ x ∈ W, ({n ∈ I | ρ (u n) x < δ / 2}).Infinite := by
        by_contra hnone; push Not at hnone
        refine hI ((W.finite_toSet.biUnion fun x hx ↦ hnone x hx).subset fun n hnI ↦ ?_)
        rcases mem_iUnion₂.mp (hWcov (hu n)) with ⟨x, hxW, _, hux⟩
        exact mem_iUnion₂.mpr ⟨x, hxW, hnI, hux⟩
      rcases hex_inf with ⟨x, hxW, hJ_inf⟩
      refine ⟨{n ∈ I | ρ (u n) x < δ / 2}, fun _ hn ↦ hn.1, hJ_inf, fun m hm n hn ↦ ?_⟩
      have hxA : x ∈ A := hWA hxW
      linarith [htri (u m) (hu m) x hxA (u n) (hu n), hsymm x hxA (u n) (hu n), hm.2, hn.2]
    let seq : ℕ → {I : Set ℕ // I.Infinite} :=
      Nat.rec ⟨univ, infinite_univ⟩ fun j prev ↦
        let h := hrefine prev.1 prev.2 (1 / ((j : ℝ) + 1)) (by positivity)
        ⟨h.choose, h.choose_spec.2.1⟩
    have hanti : Antitone (fun k ↦ (seq k).1) := antitone_nat_of_succ_le fun k ↦
      (hrefine (seq k).1 (seq k).2 (1 / ((k : ℝ) + 1)) (by positivity)).choose_spec.1
    have hseq_diam : ∀ k, ∀ m ∈ (seq (k + 1)).1, ∀ n ∈ (seq (k + 1)).1,
        ρ (u m) (u n) < 1 / ((k : ℝ) + 1) := fun k ↦
      (hrefine (seq k).1 (seq k).2 (1 / ((k : ℝ) + 1)) (by positivity)).choose_spec.2.2
    have hgt_ex : ∀ (I : {I : Set ℕ // I.Infinite}) (b : ℕ), ∃ n ∈ I.1, b < n := fun I b ↦
      let ⟨n, hnI, hnb⟩ := (I.2.sdiff (finite_Iic b)).nonempty; ⟨n, hnI, not_le.mp hnb⟩
    let φ : ℕ → ℕ :=
      Nat.rec (seq 0).2.nonempty.some fun j prev ↦ (hgt_ex (seq (j + 1)) prev).choose
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      (hgt_ex (seq (j + 1)) (φ j)).choose_spec.2
    have hφ_mem : ∀ k, φ k ∈ (seq k).1 := fun k ↦ by
      cases k with
      | zero => exact (seq 0).2.nonempty.some_mem
      | succ j => exact (hgt_ex (seq (j + 1)) (φ j)).choose_spec.1
    refine ⟨φ, hφ_strict, fun ε hε ↦ ⟨⌈1 / ε⌉₊ + 1, fun m hm k hk ↦ ?_⟩⟩
    have h1 : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left
        (show 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil (1 / ε)]) hε.le
      rwa [mul_one_div_cancel hε.ne'] at hmul
    exact (hseq_diam ⌈1 / ε⌉₊ (φ m) (hanti hm (hφ_mem m)) (φ k) (hanti hk (hφ_mem k))).trans_le h1

variable {α : Type*}

/-- The extended maximal cardinality in `ℕ∞` of a finite `ε`-distinguishable subset `U ⊆ F` with
respect to `ρ : α → α → ℝ` (`ε ≤ ρ x y` for distinct `x, y ∈ U`). -/
noncomputable def eDistinguishableCard (ρ : α → α → ℝ) (ε : ℝ) (F : Set α) : ℕ∞ :=
  ⨆ (U : Finset α) (_ : (U : Set α) ⊆ F) (_ : (U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y),
    (U.card : ℕ∞)

lemma eDistinguishableCard_def :
    eDistinguishableCard (α := α) = fun ρ ε F ↦
      ⨆ (U : Finset α) (_ : (U : Set α) ⊆ F) (_ : (U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y),
        (U.card : ℕ∞) := rfl

@[grind =]
lemma eDistinguishableCard_apply (ρ : α → α → ℝ) (ε : ℝ) (F : Set α) :
    eDistinguishableCard ρ ε F =
      ⨆ (U : Finset α) (_ : (U : Set α) ⊆ F) (_ : (U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y),
        (U.card : ℕ∞) := rfl

/-- The natural-valued maximal cardinality $m_\rho(F, \varepsilon)$ of a finite
`ε`-distinguishable subset of `F` with respect to `ρ`. -/
noncomputable def distinguishableCard (ρ : α → α → ℝ) (ε : ℝ) (F : Set α) : ℕ :=
  (eDistinguishableCard ρ ε F).toNat

lemma distinguishableCard_def :
    distinguishableCard (α := α) = fun ρ ε F ↦ (eDistinguishableCard ρ ε F).toNat := rfl

@[grind =]
lemma distinguishableCard_apply (ρ : α → α → ℝ) (ε : ℝ) (F : Set α) :
    distinguishableCard ρ ε F = (eDistinguishableCard ρ ε F).toNat := rfl

lemma le_eDistinguishableCard_of_finset {ρ : α → α → ℝ} {ε : ℝ} {F : Set α} {U : Finset α}
    (hUF : (U : Set α) ⊆ F) (hsep : (U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) :
    (U.card : ℕ∞) ≤ eDistinguishableCard ρ ε F :=
  le_iSup₂_of_le U hUF (le_iSup_of_le hsep le_rfl)

@[simp, grind =]
lemma eDistinguishableCard_empty (ρ : α → α → ℝ) (ε : ℝ) :
    eDistinguishableCard ρ ε (∅ : Set α) = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun U hU ↦ iSup_le fun _ ↦ ?_)
  rw [subset_empty_iff, Finset.coe_eq_empty] at hU; simp [hU]

@[simp, grind =]
lemma distinguishableCard_empty (ρ : α → α → ℝ) (ε : ℝ) :
    distinguishableCard ρ ε (∅ : Set α) = 0 := by simp [distinguishableCard_apply]

lemma eDistinguishableCard_le_of_forall_finset {ρ : α → α → ℝ} {ε : ℝ} {F : Set α} {M : ℕ}
    (hM : ∀ U : Finset α, (U : Set α) ⊆ F →
      ((U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) → U.card ≤ M) :
    eDistinguishableCard ρ ε F ≤ (M : ℕ∞) :=
  iSup₂_le fun U hUF ↦ iSup_le fun hsep ↦ Nat.cast_le.mpr (hM U hUF hsep)

/-- Uniform upper bound criterion for `distinguishableCard`: if every finite `ε`-distinguishable
subset of `F` has size at most `M`, then `distinguishableCard ρ ε F ≤ M`. -/
theorem distinguishableCard_le_of_forall_finset {ρ : α → α → ℝ} {ε : ℝ} {F : Set α} {M : ℕ}
    (hM : ∀ U : Finset α, (U : Set α) ⊆ F →
      ((U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) → U.card ≤ M) :
    distinguishableCard ρ ε F ≤ M :=
  (ENat.toNat_le_toNat (eDistinguishableCard_le_of_forall_finset hM)
    (ENat.natCast_ne_top M)).trans_eq (ENat.toNat_natCast M)

/-- Real upper bound criterion for `distinguishableCard`: if `0 ≤ B` and every finite
`ε`-distinguishable subset of `F` has `(U.card : ℝ) ≤ B`, then
`(distinguishableCard ρ ε F : ℝ) ≤ B`. -/
theorem distinguishableCard_real_le_of_forall_finset {ρ : α → α → ℝ} {ε B : ℝ} {F : Set α}
    (hB : 0 ≤ B) (hU : ∀ U : Finset α, (U : Set α) ⊆ F →
      ((U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) → (U.card : ℝ) ≤ B) :
    (distinguishableCard ρ ε F : ℝ) ≤ B :=
  (Nat.cast_le.mpr (distinguishableCard_le_of_forall_finset fun U hUF hsep ↦
    Nat.le_floor (hU U hUF hsep))).trans (Nat.floor_le hB)

/-- For any subset `F ⊆ A` of a precompact pseudometric space `(A, ρ)` and any `ε > 0`, the
extended `ε`-distinguishable cardinality `eDistinguishableCard ρ ε F` is strictly finite. -/
theorem eDistinguishableCard_lt_top {ρ : α → α → ℝ} {A F : Set α}
    (hρ : IsPrecompactPseudometricOn ρ A) (hFA : F ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    eDistinguishableCard ρ ε F < ⊤ := by
  rcases (isPrecompactPseudometricOn_iff_finite_ball_cover.mp hρ).2.2.2.2 (ε / 2) (half_pos hε) with
    ⟨W, hWA, hWcov⟩
  refine (eDistinguishableCard_le_of_forall_finset (M := W.card) fun U hUF hsep ↦ ?_).trans_lt
    (ENat.natCast_lt_top W.card)
  classical
  choose f hf using fun u : U ↦ show ∃ w : W, ρ u.1 w.1 < ε / 2 from
    let ⟨w, hwW, _, huw⟩ := mem_iUnion₂.mp (hWcov (hFA (hUF u.2))); ⟨⟨w, hwW⟩, huw⟩
  have hinj : Function.Injective f := fun u₁ u₂ heq ↦ by
    by_contra hne
    have hge : ε ≤ ρ u₁.1 u₂.1 := hsep u₁.2 u₂.2 fun h ↦ hne (Subtype.ext h)
    have hu₁A := hFA (hUF u₁.2); have hu₂A := hFA (hUF u₂.2); have hwA := hWA (f u₁).2
    have h2 : ρ (f u₁).1 u₂.1 < ε / 2 := by rw [hρ.symm hwA hu₂A, heq]; exact hf u₂
    linarith [hρ.triangle hu₁A hwA hu₂A, hf u₁]
  simpa using Fintype.card_le_of_injective f hinj

/-- On a precompact pseudometric space `(A, ρ)` with `F ⊆ A` and `ε > 0`, coercing
`distinguishableCard ρ ε F` to `ℕ∞` recovers `eDistinguishableCard ρ ε F`. -/
theorem coe_distinguishableCard {ρ : α → α → ℝ} {A F : Set α}
    (hρ : IsPrecompactPseudometricOn ρ A) (hFA : F ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    (distinguishableCard ρ ε F : ℕ∞) = eDistinguishableCard ρ ε F :=
  ENat.natCast_toNat (eDistinguishableCard_lt_top hρ hFA hε).ne

/-- Every finite `ε`-distinguishable subset `U ⊆ F` in a precompact pseudometric space `(A, ρ)`
(`F ⊆ A`, `ε > 0`) satisfies `U.card ≤ distinguishableCard ρ ε F`. -/
theorem card_le_distinguishableCard_of_finset {ρ : α → α → ℝ} {A F : Set α}
    (hρ : IsPrecompactPseudometricOn ρ A) (hFA : F ⊆ A) {ε : ℝ} (hε : 0 < ε) {U : Finset α}
    (hUF : (U : Set α) ⊆ F) (hsep : (U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) :
    U.card ≤ distinguishableCard ρ ε F := by
  rw [← Nat.cast_le (α := ℕ∞), coe_distinguishableCard hρ hFA hε]
  exact le_eDistinguishableCard_of_finset hUF hsep

/-- On a precompact pseudometric space `(A, ρ)`, every nonempty subset `F ⊆ A` satisfies
`1 ≤ distinguishableCard ρ ε F` for all `ε > 0`. -/
theorem one_le_distinguishableCard {ρ : α → α → ℝ} {A F : Set α}
    (hρ : IsPrecompactPseudometricOn ρ A) (hFA : F ⊆ A) (hF : F.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ distinguishableCard ρ ε F := by
  rcases hF with ⟨x₀, hx₀⟩
  simpa using card_le_distinguishableCard_of_finset hρ hFA hε (U := {x₀})
    (by simpa using hx₀) (by simp)

/-- Subset monotonicity `distinguishableCard ρ ε F ≤ distinguishableCard ρ ε A` when `(A, ρ)` is
precompact, `F ⊆ A`, and `ε > 0`. -/
theorem distinguishableCard_mono {ρ : α → α → ℝ} {F A : Set α}
    (hρ : IsPrecompactPseudometricOn ρ A) (hFA : F ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    distinguishableCard ρ ε F ≤ distinguishableCard ρ ε A :=
  distinguishableCard_le_of_forall_finset fun _ hUF hsep ↦
    card_le_distinguishableCard_of_finset hρ Subset.rfl hε (hUF.trans hFA) hsep

/-- Attainment of `distinguishableCard ρ ε F` on a precompact pseudometric space `(A, ρ)` (`F ⊆ A`,
`ε > 0`) by a maximal finite `ε`-distinguishable subset `U ⊆ F` whose open `ρ`-balls cover `F`. -/
theorem exists_finset_card_eq_distinguishableCard {ρ : α → α → ℝ} {A F : Set α}
    (hρ : IsPrecompactPseudometricOn ρ A) (hFA : F ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Finset α, (U : Set α) ⊆ F ∧ ((U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) ∧
      U.card = distinguishableCard ρ ε F ∧ F ⊆ ⋃ x ∈ U, {y ∈ F | ρ x y < ε} := by
  classical
  let m : ℕ := distinguishableCard ρ ε F
  have hcoe : (m : ℕ∞) = eDistinguishableCard ρ ε F := coe_distinguishableCard hρ hFA hε
  have hex_U : ∃ U : Finset α, (U : Set α) ⊆ F ∧
      ((U : Set α).Pairwise fun x y ↦ ε ≤ ρ x y) ∧ U.card = m := by
    rcases m.eq_zero_or_pos with hm0 | hmp
    · exact ⟨∅, by simp, by simp, by simp [hm0]⟩
    · have hlt : ((m - 1 : ℕ) : ℕ∞) < eDistinguishableCard ρ ε F := by
        rw [← hcoe]; exact_mod_cast Nat.sub_lt hmp zero_lt_one
      rw [eDistinguishableCard_apply, lt_iSup_iff] at hlt
      rcases hlt with ⟨U, hlt⟩; rw [lt_iSup_iff] at hlt; rcases hlt with ⟨hUF, hlt⟩
      rw [lt_iSup_iff] at hlt; rcases hlt with ⟨hsep, hcard⟩
      have hgt : m - 1 < U.card := by exact_mod_cast hcard
      have hle : U.card ≤ m := card_le_distinguishableCard_of_finset hρ hFA hε hUF hsep
      exact ⟨U, hUF, hsep, by omega⟩
  rcases hex_U with ⟨U, hUF, hsep, hcard⟩
  refine ⟨U, hUF, hsep, hcard, fun y hyF ↦ ?_⟩
  by_contra hncov
  have hge : ∀ x ∈ U, ε ≤ ρ x y := fun x hxU ↦
    not_lt.mp fun hlt ↦ hncov (mem_iUnion₂.mpr ⟨x, hxU, hyF, hlt⟩)
  have hyU : y ∉ U := fun hy_in ↦ by linarith [hge y hy_in, hρ.self_eq_zero (hFA hyF)]
  have hU'_sub : ((insert y U : Finset α) : Set α) ⊆ F := by
    rw [Finset.coe_insert, insert_subset_iff]; exact ⟨hyF, hUF⟩
  have hU'_sep : ((insert y U : Finset α) : Set α).Pairwise fun a b ↦ ε ≤ ρ a b := by
    rw [Finset.coe_insert, pairwise_insert]
    exact ⟨hsep, fun x hxU _ ↦
      ⟨by rw [hρ.symm (hFA hyF) (hFA (hUF hxU))]; exact hge x hxU, hge x hxU⟩⟩
  have hle := card_le_distinguishableCard_of_finset hρ hFA hε hU'_sub hU'_sep
  rw [Finset.card_insert_of_notMem hyU, hcard] at hle
  exact (Nat.lt_succ_self m).not_ge hle

end PrecompactAndDistinguishable

/-! ### Conditional capacity $c_\rho(A, \varepsilon, \mu)$ and Fundamental Covering Lemma -/

section FundamentalCovering

variable {V W : Type*} [PseudoMetricSpace V] [PseudoMetricSpace W]

/-- The diameter-restricted distinguishable supremum
$c_\rho(A, \varepsilon, \mu) = \sup \{ m_\rho(F, \mu) \mid \emptyset \ne F \subseteq A,\
\mathrm{IsBounded}\ F,\ \mathrm{diam}^V(F) \le 2\varepsilon \}$. -/
noncomputable def diamRestrictedDistinguishableSup (ρ : V → V → ℝ) (A : Set V) (ε μ : ℝ) : ℕ :=
  sSup ((distinguishableCard ρ μ) ''
    {F : Set V | F.Nonempty ∧ F ⊆ A ∧ IsBounded F ∧ Metric.diam F ≤ 2 * ε})

lemma diamRestrictedDistinguishableSup_def :
    diamRestrictedDistinguishableSup (V := V) = fun ρ A ε μ ↦
      sSup ((distinguishableCard ρ μ) ''
        {F : Set V | F.Nonempty ∧ F ⊆ A ∧ IsBounded F ∧ Metric.diam F ≤ 2 * ε}) := rfl

@[grind =]
lemma diamRestrictedDistinguishableSup_apply (ρ : V → V → ℝ) (A : Set V) (ε μ : ℝ) :
    diamRestrictedDistinguishableSup ρ A ε μ =
      sSup ((distinguishableCard ρ μ) ''
        {F : Set V | F.Nonempty ∧ F ⊆ A ∧ IsBounded F ∧ Metric.diam F ≤ 2 * ε}) := rfl

/-- Upper bound criterion for `diamRestrictedDistinguishableSup`: if every nonempty bounded subset
`F ⊆ A` of diameter at most `2 * ε` satisfies `distinguishableCard ρ μ F ≤ M`, then
`diamRestrictedDistinguishableSup ρ A ε μ ≤ M`. -/
theorem diamRestrictedDistinguishableSup_le {ρ : V → V → ℝ} {A : Set V} {ε μ : ℝ} {M : ℕ}
    (h : ∀ F : Set V, F.Nonempty → F ⊆ A → IsBounded F → Metric.diam F ≤ 2 * ε →
      distinguishableCard ρ μ F ≤ M) :
    diamRestrictedDistinguishableSup ρ A ε μ ≤ M := by
  rw [diamRestrictedDistinguishableSup_apply]
  set S : Set ℕ := (distinguishableCard ρ μ) ''
    {F : Set V | F.Nonempty ∧ F ⊆ A ∧ IsBounded F ∧ Metric.diam F ≤ 2 * ε}
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, csSup_empty]; exact Nat.zero_le M
  · refine csSup_le hne ?_
    rintro _ ⟨F, ⟨hF_ne, hFA, hF_bdd, hF_diam⟩, rfl⟩
    exact h F hF_ne hFA hF_bdd hF_diam

/-- Real upper bound criterion for `diamRestrictedDistinguishableSup`: if `0 ≤ B` and every
nonempty bounded `F ⊆ A` with `diam F ≤ 2 * ε` has `(distinguishableCard ρ μ F : ℝ) ≤ B`, then
`(diamRestrictedDistinguishableSup ρ A ε μ : ℝ) ≤ B`. -/
theorem diamRestrictedDistinguishableSup_real_le {ρ : V → V → ℝ} {A : Set V} {ε μ B : ℝ}
    (hB : 0 ≤ B) (h : ∀ F : Set V, F.Nonempty → F ⊆ A → IsBounded F → Metric.diam F ≤ 2 * ε →
      (distinguishableCard ρ μ F : ℝ) ≤ B) :
    (diamRestrictedDistinguishableSup ρ A ε μ : ℝ) ≤ B :=
  (Nat.cast_le.mpr (diamRestrictedDistinguishableSup_le fun F hF_ne hFA hF_bdd hF_diam ↦
    Nat.le_floor (h F hF_ne hFA hF_bdd hF_diam))).trans (Nat.floor_le hB)

/-- Global upper bound `diamRestrictedDistinguishableSup ρ A ε μ ≤ distinguishableCard ρ μ A`
on a precompact pseudometric space `(A, ρ)` for `μ > 0`. -/
theorem diamRestrictedDistinguishableSup_le_distinguishableCard {ρ : V → V → ℝ} {A : Set V}
    (hρ : IsPrecompactPseudometricOn ρ A) (ε : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    diamRestrictedDistinguishableSup ρ A ε μ ≤ distinguishableCard ρ μ A :=
  diamRestrictedDistinguishableSup_le fun _ _ hFA _ _ ↦ distinguishableCard_mono hρ hFA hμ

/-- Any nonempty bounded subset `F ⊆ A` of diameter at most `2 * ε` satisfies
`distinguishableCard ρ μ F ≤ diamRestrictedDistinguishableSup ρ A ε μ` when `(A, ρ)` is precompact
and `μ > 0`. -/
theorem le_diamRestrictedDistinguishableSup {ρ : V → V → ℝ} {A F : Set V}
    (hρ : IsPrecompactPseudometricOn ρ A) {ε μ : ℝ} (hμ : 0 < μ)
    (hF_ne : F.Nonempty) (hFA : F ⊆ A) (hF_bdd : IsBounded F) (hF_diam : Metric.diam F ≤ 2 * ε) :
    distinguishableCard ρ μ F ≤ diamRestrictedDistinguishableSup ρ A ε μ := by
  refine le_csSup ⟨distinguishableCard ρ μ A, ?_⟩ ⟨F, ⟨hF_ne, hFA, hF_bdd, hF_diam⟩, rfl⟩
  rintro _ ⟨G, ⟨_, hGA, _, _⟩, rfl⟩
  exact distinguishableCard_mono hρ hGA hμ

/-- Positivity `1 ≤ diamRestrictedDistinguishableSup ρ A ε μ` when `A` is nonempty, `(A, ρ)` is
precompact, `0 ≤ ε`, and `0 < μ`. -/
theorem one_le_diamRestrictedDistinguishableSup {ρ : V → V → ℝ} {A : Set V}
    (hA : A.Nonempty) (hρ : IsPrecompactPseudometricOn ρ A) {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 < μ) :
    1 ≤ diamRestrictedDistinguishableSup ρ A ε μ := by
  rcases hA with ⟨x₀, hx₀⟩
  exact (one_le_distinguishableCard hρ (singleton_subset_iff.mpr hx₀) (singleton_nonempty x₀)
    hμ).trans (le_diamRestrictedDistinguishableSup hρ hμ (singleton_nonempty x₀)
      (singleton_subset_iff.mpr hx₀) isBounded_singleton (by simp [hε]))

/-- Internal-subset characterization of `Metric.HasDiamCover`: `Metric.HasDiamCover r B n` holds
if and only if `B` is the union of `n` bounded subsets `F i ⊆ B` of diameter at most `r`. -/
theorem hasDiamCover_iff_subsets {r : ℝ} {B : Set V} {n : ℕ} :
    Metric.HasDiamCover r B n ↔
      ∃ F : Fin n → Set V, B = (⋃ i, F i) ∧
        ∀ i, F i ⊆ B ∧ IsBounded (F i) ∧ Metric.diam (F i) ≤ r := by
  rw [Metric.hasDiamCover_iff]
  refine ⟨fun ⟨U, hU_cov, hU_diam⟩ ↦ ⟨fun i ↦ U i ∩ B, Subset.antisymm (fun x hxB ↦ ?_)
    (iUnion_subset fun _ ↦ inter_subset_right), fun i ↦ ⟨inter_subset_right,
      (hU_diam i).1.subset inter_subset_left,
      (Metric.diam_mono inter_subset_left (hU_diam i).1).trans (hU_diam i).2⟩⟩,
    fun ⟨F, hF_eq, hF⟩ ↦ ⟨F, hF_eq.subset, fun i ↦ ⟨(hF i).2.1, (hF i).2.2⟩⟩⟩
  rcases mem_iUnion.mp (hU_cov hxB) with ⟨i, hxi⟩
  exact mem_iUnion.mpr ⟨i, hxi, hxB⟩

/-- Nonempty-subset characterization of `Metric.HasDiamCover`: for nonempty `B ⊆ V` and `0 ≤ ε`,
`Metric.HasDiamCover (2 * ε) B n` holds if and only if `B` is the union of `n` nonempty bounded
subsets `F i ⊆ B` of diameter at most `2 * ε`. -/
theorem hasDiamCover_two_mul_iff_nonempty_subsets {B : Set V} (hB : B.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) {n : ℕ} :
    Metric.HasDiamCover (2 * ε) B n ↔
      ∃ F : Fin n → Set V, B = (⋃ i, F i) ∧
        ∀ i, (F i).Nonempty ∧ F i ⊆ B ∧ IsBounded (F i) ∧ Metric.diam (F i) ≤ 2 * ε := by
  rw [hasDiamCover_iff_subsets]
  refine ⟨fun ⟨G, hG_eq, hG⟩ ↦ ?_, fun ⟨F, hF_eq, hF⟩ ↦ ⟨F, hF_eq, fun i ↦ (hF i).2⟩⟩
  classical
  rcases hB with ⟨x₀, hx₀⟩
  refine ⟨fun i ↦ if (G i).Nonempty then G i else {x₀}, Subset.antisymm (fun x hxB ↦ ?_)
    (iUnion_subset fun i ↦ ?_), fun i ↦ ?_⟩
  · rw [hG_eq] at hxB; rcases mem_iUnion.mp hxB with ⟨i, hxi⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    split_ifs with hne; · exact hxi
    · exact (hne ⟨x, hxi⟩).elim
  · split_ifs; · exact (hG i).1
    · exact singleton_subset_iff.mpr hx₀
  · dsimp only; split_ifs with hne
    · exact ⟨hne, hG i⟩
    · exact ⟨singleton_nonempty x₀, singleton_subset_iff.mpr hx₀, isBounded_singleton,
        by simp [hε]⟩

/-- **Two-scale diameter-cover refinement**: if `(A, ρ)` is a precompact pseudometric space,
`0 < ε`, `0 < μ`, `0 ≤ r'`, `A` admits a diameter-`(2 * ε)` cover of size `n`, and every bounded
`C ⊆ A` with `diam C ≤ 2 * ε` and `ρ`-diameter at most `2 * μ` maps under `f` to a bounded set of
diameter at most `2 * r'`, then `f '' A` admits a diameter-`(2 * r')` cover of size
`n * diamRestrictedDistinguishableSup ρ A ε μ`. -/
theorem hasDiamCover_image_mul_diamRestrictedDistinguishableSup {f : V → W} {ρ : V → V → ℝ}
    {A : Set V} (hρ : IsPrecompactPseudometricOn ρ A) {ε μ r' : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hr' : 0 ≤ r') {n : ℕ} (hn : Metric.HasDiamCover (2 * ε) A n)
    (hf : ∀ C ⊆ A, IsBounded C → Metric.diam C ≤ 2 * ε →
      (∀ x ∈ C, ∀ y ∈ C, ρ x y ≤ 2 * μ) →
      IsBounded (f '' C) ∧ Metric.diam (f '' C) ≤ 2 * r') :
    Metric.HasDiamCover (2 * r') (f '' A) (n * diamRestrictedDistinguishableSup ρ A ε μ) := by
  classical
  let c : ℕ := diamRestrictedDistinguishableSup ρ A ε μ
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · exact Metric.hasDiamCover_iff.mpr
      ⟨fun _ ↦ ∅, by simp, fun _ ↦ ⟨isBounded_empty, by simp [hr']⟩⟩
  · rcases (hasDiamCover_two_mul_iff_nonempty_subsets hA_ne hε.le).mp hn with ⟨F, hF_eq, hF⟩
    choose U hUF hU_card hU_cov using fun i : Fin n ↦
      show ∃ U : Finset V, (U : Set V) ⊆ F i ∧ U.card = distinguishableCard ρ μ (F i) ∧
          F i ⊆ ⋃ x ∈ U, {y ∈ F i | ρ x y < μ} from
        let ⟨U, hUF, _, hcard, hcov⟩ := exists_finset_card_eq_distinguishableCard hρ (hF i).2.1 hμ
        ⟨U, hUF, hcard, hcov⟩
    have hU_le : ∀ i : Fin n, (U i).card ≤ c := fun i ↦
      hU_card i ▸ le_diamRestrictedDistinguishableSup hρ hμ (hF i).1 (hF i).2.1
        (hF i).2.2.1 (hF i).2.2.2
    let Cpiece : Fin n → Fin c → Set V := fun i j ↦
      if hj : j.1 < (U i).card then {y ∈ F i | ρ (((U i).equivFin.symm ⟨j.1, hj⟩).1) y < μ} else ∅
    refine Metric.hasDiamCover_iff.mpr
      ⟨fun p ↦ f '' Cpiece (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, ?_, fun p ↦ ?_⟩
    · rintro _ ⟨y, hyA, rfl⟩
      rw [hF_eq] at hyA; rcases mem_iUnion.mp hyA with ⟨i, hyF⟩
      rcases mem_iUnion₂.mp (hU_cov i hyF) with ⟨x, hxU, _, hxy⟩
      let k : Fin (U i).card := (U i).equivFin ⟨x, hxU⟩
      let j : Fin c := ⟨k.1, k.2.trans_le (hU_le i)⟩
      refine mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
      simp only [Equiv.symm_apply_apply]; refine ⟨y, ?_, rfl⟩
      dsimp [Cpiece, j]; split_ifs with hk
      · have hx_eq : ((U i).equivFin.symm ⟨k.1, hk⟩).1 = x := by simp [k]
        rw [hx_eq]; exact ⟨hyF, hxy⟩
      · exact (hk k.2).elim
    · let i := (finProdFinEquiv.symm p).1
      let j := (finProdFinEquiv.symm p).2
      dsimp only [Cpiece]; split_ifs with hj
      · let x₀ : V := ((U i).equivFin.symm ⟨j.1, hj⟩).1
        have hx₀A : x₀ ∈ A := (hF i).2.1 (hUF i ((U i).equivFin.symm ⟨j.1, hj⟩).2)
        have hC_sub_F : {y ∈ F i | ρ x₀ y < μ} ⊆ F i := fun _ hy ↦ hy.1
        have hC_sub_A : {y ∈ F i | ρ x₀ y < μ} ⊆ A := hC_sub_F.trans (hF i).2.1
        refine hf _ hC_sub_A ((hF i).2.2.1.subset hC_sub_F)
          ((Metric.diam_mono hC_sub_F (hF i).2.2.1).trans (hF i).2.2.2) fun y₁ hy₁ y₂ hy₂ ↦ ?_
        linarith [hρ.triangle (hC_sub_A hy₁) hx₀A (hC_sub_A hy₂),
          hρ.symm (hC_sub_A hy₁) hx₀A, hy₁.2, hy₂.2]
      · exact ⟨by simp, by simp [hr']⟩

/-- **Two-scale `diamCoveringNumber` bound**: under the hypotheses of
`hasDiamCover_image_mul_diamRestrictedDistinguishableSup`, `f '' A` admits a finite
diameter-`(2 * r')` cover and its `diamCoveringNumber` is bounded by
`diamCoveringNumber (2 * ε) A * diamRestrictedDistinguishableSup ρ A ε μ`. -/
theorem diamCoveringNumber_image_le_of_diam_image_le {f : V → W} {ρ : V → V → ℝ} {A : Set V}
    (hρ : IsPrecompactPseudometricOn ρ A) {ε μ r' : ℝ} (hε : 0 < ε) (hμ : 0 < μ) (hr' : 0 ≤ r')
    (hfin : ∃ n, Metric.HasDiamCover (2 * ε) A n)
    (hf : ∀ C ⊆ A, IsBounded C → Metric.diam C ≤ 2 * ε →
      (∀ x ∈ C, ∀ y ∈ C, ρ x y ≤ 2 * μ) →
      IsBounded (f '' C) ∧ Metric.diam (f '' C) ≤ 2 * r') :
    (∃ m, Metric.HasDiamCover (2 * r') (f '' A) m) ∧
      Metric.diamCoveringNumber (2 * r') (f '' A) ≤
        Metric.diamCoveringNumber (2 * ε) A * diamRestrictedDistinguishableSup ρ A ε μ := by
  have hn := Nat.sInf_mem (s := {n : ℕ | Metric.HasDiamCover (2 * ε) A n}) hfin
  have hcov := hasDiamCover_image_mul_diamRestrictedDistinguishableSup hρ hε hμ hr' hn hf
  exact ⟨⟨_, hcov⟩, Metric.diamCoveringNumber_le_of_hasDiamCover hcov⟩

/-- Diameter-cover refinement under a contractive-plus-precompact estimate
`dist (f x) (f y) ≤ η * dist x y + ρ x y` (`0 ≤ η`, `0 < ε`, `0 < σ`). -/
theorem hasDiamCover_image_add_mul_diamRestrictedDistinguishableSup {f : V → W} {ρ : V → V → ℝ}
    {A : Set V} (hρ : IsPrecompactPseudometricOn ρ A) {η ε σ : ℝ} (hη : 0 ≤ η)
    (hf : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ η * dist x y + ρ x y)
    (hε : 0 < ε) (hσ : 0 < σ) {n : ℕ} (hn : Metric.HasDiamCover (2 * ε) A n) :
    Metric.HasDiamCover (2 * ((η + σ) * ε)) (f '' A)
      (n * diamRestrictedDistinguishableSup ρ A ε (σ * ε)) := by
  refine hasDiamCover_image_mul_diamRestrictedDistinguishableSup hρ hε (mul_pos hσ hε)
    (by positivity) hn fun C hCA hC_bdd hC_diam hC_ρ ↦ ?_
  have hdist : ∀ a ∈ f '' C, ∀ b ∈ f '' C, dist a b ≤ 2 * ((η + σ) * ε) := by
    rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩
    calc dist (f x) (f y) ≤ η * dist x y + ρ x y := hf x (hCA hxC) y (hCA hyC)
      _ ≤ η * (2 * ε) + 2 * (σ * ε) := add_le_add
          (mul_le_mul_of_nonneg_left ((Metric.dist_le_diam_of_mem hC_bdd hxC hyC).trans hC_diam) hη)
          (hC_ρ x hxC y hyC)
      _ = 2 * ((η + σ) * ε) := by ring
  exact ⟨Metric.isBounded_iff.mpr ⟨2 * ((η + σ) * ε), hdist⟩,
    Metric.diam_le_of_forall_dist_le (by positivity) hdist⟩

/-- **Chueshov–Lasiecka fundamental covering inequality**: if `(A, ρ)` is a precompact pseudometric
space, `0 ≤ η`, `dist (f x) (f y) ≤ η * dist x y + ρ x y` on `A`, `0 < ε`, `0 < σ`, and `A` admits
a finite diameter-`(2 * ε)` cover, then `f '' A` admits a finite diameter-`(2 * ((η + σ) * ε))`
cover and `diamCoveringNumber (2 * ((η + σ) * ε)) (f '' A)` is at most
`diamCoveringNumber (2 * ε) A * diamRestrictedDistinguishableSup ρ A ε (σ * ε)`. -/
theorem diamCoveringNumber_image_le_mul_diamRestrictedDistinguishableSup {f : V → W}
    {ρ : V → V → ℝ} {A : Set V} (hρ : IsPrecompactPseudometricOn ρ A) {η ε σ : ℝ} (hη : 0 ≤ η)
    (hf : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ η * dist x y + ρ x y)
    (hε : 0 < ε) (hσ : 0 < σ) (hfin : ∃ n, Metric.HasDiamCover (2 * ε) A n) :
    (∃ m, Metric.HasDiamCover (2 * ((η + σ) * ε)) (f '' A) m) ∧
      Metric.diamCoveringNumber (2 * ((η + σ) * ε)) (f '' A) ≤
        Metric.diamCoveringNumber (2 * ε) A *
          diamRestrictedDistinguishableSup ρ A ε (σ * ε) := by
  have hn := Nat.sInf_mem (s := {n : ℕ | Metric.HasDiamCover (2 * ε) A n}) hfin
  have hcov := hasDiamCover_image_add_mul_diamRestrictedDistinguishableSup hρ hη hf hε hσ hn
  exact ⟨⟨_, hcov⟩, Metric.diamCoveringNumber_le_of_hasDiamCover hcov⟩

lemma HasIteratedBallCover.mono_k₀ {𝒯 : Type*} [SMul ℕ 𝒯]
    {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {k₀ k₁ : ℕ} {a b q h : ℝ}
    (hc : HasIteratedBallCover S T B k₀ a b q h) (hk : k₀ ≤ k₁) :
    HasIteratedBallCover S T B k₁ a b q h :=
  hasIteratedBallCover_iff.mpr
    ⟨hc.pos_a, hc.pos_b, hc.q_mem_Ioo, hc.one_le_h, fun _ hge ↦ hc.bound (hk.trans hge)⟩

/-- **Iterative `HasIteratedBallCover` engine from one-step `diamCoveringNumber` shrinkage**: if
`B` is nonempty, bounded, and `S(T)`-positively invariant, `q ∈ (0, 1)`, `1 ≤ H`, and for every
nonempty `A ⊆ B` and `ε > 0` with a finite diameter-`(2 * ε)` cover the image `S T '' A` admits a
diameter-`(2 * (q * ε))` cover of size `m ≤ diamCoveringNumber (2 * ε) A * H`, then
`HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 q H` holds. -/
theorem hasIteratedBallCover_of_step_diamCoveringNumber {𝒯 : Type*} [AddMonoid 𝒯]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} {B : Set V}
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    {q H : ℝ} (hq : q ∈ Set.Ioo 0 1) (hH : 1 ≤ H)
    (hstep : ∀ A ⊆ B, A.Nonempty → ∀ ε > 0, (∃ n, Metric.HasDiamCover (2 * ε) A n) →
      ∃ m : ℕ, Metric.HasDiamCover (2 * (q * ε)) (S T '' A) m ∧
        (m : ℝ) ≤ (Metric.diamCoveringNumber (2 * ε) A : ℝ) * H) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 q H := by
  let R : ℝ := max (Metric.diam B) 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hH_nn : 0 ≤ H := zero_le_one.trans hH
  have hnsmul_img : ∀ k : ℕ, S ((k + 1) • T) '' B = S T '' (S (k • T) '' B) := fun k ↦ by
    rw [Nat.add_comm k 1, add_nsmul, one_nsmul, hS.image_add]
  have hiter_sub : ∀ k : ℕ, S (k • T) '' B ⊆ B ∧ (S (k • T) '' B).Nonempty := fun k ↦ by
    induction k with
    | zero => rw [zero_smul, hS.image_zero]; exact ⟨Subset.rfl, hB_ne⟩
    | succ k ih => rw [hnsmul_img k]; exact ⟨(image_mono ih.1).trans hB_inv, ih.2.image _⟩
  have hiter_diam : ∀ k : ℕ, ∃ m : ℕ,
      Metric.HasDiamCover (q ^ k * R) (S (k • T) '' B) m ∧ (m : ℝ) ≤ H ^ k := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨1, Metric.hasDiamCover_iff.mpr ⟨fun _ ↦ B, ?_, fun _ ↦ ⟨hB_bdd, by simp [R]⟩⟩,
        by simp⟩
      rw [zero_smul, hS.image_zero]; exact fun _ hx ↦ mem_iUnion.mpr ⟨0, hx⟩
    | succ k ih =>
      rcases ih with ⟨m_k, hcov_k, hm_le⟩
      let ε_k : ℝ := (1 / 2) * (q ^ k * R)
      have hε_pos : 0 < ε_k := mul_pos (by norm_num) (mul_pos (pow_pos hq.1 k) hR_pos)
      have h2ε : 2 * ε_k = q ^ k * R := by dsimp [ε_k]; ring
      rw [← h2ε] at hcov_k
      rcases hstep (S (k • T) '' B) (hiter_sub k).1 (hiter_sub k).2 ε_k hε_pos ⟨m_k, hcov_k⟩ with
        ⟨m_next, hcov_next, hm_next_le⟩
      have hscale : 2 * (q * ε_k) = q ^ (k + 1) * R := by dsimp [ε_k]; rw [pow_succ']; ring
      refine ⟨m_next, by rwa [hnsmul_img k, ← hscale], hm_next_le.trans ?_⟩
      have hN_le : (Metric.diamCoveringNumber (2 * ε_k) (S (k • T) '' B) : ℝ) ≤ H ^ k :=
        (Nat.cast_le.mpr (Metric.diamCoveringNumber_le_of_hasDiamCover hcov_k)).trans hm_le
      simpa [pow_succ] using mul_le_mul_of_nonneg_right hN_le hH_nn
  refine hasIteratedBallCover_iff.mpr ⟨by positivity, zero_lt_one, hq, hH, fun k _ ↦ ?_⟩
  rcases hiter_diam k with ⟨m_k, hcov_k, hm_le⟩
  let ε_k : ℝ := (1 / 2) * (q ^ k * R)
  have hε_pos : 0 < ε_k := mul_pos (by norm_num) (mul_pos (pow_pos hq.1 k) hR_pos)
  have h2ε : 2 * ε_k = q ^ k * R := by dsimp [ε_k]; ring
  rw [← h2ε] at hcov_k
  have hball_le := internalOpenCoveringNumber_three_mul_le_diamCoveringNumber hε_pos
    ⟨m_k, hcov_k⟩
  have hN_le : (Metric.diamCoveringNumber (2 * ε_k) (S (k • T) '' B) : ℝ) ≤ 1 * H ^ k := by
    rw [one_mul]
    exact (Nat.cast_le.mpr (Metric.diamCoveringNumber_le_of_hasDiamCover hcov_k)).trans hm_le
  rw [show (3 / 2 * R) * q ^ k = 3 * ε_k by dsimp [ε_k]; ring]
  calc (Metric.internalOpenCoveringNumber (S (k • T) '' B) (3 * ε_k) : ℝ≥0∞)
    _ ≤ ((Metric.diamCoveringNumber (2 * ε_k) (S (k • T) '' B) : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_mono hball_le
    _ = ENNReal.ofReal (Metric.diamCoveringNumber (2 * ε_k) (S (k • T) '' B) : ℝ) := by
        rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 * H ^ k) := ENNReal.ofReal_le_ofReal hN_le

end FundamentalCovering

/-! ### Compact seminorms, unit-ball capacity, and quasi-stable semigroups -/

section CompactSeminorm

section Seminormed

variable {𝕜 : Type*} [NormedField 𝕜] {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- A seminorm `p : Seminorm 𝕜 Z` on a seminormed `𝕜`-space `Z` is **compact** if every bounded
sequence in `Z` admits a subsequence that is Cauchy with respect to `(u, v) ↦ p (u - v)`. -/
def IsCompactSeminorm (p : Seminorm 𝕜 Z) : Prop :=
  ∀ z : ℕ → Z, IsBounded (range z) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, p (z (φ m) - z (φ l)) < ε

lemma isCompactSeminorm_def :
    IsCompactSeminorm (𝕜 := 𝕜) (Z := Z) = fun p ↦
      ∀ z : ℕ → Z, IsBounded (range z) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, p (z (φ m) - z (φ l)) < ε := rfl

@[simp, grind =]
lemma isCompactSeminorm_iff {p : Seminorm 𝕜 Z} :
    IsCompactSeminorm p ↔
      ∀ z : ℕ → Z, IsBounded (range z) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, p (z (φ m) - z (φ l)) < ε := Iff.rfl

variable (Z) in
/-- The zero seminorm on any seminormed space is a compact seminorm. -/
theorem isCompactSeminorm_zero : IsCompactSeminorm (0 : Seminorm 𝕜 Z) :=
  fun _ _ ↦ ⟨id, strictMono_id, fun _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩⟩

/-- Every compact seminorm `p` induces a sequentially precompact pseudometric
`(w, z) ↦ p (w - z)` on any bounded subset `U ⊆ Z`. -/
theorem IsCompactSeminorm.isPrecompactPseudometricOn_sub {p : Seminorm 𝕜 Z}
    (hp : IsCompactSeminorm p) {U : Set Z} (hU : IsBounded U) :
    IsPrecompactPseudometricOn (fun w z ↦ p (w - z)) U :=
  isPrecompactPseudometricOn_iff.mpr
    ⟨fun x _ ↦ by rw [sub_self, map_zero],
     fun x _ y _ ↦ apply_nonneg p (x - y),
     fun x _ y _ ↦ map_sub_rev p x y,
     fun x _ y _ z _ ↦ (by abel_nf : p (x - z) = p ((x - y) + (y - z))).trans_le
       (map_add_le_add p _ _),
     fun u hu ↦ hp u (hU.subset (range_subset_iff.mpr hu))⟩

/-- The closed-unit-ball capacity $\mathfrak{m}_Z(\delta) = m_{\mathfrak{n}_Z}(\overline{B}^Z(0, 1),
\delta)$ of a seminorm `p : Seminorm 𝕜 Z` at scale `δ`. -/
noncomputable def seminormUnitBallCapacity (p : Seminorm 𝕜 Z) (δ : ℝ) : ℕ :=
  distinguishableCard (fun w z ↦ p (w - z)) δ (Metric.closedBall (0 : Z) 1)

lemma seminormUnitBallCapacity_def :
    seminormUnitBallCapacity (𝕜 := 𝕜) (Z := Z) = fun p δ ↦
      distinguishableCard (fun w z ↦ p (w - z)) δ (Metric.closedBall (0 : Z) 1) := rfl

@[grind =]
lemma seminormUnitBallCapacity_apply (p : Seminorm 𝕜 Z) (δ : ℝ) :
    seminormUnitBallCapacity p δ =
      distinguishableCard (fun w z ↦ p (w - z)) δ (Metric.closedBall (0 : Z) 1) := rfl

/-- For any compact seminorm `p` and `δ > 0`, `1 ≤ seminormUnitBallCapacity p δ`. -/
theorem one_le_seminormUnitBallCapacity {p : Seminorm 𝕜 Z} (hp : IsCompactSeminorm p)
    {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ seminormUnitBallCapacity p δ :=
  one_le_distinguishableCard (hp.isPrecompactPseudometricOn_sub Metric.isBounded_closedBall)
    Subset.rfl ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hδ

end Seminormed

/-- Every compact seminorm on a normed space over `𝕜` (`[RCLike 𝕜]`) is bounded with respect to the
ambient norm: `∃ C ≥ 0, ∀ z, p z ≤ C * ‖z‖`. -/
theorem IsCompactSeminorm.exists_bound {𝕜 : Type*} [RCLike 𝕜] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {p : Seminorm 𝕜 Z}
    (hp : IsCompactSeminorm p) :
    ∃ C ≥ (0 : ℝ), ∀ z : Z, p z ≤ C * ‖z‖ := by
  by_contra hnot; push Not at hnot
  choose w hw using fun l : ℕ ↦ hnot (l : ℝ) (Nat.cast_nonneg l)
  have hw_pos : ∀ l : ℕ, 0 < ‖w l‖ := fun l ↦ norm_pos_iff.mpr fun h0 ↦ by
    have hl := hw l; rw [h0, norm_zero, mul_zero, map_zero] at hl; exact lt_irrefl 0 hl
  let z : ℕ → Z := fun l ↦ (((‖w l‖⁻¹ : ℝ) : 𝕜)) • w l
  have hz_bdd : IsBounded (range z) :=
    Metric.isBounded_closedBall (x := (0 : Z)) (r := 1) |>.subset <| by
      rintro _ ⟨l, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hw_pos l)),
        inv_mul_cancel₀ (hw_pos l).ne']
  have hz_gt : ∀ l : ℕ, (l : ℝ) < p (z l) := fun l ↦ by
    dsimp [z]
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hw_pos l))]
    calc (l : ℝ) = ‖w l‖⁻¹ * ((l : ℝ) * ‖w l‖) := by field_simp [(hw_pos l).ne']
      _ < ‖w l‖⁻¹ * p (w l) := mul_lt_mul_of_pos_left (hw l) (inv_pos.mpr (hw_pos l))
  rcases hp z hz_bdd with ⟨φ, hφ, hcauchy⟩
  rcases hcauchy 1 zero_lt_one with ⟨N, hN⟩
  let M : ℕ := max N (⌊1 + p (z (φ N))⌋₊ + 1)
  have hdiff : p (z (φ M) - z (φ N)) < 1 := hN M (le_max_left _ _) N le_rfl
  have hp_le : p (z (φ M)) < 1 + p (z (φ N)) := by
    have htri : p (z (φ M)) ≤ p (z (φ M) - z (φ N)) + p (z (φ N)) :=
      (by abel_nf : p (z (φ M)) = p ((z (φ M) - z (φ N)) + z (φ N))).trans_le (map_add_le_add p _ _)
    linarith
  have hM_gt : 1 + p (z (φ N)) < (M : ℝ) :=
    (show 1 + p (z (φ N)) < ((⌊1 + p (z (φ N))⌋₊ + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.lt_floor_add_one _).trans_le (Nat.cast_le.mpr (le_max_right _ _))
  linarith [hz_gt (φ M), show (M : ℝ) ≤ φ M from Nat.cast_le.mpr (hφ.id_le M)]

/-- Pulling back `normSeminorm 𝕜 Y` along any compact linear map `ι : Z →ₗ[𝕜] Y` produces a
compact seminorm on `Z` (without requiring completeness of `Y`). -/
theorem isCompactSeminorm_comp_of_isCompactOperator {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {Z Y : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z] [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {ι : Z →ₗ[𝕜] Y} (hι : IsCompactOperator ι) :
    IsCompactSeminorm ((normSeminorm 𝕜 Y).comp ι) := by
  intro z hz_bdd
  rcases hz_bdd.subset_closedBall 0 with ⟨R, hR⟩
  rcases hι.image_closedBall_subset_compact R with ⟨K, hK_comp, hK_sub⟩
  rcases hK_comp.isSeqCompact (fun n ↦ hK_sub ⟨z n, hR (mem_range_self n), rfl⟩) with
    ⟨_, _, φ, hφ, hlim⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm l hl ↦ by
    simpa [Seminorm.comp_apply, map_sub, dist_eq_norm] using hN m hm l hl⟩

/-- Continuous-linear-map specialization of `isCompactSeminorm_comp_of_isCompactOperator`. -/
theorem isCompactSeminorm_comp_clm_of_isCompactOperator {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {Z Y : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ι : Z →L[𝕜] Y} (hι : IsCompactOperator ι) :
    IsCompactSeminorm ((normSeminorm 𝕜 Y).comp ι.toLinearMap) :=
  isCompactSeminorm_comp_of_isCompactOperator (hι : IsCompactOperator ι.toLinearMap)

/-- On any finite-dimensional normed space `Z` over an `RCLike` field `𝕜`, `normSeminorm 𝕜 Z` is a
compact seminorm. -/
theorem isCompactSeminorm_normSeminorm (𝕜 : Type*) [RCLike 𝕜] (Z : Type*) [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] [FiniteDimensional 𝕜 Z] :
    IsCompactSeminorm (normSeminorm 𝕜 Z) := by
  have : ProperSpace Z := FiniteDimensional.proper_rclike 𝕜 Z
  intro z hz_bdd
  rcases hz_bdd.isCompact_closure.isSeqCompact (fun n ↦ subset_closure (mem_range_self n)) with
    ⟨_, _, φ, hφ, hlim⟩
  refine ⟨φ, hφ, fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm l hl ↦ by simpa [dist_eq_norm] using hN m hm l hl⟩

end CompactSeminorm

section QuasiStable

variable {𝒯 V : Type*} [PseudoMetricSpace V] {𝕜 : Type*} [RCLike 𝕜]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Explicit witness predicate for quasi-stability of `S : 𝒯 → V → V` on `B ⊆ V` at time `T : 𝒯`
with respect to a compact seminorm `p : Seminorm 𝕜 Z`, map `K : V → Z`, contraction factor
`η ∈ [0, 1)`, and Lipschitz constant `κ > 0`. -/
def IsQuasiStableWith (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (p : Seminorm 𝕜 Z) (K : V → Z)
    (η κ : ℝ) : Prop :=
  0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactSeminorm p ∧
    (∀ x ∈ B, ∀ y ∈ B, ‖K x - K y‖ ≤ κ * dist x y) ∧
    ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + p (K x - K y)

lemma isQuasiStableWith_def :
    IsQuasiStableWith (𝒯 := 𝒯) (V := V) (𝕜 := 𝕜) (Z := Z) = fun S B T p K η κ ↦
      0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactSeminorm p ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖K x - K y‖ ≤ κ * dist x y) ∧
        ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + p (K x - K y) := rfl

@[simp, grind =]
lemma isQuasiStableWith_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {p : Seminorm 𝕜 Z}
    {K : V → Z} {η κ : ℝ} :
    IsQuasiStableWith S B T p K η κ ↔
      0 ≤ η ∧ η < 1 ∧ 0 < κ ∧ IsCompactSeminorm p ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖K x - K y‖ ≤ κ * dist x y) ∧
        ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ η * dist x y + p (K x - K y) := Iff.rfl

/-- Quasi-stability of `S : 𝒯 → V → V` on `B ⊆ V` at time `T : 𝒯` with respect to a compact
seminorm `p : Seminorm 𝕜 Z` and parameters `(η, κ)`: existence of a map `K : V → Z` satisfying
`IsQuasiStableWith S B T p K η κ`. -/
def IsQuasiStableOn (S : 𝒯 → V → V) (B : Set V) (T : 𝒯) (p : Seminorm 𝕜 Z) (η κ : ℝ) : Prop :=
  ∃ K : V → Z, IsQuasiStableWith S B T p K η κ

lemma isQuasiStableOn_def :
    IsQuasiStableOn (𝒯 := 𝒯) (V := V) (𝕜 := 𝕜) (Z := Z) = fun S B T p η κ ↦
      ∃ K : V → Z, IsQuasiStableWith S B T p K η κ := rfl

@[simp, grind =]
lemma isQuasiStableOn_iff {S : 𝒯 → V → V} {B : Set V} {T : 𝒯} {p : Seminorm 𝕜 Z} {η κ : ℝ} :
    IsQuasiStableOn S B T p η κ ↔ ∃ K : V → Z, IsQuasiStableWith S B T p K η κ := Iff.rfl

section Projections

variable {S : 𝒯 → V → V} {B B₁ B₂ : Set V} {T : 𝒯} {p : Seminorm 𝕜 Z} {K : V → Z} {η κ : ℝ}

lemma IsQuasiStableWith.eta_nonneg (h : IsQuasiStableWith S B T p K η κ) : 0 ≤ η := h.1
lemma IsQuasiStableWith.eta_lt_one (h : IsQuasiStableWith S B T p K η κ) : η < 1 := h.2.1
lemma IsQuasiStableWith.kappa_pos (h : IsQuasiStableWith S B T p K η κ) : 0 < κ := h.2.2.1
lemma IsQuasiStableWith.isCompactSeminorm (h : IsQuasiStableWith S B T p K η κ) :
    IsCompactSeminorm p := h.2.2.2.1
lemma IsQuasiStableWith.norm_sub_le (h : IsQuasiStableWith S B T p K η κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) : ‖K x - K y‖ ≤ κ * dist x y := h.2.2.2.2.1 x hx y hy
lemma IsQuasiStableWith.dist_le (h : IsQuasiStableWith S B T p K η κ)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    dist (S T x) (S T y) ≤ η * dist x y + p (K x - K y) := h.2.2.2.2.2 x hx y hy
lemma IsQuasiStableWith.isQuasiStableOn (h : IsQuasiStableWith S B T p K η κ) :
    IsQuasiStableOn S B T p η κ := ⟨K, h⟩

lemma IsQuasiStableWith.mono (h : IsQuasiStableWith S B₂ T p K η κ) (hsub : B₁ ⊆ B₂) :
    IsQuasiStableWith S B₁ T p K η κ :=
  ⟨h.eta_nonneg, h.eta_lt_one, h.kappa_pos, h.isCompactSeminorm,
    fun _ hx _ hy ↦ h.norm_sub_le (hsub hx) (hsub hy),
    fun _ hx _ hy ↦ h.dist_le (hsub hx) (hsub hy)⟩

lemma IsQuasiStableOn.eta_nonneg (h : IsQuasiStableOn S B T p η κ) : 0 ≤ η :=
  let ⟨_, hk⟩ := h; hk.eta_nonneg
lemma IsQuasiStableOn.eta_lt_one (h : IsQuasiStableOn S B T p η κ) : η < 1 :=
  let ⟨_, hk⟩ := h; hk.eta_lt_one
lemma IsQuasiStableOn.kappa_pos (h : IsQuasiStableOn S B T p η κ) : 0 < κ :=
  let ⟨_, hk⟩ := h; hk.kappa_pos
lemma IsQuasiStableOn.isCompactSeminorm (h : IsQuasiStableOn S B T p η κ) :
    IsCompactSeminorm p := let ⟨_, hk⟩ := h; hk.isCompactSeminorm

lemma IsQuasiStableOn.mono (h : IsQuasiStableOn S B₂ T p η κ) (hsub : B₁ ⊆ B₂) :
    IsQuasiStableOn S B₁ T p η κ :=
  let ⟨K, hk⟩ := h; ⟨K, hk.mono hsub⟩

/-- Under `IsQuasiStableWith S B T p K η κ`, if `B` is bounded, `(x, y) ↦ p (K x - K y)` is a
sequentially precompact pseudometric on `B`. -/
theorem IsQuasiStableWith.isPrecompactPseudometricOn (h : IsQuasiStableWith S B T p K η κ)
    (hB : IsBounded B) : IsPrecompactPseudometricOn (fun x y ↦ p (K x - K y)) B := by
  rcases Metric.isBounded_iff.mp hB with ⟨D, hD⟩
  have hKB_bdd : IsBounded (K '' B) := Metric.isBounded_iff.mpr ⟨κ * max D 0, by
    rintro _ ⟨x, hxB, rfl⟩ _ ⟨y, hyB, rfl⟩
    rw [dist_eq_norm]
    exact (h.norm_sub_le hxB hyB).trans
      (mul_le_mul_of_nonneg_left ((hD hxB hyB).trans (le_max_left D 0)) h.kappa_pos.le)⟩
  exact (h.isCompactSeminorm.isPrecompactPseudometricOn_sub hKB_bdd).comp_mapsTo (mapsTo_image K B)

/-- Every map `S T` that is quasi-stable on `B` is Lipschitz on `B`:
`∃ L ≥ 0, ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ L * dist x y`. -/
theorem IsQuasiStableOn.exists_lipschitzOn (hqs : IsQuasiStableOn S B T p η κ) :
    ∃ L ≥ (0 : ℝ), ∀ x ∈ B, ∀ y ∈ B, dist (S T x) (S T y) ≤ L * dist x y := by
  rcases hqs with ⟨K, h⟩
  rcases h.isCompactSeminorm.exists_bound with ⟨C, hC, hp_le⟩
  refine ⟨η + C * κ, add_nonneg h.eta_nonneg (mul_nonneg hC h.kappa_pos.le), fun x hx y hy ↦ ?_⟩
  calc dist (S T x) (S T y) ≤ η * dist x y + p (K x - K y) := h.dist_le hx hy
    _ ≤ η * dist x y + C * ‖K x - K y‖ := by gcongr; exact hp_le _
    _ ≤ η * dist x y + C * (κ * dist x y) := by gcongr; exact h.norm_sub_le hx hy
    _ = (η + C * κ) * dist x y := by ring

/-- Every map `S T` that is quasi-stable on `B` is continuous on `B`. -/
theorem IsQuasiStableOn.continuousOn (hqs : IsQuasiStableOn S B T p η κ) :
    ContinuousOn (S T) B := by
  rcases hqs.exists_lipschitzOn with ⟨L, hL, hlip⟩
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) hlip).continuousOn

/-- Under `IsQuasiStableWith S B T p K η κ`, for any `A ⊆ B`, `ε > 0`, and `σ > 0`, the
conditional capacity `diamRestrictedDistinguishableSup (fun x y ↦ p (K x - K y)) A ε (σ * ε)` is
at most `seminormUnitBallCapacity p (σ / (2 * κ))`. -/
theorem IsQuasiStableWith.diamRestrictedDistinguishableSup_le
    (h : IsQuasiStableWith S B T p K η κ) {A : Set V} (hAB : A ⊆ B) {ε σ : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) :
    diamRestrictedDistinguishableSup (fun x y ↦ p (K x - K y)) A ε (σ * ε) ≤
      seminormUnitBallCapacity p (σ / (2 * κ)) := by
  have hκ := h.kappa_pos
  have h2εκ : 0 < 2 * ε * κ := by positivity
  have hball_prec := h.isCompactSeminorm.isPrecompactPseudometricOn_sub
    (Metric.isBounded_closedBall (x := (0 : Z)) (r := 1))
  refine Papers.arxiv_2506_10388.diamRestrictedDistinguishableSup_le
    fun F _ hFA hF_bdd hF_diam ↦ ?_
  have hFB : F ⊆ B := hFA.trans hAB
  refine distinguishableCard_le_of_forall_finset fun U hUF hsep ↦ ?_
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀U⟩
  · simp
  · have hy₀F : y₀ ∈ F := hUF hy₀U
    let c : 𝕜 := (((2 * ε * κ)⁻¹ : ℝ) : 𝕜)
    let g : V → Z := fun y ↦ c • (K y - K y₀)
    have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero h2εκ.ne')
    have hinj : Set.InjOn g U := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      by_contra hne
      have hK_eq : K y₁ - K y₀ = K y₂ - K y₀ := smul_right_injective Z hc_ne heq
      have hsub0 : K y₁ - K y₂ = 0 := by
        calc K y₁ - K y₂ = (K y₁ - K y₀) - (K y₂ - K y₀) := by abel
          _ = 0 := by rw [hK_eq, sub_self]
      have hge : σ * ε ≤ p (K y₁ - K y₂) := hsep hy₁ hy₂ hne
      rw [hsub0, map_zero] at hge; linarith [mul_pos hσ hε]
    let W : Finset Z := U.image g
    have hW_ball : (W : Set Z) ⊆ Metric.closedBall (0 : Z) 1 := by
      intro w hw
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨y, hyU, rfl⟩
      have hyF : y ∈ F := hUF hyU
      have hnorm : ‖K y - K y₀‖ ≤ 2 * ε * κ :=
        (h.norm_sub_le (hFB hyF) (hFB hy₀F)).trans <|
          (mul_le_mul_of_nonneg_left ((Metric.dist_le_diam_of_mem hF_bdd hyF hy₀F).trans hF_diam)
            hκ.le).trans_eq (by ring)
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g, c]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h2εκ)]
      exact (inv_mul_le_one₀ h2εκ).mpr hnorm
    have hW_sep : (W : Set Z).Pairwise fun w₁ w₂ ↦ σ / (2 * κ) ≤ p (w₁ - w₂) := by
      intro w₁ hw₁ w₂ hw₂ hw_ne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw₁) with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw₂) with ⟨y₂, hy₂, rfl⟩
      have hge := hsep hy₁ hy₂ fun hy_eq ↦ hw_ne (congrArg g hy_eq)
      have gsub : g y₁ - g y₂ = c • (K y₁ - K y₂) := by
        dsimp [g]; rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [gsub, map_smul_eq_mul]; dsimp [c]
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h2εκ)]
      calc σ / (2 * κ) = (2 * ε * κ)⁻¹ * (σ * ε) := by field_simp [hε.ne', hκ.ne']
        _ ≤ (2 * ε * κ)⁻¹ * p (K y₁ - K y₂) :=
            mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr h2εκ.le)
    rw [← Finset.card_image_of_injOn hinj, seminormUnitBallCapacity_apply]
    exact card_le_distinguishableCard_of_finset hball_prec Subset.rfl (by positivity) hW_ball
      hW_sep

end Projections

section AddMonoidTime

variable [AddMonoid 𝒯] {S : 𝒯 → V → V} {T : 𝒯} {B : Set V} {p : Seminorm 𝕜 Z} {η κ : ℝ}

/-- Iterated Lipschitz bound `dist (S (k • T) x) (S (k • T) y) ≤ L ^ k * dist x y` on an
`S(T)`-positively invariant subset `B` under `IsQuasiStableOn S B T p η κ`. -/
theorem IsQuasiStableOn.exists_dist_nsmul_le (hqs : IsQuasiStableOn S B T p η κ)
    (hS : IsTimeSemigroup S) (hB_inv : S T '' B ⊆ B) :
    ∃ L ≥ (0 : ℝ), ∀ (k : ℕ), ∀ x ∈ B, ∀ y ∈ B,
      dist (S (k • T) x) (S (k • T) y) ≤ L ^ k * dist x y := by
  rcases hqs.exists_lipschitzOn with ⟨L, hL, hlip⟩
  have hstep : ∀ (k : ℕ) (x : V), S ((k + 1) • T) x = S T (S (k • T) x) := fun k x ↦ by
    rw [Nat.add_comm k 1, add_nsmul, one_nsmul, hS.map_add]
  have hmem : ∀ (k : ℕ) {x : V}, x ∈ B → S (k • T) x ∈ B := fun k x hx ↦ by
    induction k with
    | zero => rw [zero_smul, hS.map_zero]; exact hx
    | succ k ih => rw [hstep k x]; exact hB_inv ⟨S (k • T) x, ih, rfl⟩
  refine ⟨L, hL, fun k x hx y hy ↦ ?_⟩
  induction k with
  | zero => simp [hS.map_zero]
  | succ k ih =>
    rw [hstep k x, hstep k y]
    exact (hlip _ (hmem k hx) _ (hmem k hy)).trans
      ((mul_le_mul_of_nonneg_left ih hL).trans_eq (by rw [pow_succ', mul_assoc]))

/-- **Iterated open-ball covering theorem for quasi-stable semigroups**: if `S` is a semigroup on
`V`, `B ⊆ V` is nonempty, bounded, and satisfies `S T '' B ⊆ B`, `S` is quasi-stable on `B` at time
`T` with respect to `p : Seminorm 𝕜 Z` and parameters `(η, κ)`, and `σ ∈ (0, 1 - η)`, then
`HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
(seminormUnitBallCapacity p (σ / (2 * κ)))` holds. -/
theorem hasIteratedBallCover_of_isQuasiStableOn (hS : IsTimeSemigroup S)
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (hqs : IsQuasiStableOn S B T p η κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    HasIteratedBallCover S T B 0 ((3 / 2) * max (Metric.diam B) 1) 1 (η + σ)
      (seminormUnitBallCapacity p (σ / (2 * κ))) := by
  rcases hqs with ⟨K, h⟩
  have hq : η + σ ∈ Set.Ioo 0 1 := ⟨by linarith [h.eta_nonneg, hσ.1], by linarith [hσ.2]⟩
  have hh : 1 ≤ (seminormUnitBallCapacity p (σ / (2 * κ)) : ℝ) := by
    exact_mod_cast one_le_seminormUnitBallCapacity h.isCompactSeminorm
      (div_pos hσ.1 (mul_pos two_pos h.kappa_pos))
  have hB_prec := h.isPrecompactPseudometricOn hB_bdd
  refine hasIteratedBallCover_of_step_diamCoveringNumber hS hB_ne hB_bdd hB_inv hq hh
    fun A hAB _ ε hε hfin ↦ ?_
  obtain ⟨hcov_ex, hdiam_le⟩ :=
    diamCoveringNumber_image_le_mul_diamRestrictedDistinguishableSup
      (hB_prec.mono hAB) h.eta_nonneg (fun x hx y hy ↦ h.dist_le (hAB hx) (hAB hy)) hε hσ.1 hfin
  refine ⟨Metric.diamCoveringNumber (2 * ((η + σ) * ε)) (S T '' A),
    Nat.sInf_mem (s := {m : ℕ | Metric.HasDiamCover (2 * ((η + σ) * ε)) (S T '' A) m}) hcov_ex, ?_⟩
  exact_mod_cast hdiam_le.trans (Nat.mul_le_mul_left _
    (h.diamRestrictedDistinguishableSup_le hAB hε hσ.1))

/-- Existential form of `hasIteratedBallCover_of_isQuasiStableOn`. -/
theorem exists_hasIteratedBallCover_of_isQuasiStableOn (hS : IsTimeSemigroup S)
    (hB_ne : B.Nonempty) (hB_bdd : IsBounded B) (hB_inv : S T '' B ⊆ B)
    (hqs : IsQuasiStableOn S B T p η κ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ (k₀ : ℕ) (a b : ℝ), HasIteratedBallCover S T B k₀ a b (η + σ)
      (seminormUnitBallCapacity p (σ / (2 * κ))) :=
  ⟨0, (3 / 2) * max (Metric.diam B) 1, 1,
    hasIteratedBallCover_of_isQuasiStableOn hS hB_ne hB_bdd hB_inv hqs hσ⟩

end AddMonoidTime

end QuasiStable

/-! ### Absorbing-set upgrade and $T$-discrete exponential attractors -/

section DiscreteAttractorAssembly

/-- Every absorbing set of a semigroup on a nonempty pseudometric space is nonempty. -/
theorem IsAbsorbingSemigroup.nonempty_of_nonempty {𝒯 V : Type*} [Preorder 𝒯]
    [PseudoMetricSpace V] [Nonempty V] {S : 𝒯 → V → V} {B : Set V}
    (hB : IsAbsorbingSemigroup S B) : B.Nonempty :=
  let x₀ : V := Classical.arbitrary V
  let ⟨t₀, ht₀⟩ := isAbsorbingSemigroup_iff.mp hB {x₀} isBounded_singleton
  ⟨S t₀ x₀, ht₀ le_rfl ⟨x₀, rfl, rfl⟩⟩

/-- Every nonempty bounded absorbing set `B₀` of a semigroup `S` contains a nonempty bounded
positively invariant absorbing subset `B ⊆ B₀`. -/
theorem exists_positivelyInvariant_absorbing_subset {𝒯 V : Type*} [AddCommMonoid 𝒯]
    [PartialOrder 𝒯] [CanonicallyOrderedAdd 𝒯] [PseudoMetricSpace V]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {B₀ : Set V} (hB₀_ne : B₀.Nonempty)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀) :
    ∃ B : Set V, B ⊆ B₀ ∧ B.Nonempty ∧ IsBounded B ∧ IsPositivelyInvariant S B ∧
      IsAbsorbingSemigroup S B := by
  rcases isAbsorbingSemigroup_iff.mp hB₀_abs B₀ hB₀_bdd with ⟨t₀, ht₀⟩
  let B : Set V := ⋃ t ≥ t₀, S t '' B₀
  have hB_sub : B ⊆ B₀ := fun _ hy ↦ let ⟨_, ht, hyt⟩ := mem_iUnion₂.mp hy; ht₀ ht hyt
  have hB_ne : B.Nonempty :=
    let ⟨x₀, hx₀⟩ := hB₀_ne; ⟨S t₀ x₀, mem_iUnion₂.mpr ⟨t₀, le_rfl, ⟨x₀, hx₀, rfl⟩⟩⟩
  have hB_inv : IsPositivelyInvariant S B := isPositivelyInvariant_iff.mpr fun s ↦ by
    rintro _ ⟨_, hy, rfl⟩; rcases mem_iUnion₂.mp hy with ⟨t, ht, x, hxB₀, rfl⟩
    rw [← hS.map_add]; exact mem_iUnion₂.mpr ⟨s + t, ht.trans le_add_self, ⟨x, hxB₀, rfl⟩⟩
  have hB_abs : IsAbsorbingSemigroup S B := isAbsorbingSemigroup_iff.mpr fun G hG ↦ by
    rcases isAbsorbingSemigroup_iff.mp hB₀_abs G hG with ⟨t_G, ht_G⟩
    refine ⟨t₀ + t_G, fun t ht ↦ ?_⟩
    rintro _ ⟨g, hgG, rfl⟩; rcases exists_add_of_le ht with ⟨d, rfl⟩
    rw [show t₀ + t_G + d = (t₀ + d) + t_G by abel, hS.map_add]
    exact mem_iUnion₂.mpr ⟨t₀ + d, le_self_add, ⟨S t_G g, ht_G le_rfl ⟨g, hgG, rfl⟩, rfl⟩⟩
  exact ⟨B, hB_sub, hB_ne, hB₀_bdd.subset hB_sub, hB_inv, hB_abs⟩

section CompleteMetric

variable {𝒯 V : Type*} [Semiring 𝒯] [LinearOrder 𝒯] [IsOrderedCancelAddMonoid 𝒯]
  [CanonicallyOrderedAdd 𝒯] [Sub 𝒯] [OrderedSub 𝒯] [Archimedean 𝒯] [Module 𝒯 ℝ]
  [SMulPosMono 𝒯 ℝ] [SMulPosStrictMono 𝒯 ℝ] [MetricSpace V] [CompleteSpace V] [Nonempty V]

/-- Unified $T$-discrete exponential attractor assembly: on a nonempty complete metric space `V`,
given a bounded absorbing set `B₀`, either asymptotic closedness of `S` or closedness of `B₀` with
continuity of `S T` on `B₀`, and an iterated ball cover with parameters `(q, h)` on every nonempty
bounded positively invariant subset `B ⊆ B₀`, there exists a $T$-discrete exponential attractor
`M₀ ⊆ B₀` of upper box-counting dimension at most `Real.logb (1 / q) h` attracting bounded sets at
all rates `ξ ∈ (0, -(Real.log q) / (T • 1))` (and containing the global attractor `A` whenever `S`
is asymptotically closed). -/
theorem exists_isDiscreteExponentialAttractor_of_asymptoticallyClosed_or_isClosed
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ (IsClosed B₀ ∧ ContinuousOn (S T) B₀)) {q h : ℝ}
    (hcov_B : ∀ B ⊆ B₀, B.Nonempty → IsBounded B → IsPositivelyInvariant S B →
      ∃ k₀ a b, HasIteratedBallCover S T B k₀ a b q h) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤ Real.logb (1 / q) h ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log q) / (T • (1 : ℝ)) → ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S →
        ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
          Metric.realUpperBoxDim A ≤ Real.logb (1 / q) h) := by
  obtain ⟨B, hB_sub, hB_ne, hB_bdd, hB_inv, hB_abs⟩ :=
    exists_positivelyInvariant_absorbing_subset hS hB₀_abs.nonempty_of_nonempty hB₀_bdd hB₀_abs
  obtain ⟨k₀, a, b, hcov⟩ := hcov_B B hB_sub hB_ne hB_bdd hB_inv
  by_cases hcl : IsAsymptoticallyClosed S
  · obtain ⟨M₀, _, A, hM₀, hA, _, _, hM₀_sub_B, hM₀_eq_union, _, _, hM₀_dim, hA_dim, hM₀_attr⟩ :=
      exists_isDiscreteExponentialAttractor_of_hasIteratedBallCover
        hS hcl hT hB_ne hB_bdd hB_abs hcov
    exact ⟨M₀, hM₀, hM₀_sub_B.trans hB_sub, hM₀_dim, hM₀_attr,
      fun _ ↦ ⟨A, hA, hM₀_eq_union ▸ subset_union_left, hA_dim⟩⟩
  · rcases hcl_or.resolve_left hcl with ⟨hB₀_closed, hcont⟩
    have hclB_sub : closure B ⊆ B₀ := hB₀_closed.closure_subset_iff.mpr hB_sub
    obtain ⟨M₀, _, hM₀, _, _, hM₀_sub_cl, _, hM₀_dim, hM₀_attr⟩ :=
      exists_isDiscreteExponentialAttractor_of_continuousOn
        hS hT hB_ne hB_bdd hB_abs (hcont.mono hclB_sub) hcov
    exact ⟨M₀, hM₀, hM₀_sub_cl.trans hclB_sub, hM₀_dim, hM₀_attr, fun h ↦ (hcl h).elim⟩

/-- **$T$-discrete exponential attractor existence under quasi-stability (asymptotically closed or
closed absorbing set)**: on a nonempty complete metric space `V`, if `B₀` is a bounded absorbing
set on which `S` is quasi-stable at time `T > 0` with respect to `p` and `(η, κ)`, and either `S`
is asymptotically closed or `B₀` is closed, then for every `σ ∈ (0, 1 - η)` there exists a
$T$-discrete exponential attractor `M₀ ⊆ B₀` of upper box-counting dimension at most
`Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ)))`. -/
theorem exists_isDiscreteExponentialAttractor_of_isQuasiStableOn_or_isClosed
    {𝕜 : Type*} [RCLike 𝕜] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) {T : 𝒯} (hT : 0 < T)
    {B₀ : Set V} (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    (hcl_or : IsAsymptoticallyClosed S ∨ IsClosed B₀)
    {p : Seminorm 𝕜 Z} {η κ : ℝ} (hqs : IsQuasiStableOn S B₀ T p η κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ M₀ ⊆ B₀ ∧
      Metric.realUpperBoxDim M₀ ≤
        Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀) ∧
      (IsAsymptoticallyClosed S →
        ∃ A : Set V, IsGlobalAttractorSemigroup S A ∧ A ⊆ M₀ ∧
          Metric.realUpperBoxDim A ≤
            Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ)))) :=
  exists_isDiscreteExponentialAttractor_of_asymptoticallyClosed_or_isClosed hS hT hB₀_bdd hB₀_abs
    (hcl_or.imp_right fun hclB ↦ ⟨hclB, hqs.continuousOn⟩) fun _ hB_sub hB_ne hB_bdd hB_inv ↦
      exists_hasIteratedBallCover_of_isQuasiStableOn hS hB_ne hB_bdd
        (isPositivelyInvariant_iff.mp hB_inv T) (hqs.mono hB_sub) hσ

/-- **Existence of $T$-discrete exponential attractors and global attractors for quasi-stable
semigroups**: if `S` is an asymptotically closed semigroup on a nonempty complete metric space `V`
with a bounded absorbing set `B₀` on which `S` is quasi-stable at time `T > 0` with respect to `p`
and `(η, κ)`, then for every `σ ∈ (0, 1 - η)` there exist a $T$-discrete exponential attractor
`M₀ ⊆ B₀` and global attractor `A ⊆ M₀` with upper box-counting dimensions bounded by
`Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ)))` and exponential attraction at
every rate `ξ ∈ (0, -(Real.log (η + σ)) / (T • 1))`. -/
theorem exists_isDiscreteExponentialAttractor_of_isQuasiStableOn
    {𝕜 : Type*} [RCLike 𝕜] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {S : 𝒯 → V → V} (hS : IsTimeSemigroup S) (hcl : IsAsymptoticallyClosed S)
    {T : 𝒯} (hT : 0 < T) {B₀ : Set V} (hB₀_bdd : IsBounded B₀)
    (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {p : Seminorm 𝕜 Z} {η κ : ℝ} (hqs : IsQuasiStableOn S B₀ T p η κ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (1 - η)) :
    ∃ M₀ A : Set V,
      IsDiscreteExponentialAttractor S T M₀ ∧ IsGlobalAttractorSemigroup S A ∧
      M₀ ⊆ B₀ ∧ A ⊆ M₀ ∧
      Metric.realUpperBoxDim M₀ ≤
        Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
      Metric.realUpperBoxDim A ≤
        Real.logb (1 / (η + σ)) (seminormUnitBallCapacity p (σ / (2 * κ))) ∧
      ∀ ξ : ℝ, 0 < ξ → ξ < -(Real.log (η + σ)) / (T • (1 : ℝ)) →
        ExponentiallyAttractsAt S ξ M₀ := by
  obtain ⟨M₀, hM₀, hM₀_sub, hM₀_dim, hM₀_attr, hA_ex⟩ :=
    exists_isDiscreteExponentialAttractor_of_isQuasiStableOn_or_isClosed hS hT hB₀_bdd hB₀_abs
      (Or.inl hcl) hqs hσ
  obtain ⟨A, hA, hA_sub, hA_dim⟩ := hA_ex hcl
  exact ⟨M₀, A, hM₀, hA, hM₀_sub, hA_sub, hM₀_dim, hA_dim, hM₀_attr⟩

end CompleteMetric

end DiscreteAttractorAssembly

/-! ### Kuratowski $\alpha$-contraction and asymptotic compactness of quasi-stable semigroups -/

section AlphaContractionAndAsymptoticCompactness

section PointwiseStep

variable {𝒯 V : Type*} [PseudoMetricSpace V] {𝕜 : Type*} [RCLike 𝕜]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {S : 𝒯 → V → V} {B₀ : Set V} {T : 𝒯} {p : Seminorm 𝕜 Z} {η κ : ℝ}

/-- Every map `S T` that is quasi-stable on `B₀` maps bounded subsets `D ⊆ B₀` to bounded sets. -/
theorem IsQuasiStableOn.isBounded_image (hqs : IsQuasiStableOn S B₀ T p η κ) {D : Set V}
    (hDB₀ : D ⊆ B₀) (hD : IsBounded D) : IsBounded (S T '' D) := by
  rcases (hqs.mono hDB₀).exists_lipschitzOn with ⟨L, hL, hlip⟩
  rcases Metric.isBounded_iff.mp hD with ⟨M, hM⟩
  refine Metric.isBounded_iff.mpr ⟨L * max M 0, ?_⟩
  rintro _ ⟨x, hxD, rfl⟩ _ ⟨y, hyD, rfl⟩
  exact (hlip x hxD y hyD).trans (mul_le_mul_of_nonneg_left ((hM hxD hyD).trans (le_max_left M 0))
    hL)

/-- Extended Kuratowski measure contraction under `IsQuasiStableOn`: for every bounded subset
`D ⊆ B₀`, `eKuratowskiMeasure (S T '' D) ≤ ENNReal.ofReal η * eKuratowskiMeasure D`. -/
theorem IsQuasiStableOn.eKuratowskiMeasure_image_le (hqs : IsQuasiStableOn S B₀ T p η κ)
    {D : Set V} (hDB₀ : D ⊆ B₀) (hD : IsBounded D) :
    Metric.eKuratowskiMeasure (S T '' D) ≤ ENNReal.ofReal η * Metric.eKuratowskiMeasure D := by
  rcases D.eq_empty_or_nonempty with rfl | _
  · simp
  · rcases hqs with ⟨K, h⟩
    have hη0 := h.eta_nonneg; have hη1 := h.eta_lt_one
    have hD_prec := (h.mono hDB₀).isPrecompactPseudometricOn hD
    have hfin_α := (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hD).ne
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let δ4 : ℝ≥0 := δ / 4
    have hlt_iInf : Metric.eKuratowskiMeasure D < Metric.eKuratowskiMeasure D + (δ4 : ℝ≥0∞) :=
      ENNReal.lt_add_right hfin_α (ENNReal.coe_ne_zero.mpr (by dsimp [δ4]; positivity))
    rw [Metric.eKuratowskiMeasure_def, iInf_lt_iff] at hlt_iInf
    rcases hlt_iInf with ⟨r, hr_lt⟩; rw [iInf_lt_iff] at hr_lt
    rcases hr_lt with ⟨⟨n, hn⟩, hr_bound⟩
    let ε : ℝ := ((r : ℝ) + (δ : ℝ) / 4) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let σ : ℝ := (δ : ℝ) / (4 * ε)
    have hσ_pos : 0 < σ := div_pos hδ_real (mul_pos (by norm_num) hε_pos)
    have hcov := hasDiamCover_image_add_mul_diamRestrictedDistinguishableSup hD_prec hη0
      (fun x hx y hy ↦ h.dist_le (hDB₀ hx) (hDB₀ hy)) hε_pos hσ_pos
      (hn.mono_scale (by dsimp [ε]; linarith))
    let s_real : ℝ := η * (r : ℝ) + 3 * (δ : ℝ) / 4
    have hscale : 2 * ((η + σ) * ε) ≤ s_real := by
      have h2σε : 2 * (σ * ε) = (δ : ℝ) / 2 := by dsimp [σ]; field_simp [hε_pos.ne']; ring
      have h2ε : 2 * ε = (r : ℝ) + (δ : ℝ) / 4 := by dsimp [ε]; ring
      calc 2 * ((η + σ) * ε) = η * (2 * ε) + 2 * (σ * ε) := by ring
        _ = η * (r : ℝ) + η * ((δ : ℝ) / 4) + (δ : ℝ) / 2 := by rw [h2ε, h2σε]; ring
        _ ≤ η * (r : ℝ) + 1 * ((δ : ℝ) / 4) + (δ : ℝ) / 2 := by gcongr
        _ = s_real := by dsimp [s_real]; ring
    let s : ℝ≥0 := ⟨s_real, by dsimp [s_real]; positivity⟩
    have hcov_s : Metric.HasDiamCover (s : ℝ) (S T '' D) _ := hcov.mono_scale hscale
    have hδ4_eq : (δ4 : ℝ≥0∞) = ENNReal.ofReal ((δ : ℝ) / 4) := by
      dsimp [δ4]; rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
    calc Metric.eKuratowskiMeasure (S T '' D)
      _ ≤ (s : ℝ≥0∞) := Metric.eKuratowskiMeasure_le_of_hasDiamCover hcov_s
      _ = ENNReal.ofReal η * (r : ℝ≥0∞) + ENNReal.ofReal (3 * (δ : ℝ) / 4) := by
          rw [← ENNReal.ofReal_coe_nnreal]; change ENNReal.ofReal s_real = _; dsimp [s_real]
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hη0,
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal η * (Metric.eKuratowskiMeasure D + (δ4 : ℝ≥0∞)) +
            ENNReal.ofReal (3 * (δ : ℝ) / 4) := by gcongr; exact hr_bound.le
      _ = ENNReal.ofReal η * Metric.eKuratowskiMeasure D +
            ENNReal.ofReal (η * ((δ : ℝ) / 4) + 3 * (δ : ℝ) / 4) := by
          rw [mul_add, add_assoc, hδ4_eq, ← ENNReal.ofReal_mul hη0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal η * Metric.eKuratowskiMeasure D + (δ : ℝ≥0∞) := by
          gcongr; rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hη1, hδ_real])

/-- Real Kuratowski measure contraction under `IsQuasiStableOn`: for every bounded subset `D ⊆ B₀`,
`kuratowskiMeasure (S T '' D) ≤ η * kuratowskiMeasure D`. -/
theorem IsQuasiStableOn.kuratowskiMeasure_image_le (hqs : IsQuasiStableOn S B₀ T p η κ)
    {D : Set V} (hDB₀ : D ⊆ B₀) (hD : IsBounded D) :
    Metric.kuratowskiMeasure (S T '' D) ≤ η * Metric.kuratowskiMeasure D := by
  have hfin : ENNReal.ofReal η * Metric.eKuratowskiMeasure D ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hD).ne
  have hle := ENNReal.toReal_mono hfin (hqs.eKuratowskiMeasure_image_le hDB₀ hD)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hqs.eta_nonneg, ← Metric.kuratowskiMeasure_def,
    ← Metric.kuratowskiMeasure_def] at hle

/-- If `S` is quasi-stable on `B₀` at time `T` with contraction factor `η ∈ [0, 1)` and
`S T '' B₀ ⊆ B₀`, then `S T` is a Kuratowski `α`-contraction on `B₀` with factor `η`. -/
theorem IsQuasiStableOn.isAlphaContractionOn (hqs : IsQuasiStableOn S B₀ T p η κ)
    (hB₀_inv : S T '' B₀ ⊆ B₀) :
    Metric.IsAlphaContractionOn ⟨η, hqs.eta_nonneg⟩ (S T) B₀ := by
  let q : ℝ≥0 := ⟨η, hqs.eta_nonneg⟩
  change Metric.IsAlphaContractionOn q (S T) B₀
  refine Metric.isAlphaContractionOn_iff.mpr
    ⟨hqs.eta_lt_one, mapsTo_iff_image_subset.mpr hB₀_inv,
      fun _ hDB₀ hD ↦ hqs.isBounded_image hDB₀ hD, fun _ hDB₀ hD ↦ ?_⟩
  have hq_eq : (q : ℝ≥0∞) = ENNReal.ofReal η := (ENNReal.ofReal_eq_coe_nnreal hqs.eta_nonneg).symm
  rw [hq_eq]; exact hqs.eKuratowskiMeasure_image_le hDB₀ hD

end PointwiseStep

section AsymptoticCompactness

variable {𝒯 V : Type*} [AddCommMonoid 𝒯] [LinearOrder 𝒯] [CanonicallyOrderedAdd 𝒯]
  {𝕜 : Type*} [RCLike 𝕜] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- If `S` is a semigroup with a bounded absorbing set `B₀` on which `S` is quasi-stable at time
`T`, then for every bounded positively invariant subset `D ⊆ V`,
`eKuratowskiMeasure (S t '' D) → 0` as `t → ∞`. -/
theorem IsQuasiStableOn.tendsto_eKuratowskiMeasure_zero [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B₀ : Set V} {p : Seminorm 𝕜 Z} {η κ : ℝ}
    (hqs : IsQuasiStableOn S B₀ T p η κ) (hS : IsTimeSemigroup S)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {D : Set V} (hD_bdd : IsBounded D) (hD_inv : IsPositivelyInvariant S D) :
    Tendsto (fun t : 𝒯 ↦ Metric.eKuratowskiMeasure (S t '' D)) atTop (𝓝 0) := by
  rcases isAbsorbingSemigroup_iff.mp hB₀_abs D hD_bdd with ⟨t_D, ht_D⟩
  have hiter_sub : ∀ k : ℕ, S (t_D + k • T) '' D ⊆ B₀ := fun k ↦ ht_D le_self_add
  have hiter_bdd : ∀ k : ℕ, IsBounded (S (t_D + k • T) '' D) :=
    fun k ↦ hB₀_bdd.subset (hiter_sub k)
  have hiter_meas : ∀ k : ℕ, Metric.eKuratowskiMeasure (S (t_D + k • T) '' D) ≤
      (ENNReal.ofReal η) ^ k * Metric.eKuratowskiMeasure (S t_D '' D) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : S (t_D + (k + 1) • T) '' D = S T '' (S (t_D + k • T) '' D) := by
        rw [add_nsmul, one_nsmul, show t_D + (k • T + T) = T + (t_D + k • T) by abel,
          hS.image_add]
      rw [heq]
      exact (hqs.eKuratowskiMeasure_image_le (hiter_sub k) (hiter_bdd k)).trans
        ((mul_le_mul_of_nonneg_left ih zero_le).trans_eq (by rw [pow_succ', mul_assoc]))
  have hfin_0 : Metric.eKuratowskiMeasure (S t_D '' D) ≠ ⊤ := by
    simpa using (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr (hiter_bdd 0)).ne
  have hpow_lim : Tendsto
      (fun k : ℕ ↦ (ENNReal.ofReal η) ^ k * Metric.eKuratowskiMeasure (S t_D '' D))
      atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hqs.eta_lt_one))
      (Or.inr hfin_0)
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hpow_lim) ε hε) with ⟨k, hk⟩
  refine eventually_atTop.mpr ⟨t_D + k • T, fun t ht ↦ ?_⟩
  rcases exists_add_of_le ht with ⟨s, rfl⟩
  have hsub : S ((t_D + k • T) + s) '' D ⊆ S (t_D + k • T) '' D := by
    rw [hS.image_add]; exact image_mono (isPositivelyInvariant_iff.mp hD_inv s)
  exact (Metric.eKuratowskiMeasure_mono hsub).trans ((hiter_meas k).trans (hk k le_rfl))

/-- If `S` is a semigroup with a bounded absorbing set `B₀` on which `S` is quasi-stable at time
`T`, then for every bounded positively invariant subset `D ⊆ V`,
`kuratowskiMeasure (S t '' D) → 0` as `t → ∞`. -/
theorem IsQuasiStableOn.tendsto_kuratowskiMeasure_zero [PseudoMetricSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B₀ : Set V} {p : Seminorm 𝕜 Z} {η κ : ℝ}
    (hqs : IsQuasiStableOn S B₀ T p η κ) (hS : IsTimeSemigroup S)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀)
    {D : Set V} (hD_bdd : IsBounded D) (hD_inv : IsPositivelyInvariant S D) :
    Tendsto (fun t : 𝒯 ↦ Metric.kuratowskiMeasure (S t '' D)) atTop (𝓝 0) := by
  have hext := hqs.tendsto_eKuratowskiMeasure_zero hS hB₀_bdd hB₀_abs hD_bdd hD_inv
  have htoReal : Tendsto (fun t : 𝒯 ↦ (Metric.eKuratowskiMeasure (S t '' D)).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hext
  exact htoReal.congr fun t ↦ (Metric.kuratowskiMeasure_def (S t '' D)).symm

/-- **Asymptotic compactness of quasi-stable semigroups**: on a complete metric space `V`, any
semigroup `S` possessing a bounded absorbing set `B₀` on which `S` is quasi-stable at some time `T`
satisfies `IsAsymptoticallyCompactSemigroup S`. -/
theorem IsQuasiStableOn.isAsymptoticallyCompactSemigroup [MetricSpace V] [CompleteSpace V]
    {S : 𝒯 → V → V} {T : 𝒯} {B₀ : Set V} {p : Seminorm 𝕜 Z} {η κ : ℝ}
    (hqs : IsQuasiStableOn S B₀ T p η κ) (hS : IsTimeSemigroup S)
    (hB₀_bdd : IsBounded B₀) (hB₀_abs : IsAbsorbingSemigroup S B₀) :
    IsAsymptoticallyCompactSemigroup S := by
  rw [isAsymptoticallyCompactSemigroup_iff]
  intro B hB _ τ hτ x hx
  rcases isAbsorbingSemigroup_iff.mp hB₀_abs B hB with ⟨t_B, ht_B⟩
  let D : Set V := ⋃ s ≥ t_B, S s '' B
  have hD_sub : D ⊆ B₀ := fun _ hy ↦ let ⟨_, hs, hys⟩ := mem_iUnion₂.mp hy; ht_B hs hys
  have hD_inv : IsPositivelyInvariant S D := isPositivelyInvariant_iff.mpr fun u ↦ by
    rintro _ ⟨_, hy, rfl⟩; rcases mem_iUnion₂.mp hy with ⟨s, hs, b, hbB, rfl⟩
    rw [← hS.map_add]; exact mem_iUnion₂.mpr ⟨u + s, hs.trans le_add_self, ⟨b, hbB, rfl⟩⟩
  have hlim_D := hqs.tendsto_eKuratowskiMeasure_zero hS hB₀_bdd hB₀_abs (hB₀_bdd.subset hD_sub)
    hD_inv
  let u : ℕ → V := fun k ↦ S (τ k) (x k)
  have hu_zero : Metric.eKuratowskiMeasure (range u) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hlim_D) ε
      (ENNReal.coe_pos.mpr hε)) with ⟨t₁, ht₁⟩
    rcases eventually_atTop.mp (hτ.eventually (eventually_ge_atTop (t₁ + t_B))) with ⟨N, hN⟩
    have hdecomp : range u = u '' {k | k < N} ∪ u '' {k | N ≤ k} := by
      ext w; simp only [mem_range, mem_union, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨k, hk⟩ ↦ (lt_or_ge k N).imp (fun h ↦ ⟨k, h, hk⟩) (fun h ↦ ⟨k, h, hk⟩),
        by rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> exact ⟨k, rfl⟩⟩
    have htail : u '' {k | N ≤ k} ⊆ S t₁ '' D := by
      rintro _ ⟨k, hk, rfl⟩; rcases exists_add_of_le (hN k hk) with ⟨d, hd⟩
      dsimp [u]; rw [hd, show t₁ + t_B + d = t₁ + (t_B + d) by abel, hS.map_add]
      exact ⟨S (t_B + d) (x k), mem_iUnion₂.mpr ⟨t_B + d, le_self_add, ⟨x k, hx k, rfl⟩⟩, rfl⟩
    rw [hdecomp, Metric.eKuratowskiMeasure_union,
      ((Set.finite_lt_nat N).image u).eKuratowskiMeasure_eq_zero, zero_max]
    exact (Metric.eKuratowskiMeasure_mono htail).trans (ht₁ t₁ le_rfl)
  rcases (Metric.eKuratowskiMeasure_eq_zero_iff_isCompact_closure.mp hu_zero).isSeqCompact
    (fun k ↦ subset_closure (mem_range_self k)) with ⟨y, _, φ, hφ, hy_lim⟩
  exact ⟨y, φ, hφ, hy_lim⟩

end AsymptoticCompactness

end AlphaContractionAndAsymptoticCompactness

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Infinite-dimensional separation witness for `IsCompactSeminorm`: on `ℓ^∞(ℕ, ℝ)`, the ambient
norm seminorm `normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤)` is not a compact seminorm. -/
theorem not_isCompactSeminorm_normSeminorm_lp_top :
    ¬ IsCompactSeminorm (normSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  intro hp
  have hprec := hp.isPrecompactPseudometricOn_sub
    (Metric.isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) ⊤)) (r := 1))
  have heq : (fun (w z : lp (fun _ : ℕ ↦ ℝ) ⊤) ↦ (normSeminorm ℝ _) (w - z)) = dist := by
    ext w z; simp [dist_eq_norm]
  rw [heq] at hprec
  exact not_isPrecompactPseudometricOn_dist_lInfty hprec

/-- Positive witness for `IsQuasiStableOn`: on any nontrivial real normed space `X`, the
exponential contraction semigroup `fun t : ℝ≥0 ↦ expContractionFlow 1 t` on `closedBall 0 1` at
`T = 1` satisfies `IsQuasiStableOn` and moves a point of `closedBall 0 1`. -/
theorem exists_isQuasiStableOn_expContractionFlow {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] :
    ∃ x ∈ Metric.closedBall (0 : X) 1,
      expContractionFlow 1 (1 : ℝ) x ≠ x ∧
      IsQuasiStableOn (fun t : ℝ≥0 ↦ expContractionFlow (E := X) 1 t)
        (Metric.closedBall 0 1) (1 : ℝ≥0) (0 : Seminorm ℝ ℝ) (Real.exp (-1)) 1 := by
  rcases exists_ne (0 : X) with ⟨v, hv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : X := ‖v‖⁻¹ • v
  have hx_ball : x ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hx_ne : x ≠ 0 := smul_ne_zero (inv_ne_zero hv_pos.ne') hv
  have hmove : expContractionFlow 1 (1 : ℝ) x ≠ x := fun heq ↦ by
    rw [expContractionFlow_apply, neg_mul, mul_one] at heq
    have hsub : (Real.exp (-1) - 1) • x = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hx_ne ((smul_eq_zero.mp hsub).resolve_left
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne))
  refine ⟨x, hx_ball, hmove, ⟨fun _ ↦ 0, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by norm_num), zero_lt_one, isCompactSeminorm_zero ℝ,
    fun _ _ _ _ ↦ by simp, fun a _ b _ ↦ ?_⟩⟩
  simp only [NNReal.coe_one, expContractionFlow_apply, mul_one, sub_self, map_zero, add_zero,
    dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]

/-- Infinite-dimensional negative witness for `IsQuasiStableOn`: on `ℓ^∞(ℕ, ℝ)`, the constant
identity semigroup `fun (_ : ℝ≥0) x ↦ x` is not quasi-stable on `closedBall 0 1` at `T = 1` for any
auxiliary normed space `Z`, seminorm `p`, or parameters `(η, κ)`. -/
theorem not_isQuasiStableOn_id_closedBall_lp_top {𝕜 : Type*} [RCLike 𝕜] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (p : Seminorm 𝕜 Z) (η κ : ℝ) :
    ¬ IsQuasiStableOn (fun (_ : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℝ) ⊤) ↦ x)
      (Metric.closedBall 0 1) 1 p η κ := by
  intro hqs
  have hle := hqs.kuratowskiMeasure_image_le Subset.rfl Metric.isBounded_closedBall
  rw [image_id', Metric.kuratowskiMeasure_closedBall_lp_top zero_le_one] at hle
  linarith [hqs.eta_lt_one]

end Witnesses

end Papers.arxiv_2506_10388
