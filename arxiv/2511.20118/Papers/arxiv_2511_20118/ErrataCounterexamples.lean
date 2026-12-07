module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_20118.CaratheodoryKolmogorov
public import Papers.arxiv_2511_20118.GaussianProcessLaw

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2511.20118v2`

This module formalizes under standard Lean axioms the three genuine-carrier counterexamples
documented in `README.md#formalization-notes`:

1. **Missing finiteness hypothesis in continuity at `∅` for inner-regular additive contents**
   (`main.tex` L494–L496, `\label{l:stetigcompact}`): On `ℝ` equipped with the Borel `σ`-algebra
   `R = {s : Set ℝ | MeasurableSet s}` and compact system `C = {K : Set ℝ | IsCompact K}`,
   Lebesgue measure `volume` defines an `[0, ∞]`-valued additive content `lebesgueBorelContent`
   that is inner regular with respect to `C`, yet the antitone Borel sequence `A n = [n, ∞)` has
   empty intersection while `μ (A n) = ∞` does not converge to `0`
   (`not_tendsto_zero_lebesgue_innerRegular_compact`).
2. **Pair-domain typo in item (2) of the pair reduction lemma** (`main.tex` L823–L831,
   `\label{lem:pair_reduction}`): On `T = ℝ` with `J = {0, 2}`, `a = 2`, `c = 1`, and `n = 1`,
   `(#J : ℝ≥0∞) ≤ a ^ n` holds, yet no subset `K ⊆ J ×ˢ J` can satisfy `edist s t ≤ n * c` for
   all `(s, t) ∈ J ×ˢ J` because `(0, 2) ∈ J ×ˢ J` has `edist 0 2 = 2 > 1`
   (`not_pair_reduction_forall_mem_product`).
3. **Transpose order in affine pushforward covariance matrix** (`main.tex` L630, cf.
   `\eqref{eq:gausslin}` at L205–L208): On `EuclideanSpace ℝ (Fin 2)` with `C = 1`, `m = 0`,
   `b = 0`, and `A = E_{0, 1}`, pushing `multivariateGaussian m C` forward along `x ↦ A x + b`
   yields covariance matrix `A * C * A.transpose` rather than `A.transpose * C * A`, so the literal
   `A.transpose * C * A` formula fails (`not_multivariateGaussian_map_affine_transpose_left`).

## Main declarations

* `Papers.«arxiv-2511.20118».lebesgueBorelContent`
* `Papers.«arxiv-2511.20118».isInnerRegularContentWRT_lebesgueBorelContent`
* `Papers.«arxiv-2511.20118».not_tendsto_zero_lebesgue_innerRegular_compact`
* `Papers.«arxiv-2511.20118».not_pair_reduction_forall_mem_product`
* `Papers.«arxiv-2511.20118».not_multivariateGaussian_map_affine_transpose_left`

## Source correspondence

* `\label{l:stetigcompact}` (`main.tex` L494–L496) & `README.md#formalization-notes` item 1:
  `lebesgueBorelContent`, `isInnerRegularContentWRT_lebesgueBorelContent`,
  `not_tendsto_zero_lebesgue_innerRegular_compact`.
* `\label{lem:pair_reduction}` (`main.tex` L823–L831) & `README.md#formalization-notes` item 2:
  `not_pair_reduction_forall_mem_product`.
* `main.tex` L630 (cf. `\eqref{eq:gausslin}` at L205–L208) & `README.md#formalization-notes`
  item 3: `not_multivariateGaussian_map_affine_transpose_left`.
-/

public section

namespace Papers.arxiv_2511_20118

open Filter MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped ENNReal Finset Topology

/-! ### Counterexample 1: Infinite inner-regular additive content on Borel sets of `ℝ` -/

/-- Lebesgue measure on `ℝ` bundled as an `[0, ∞]`-valued additive content on the Borel set ring
`{s : Set ℝ | MeasurableSet s}`. -/
noncomputable def lebesgueBorelContent : AddContent ℝ≥0∞ {s : Set ℝ | MeasurableSet s} where
  toFun s := volume s
  empty' := measure_empty
  sUnion' I hI hdisj _ := by
    rw [sUnion_eq_biUnion]
    exact measure_biUnion_finset hdisj fun s hs ↦ hI hs

/-- Unapplied coercion formula for `lebesgueBorelContent`. -/
theorem lebesgueBorelContent_def :
    (lebesgueBorelContent : Set ℝ → ℝ≥0∞) = fun s ↦ (volume : Measure ℝ) s := by rfl

/-- Evaluation of `lebesgueBorelContent` on `s : Set ℝ` equals `volume s`. -/
@[simp, grind =]
theorem lebesgueBorelContent_apply (s : Set ℝ) :
    lebesgueBorelContent s = (volume : Measure ℝ) s := by rfl

/-- Lebesgue Borel content on `ℝ` is inner regular with respect to compact subsets on all Borel
measurable sets, including sets of infinite measure. -/
theorem isInnerRegularContentWRT_lebesgueBorelContent :
    IsInnerRegularContentWRT {s : Set ℝ | MeasurableSet s} lebesgueBorelContent
      (· ∈ {K : Set ℝ | IsCompact K}) (fun _ ↦ True) := by
  rw [isInnerRegularContentWRT_iff]
  intro A hA _
  simp only [lebesgueBorelContent_apply, mem_ofPred]
  refine le_antisymm ?_ (iSup₂_le fun K _ ↦ iSup_le fun hKA ↦ measure_mono hKA)
  let B : ℕ → Set ℝ := fun n ↦ A ∩ Icc (-(n : ℝ)) (n : ℝ)
  have hB_mono : Monotone B := fun m n hmn x hx ↦
    ⟨hx.1, ⟨(neg_le_neg (Nat.cast_le.mpr hmn)).trans hx.2.1, hx.2.2.trans (Nat.cast_le.mpr hmn)⟩⟩
  have hB_union : (⋃ n, B n) = A := by
    ext x
    simp only [B, mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun ⟨_, hxA, _⟩ ↦ hxA, fun hxA ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, hxA, abs_le.mp hn⟩
  have hvol_eq : volume A = ⨆ n, volume (B n) := by
    rw [← hB_union]
    exact hB_mono.measure_iUnion
  rw [hvol_eq]
  refine iSup_le fun n ↦ le_of_forall_lt fun r hr ↦ ?_
  have hBn_meas : MeasurableSet (B n) := hA.inter isClosed_Icc.measurableSet
  have hBn_fin : volume (B n) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
  obtain ⟨K, hKB, hKc, hrK⟩ := hBn_meas.exists_lt_isCompact_of_ne_top hBn_fin hr
  exact hrK.trans_le (le_iSup₂_of_le K hKc (le_iSup_of_le (hKB.trans inter_subset_left) le_rfl))

/-- Counterexample showing that an `[0, ∞]`-valued additive content on a set ring `R` containing
a compact system `C` can be inner regular with respect to `C` yet fail continuity from above at
`∅` when the finiteness hypothesis `∀ A ∈ R, μ A ≠ ∞` is omitted. -/
theorem not_tendsto_zero_lebesgue_innerRegular_compact :
    let R : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let C : Set (Set ℝ) := {K : Set ℝ | IsCompact K}
    let μ : AddContent ℝ≥0∞ R := lebesgueBorelContent
    let A : ℕ → Set ℝ := fun n ↦ Ici (n : ℝ)
    IsSetRing R ∧ IsCompactSystem C ∧ C ⊆ R ∧
      IsInnerRegularContentWRT R μ (· ∈ C) (fun _ ↦ True) ∧
      (∀ n, A n ∈ R) ∧ Antitone A ∧ (⋂ n, A n) = ∅ ∧
      ¬ Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
  dsimp only
  refine ⟨⟨mem_ofPred.mpr MeasurableSet.empty,
      fun _ _ hs ht ↦ mem_ofPred.mpr ((mem_ofPred.mp hs).union (mem_ofPred.mp ht)),
      fun _ _ hs ht ↦ mem_ofPred.mpr ((mem_ofPred.mp ht).diff (mem_ofPred.mp hs) |> fun _ ↦
        (mem_ofPred.mp hs).diff (mem_ofPred.mp ht))⟩,
    isCompactSystem_isCompact ℝ,
    fun _ hK ↦ mem_ofPred.mpr (mem_ofPred.mp hK).isClosed.measurableSet,
    isInnerRegularContentWRT_lebesgueBorelContent, fun _ ↦ mem_ofPred.mpr measurableSet_Ici,
    fun _ _ hmn ↦ Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn), ?_, ?_⟩
  · refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact not_le_of_gt hn (mem_iInter.mp hx n)
  · intro hlim
    have hconst : (fun n : ℕ ↦ lebesgueBorelContent (Ici (n : ℝ))) = fun _ ↦ ∞ := by
      ext n
      simp [Real.volume_Ici]
    rw [hconst] at hlim
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-! ### Counterexample 2: Pair-domain typo in item (2) of the pair reduction lemma -/

/-- Counterexample showing that in the pair reduction lemma on `T = ℝ`, quantifying item (2) over
all `(s, t) ∈ J ×ˢ J` rather than `(s, t) ∈ K` is false even for `J = {0, 2}`, `a = 2`, `c = 1`,
and `n = 1`. -/
theorem not_pair_reduction_forall_mem_product :
    let J : Finset ℝ := {0, 2}
    let a : ℝ≥0∞ := 2
    let c : ℝ≥0∞ := 1
    let n : ℕ := 1
    (#J : ℝ≥0∞) ≤ a ^ n ∧
      ¬ ∃ K : Finset (ℝ × ℝ), K ⊆ J ×ˢ J ∧
        ∀ s t, (s, t) ∈ J ×ˢ J → edist s t ≤ n * c := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hcard : #({0, 2} : Finset ℝ) = 2 := Finset.card_pair (by norm_num)
    simp [hcard]
  · rintro ⟨_, _, hbound⟩
    have hmem : ((0 : ℝ), (2 : ℝ)) ∈ ({0, 2} : Finset ℝ) ×ˢ ({0, 2} : Finset ℝ) := by simp
    have hle : edist (0 : ℝ) (2 : ℝ) ≤ (1 : ℕ) * (1 : ℝ≥0∞) := hbound 0 2 hmem
    have hedist : edist (0 : ℝ) (2 : ℝ) = 2 := by
      rw [edist_dist, Real.dist_eq]
      norm_num
    rw [hedist] at hle
    norm_num at hle

/-! ### Counterexample 3: Transpose order in affine pushforward covariance matrix -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for a non-symmetric matrix `A`, the
pushforward of `multivariateGaussian m C` (`C` positive semidefinite) under `x ↦ A x + b` does not
have covariance matrix `A.transpose * C * A` (the true covariance matrix is `A * C * A.transpose`,
proved in `multivariateGaussian_map_affine`). -/
theorem not_multivariateGaussian_map_affine_transpose_left :
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let m : EuclideanSpace ℝ (Fin 2) := 0
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
    C.PosSemidef ∧
      (multivariateGaussian m C).map (fun x ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) + b) ≠
        multivariateGaussian (WithLp.toLp 2 (A *ᵥ WithLp.ofLp m) + b) (A.transpose * C * A) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨Matrix.PosSemidef.one, fun heq ↦ ?_⟩
  have hmap := multivariateGaussian_map_affine (0 : EuclideanSpace ℝ (Fin 2)) 0
    (C := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one A
  have hmu :
      multivariateGaussian (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) + 0)
          (A * 1 * A.transpose) =
        multivariateGaussian (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) + 0)
          (A.transpose * 1 * A) := hmap.symm.trans heq
  have hpsd_left : (A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * A.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  have hpsd_right : (A.transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) * A).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self A
  have hvar := congrArg (fun ν ↦ Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; ν]) hmu
  dsimp only at hvar
  rw [variance_eval_multivariateGaussian hpsd_left 0,
    variance_eval_multivariateGaussian hpsd_right 0] at hvar
  simp [A, Matrix.mul_apply] at hvar

end Papers.arxiv_2511_20118
