module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.WishartAdaptiveQuery
public import Papers.arxiv_2507_19290.GaussianInnerProd
public import Papers.arxiv_2507_19290.WishartBlockReduction

import all Papers.arxiv_2507_19290.QueryModel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Adaptive Wishart Query Decomposition and Two-Sided Block Anti-Concentration

Formalizes `\label{lem:wishart_query}` (`main.tex` L867–875) and
the unified two-sided Wishart block anti-concentration bound used by both
`\label{thm:two_sided_lower_bound}` and `\label{cor:butterfly}`:

1. **`lem_wishart_query_orthonormal`**: Direct translation of Braverman–Hazan–Simchowitz (2020)
   Lemma 13 for measurable orthonormal-preserving adaptive query rules.
2. **`lem_wishart_query`**: Extension to arbitrary measurable two-sided `AdaptiveMatvecAlg`
   algorithms on symmetric Wishart inputs `A = G * Gᵀ`, reconstructing the algorithm transcript
   measurably from adaptive orthonormalized queries `(Q, R)` via Householder complements.
3. **`lem_wishart_query_requires_orthonormality`**: Erratum witness demonstrating that the omitted
   orthonormality / linear-independence guard is genuinely necessary (`n = 2, m = 1, q₀ = 0`).
4. **`prob_two_sided_wishart_block_ge`**: For any grid embedding `(rEmb, cEmb : Fin z ↪ Fin n)`
   with `20_000_002 ≤ z` and `2 * m ≤ z`, any measurable `m`-query two-sided matvec algorithm
   incurs Frobenius error at least `z √z / 200` on `embedGridMat rEmb cEmb (G * Gᵀ)` with
   probability at least `24 / 25`.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{lem:wishart_query}` (L867–875): `lem_wishart_query_orthonormal`, `lem_wishart_query`.
  - `\label{thm:two_sided_lower_bound}` (L911–945): `prob_two_sided_wishart_block_ge`.

## Formalization Notes

- `\label{lem:wishart_query}` (L867–875) omits the linear-independence / orthonormality
  hypothesis on `q₁, ..., q_m`; `lem_wishart_query_requires_orthonormality` documents the `q₀ = 0`
  counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2507_19290

section WishartQueryLemma

private lemma measurable_transpose_mat {a b : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin a) (Fin b) ℝ → Matrix (Fin b) (Fin a) ℝ) := by
  rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply

private lemma measurable_mulVec_comp {α : Type*} [MeasurableSpace α] {a b : ℕ}
    {f : α → Matrix (Fin a) (Fin b) ℝ} {g : α → Fin b → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x *ᵥ g x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_iff.mp hf) i j).mul ((measurable_pi_apply j).comp hg)

private lemma measurable_colsToMatrix {α : Type*} [MeasurableSpace α] {n k : ℕ}
    {f : α → Fin k → Fin n → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ Matrix.of fun (i : Fin n) (j : Fin k) ↦ f x j i) := by
  rw [Matrix.measurable_iff]; intro i j
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

private def safeUnitVec {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ) : Fin r → ℝ :=
  if v = 0 then Pi.single ⟨0, hr⟩ 1 else (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

private lemma safeUnitVec_dotProduct_self {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ) :
    safeUnitVec hr v ⬝ᵥ safeUnitVec hr v = 1 := by
  by_cases hv : v = 0
  · simp [safeUnitVec, hv]
  · have hpos : 0 < v ⬝ᵥ v := by
      have hne : ∃ i : Fin r, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      simpa [dotProduct, sq] using Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simp only [safeUnitVec, hv, ↓reduceIte, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma sqrt_dotProduct_smul_safeUnitVec {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ) :
    Real.sqrt (v ⬝ᵥ v) • safeUnitVec hr v = v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < v ⬝ᵥ v := by
      have hne : ∃ i : Fin r, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      obtain ⟨i₀, hi₀⟩ := hne
      simpa [dotProduct, sq] using Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simp only [safeUnitVec, hv, ↓reduceIte, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]

private lemma measurable_safeUnitVec {r : ℕ} (hr : 1 ≤ r) : Measurable (safeUnitVec hr) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hdot : Measurable (fun v : Fin r → ℝ ↦ v ⬝ᵥ v) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).mul (measurable_pi_apply i)
  exact measurable_pi_iff.mpr fun i ↦
    ((continuous_sqrt.measurable.comp hdot).inv).mul (measurable_pi_apply i)

private def recoverAlgPrefix {n m : ℕ} {Ω Out : Type*} (hmn : m ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) :
    (k : ℕ) → k ≤ m → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin k → Fin n → ℝ
  | 0, _, _, _ => Fin.elim0
  | k + 1, hk, qs, rs =>
    let hk' : k ≤ m := Nat.le_of_succ_le hk
    let prevQs : Fin k → Fin n → ℝ := fun j ↦ qs j.castSucc
    let prevRs : Fin k → Fin n → ℝ := fun j ↦ rs j.castSucc
    let prevAns := recoverAlgPrefix hmn alg ω k hk' prevQs prevRs
    let xk := (alg.step ⟨k, hk⟩ ω prevAns).2
    let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ prevQs j i
    let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ prevRs j i
    let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
    let uRem := Vkᵀ *ᵥ xk
    let ak := Rk *ᵥ (Qkᵀ *ᵥ xk) + Real.sqrt (uRem ⬝ᵥ uRem) • rs (Fin.last k)
    @Fin.snoc k (fun _ ↦ Fin n → ℝ) prevAns ak

private lemma measurable_dotProduct_self {α : Type*} [MeasurableSpace α] {r : ℕ}
    {f : α → Fin r → ℝ} (hf : Measurable f) : Measurable (fun x ↦ f x ⬝ᵥ f x) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hf)

private lemma measurable_recoverAlgPrefix {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] (hmn : m ≤ n)
    {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable) :
    ∀ (k : ℕ) (hk : k ≤ m),
      Measurable (fun p : Ω × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        recoverAlgPrefix hmn alg p.1 k hk p.2.1 p.2.2)
  | 0, _ => measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
  | k + 1, hk => by
    let hk' : k ≤ m := Nat.le_of_succ_le hk
    let Z := Ω × (Fin (k + 1) → Fin n → ℝ) × (Fin (k + 1) → Fin n → ℝ)
    let prevProj : Z → Ω × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) := fun p ↦
      (p.1, fun j ↦ p.2.1 j.castSucc, fun j ↦ p.2.2 j.castSucc)
    have hproj : Measurable prevProj :=
      measurable_fst.prodMk
        ((measurable_pi_iff.mpr fun j ↦
            (measurable_pi_apply j.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr fun j ↦
            (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_snd)))
    have hprev := (measurable_recoverAlgPrefix hmn halg k hk').comp hproj
    have hxk :=
      measurable_snd.comp ((halg.step_measurable ⟨k, hk⟩).comp (measurable_fst.prodMk hprev))
    have hQk := measurable_colsToMatrix (measurable_fst.comp (measurable_snd.comp hproj))
    have hRk := measurable_colsToMatrix (measurable_snd.comp (measurable_snd.comp hproj))
    have hVk := (measurable_wishartComplementFrame (by omega : k ≤ n)).comp hQk
    have huRem := measurable_mulVec_comp (measurable_transpose_mat.comp hVk) hxk
    have huDot := measurable_dotProduct_self huRem
    have hrlast : Measurable (fun p : Z ↦ p.2.2 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)
    have hterm1 := measurable_mulVec_comp hRk
      (measurable_mulVec_comp (measurable_transpose_mat.comp hQk) hxk)
    have hterm2 := (continuous_sqrt.measurable.comp huDot).smul hrlast
    have hak := hterm1.add hterm2
    refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j
    · convert hak using 1
      funext p
      simp only [recoverAlgPrefix, Fin.snoc_last, Z, prevProj, Function.comp_apply, Pi.add_apply]
      rfl
    · convert (measurable_pi_apply j').comp hprev using 1
      funext p
      simp only [recoverAlgPrefix, Fin.snoc_castSucc, Z, prevProj, Function.comp_apply]

private def twoSidedQStep {n m : ℕ} {Ω Out : Type*} (hmn : m ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (k : Fin m)
    (qs rs : Fin k.1 → Fin n → ℝ) : Fin n → ℝ :=
  let prevAns := recoverAlgPrefix hmn alg ω k.1 k.isLt.le qs rs
  let xk := (alg.step k ω prevAns).2
  let Qk : Matrix (Fin n) (Fin k.1) ℝ := Matrix.of fun i j ↦ qs j i
  let Vk := wishartComplementFrame (by omega : k.1 ≤ n) Qk
  Vk *ᵥ safeUnitVec (by omega : 1 ≤ n - k.1) (Vkᵀ *ᵥ xk)

private lemma measurable_twoSidedQStep {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] (hmn : m ≤ n)
    {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable) (k : Fin m) :
    Measurable (fun p : Ω × (Fin k.1 → Fin n → ℝ) × (Fin k.1 → Fin n → ℝ) ↦
      twoSidedQStep hmn alg p.1 k p.2.1 p.2.2) := by
  have hprev := measurable_recoverAlgPrefix hmn halg k.1 k.isLt.le
  have hxk := measurable_snd.comp ((halg.step_measurable k).comp (measurable_fst.prodMk hprev))
  have hQk : Measurable (fun p : Ω × (Fin k.1 → Fin n → ℝ) × (Fin k.1 → Fin n → ℝ) ↦
      (Matrix.of fun i j ↦ p.2.1 j i : Matrix (Fin n) (Fin k.1) ℝ)) :=
    measurable_colsToMatrix (measurable_fst.comp measurable_snd)
  have hVk := (measurable_wishartComplementFrame (by omega : k.1 ≤ n)).comp hQk
  have hu := (measurable_safeUnitVec (by omega : 1 ≤ n - k.1)).comp
    (measurable_mulVec_comp (measurable_transpose_mat.comp hVk) hxk)
  exact measurable_mulVec_comp hVk hu

private lemma twoSidedQStep_orthonormal {n m : ℕ} {Ω Out : Type*} (hmn : m ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) (k : Fin m) (qs rs : Fin k.1 → Fin n → ℝ) :
    twoSidedQStep hmn alg ω k qs rs ⬝ᵥ twoSidedQStep hmn alg ω k qs rs = 1 ∧
      ∀ j : Fin k.1, qs j ⬝ᵥ twoSidedQStep hmn alg ω k qs rs = 0 := by
  let Qk : Matrix (Fin n) (Fin k.1) ℝ := Matrix.of fun i j ↦ qs j i
  let Vk := wishartComplementFrame (by omega : k.1 ≤ n) Qk
  let u := safeUnitVec (by omega : 1 ≤ n - k.1)
    (Vkᵀ *ᵥ (alg.step k ω (recoverAlgPrefix hmn alg ω k.1 k.isLt.le qs rs)).2)
  have hVk_orth : Vkᵀ * Vk = 1 := by
    have h := isUnitaryCols_wishartComplementFrame (by omega : k.1 ≤ n) Qk
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hnorm : (Vk *ᵥ u) ⬝ᵥ (Vk *ᵥ u) = 1 := by
    calc (Vk *ᵥ u) ⬝ᵥ (Vk *ᵥ u)
        = (u ᵥ* Vkᵀ) ⬝ᵥ (Vk *ᵥ u) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = u ⬝ᵥ (Vkᵀ *ᵥ (Vk *ᵥ u)) := (Matrix.dotProduct_mulVec u Vkᵀ (Vk *ᵥ u)).symm
      _ = u ⬝ᵥ ((Vkᵀ * Vk) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ u := by rw [hVk_orth, Matrix.one_mulVec]
      _ = 1 := safeUnitVec_dotProduct_self _ _
  have horth (j : Fin k.1) : qs j ⬝ᵥ (Vk *ᵥ u) = 0 := by
    have hq0 : Qkᵀ *ᵥ (Vk *ᵥ u) = 0 := by
      rw [Matrix.mulVec_mulVec, transpose_mul_wishartComplementFrame, Matrix.zero_mulVec]
    simpa [Matrix.mulVec, dotProduct, Qk] using congrFun hq0 j
  exact ⟨hnorm, horth⟩

private lemma recoverAlgPrefix_evalPrefix {n m : ℕ} {Ω Out : Type*} (hmn : m ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (ω : Ω) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let hist := adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) k hk A
      recoverAlgPrefix hmn alg ω k hk hist.1 hist.2 = alg.evalPrefix ω A k hk
  | 0, _ => rfl
  | k + 1, hk => by
    let hk' : k ≤ m := Nat.le_of_succ_le hk
    have ih := recoverAlgPrefix_evalPrefix hmn alg ω hA k hk'
    dsimp only at ih ⊢
    have hcast1 (j : Fin k) :
        (adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) (k + 1) hk A).1 j.castSucc =
        (adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) k hk' A).1 j := by
      simp [adaptiveOrthonormalQueryHist_succ, Fin.snoc_castSucc]
    have hcast2 (j : Fin k) :
        (adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) (k + 1) hk A).2 j.castSucc =
        (adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) k hk' A).2 j := by
      simp [adaptiveOrthonormalQueryHist_succ, Fin.snoc_castSucc]
    funext idx
    cases idx using Fin.lastCases with
    | last =>
      rw [recoverAlgPrefix, Fin.snoc_last, alg.evalPrefix_last ω A hk]
      dsimp only
      simp_rw [hcast1, hcast2, ih]
      let hist := adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) k hk' A
      let hist1 := adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg ω) (k + 1) hk A
      let prevAns := alg.evalPrefix ω A k hk'
      let xk := (alg.step ⟨k, hk⟩ ω prevAns).2
      let Qk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.1 j i
      let Rk : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ hist.2 j i
      let Vk := wishartComplementFrame (by omega : k ≤ n) Qk
      let qk := twoSidedQStep hmn alg ω ⟨k, hk⟩ hist.1 hist.2
      have horth := isOrthonormal_adaptiveOrthonormalQueryHist
        (fun k' qs rs _ _ ↦ twoSidedQStep_orthonormal hmn alg ω k' qs rs) hk' A
      have hQk_cols : Qk.IsUnitaryCols := by
        rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; by_cases hij : i = j
        · subst hij; simpa [Qk, Matrix.mul_apply, dotProduct] using horth.1 i
        · simpa [Qk, Matrix.mul_apply, dotProduct, hij] using horth.2 i j hij
      have hVVT : Vk * Vkᵀ = 1 - Qk * Qkᵀ :=
        wishartComplementFrame_mul_transpose_eq_one_sub (by omega : k ≤ n) hQk_cols
      have hRk_eq : Rk = A * Qk := by
        ext i j
        change hist.2 j i = (A * Qk) i j
        rw [adaptiveOrthonormalQueryHist_snd_eq_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rfl
      have hrlast : hist1.2 (Fin.last k) = A *ᵥ qk := by
        simp [hist1, adaptiveOrthonormalQueryHist_succ, Fin.snoc_last, qk, hist]
      have hqk_eq : qk = Vk *ᵥ safeUnitVec (by omega : 1 ≤ n - k) (Vkᵀ *ᵥ xk) := by
        change twoSidedQStep hmn alg ω ⟨k, hk⟩ hist.1 hist.2 = _
        dsimp only [twoSidedQStep]
        rw [ih]
      have hterm1 : Rk *ᵥ (Qkᵀ *ᵥ xk) = A *ᵥ ((Qk * Qkᵀ) *ᵥ xk) := by
        rw [hRk_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have hterm2 : Real.sqrt ((Vkᵀ *ᵥ xk) ⬝ᵥ (Vkᵀ *ᵥ xk)) • hist1.2 (Fin.last k) =
          A *ᵥ ((Vk * Vkᵀ) *ᵥ xk) := by
        rw [hrlast, hqk_eq, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
          sqrt_dotProduct_smul_safeUnitVec]
        exact congrArg (A *ᵥ ·) (Matrix.mulVec_mulVec xk Vk Vkᵀ)
      change Rk *ᵥ (Qkᵀ *ᵥ xk) +
          Real.sqrt ((Vkᵀ *ᵥ xk) ⬝ᵥ (Vkᵀ *ᵥ xk)) • hist1.2 (Fin.last k) =
        matvecSide (alg.step ⟨k, hk⟩ ω prevAns).1 A *ᵥ xk
      rw [hterm1, hterm2, ← Matrix.mulVec_add, ← Matrix.add_mulVec, hVVT, add_sub_cancel,
        Matrix.one_mulVec, matvecSide_eq_of_isSymm hA]
    | cast idx' =>
      rw [recoverAlgPrefix, Fin.snoc_castSucc]
      simp_rw [hcast1, hcast2, ih]
      exact (alg.evalPrefix_castSucc ω A hk idx').symm

private lemma measurable_queryHist_param {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (qStep : α → (k : Fin m) → (Fin k.1 → Fin n → ℝ) → (Fin k.1 → Fin n → ℝ) → Fin n → ℝ)
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : α × (Fin k.1 → Fin n → ℝ) × (Fin k.1 → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2)) :
    ∀ {k : ℕ} (hk : k ≤ m),
      Measurable (fun p : α × Matrix (Fin n) (Fin n) ℝ ↦
        adaptiveOrthonormalQueryHist (qStep p.1) k hk p.2)
  | 0, hk => by
    simp_rw [adaptiveOrthonormalQueryHist_zero _ hk]
    exact measurable_const
  | k + 1, hk => by
    have ih := measurable_queryHist_param qStep hq_meas (Nat.le_of_succ_le hk)
    have hqk := (hq_meas ⟨k, hk⟩).comp (measurable_fst.prodMk ih)
    have hrk := measurable_mulVec_comp measurable_snd hqk
    simp_rw [adaptiveOrthonormalQueryHist_succ]
    refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_) (measurable_pi_iff.mpr fun j ↦ ?_)
    · cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hqk
      | cast j' =>
        simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j').comp (measurable_fst.comp ih)
    · cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hrk
      | cast j' =>
        simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j').comp (measurable_snd.comp ih)

private def twoSidedPost {n m : ℕ} {Ω Out : Type*} (hmn : m ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω Out)
    (z : Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Ω) :
    Out × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin (n - m)) ℝ :=
  (alg.output z.2.2 (recoverAlgPrefix hmn alg z.2.2 m le_rfl
      (fun j i ↦ z.1 i j) (fun j i ↦ z.2.1 i j)),
    wishartQueryDelta z.1 z.2.1, wishartComplementFrame hmn z.1)

private lemma measurable_twoSidedPost {n m : ℕ} {Ω Out : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Out] (hmn : m ≤ n)
    {alg : AdaptiveMatvecAlg n m Ω Out} (halg : alg.IsMeasurable) :
    Measurable (twoSidedPost hmn alg) := by
  let Z := Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin m) ℝ × Ω
  have hqCols : Measurable (fun z : Z ↦ fun (j : Fin m) (i : Fin n) ↦ z.1 i j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      Matrix.measurable_apply.comp measurable_fst
  have hrCols : Measurable (fun z : Z ↦ fun (j : Fin m) (i : Fin n) ↦ z.2.1 i j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      Matrix.measurable_apply.comp (measurable_fst.comp measurable_snd)
  have hrec := (measurable_recoverAlgPrefix hmn halg m le_rfl).comp
    ((measurable_snd.comp measurable_snd).prodMk (hqCols.prodMk hrCols))
  have hout := halg.output_measurable.comp ((measurable_snd.comp measurable_snd).prodMk hrec)
  have hQR : Measurable (fun z : Z ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hΔ := (measurable_wishartQueryDelta (m := m) (n := n)).comp hQR
  have hV := (measurable_wishartComplementFrame (n := n) hmn).comp
    (measurable_fst : Measurable fun z : Z ↦ z.1)
  exact hout.prodMk (hΔ.prodMk hV)

/-- **Braverman–Hazan–Simchowitz Wishart query decomposition** for
measurable orthonormal-preserving adaptive query schemes. -/
theorem lem_wishart_query_orthonormal {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    [IsProbabilityMeasure P_Ω] {m n : ℕ} (hmn : m ≤ n)
    {qStep : Ω → (k : Fin m) → (Fin k → Fin n → ℝ) → (Fin k → Fin n → ℝ) → Fin n → ℝ}
    (hq_meas : ∀ k : Fin m,
      Measurable (fun p : Ω × (Fin k → Fin n → ℝ) × (Fin k → Fin n → ℝ) ↦
        qStep p.1 k p.2.1 p.2.2))
    (hq_orth : ∀ (ω : Ω) (k : Fin m) (qs rs : Fin k → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      qStep ω k qs rs ⬝ᵥ qStep ω k qs rs = 1 ∧ ∀ j, qs j ⬝ᵥ qStep ω k qs rs = 0) :
    let P := (TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω
    let G_hat := fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
      wishartAdaptiveResidual (qStep p.2) hmn m (le_refl m) p.1
    Measurable G_hat ∧
      (∀ Q : Matrix (Fin n) (Fin m) ℝ, (wishartComplementFrame hmn Q).IsUnitaryCols) ∧
      HasLaw G_hat (TauCeti.Probability.stdGaussianMatrix (n - m) (n - m)) P ∧
      IndepFun (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦
        (adaptiveOrthonormalQ (qStep p.2) (p.1 * p.1ᵀ),
          adaptiveOrthonormalR (qStep p.2) (p.1 * p.1ᵀ), p.2))
        G_hat P ∧
      ∀ᵐ p ∂P,
        let Q := adaptiveOrthonormalQ (qStep p.2) (p.1 * p.1ᵀ)
        let R := adaptiveOrthonormalR (qStep p.2) (p.1 * p.1ᵀ)
        let V := wishartComplementFrame hmn Q
        p.1 * p.1ᵀ = wishartQueryDelta Q R + V * (G_hat p * (G_hat p)ᵀ) * Vᵀ :=
  ProbabilityTheory.wishart_adaptive_query_decomp_randomized hmn hq_meas hq_orth

/-- **Adaptive Wishart query decomposition** for any measurable
randomized two-sided `AdaptiveMatvecAlg`: after `m ≤ n` adaptive matvec queries to `A = G * Gᵀ`,
there exist measurable maps `Δ`, `V` (`Vᵀ * V = 1`), and `G_hat ~ stdGaussianMatrix (n - m) (n - m)`
independent of `(alg.run ω A, Δ, V)` such that `A = Δ + V * (G_hat * G_hatᵀ) * Vᵀ` a.s. -/
theorem lem_wishart_query {Ω Out : Type*} [MeasurableSpace Ω] [MeasurableSpace Out]
    {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω] {m n : ℕ} (hmn : m ≤ n)
    (alg : AdaptiveMatvecAlg n m Ω Out) (halg : alg.IsMeasurable) :
    let P := (TauCeti.Probability.stdGaussianMatrix n n).prod P_Ω
    ∃ (Δ : Matrix (Fin n) (Fin n) ℝ × Ω → Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ × Ω → Matrix (Fin n) (Fin (n - m)) ℝ)
      (G_hat : Matrix (Fin n) (Fin n) ℝ × Ω → Matrix (Fin (n - m)) (Fin (n - m)) ℝ),
      Measurable Δ ∧ Measurable V ∧ Measurable G_hat ∧
      (∀ p, (V p)ᵀ * V p = 1) ∧
      HasLaw G_hat (TauCeti.Probability.stdGaussianMatrix (n - m) (n - m)) P ∧
      IndepFun (fun p ↦ (alg.run p.2 (p.1 * p.1ᵀ), Δ p, V p)) G_hat P ∧
      ∀ᵐ p ∂P, p.1 * p.1ᵀ = Δ p + V p * (G_hat p * (G_hat p)ᵀ) * (V p)ᵀ := by
  intro P
  have hq_meas : ∀ k : Fin m,
      Measurable (fun p : Ω × (Fin k.1 → Fin n → ℝ) × (Fin k.1 → Fin n → ℝ) ↦
        twoSidedQStep hmn alg p.1 k p.2.1 p.2.2) :=
    fun k ↦ measurable_twoSidedQStep hmn halg k
  have hq_orth : ∀ (ω : Ω) (k : Fin m) (qs rs : Fin k.1 → Fin n → ℝ),
      (∀ j, qs j ⬝ᵥ qs j = 1) → (∀ i j, i ≠ j → qs i ⬝ᵥ qs j = 0) →
      twoSidedQStep hmn alg ω k qs rs ⬝ᵥ twoSidedQStep hmn alg ω k qs rs = 1 ∧
        ∀ j, qs j ⬝ᵥ twoSidedQStep hmn alg ω k qs rs = 0 :=
    fun ω k qs rs _ _ ↦ twoSidedQStep_orthonormal hmn alg ω k qs rs
  obtain ⟨hG_meas, hV_orth, hG_law, hInd, hae⟩ :=
    lem_wishart_query_orthonormal (P_Ω := P_Ω) hmn hq_meas hq_orth
  let Q_of : Matrix (Fin n) (Fin n) ℝ × Ω → Matrix (Fin n) (Fin m) ℝ :=
    fun p ↦ adaptiveOrthonormalQ (twoSidedQStep hmn alg p.2) (p.1 * p.1ᵀ)
  let R_of : Matrix (Fin n) (Fin n) ℝ × Ω → Matrix (Fin n) (Fin m) ℝ :=
    fun p ↦ adaptiveOrthonormalR (twoSidedQStep hmn alg p.2) (p.1 * p.1ᵀ)
  have hA_meas : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Ω ↦ p.1 * p.1ᵀ) :=
    TauCeti.measurable_matrix_mul.comp
      (measurable_fst.prodMk (measurable_transpose_mat.comp measurable_fst))
  have hhist_param :=
    (measurable_queryHist_param (twoSidedQStep hmn alg) hq_meas (le_refl m)).comp
      (measurable_snd.prodMk hA_meas)
  have hQ_meas : Measurable Q_of := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [Q_of, adaptiveOrthonormalQ_apply]
    exact (measurable_pi_apply i).comp
      ((measurable_pi_apply j).comp (measurable_fst.comp hhist_param))
  have hR_meas : Measurable R_of := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [R_of, adaptiveOrthonormalR_apply]
    exact (measurable_pi_apply i).comp
      ((measurable_pi_apply j).comp (measurable_snd.comp hhist_param))
  have hpost_eq : ∀ p : Matrix (Fin n) (Fin n) ℝ × Ω,
      twoSidedPost hmn alg (Q_of p, R_of p, p.2) =
        (alg.run p.2 (p.1 * p.1ᵀ), wishartQueryDelta (Q_of p) (R_of p),
          wishartComplementFrame hmn (Q_of p)) := fun p ↦ by
    have hsymm : (p.1 * p.1ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hrec := recoverAlgPrefix_evalPrefix hmn alg p.2 hsymm m le_rfl
    have hq_eta : (fun j i ↦ Q_of p i j) =
        (adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg p.2)
          m (le_refl m) (p.1 * p.1ᵀ)).1 := by
      ext j i; simp [Q_of]
    have hr_eta : (fun j i ↦ R_of p i j) =
        (adaptiveOrthonormalQueryHist (twoSidedQStep hmn alg p.2)
          m (le_refl m) (p.1 * p.1ᵀ)).2 := by
      ext j i; simp [R_of]
    simp only [twoSidedPost, hq_eta, hr_eta, hrec]
    rw [AdaptiveMatvecAlg.run_def, AdaptiveMatvecAlg.evalAnswers_def]
  refine ⟨fun p ↦ wishartQueryDelta (Q_of p) (R_of p),
    fun p ↦ wishartComplementFrame hmn (Q_of p),
    fun p ↦ wishartAdaptiveResidual (twoSidedQStep hmn alg p.2) hmn m (le_refl m) p.1,
    measurable_wishartQueryDelta.comp (hQ_meas.prodMk hR_meas),
    (measurable_wishartComplementFrame hmn).comp hQ_meas, hG_meas, fun p ↦ ?_,
    hG_law, ?_, hae⟩
  · have h := hV_orth (Q_of p)
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · exact (hInd.comp (measurable_twoSidedPost hmn halg) measurable_id).congr
      (ae_of_all _ hpost_eq) (ae_of_all _ fun _ ↦ rfl)

/-- Erratum witness for `\label{lem:wishart_query}` (`main.tex` L867–875): without an
orthonormality / linear-independence hypothesis on `q₁, ..., q_m`, e.g. `q₀ = 0` at `n = 2, m = 1`,
no residual factor `G_hat` can satisfy `G * Gᵀ = Δ(Q, R) + V(Q) * (G_hat * G_hatᵀ) * V(Q)ᵀ` when
`(G * Gᵀ).PosDef`. -/
theorem lem_wishart_query_requires_orthonormality :
    let qStep_bad : (k : Fin 1) → (Fin k → Fin 2 → ℝ) → (Fin k → Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun _ _ _ ↦ 0
    ∀ (G : Matrix (Fin 2) (Fin 2) ℝ), (G * Gᵀ).PosDef →
      ∀ (G_hat : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ),
        let Q := adaptiveOrthonormalQ qStep_bad (G * Gᵀ)
        let R := adaptiveOrthonormalR qStep_bad (G * Gᵀ)
        let V := wishartComplementFrame (by decide : 1 ≤ 2) Q
        G * Gᵀ ≠ wishartQueryDelta Q R + V * (G_hat G * (G_hat G)ᵀ) * Vᵀ :=
  ProbabilityTheory.exists_wishart_adaptive_query_counterexample_zero_query

end WishartQueryLemma

section BlockAntiConcentration

private lemma prob_wishart_sub_fixed_ge {z r : ℕ} (hz : 20_000_002 ≤ z)
    (hr_lb : 10_000_001 ≤ r) (hz_le : z ≤ 2 * r) (Z₀ : Matrix (Fin r) (Fin r) ℝ) :
    (24 / 25 : ℝ) ≤ (TauCeti.Probability.stdGaussianMatrix r r).real
      {G : Matrix (Fin r) (Fin r) ℝ |
        (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
          (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ - Z₀‖)} := by
  let μ_r := TauCeti.Probability.stdGaussianMatrix r r
  have hr_pos : 0 < r := by omega
  have hr_gt : 4000 / (1 / 50 : ℝ) ^ 2 < (r : ℝ) := by
    have h1 : (10_000_001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lb
    linarith
  let δ : ℝ := (1 / 50 : ℝ) * Real.sqrt (r : ℝ)
  let S : Fin r → Fin r → Set (Matrix (Fin r) (Fin r) ℝ) :=
    fun i j ↦ {G | |(G * Gᵀ) i j - Z₀ i j| < δ}
  have hA_meas : Measurable (fun G : Matrix (Fin r) (Fin r) ℝ ↦ G * Gᵀ) :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_transpose_mat)
  have hS_meas (i j : Fin r) : MeasurableSet (S i j) :=
    measurableSet_lt (continuous_abs.measurable.comp
      (((Matrix.measurable_apply (i := i) (j := j)).comp hA_meas).sub measurable_const))
      measurable_const
  let badCount : Matrix (Fin r) (Fin r) ℝ → ℝ := fun G ↦
    ∑ i : Fin r, ∑ j : Fin r, (S i j).indicator (fun _ ↦ (1 : ℝ)) G
  have hbad_meas : Measurable badCount :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator (hS_meas i j)
  have hind_int (i j : Fin r) :
      Integrable (fun G ↦ (S i j).indicator (fun _ ↦ (1 : ℝ)) G) μ_r :=
    (integrable_const (1 : ℝ)).indicator (hS_meas i j)
  have hbad_int : Integrable badCount μ_r :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hind_int i j
  have hbad_nn (G : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ badCount G :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hbad_exp : ∫ G, badCount G ∂μ_r ≤ (r : ℝ) ^ 2 / 50 := by
    dsimp only [badCount]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hind_int i j]
    have hrow (i : Fin r) :
        ∫ G, (∑ j : Fin r, (S i j).indicator (fun _ ↦ (1 : ℝ)) G) ∂μ_r ≤
          (r : ℝ) / 50 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hind_int i j]
      calc ∑ j : Fin r, ∫ G, (S i j).indicator (fun _ ↦ (1 : ℝ)) G ∂μ_r
          = ∑ j : Fin r, μ_r.real (S i j) :=
            Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_indicator_one (hS_meas i j)
        _ ≤ ∑ _j : Fin r, (1 / 50 : ℝ) := Finset.sum_le_sum fun j _ ↦
            (prob_wishart_entry_abs_sub_lt (by norm_num) hr_gt i j (Z₀ i j)).le
        _ = (r : ℝ) / 50 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc ∑ i : Fin r, ∫ G, (∑ j : Fin r, (S i j).indicator (fun _ ↦ (1 : ℝ)) G) ∂μ_r
        ≤ ∑ _i : Fin r, (r : ℝ) / 50 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (r : ℝ) ^ 2 / 50 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hC_pos : (0 : ℝ) < (r : ℝ) ^ 2 / 2 := by positivity
  have hbad_prob : μ_r.real {G | (r : ℝ) ^ 2 / 2 ≤ badCount G} ≤ 1 / 25 := by
    refine (markov_real_le hbad_meas hbad_int hbad_nn hC_pos).trans ?_
    calc (∫ G, badCount G ∂μ_r) / ((r : ℝ) ^ 2 / 2)
        ≤ ((r : ℝ) ^ 2 / 50) / ((r : ℝ) ^ 2 / 2) := div_le_div_of_nonneg_right hbad_exp hC_pos.le
      _ = 1 / 25 := by
          have hr2 : (r : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (by exact_mod_cast hr_pos)).ne'
          field_simp [hr2]; norm_num
  have hsub : {G : Matrix (Fin r) (Fin r) ℝ | (r : ℝ) ^ 2 / 2 ≤ badCount G}ᶜ ⊆
      {G : Matrix (Fin r) (Fin r) ℝ |
        (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
          (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ - Z₀‖)} := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
    let goodCount : ℝ :=
      ∑ i : Fin r, ∑ j : Fin r, if G ∈ S i j then (0 : ℝ) else 1
    have hsum_id : badCount G + goodCount = (r : ℝ) ^ 2 := by
      dsimp only [badCount, goodCount]
      rw [← Finset.sum_add_distrib]
      have hrow (i : Fin r) :
          (∑ j : Fin r, (S i j).indicator (fun _ ↦ (1 : ℝ)) G) +
            (∑ j : Fin r, if G ∈ S i j then (0 : ℝ) else 1) = (r : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have hterm (j : Fin r) :
            (S i j).indicator (fun _ ↦ (1 : ℝ)) G + (if G ∈ S i j then (0 : ℝ) else 1) = 1 := by
          by_cases hmem : G ∈ S i j <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hgood_ge : (r : ℝ) ^ 2 / 2 ≤ goodCount := by linarith
    have hfrob_lb : goodCount * δ ^ 2 ≤
        (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ - Z₀‖ ^ 2) := by
      rw [frobenius_norm_sq_eq_sum_sq]
      dsimp only [goodCount]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hmem : G ∈ S i j
      · simp [hmem, sq_nonneg]
      · simp only [hmem, ↓reduceIte, one_mul, Matrix.sub_apply]
        have hge : δ ≤ |(G * Gᵀ) i j - Z₀ i j| := by
          simpa [S, Set.mem_ofPred_eq, not_lt] using hmem
        simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hge 2
    have hsq_lb : ((z : ℝ) * Real.sqrt (z : ℝ) / 200) ^ 2 ≤
        (open scoped Matrix.Norms.Frobenius in ‖G * Gᵀ - Z₀‖ ^ 2) := by
      have hz_real : (z : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hz_le
      have hr3_ge : (z : ℝ) ^ 3 / 8 ≤ (r : ℝ) ^ 3 := by
        have hzr : (z : ℝ) / 2 ≤ (r : ℝ) := by linarith
        calc (z : ℝ) ^ 3 / 8 = ((z : ℝ) / 2) ^ 3 := by ring
          _ ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hzr 3
      have hlhs : ((z : ℝ) * Real.sqrt (z : ℝ) / 200) ^ 2 = (z : ℝ) ^ 3 / 40000 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hrhs : ((r : ℝ) ^ 2 / 2) * δ ^ 2 = (r : ℝ) ^ 3 / 5000 := by
        dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hmid : (z : ℝ) ^ 3 / 40000 ≤ (r : ℝ) ^ 3 / 5000 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hgood_ge (sq_nonneg δ)
      linarith
    open scoped Matrix.Norms.Frobenius in
    exact le_of_sq_le_sq hsq_lb (norm_nonneg _)
  have hcomp_ge : (24 / 25 : ℝ) ≤ μ_r.real {G | (r : ℝ) ^ 2 / 2 ≤ badCount G}ᶜ := by
    rw [measureReal_compl (measurableSet_le measurable_const hbad_meas), probReal_univ]
    linarith
  exact hcomp_ge.trans (measureReal_mono hsub)

private lemma frobenius_norm_eq_sqrt {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖M‖) =
      Real.sqrt (∑ i : Fin a, ∑ j : Fin b, M i j ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [← Real.sqrt_sq (norm_nonneg M), frobenius_norm_sq_eq_sum_sq]

private lemma measurable_extractGridMat {z n : ℕ} (rEmb cEmb : Fin z ↪ Fin n) :
    Measurable (extractGridMat rEmb cEmb) := by
  rw [Matrix.measurable_iff]
  intro a b
  simp only [extractGridMat_apply]
  exact Matrix.measurable_apply

/-- Unified two-sided Wishart block anti-concentration bound: for any grid embeddings
`rEmb, cEmb : Fin z ↪ Fin n` with `20_000_002 ≤ z` and `2 * m ≤ z`, any measurable `m`-query
two-sided matvec algorithm incurs Frobenius error at least `z √z / 200` on
`embedGridMat rEmb cEmb (G * Gᵀ)` with probability at least `24 / 25`. -/
theorem prob_two_sided_wishart_block_ge {z n m : ℕ} (hz : 20_000_002 ≤ z) (hm : 2 * m ≤ z)
    (rEmb cEmb : Fin z ↪ Fin n) {Ω : Type*} [MeasurableSpace Ω] {P_Ω : Measure Ω}
    [IsProbabilityMeasure P_Ω] (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ))
    (halg : alg.IsMeasurable) :
    let μ : Measure (Matrix (Fin n) (Fin n) ℝ) :=
      (TauCeti.Probability.stdGaussianMatrix z z).map (fun G ↦ embedGridMat rEmb cEmb (G * Gᵀ))
    (24 / 25 : ℝ) ≤ (P_Ω.prod μ).real {p : Ω × Matrix (Fin n) (Fin n) ℝ |
      (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
        (open scoped Matrix.Norms.Frobenius in ‖p.2 - alg.run p.1 p.2‖)} := by
  intro μ
  have hmz : m ≤ z := by omega
  let algZ := embedGridAlg rEmb cEmb alg
  have halgZ : algZ.IsMeasurable := isMeasurable_embedGridAlg rEmb cEmb halg
  let P_GP := (TauCeti.Probability.stdGaussianMatrix z z).prod P_Ω
  obtain ⟨Δ, V, G_hat, hΔ_meas, hV_meas, hG_hat_meas, hV_orth, hG_hat_law, hInd, hae⟩ :=
    lem_wishart_query (P_Ω := P_Ω) hmz algZ halgZ
  let r : ℕ := z - m
  have hr_lb : 10_000_001 ≤ r := by omega
  have hz_le : z ≤ 2 * r := by omega
  let QSpace := Matrix (Fin n) (Fin n) ℝ × Matrix (Fin z) (Fin z) ℝ × Matrix (Fin z) (Fin r) ℝ
  let gZ : QSpace → Matrix (Fin r) (Fin r) ℝ :=
    fun q ↦ q.2.2ᵀ * (extractGridMat rEmb cEmb q.1 - q.2.1) * q.2.2
  have hgZ_meas : Measurable gZ := by
    have hV : Measurable (fun q : QSpace ↦ q.2.2) := measurable_snd.comp measurable_snd
    have hV' := measurable_transpose_mat.comp hV
    have hT : Measurable (fun q : QSpace ↦ extractGridMat rEmb cEmb q.1 - q.2.1) := by
      rw [Matrix.measurable_iff]; intro a b
      exact (Matrix.measurable_apply.comp ((measurable_extractGridMat rEmb cEmb).comp
        measurable_fst)).sub (Matrix.measurable_apply.comp (measurable_fst.comp measurable_snd))
    exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hV'.prodMk hT)).prodMk hV)
  let Z : Matrix (Fin z) (Fin z) ℝ × Ω → Matrix (Fin r) (Fin r) ℝ :=
    fun p ↦ gZ (algZ.run p.2 (p.1 * p.1ᵀ), Δ p, V p)
  have hZ_meas : Measurable Z := by
    have hA : Measurable (fun p : Matrix (Fin z) (Fin z) ℝ × Ω ↦ p.1 * p.1ᵀ) :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_transpose_mat.comp measurable_fst))
    have hrun := halgZ.measurable_run.comp (measurable_snd.prodMk hA)
    exact hgZ_meas.comp (hrun.prodMk (hΔ_meas.prodMk hV_meas))
  have hInd_Z : IndepFun Z G_hat P_GP := hInd.comp hgZ_meas measurable_id
  let E : Set (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ) :=
    {q | (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
      (open scoped Matrix.Norms.Frobenius in ‖q.2 * q.2ᵀ - q.1‖)}
  have hE_meas : MeasurableSet E := by
    have heq : E = {q : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ |
        (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
          Real.sqrt (∑ i : Fin r, ∑ j : Fin r, ((q.2 * q.2ᵀ) i j - q.1 i j) ^ 2)} := by
      ext q; simp only [E, Set.mem_ofPred_eq, frobenius_norm_eq_sqrt, Matrix.sub_apply]
    rw [heq]
    have hW : Measurable (fun q : Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ↦
        q.2 * q.2ᵀ) :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_transpose_mat.comp measurable_snd))
    refine measurableSet_le measurable_const (continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    exact (((Matrix.measurable_apply.comp hW).sub
      (Matrix.measurable_apply.comp measurable_fst)).pow_const 2)
  have hP_GP_prob : IsProbabilityMeasure P_GP := inferInstance
  have hZ_map_prob : IsProbabilityMeasure (P_GP.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr hP_GP_prob
  have hjoint : P_GP.map (fun p ↦ (Z p, G_hat p)) =
      (P_GP.map Z).prod (TauCeti.Probability.stdGaussianMatrix r r) := by
    rw [hInd_Z.map_prod_eq_prod_map_map hZ_meas.aemeasurable hG_hat_meas.aemeasurable,
      hG_hat_law.map_eq]
  have hE_enn : (24 / 25 : ℝ≥0∞) ≤ P_GP ((fun p ↦ (Z p, G_hat p)) ⁻¹' E) := by
    rw [← Measure.map_apply (hZ_meas.prodMk hG_hat_meas) hE_meas, hjoint,
      Measure.prod_apply hE_meas]
    calc (24 / 25 : ℝ≥0∞)
        = ∫⁻ _Z₀, (24 / 25 : ℝ≥0∞) ∂(P_GP.map Z) := by simp
      _ ≤ ∫⁻ Z₀, (TauCeti.Probability.stdGaussianMatrix r r) (Prod.mk Z₀ ⁻¹' E)
            ∂(P_GP.map Z) := by
          refine lintegral_mono fun Z₀ ↦ ?_
          have hreal := prob_wishart_sub_fixed_ge hz hr_lb hz_le Z₀
          rw [measureReal_def] at hreal
          have hof := ENNReal.ofReal_le_ofReal hreal
          rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
          have hc : ENNReal.ofReal (24 / 25 : ℝ) = (24 / 25 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          exact hc ▸ hof
  have hE_real : (24 / 25 : ℝ) ≤ P_GP.real ((fun p ↦ (Z p, G_hat p)) ⁻¹' E) := by
    rw [measureReal_def]
    have hto := ENNReal.toReal_mono (measure_ne_top P_GP _) hE_enn
    simpa using hto
  let ψ : Matrix (Fin z) (Fin z) ℝ × Ω → Ω × Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ (p.2, embedGridMat rEmb cEmb (p.1 * p.1ᵀ))
  have hψ_meas : Measurable ψ := by
    have hA : Measurable (fun p : Matrix (Fin z) (Fin z) ℝ × Ω ↦ p.1 * p.1ᵀ) :=
      TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_transpose_mat.comp measurable_fst))
    exact measurable_snd.prodMk ((measurable_embedGridMat rEmb cEmb).comp hA)
  let target : Set (Ω × Matrix (Fin n) (Fin n) ℝ) :=
    {q | (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
      (open scoped Matrix.Norms.Frobenius in ‖q.2 - alg.run q.1 q.2‖)}
  have htarget_meas : MeasurableSet target := by
    have heq : target = {q : Ω × Matrix (Fin n) (Fin n) ℝ |
        (z : ℝ) * Real.sqrt (z : ℝ) / 200 ≤
          Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (q.2 i j - alg.run q.1 q.2 i j) ^ 2)} := by
      ext q; simp only [target, Set.mem_ofPred_eq, frobenius_norm_eq_sqrt, Matrix.sub_apply]
    rw [heq]
    refine measurableSet_le measurable_const (continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    exact (((Matrix.measurable_apply.comp measurable_snd).sub
      (Matrix.measurable_apply.comp halg.measurable_run)).pow_const 2)
  have hsub_ae : ∀ᵐ p ∂P_GP,
      p ∈ (fun p ↦ (Z p, G_hat p)) ⁻¹' E → p ∈ ψ ⁻¹' target := by
    filter_upwards [hae] with p hp hmem
    simp only [Set.mem_preimage, E, target, Set.mem_ofPred_eq, ψ] at hmem ⊢
    open scoped Matrix.Norms.Frobenius in
    have h1 : ‖G_hat p * (G_hat p)ᵀ - Z p‖ ≤
        ‖V p * (G_hat p * (G_hat p)ᵀ) * (V p)ᵀ -
          (extractGridMat rEmb cEmb (algZ.run p.2 (p.1 * p.1ᵀ)) - Δ p)‖ :=
      frobenius_sub_transpose_mul_le (hV_orth p) _ _
    have hsub_eq : V p * (G_hat p * (G_hat p)ᵀ) * (V p)ᵀ -
        (extractGridMat rEmb cEmb (algZ.run p.2 (p.1 * p.1ᵀ)) - Δ p) =
        p.1 * p.1ᵀ -
          extractGridMat rEmb cEmb (alg.run p.2 (embedGridMat rEmb cEmb (p.1 * p.1ᵀ))) := by
      have hrun : algZ.run p.2 (p.1 * p.1ᵀ) =
          alg.run p.2 (embedGridMat rEmb cEmb (p.1 * p.1ᵀ)) :=
        embedGridAlg_run rEmb cEmb alg p.2 (p.1 * p.1ᵀ)
      rw [hrun, hp]
      abel
    rw [hsub_eq] at h1
    have h2 := frobenius_extractGridMat_sub_le rEmb cEmb (p.1 * p.1ᵀ)
      (alg.run p.2 (embedGridMat rEmb cEmb (p.1 * p.1ᵀ)))
    exact hmem.trans (h1.trans h2)
  have h_pre_ge : (24 / 25 : ℝ) ≤ P_GP.real (ψ ⁻¹' target) := by
    refine hE_real.trans ?_
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P_GP _) (MeasureTheory.measure_mono_ae hsub_ae)
  have hmap_ψ : P_GP.map ψ = P_Ω.prod μ := by
    have hA_meas : Measurable (fun G : Matrix (Fin z) (Fin z) ℝ ↦
        embedGridMat rEmb cEmb (G * Gᵀ)) :=
      (measurable_embedGridMat rEmb cEmb).comp
        (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_transpose_mat))
    have h2_meas : Measurable (fun p : Matrix (Fin z) (Fin z) ℝ × Ω ↦
        embedGridMat rEmb cEmb (p.1 * p.1ᵀ)) := hA_meas.comp measurable_fst
    have hind : IndepFun (fun p : Matrix (Fin z) (Fin z) ℝ × Ω ↦ p.2)
        (fun p ↦ embedGridMat rEmb cEmb (p.1 * p.1ᵀ)) P_GP :=
      (indepFun_prod hA_meas measurable_id).symm
    change P_GP.map (fun p ↦ (p.2, embedGridMat rEmb cEmb (p.1 * p.1ᵀ))) = P_Ω.prod μ
    rw [hind.map_prod_eq_prod_map_map measurable_snd.aemeasurable h2_meas.aemeasurable]
    have h1 : P_GP.map Prod.snd = P_Ω := by
      simp [P_GP, Measure.map_snd_prod, measure_univ]
    have h2 : P_GP.map (fun p : Matrix (Fin z) (Fin z) ℝ × Ω ↦
        embedGridMat rEmb cEmb (p.1 * p.1ᵀ)) = μ := by
      have h2_eq : (fun p : Matrix (Fin z) (Fin z) ℝ × Ω ↦
          embedGridMat rEmb cEmb (p.1 * p.1ᵀ)) =
          (fun G ↦ embedGridMat rEmb cEmb (G * Gᵀ)) ∘ Prod.fst := rfl
      rw [h2_eq, ← Measure.map_map hA_meas measurable_fst]
      simp [P_GP, μ, Measure.map_fst_prod, measure_univ]
    rw [h1, h2]
  refine h_pre_ge.trans_eq ?_
  rw [measureReal_def, measureReal_def, ← hmap_ψ, Measure.map_apply hψ_meas htarget_meas]

end BlockAntiConcentration

end Papers.arxiv_2507_19290

end

