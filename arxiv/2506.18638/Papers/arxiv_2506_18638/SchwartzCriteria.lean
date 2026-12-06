module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Tang, "A Selection of Distributions
   and Their Fourier Transforms with Applications in Magnetic Resonance Imaging",
   arXiv:2506.18638, https://arxiv.org/abs/2506.18638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Schwartz Seminorms, Continuity Criterion, and 1D Equivalence Bridge

This module formalizes Section 1 of Kaibo Tang's note on distributions and Fourier transforms
in magnetic resonance imaging:

1. **Definition 1.1 (Schwartz seminorms and topology)**: the countable family of seminorms
   `schwartzSeminormQ n N` on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)` corresponding to
   $$q_N(f) = \sup_{x \in \mathbb{R}^n,\, |\alpha| \le N} (1 + \|x\|)^N \|\partial^\alpha f(x)\|,$$
   its comparison with Mathlib's `SchwartzMap.seminorm`, multi-index coordinate partial derivative
   bounds, and the proof (`withSeminorms_schwartzSeminormQ`) that `{q_N : N ∈ ℕ}` induces the
   standard Fréchet topology of `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.
2. **Definition 1.2 & Continuity Criterion**: `continuous_linearMap_iff_exists_seminormQ`,
   characterizing continuous linear functionals `u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ` by
   a single seminorm estimate `‖u φ‖ ≤ C * schwartzSeminormQ n N φ`, together with the constructor
   `temperedDistributionOfBound` producing an element of `𝓢'(EuclideanSpace ℝ (Fin n), ℂ)`.
3. **Integrable Functions as Tempered Distributions**: `lpToTemperedDistribution` embedding
   `L¹(ℝⁿ; ℂ)` into `𝓢'(EuclideanSpace ℝ (Fin n), ℂ)` with the explicit `N = 1`, `C₁ = ‖f‖_{L¹}`
   seminorm bound `lpToTemperedDistribution_bound`.
4. **One-Dimensional Equivalence Bridge**: isometric identification `realEquivRn1` between `ℝ`
   and `EuclideanSpace ℝ (Fin 1)` lifting to `schwartzRealEquiv` on `𝓢` and `temperedRealEquiv`
   on `𝓢'`.

All declarations are proved under standard Lean axioms.
-/

open scoped SchwartzMap NNReal
open MeasureTheory

namespace Papers.arxiv_2506_18638

public section

/-! ### Section 1.1: The Family of Seminorms `q_N` on `𝓢(ℝⁿ, ℂ)` -/

private theorem schwartzSeminormQ_bounds_nonempty (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    { c : ℝ | 0 ≤ c ∧ ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ c }.Nonempty := by
  let M : ℝ := 2 ^ N * (Finset.Iic (N, N)).sup (fun p => SchwartzMap.seminorm ℂ p.1 p.2) f
  refine ⟨M, mul_nonneg (by positivity) (apply_nonneg _ _), fun m hm x => ?_⟩
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, N)) le_rfl hm f x

private theorem schwartzSeminormQ_bounds_bddBelow (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    BddBelow { c : ℝ | 0 ≤ c ∧ ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ c } :=
  ⟨0, fun _ ⟨hc, _⟩ => hc⟩

private noncomputable def schwartzSeminormQAux (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ c }

private theorem schwartzSeminormQAux_nonneg (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 0 ≤ schwartzSeminormQAux n N f :=
  le_csInf (schwartzSeminormQ_bounds_nonempty n N f) fun _ ⟨hc, _⟩ => hc

private theorem le_schwartzSeminormQAux (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {m : ℕ} (hm : m ≤ N)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ schwartzSeminormQAux n N f :=
  le_csInf (schwartzSeminormQ_bounds_nonempty n N f) fun _ ⟨_, h⟩ => h m hm x

private theorem schwartzSeminormQAux_le_bound (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ M) :
    schwartzSeminormQAux n N f ≤ M :=
  csInf_le (schwartzSeminormQ_bounds_bddBelow n N f) ⟨hMp, hM⟩

private theorem schwartzSeminormQAux_zero (n N : ℕ) :
    schwartzSeminormQAux n N 0 = 0 :=
  le_antisymm
    (schwartzSeminormQAux_le_bound n N 0 le_rfl fun _ _ _ => by simp [FunLike.coe_zero])
    (schwartzSeminormQAux_nonneg n N 0)

private theorem schwartzSeminormQAux_add_le (n N : ℕ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQAux n N (f + g) ≤
      schwartzSeminormQAux n N f + schwartzSeminormQAux n N g := by
  have hfg : (⇑(f + g) : EuclideanSpace ℝ (Fin n) → ℂ) = ⇑f + ⇑g :=
    funext fun y => add_apply f g y
  refine schwartzSeminormQAux_le_bound n N (f + g)
    (add_nonneg (schwartzSeminormQAux_nonneg n N f) (schwartzSeminormQAux_nonneg n N g))
    fun m hm x => ?_
  calc
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m (f + g) x‖
      ≤ (1 + ‖x‖) ^ N * (‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖) := by
        gcongr
        rw [hfg, iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt]
        exact norm_add_le _ _
    _ = (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ +
        (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m g x‖ := by ring
    _ ≤ schwartzSeminormQAux n N f + schwartzSeminormQAux n N g :=
        add_le_add (le_schwartzSeminormQAux n N f hm x) (le_schwartzSeminormQAux n N g hm x)

private theorem schwartzSeminormQAux_smul_le (n N : ℕ) (c : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQAux n N (c • f) ≤ ‖c‖ * schwartzSeminormQAux n N f := by
  have hcf : (⇑(c • f) : EuclideanSpace ℝ (Fin n) → ℂ) = c • ⇑f := rfl
  refine schwartzSeminormQAux_le_bound n N (c • f)
    (mul_nonneg (norm_nonneg c) (schwartzSeminormQAux_nonneg n N f))
    fun m hm x => ?_
  calc
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m (c • f) x‖
      = ‖c‖ * ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖) := by
        rw [hcf, iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, norm_smul]
        ring
    _ ≤ ‖c‖ * schwartzSeminormQAux n N f := by
        gcongr
        exact le_schwartzSeminormQAux n N f hm x

/-- The `N`-th Schwartz seminorm `q_N` on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, defined as
`sup_{x, m ≤ N} (1 + ‖x‖)^N * ‖iteratedFDeriv ℝ m f x‖`.

Source correspondence: Definition 1.1 (`main.tex:36-42`). -/
noncomputable def schwartzSeminormQ (n N : ℕ) :
    Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  Seminorm.ofSMulLE (schwartzSeminormQAux n N) (schwartzSeminormQAux_zero n N)
    (schwartzSeminormQAux_add_le n N) (schwartzSeminormQAux_smul_le n N)

/-- Explicit `sInf` formula for `schwartzSeminormQ n N f`. -/
theorem schwartzSeminormQ_apply (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQ n N f =
      sInf { c : ℝ | 0 ≤ c ∧ ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
        (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ c } := by
  unfold schwartzSeminormQ
  rfl

/-- `schwartzSeminormQ n N f` dominates `(1 + ‖x‖)^N * ‖iteratedFDeriv ℝ m f x‖` for all `m ≤ N`
and `x ∈ ℝⁿ`. -/
theorem le_schwartzSeminormQ (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {m : ℕ} (hm : m ≤ N) (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ schwartzSeminormQ n N f :=
  le_schwartzSeminormQAux n N f hm x

/-- If `M ≥ 0` bounds `(1 + ‖x‖)^N * ‖iteratedFDeriv ℝ m f x‖` for all `m ≤ N` and `x`, then
`schwartzSeminormQ n N f ≤ M`. -/
theorem schwartzSeminormQ_le_bound (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ m ≤ N, ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ ≤ M) :
    schwartzSeminormQ n N f ≤ M :=
  schwartzSeminormQAux_le_bound n N f hMp hM

/-- Pointwise norm bound `‖f x‖ ≤ schwartzSeminormQ n N f`. -/
theorem norm_le_schwartzSeminormQ (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖f x‖ ≤ schwartzSeminormQ n N f := by
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ N :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  calc
    ‖f x‖ = 1 * ‖iteratedFDeriv ℝ 0 f x‖ := by rw [norm_iteratedFDeriv_zero, one_mul]
    _ ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ 0 f x‖ := by gcongr
    _ ≤ schwartzSeminormQ n N f := le_schwartzSeminormQ n N f (Nat.zero_le N) x

/-- Monotonicity of `schwartzSeminormQ n N` in the order `N`. -/
theorem schwartzSeminormQ_mono {n N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQ n N₁ f ≤ schwartzSeminormQ n N₂ f := by
  refine schwartzSeminormQ_le_bound n N₁ f (apply_nonneg _ _) fun m hm x => ?_
  have hpow : (1 + ‖x‖) ^ N₁ ≤ (1 + ‖x‖) ^ N₂ :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hN
  calc
    (1 + ‖x‖) ^ N₁ * ‖iteratedFDeriv ℝ m f x‖
      ≤ (1 + ‖x‖) ^ N₂ * ‖iteratedFDeriv ℝ m f x‖ := by gcongr
    _ ≤ schwartzSeminormQ n N₂ f := le_schwartzSeminormQ n N₂ f (hm.trans hN) x

/-- Upper bound for `schwartzSeminormQ n N` in terms of Mathlib's `SchwartzMap.seminorm`. -/
theorem schwartzSeminormQ_le_sup_seminorm (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQ n N f ≤
      2 ^ N * (Finset.Iic (N, N)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) f := by
  refine schwartzSeminormQ_le_bound n N f (mul_nonneg (by positivity) (apply_nonneg _ _))
    fun m hm x => ?_
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, N)) le_rfl hm f x

/-- Upper bound for Mathlib's `SchwartzMap.seminorm ℂ k m` when `k ≤ N` and `m ≤ N`. -/
theorem seminorm_le_schwartzSeminormQ (n N k m : ℕ) (hk : k ≤ N) (hm : m ≤ N)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    SchwartzMap.seminorm ℂ k m f ≤ schwartzSeminormQ n N f := by
  refine SchwartzMap.seminorm_le_bound ℂ k m f (apply_nonneg _ _) fun x => ?_
  have h1 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k
  have h2 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ N :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hk
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ := by gcongr; exact h1.trans h2
    _ ≤ schwartzSeminormQ n N f := le_schwartzSeminormQ n N f hm x

/-! ### Multi-index Partial Derivatives and `iteratedFDeriv` Bounds -/

private noncomputable def coordDeriv {n : ℕ} (i : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

private theorem contDiff_coordDeriv {n : ℕ} (i : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (coordDeriv i g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem norm_iteratedFDeriv_coordDeriv_le {n : ℕ} (i : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (coordDeriv i g) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) g x‖ := by
  have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ g) := hg.fderiv_right (by simp)
  have h1 : ‖iteratedFDeriv ℝ k (coordDeriv i g) x‖ ≤
      ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖ :=
    norm_iteratedFDeriv_clm_apply_const (N := ↑(⊤ : ℕ∞)) hf'.contDiffAt (by simp)
  have hsingle : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖iteratedFDeriv ℝ (k + 1) g x‖ = ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  rw [hsingle, one_mul] at h1
  exact h1.trans_eq h2.symm

private theorem contDiff_iterate_coordDeriv {n : ℕ} (i : Fin n) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((coordDeriv i)^[m] g) := by
  induction m generalizing g with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_coordDeriv i (ih hg)

private theorem norm_iteratedFDeriv_iterate_coordDeriv_le {n : ℕ} (i : Fin n) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k ((coordDeriv i)^[m] g) x‖ ≤ ‖iteratedFDeriv ℝ (k + m) g x‖ := by
  induction m generalizing g k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, Nat.add_right_comm k m 1]
    exact (norm_iteratedFDeriv_coordDeriv_le i
      (contDiff_iterate_coordDeriv i m hg) k x).trans (ih hg (k + 1))

private noncomputable def foldPartial {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  l.foldr (fun i acc => (coordDeriv i)^[α i] acc) g

private theorem contDiff_foldPartial {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (foldPartial l α g) := by
  induction l with
  | nil => exact hg
  | cons i l ih =>
    simpa [foldPartial] using contDiff_iterate_coordDeriv i (α i) ih

private theorem norm_iteratedFDeriv_foldPartial_le {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (foldPartial l α g) x‖ ≤
      ‖iteratedFDeriv ℝ (k + (l.map α).sum) g x‖ := by
  induction l generalizing k with
  | nil =>
    simp only [foldPartial, List.foldr_nil]
    exact le_rfl
  | cons i l ih =>
    simp only [foldPartial, List.foldr_cons]
    have hsum : k + α i + (l.map α).sum = k + ((i :: l).map α).sum := by
      simp [Nat.add_assoc]
    rw [← hsum]
    exact (norm_iteratedFDeriv_iterate_coordDeriv_le i (α i)
      (contDiff_foldPartial l α hg) k x).trans (ih (k + α i))

/-- Multi-index coordinate partial derivative `∂^α f` on `EuclideanSpace ℝ (Fin n)`, obtained by
iterating `fderiv ℝ` along the standard basis vectors `EuclideanSpace.single i 1`. -/
noncomputable def multiPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  foldPartial (List.finRange n) α f

/-- Pointwise norm bound `‖∂^α f(x)‖ ≤ ‖D^{|α|} f(x)‖` comparing multi-index coordinate partial
derivatives with the total Fréchet derivative of order `|α| = ∑ i, α i`. -/
theorem norm_multiPartialDeriv_le_iteratedFDeriv {n : ℕ} (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖multiPartialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ := by
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  have h0 := norm_iteratedFDeriv_foldPartial_le (List.finRange n) α hf 0 x
  rwa [norm_iteratedFDeriv_zero, zero_add, hsum] at h0

/-- Multi-index derivative bound in terms of `schwartzSeminormQ n N` when `∑ i, α i ≤ N`. -/
theorem norm_multiPartialDeriv_le_schwartzSeminormQ {n N : ℕ} (α : Fin n → ℕ)
    (hα : ∑ i, α i ≤ N) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α φ x‖ ≤ schwartzSeminormQ n N φ := by
  calc
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α φ x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ (∑ i, α i) φ x‖ := by
        gcongr
        exact norm_multiPartialDeriv_le_iteratedFDeriv α (φ.smooth ⊤) x
    _ ≤ schwartzSeminormQ n N φ := le_schwartzSeminormQ n N φ hα x

/-! ### Equivalence of Seminorm Families on `𝓢(ℝⁿ, ℂ)` -/

/-- The countable family `{q_N : N ∈ ℕ}` of Schwartz seminorms on
`𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
noncomputable def schwartzSeminormQFamily (n : ℕ) :
    SeminormFamily ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ℕ :=
  schwartzSeminormQ n

@[simp]
theorem schwartzSeminormQFamily_apply (n N : ℕ) :
    schwartzSeminormQFamily n N = schwartzSeminormQ n N := by
  unfold schwartzSeminormQFamily
  rfl

/-- The countable family `{q_N : N ∈ ℕ}` induces the exact locally convex topology on
`𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.

Source correspondence: Definition 1.1 (`main.tex:36-42`). -/
theorem withSeminorms_schwartzSeminormQ (n : ℕ) :
    WithSeminorms (schwartzSeminormQFamily n) := by
  refine (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ).congr ?_ ?_
  · intro N
    let C : ℝ≥0 := ⟨2 ^ N, by positivity⟩
    refine ⟨Finset.Iic (N, N), C, fun φ => ?_⟩
    change schwartzSeminormQ n N φ ≤
      (C • (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ)) φ
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    exact schwartzSeminormQ_le_sup_seminorm n N φ
  · intro p
    let N := max p.1 p.2
    refine ⟨{N}, 1, fun φ => ?_⟩
    change (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ p) φ ≤
      ((1 : ℝ≥0) • ({N} : Finset ℕ).sup (schwartzSeminormQFamily n)) φ
    rw [SchwartzMap.schwartzSeminormFamily_apply, Finset.sup_singleton, one_smul,
      schwartzSeminormQFamily_apply]
    exact seminorm_le_schwartzSeminormQ n N p.1 p.2 (le_max_left _ _) (le_max_right _ _) φ

/-! ### Section 1.2: Continuity Criterion for Tempered Distributions -/

/-- A `ℂ`-linear functional `u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ` is continuous if and
only if there exist `N : ℕ` and `C ≥ 0` such that `‖u φ‖ ≤ C * schwartzSeminormQ n N φ` for all
`φ ∈ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.

Source correspondence: Definition 1.2 & Proposition `\ref{criterion}` (`main.tex:44-55`). -/
theorem continuous_linearMap_iff_exists_seminormQ (n : ℕ)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) :
    Continuous u ↔
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ‖u φ‖ ≤ C * schwartzSeminormQ n N φ := by
  constructor
  · intro hu
    have hq : Continuous ((normSeminorm ℂ ℂ).comp u) := continuous_norm.comp hu
    obtain ⟨s, C, _, hC⟩ :=
      Seminorm.bound_of_continuous (withSeminorms_schwartzSeminormQ n) _ hq
    refine ⟨s.sup id, (C : ℝ), C.coe_nonneg, fun φ => ?_⟩
    have hsup : s.sup (schwartzSeminormQFamily n) ≤ schwartzSeminormQ n (s.sup id) :=
      Finset.sup_le fun k hk => schwartzSeminormQ_mono (Finset.le_sup (f := id) hk)
    calc
      ‖u φ‖ = ((normSeminorm ℂ ℂ).comp u) φ := rfl
      _ ≤ (C : ℝ) * (s.sup (schwartzSeminormQFamily n)) φ := by
        have hCφ : ((normSeminorm ℂ ℂ).comp u) φ ≤ (C • s.sup (schwartzSeminormQFamily n)) φ :=
          hC φ
        simpa [smul_apply, NNReal.smul_def, smul_eq_mul] using hCφ
      _ ≤ (C : ℝ) * schwartzSeminormQ n (s.sup id) φ := by gcongr; exact hsup φ
  · rintro ⟨N, C, hC, hbound⟩
    let C' : ℝ≥0 := ⟨C, hC⟩
    refine WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms_schwartzSeminormQ n) u
      ⟨{N}, C', fun φ => ?_⟩
    change ((normSeminorm ℂ ℂ).comp u) φ ≤
      (C' • ({N} : Finset ℕ).sup (schwartzSeminormQFamily n)) φ
    rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul,
      schwartzSeminormQFamily_apply]
    exact hbound φ

/-- Construct a tempered distribution `u ∈ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)` from a `ℂ`-linear
functional bounded by `C * schwartzSeminormQ n N φ`.

Source correspondence: Definition 1.2 & Proposition `\ref{criterion}` (`main.tex:44-55`). -/
noncomputable def temperedDistributionOfBound {n N : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ‖u φ‖ ≤ C * schwartzSeminormQ n N φ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  let uCLM : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ :=
    { u with cont := (continuous_linearMap_iff_exists_seminormQ n u).2 ⟨N, C, hC, hbound⟩ }
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ℂ uCLM

@[simp]
theorem temperedDistributionOfBound_apply {n N : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ‖u φ‖ ≤ C * schwartzSeminormQ n N φ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedDistributionOfBound u hC hbound φ = u φ := by
  unfold temperedDistributionOfBound
  rfl

/-! ### Section 1.3: `L¹(ℝⁿ)` Functions as Tempered Distributions -/

/-- Canonical embedding of `f ∈ L¹(EuclideanSpace ℝ (Fin n); ℂ)` into tempered distributions
`𝓢'(EuclideanSpace ℝ (Fin n), ℂ)`.

Source correspondence: Corollary `\ref{L1}` (`main.tex:57-67`). -/
noncomputable def lpToTemperedDistribution {n : ℕ}
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  Lp.toTemperedDistribution f

@[simp]
theorem lpToTemperedDistribution_apply {n : ℕ}
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    lpToTemperedDistribution f φ = ∫ x, φ x * f x := by
  simp [lpToTemperedDistribution, Lp.toTemperedDistribution_apply]

/-- Explicit `N = 1`, `C₁ = ‖f‖_{L¹}` continuity bound for `lpToTemperedDistribution f`.

Source correspondence: Corollary `\ref{L1}` (`main.tex:57-67`). -/
theorem lpToTemperedDistribution_bound {n : ℕ}
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖lpToTemperedDistribution f φ‖ ≤ ‖f‖ * schwartzSeminormQ n 1 φ := by
  have hf_int : Integrable (fun x => ‖f x‖) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (L1.integrable_coeFn f).norm
  have hnorm : ‖f‖ = ∫ x, ‖f x‖ := L1.norm_eq_integral_norm f
  calc
    ‖lpToTemperedDistribution f φ‖ = ‖∫ x, φ x * f x‖ := by rw [lpToTemperedDistribution_apply]
    _ ≤ ∫ x, ‖φ x * f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖φ x‖ * ‖f x‖ := by simp only [norm_mul]
    _ ≤ ∫ x, schwartzSeminormQ n 1 φ * ‖f x‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          (hf_int.const_mul _) (ae_of_all _ fun x => ?_)
        exact mul_le_mul_of_nonneg_right (norm_le_schwartzSeminormQ n 1 φ x) (norm_nonneg _)
    _ = schwartzSeminormQ n 1 φ * ∫ x, ‖f x‖ := integral_const_mul _ _
    _ = ‖f‖ * schwartzSeminormQ n 1 φ := by rw [← hnorm, mul_comm]

/-! ### Section 1.4: One-Dimensional Equivalence Bridge (`n = 1`) -/

/-- Canonical linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)` sending `t ↦ (t)`
and `(x) ↦ x 0`. -/
noncomputable def realEquivRn1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  map_add' t₁ t₂ := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [EuclideanSpace.single]
  map_smul' c t := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [EuclideanSpace.single]
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [EuclideanSpace.single]
  norm_map' t := by simp

@[simp]
theorem realEquivRn1_apply (t : ℝ) : realEquivRn1 t = EuclideanSpace.single 0 t := by
  unfold realEquivRn1
  rfl

@[simp]
theorem realEquivRn1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : realEquivRn1.symm x = x 0 := by
  unfold realEquivRn1
  rfl

/-- Continuous linear equivalence between `𝓢(ℝ, ℂ)` and `𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`
induced by precomposition with `realEquivRn1`. -/
noncomputable def schwartzRealEquiv : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) where
  toLinearEquiv :=
    { toFun :=
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.symm.toContinuousLinearEquiv
      invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.toContinuousLinearEquiv
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun φ => by
        refine SchwartzMap.ext fun t => ?_
        simp
      right_inv := fun ψ => by
        refine SchwartzMap.ext fun x => ?_
        change ψ (realEquivRn1 (realEquivRn1.symm x)) = ψ x
        rw [realEquivRn1.apply_symm_apply] }
  continuous_toFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.symm.toContinuousLinearEquiv).cont
  continuous_invFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.toContinuousLinearEquiv).cont

@[simp]
theorem schwartzRealEquiv_apply (φ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 1)) :
    schwartzRealEquiv φ x = φ (x 0) := by
  unfold schwartzRealEquiv
  rfl

@[simp]
theorem schwartzRealEquiv_symm_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (t : ℝ) :
    schwartzRealEquiv.symm ψ t = ψ (EuclideanSpace.single 0 t) := by
  unfold schwartzRealEquiv
  rfl

/-- Linear equivalence between `𝓢'(ℝ, ℂ)` and `𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)` induced by
precomposition with `schwartzRealEquiv`. -/
noncomputable def temperedRealEquiv : 𝓢'(ℝ, ℂ) ≃ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) where
  toFun := PointwiseConvergenceCLM.precomp ℂ schwartzRealEquiv.symm.toContinuousLinearMap
  invFun := PointwiseConvergenceCLM.precomp ℂ schwartzRealEquiv.toContinuousLinearMap
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := fun u => by
    refine ContinuousLinearMap.ext fun φ => ?_
    dsimp [PointwiseConvergenceCLM.precomp]
    exact congrArg u (schwartzRealEquiv.left_inv φ)
  right_inv := fun v => by
    refine ContinuousLinearMap.ext fun ψ => ?_
    dsimp [PointwiseConvergenceCLM.precomp]
    exact congrArg v (schwartzRealEquiv.right_inv ψ)

@[simp]
theorem temperedRealEquiv_apply (u : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    temperedRealEquiv u ψ = u (schwartzRealEquiv.symm ψ) := by
  unfold temperedRealEquiv
  rfl

@[simp]
theorem temperedRealEquiv_symm_apply (v : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    temperedRealEquiv.symm v φ = v (schwartzRealEquiv φ) := by
  unfold temperedRealEquiv
  rfl

end

end Papers.arxiv_2506_18638
