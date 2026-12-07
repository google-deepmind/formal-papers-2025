module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2502_07558.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spectral Inheritance, Lemma 4.4, and Korovkin–Jackson Chebyshev Approximation

Formalization of the spectral inheritance and Korovkin–Jackson Chebyshev approximation results in
Section 4.4 of `arXiv:2502.07558v2` (Savostianov, Schaub, Guglielmi, Tudisco, *Efficient
Sparsification of Simplicial Complexes via Local Densities of States*) under standard Lean
axioms:

1. **Spectral inheritance & Lemma 4.4** (`ex_article.tex`, lines 528–540 and 570): rank equality
   `rank(L_{m+1}^↓) = rank(L_m^↑)`, Hodge dimension identity
   `faceCount_eq_rank_down_add_betti_add_rank_up` (`m_k = rank(L_k^↓) + β_k + rank(L_k^↑)`),
   repaired alternating Euler–Betti formula for `‖r‖₁`, counterexample on `fig2Complex` refuting
   the literal `(m_i - β_{i+1})` sign, and the density lower bound
   `half_faceCount_le_sum_weightedGER_of_dense` (`‖r‖₁ ≥ m_k / 2`).
2. **First-principles Korovkin–Jackson Chebyshev approximation** (`ex_article.tex`, Section 4.4,
   lines 515–525): Korovkin kernel positivity, normalization, first-moment bound
   `≤ π^2 / (2 (M + 2))`, uniform Lipschitz approximation bound `≤ 6 L / M` on `[-1, 1]`, upper
   and uniform `L^∞` bound preservation (`korovkinChebyshevPoly_eval_le`,
   `abs_korovkinChebyshevPoly_eval_le`), and odd-monotone lower margin bound `-(4 / π - 1) K_∞`.

## Source correspondence

- `ex_article.tex`: Section 4.4 (spectral inheritance, Lemma 4.4,
  density lower bound, and Korovkin–Jackson Chebyshev approximation bounds; see
  `ErrorPropagation.lean` for Eq. `\eqref{eq:err1}` / Theorem 4.5 and `VietorisRips.lean` for
  Section 5).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Polynomial
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

private lemma intervalIntegral_finset_sum_fun {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      clear ih hf hi
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hjt iht =>
        have := (hfs j (Finset.mem_insert_self j t)).add
          (iht fun k hk ↦ hfs k (Finset.mem_insert_of_mem hk))
        simpa [Finset.sum_insert hjt] using this
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int, ih hfs]

/-! ### 1. Spectral Inheritance, Hodge Dimension Identity, and Lemma 4.4 -/

section SignedCount

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- Signed-index simplex count `m_i` extending `K.faceCount` to `ℤ` with `m_i = 0` for
`i < 0` (in particular `m_{-1} = 0`). -/
def signedSimplexCount : ℤ → ℝ
  | Int.ofNat j => (K.faceCount j : ℝ)
  | Int.negSucc _ => 0

/-- `signedSimplexCount` on nonnegative integers equals `K.faceCount`. -/
@[simp]
theorem signedSimplexCount_nat (j : ℕ) :
    signedSimplexCount K (j : ℤ) = (K.faceCount j : ℝ) := by rfl

/-- `signedSimplexCount` at `-1` equals `0` (`m_{-1} = 0`). -/
@[simp]
theorem signedSimplexCount_neg_one : signedSimplexCount K (-1 : ℤ) = 0 := by rfl

/-- `signedSimplexCount` vanishes on all negative integers. -/
theorem signedSimplexCount_negSucc (j : ℕ) :
    signedSimplexCount K (Int.negSucc j) = 0 := by rfl

end SignedCount

section SpectralInheritanceLemma44

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Spectral inheritance rank identity: `rank(L_{m+1}^↓) = rank(L_m^↑)`. -/
theorem rank_weightedDownLaplacian_succ_eq_rank_weightedUpLaplacian
    (w : SimplexWeight K) (m : ℕ) :
    (weightedDownLaplacian K w (m + 1)).rank = (weightedUpLaplacian K w m).rank := by
  rw [weightedDownLaplacian_succ, weightedUpLaplacian_def,
    Matrix.rank_transpose_mul_self, Matrix.rank_self_mul_transpose]

private lemma ker_eq_orthogonal_range_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    LinearMap.ker T = (LinearMap.range T)ᗮ := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range]
  exact ⟨fun hx _ ⟨y, hy⟩ ↦ by rw [← hy, hT y x, hx, inner_zero_right],
    fun h ↦ ext_inner_left ℝ fun y ↦ by rw [inner_zero_right, ← hT y x]; exact h (T y) ⟨y, rfl⟩⟩

private lemma orthogonal_sup_eq_inf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V : Submodule ℝ E) : (U ⊔ V)ᗮ = Uᗮ ⊓ Vᗮ := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_sup]
  exact ⟨fun hx ↦ ⟨fun u hu ↦ hx u ⟨u, hu, 0, zero_mem V, add_zero u⟩,
    fun v hv ↦ hx v ⟨0, zero_mem U, v, hv, zero_add v⟩⟩,
    fun ⟨hu, hv⟩ _ ⟨a, ha, b, hb, h⟩ ↦ by rw [← h, inner_add_left, hu a ha, hv b hb, add_zero]⟩

/-- Discrete Hodge dimension identity: `m_k = rank(L_k^↓) + β_k + rank(L_k^↑)`. -/
theorem faceCount_eq_rank_down_add_betti_add_rank_up
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    K.faceCount k =
      (weightedDownLaplacian K w k).rank + K.bettiNumber ℝ k +
        (weightedUpLaplacian K w k).rank := by
  set Ld := weightedDownLaplacian K w k
  set Lu := weightedUpLaplacian K w k
  set Td := Ld.toEuclideanLin
  set Tu := Lu.toEuclideanLin
  set T := (weightedHodgeLaplacian K w k).toEuclideanLin
  have hTd_sym : Td.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (posSemidef_weightedDownLaplacian K w k).isHermitian
  have hTu_sym : Tu.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (posSemidef_weightedUpLaplacian K w k).isHermitian
  have hcomp : Td ∘ₗ Tu = 0 := by
    rw [← Matrix.toLpLin_mul_same (p := 2) Ld Lu,
      weightedDownLaplacian_mul_weightedUpLaplacian K hw k, map_zero]
  have hortho : LinearMap.range Td ⟂ LinearMap.range Tu := by
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [hTd_sym u (Tu v), ← LinearMap.comp_apply, hcomp, LinearMap.zero_apply, inner_zero_right]
  have hdisj : Disjoint (LinearMap.range Td) (LinearMap.range Tu) := hortho.disjoint
  have hT_eq : T = Td + Tu := by
    change (weightedHodgeLaplacian K w k).toEuclideanLin = Ld.toEuclideanLin + Lu.toEuclideanLin
    rw [weightedHodgeLaplacian_def, map_add]
  have hker : LinearMap.ker T = (LinearMap.range Td ⊔ LinearMap.range Tu)ᗮ := by
    rw [orthogonal_sup_eq_inf, ← ker_eq_orthogonal_range_of_isSymmetric hTd_sym,
      ← ker_eq_orthogonal_range_of_isSymmetric hTu_sym]
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_inf, hT_eq, LinearMap.add_apply]
    refine ⟨fun hsum ↦ ?_, fun ⟨hd, hu⟩ ↦ by rw [hd, hu, add_zero]⟩
    have hmem : Td x ∈ LinearMap.range Td ⊓ LinearMap.range Tu :=
      ⟨⟨x, rfl⟩, ⟨-x, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hsum).symm⟩⟩
    rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
    exact ⟨hmem, by simpa [hmem] using hsum⟩
  have hsplit :=
    Submodule.finrank_add_finrank_orthogonal (LinearMap.range Td ⊔ LinearMap.range Tu)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Td) (LinearMap.range Tu)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
  rw [finrank_euclideanSpace (𝕜 := ℝ), card_realizationCell_eq_faceCount, ← hker, hsup,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin Ld,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin Lu,
    finrank_ker_weightedHodgeLaplacian_eq_bettiNumber K hw k] at hsplit
  omega

/-- Alternating Euler–Betti formula for `‖r‖₁` in `Finset.range` form (repaired Lemma 4.4):
`∑ σ, weightedGER K w k σ = ∑ j ∈ Finset.range (k + 1), (-1)^(k - j) * (m_j - β_j)`. -/
theorem sum_weightedGER_eq_alternating_range
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) :
    ∀ k : ℕ,
      ∑ σ : K.RealizationCell (k + 1), weightedGER K w k σ =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * ((K.faceCount j : ℝ) - (K.bettiNumber ℝ j : ℝ))
  | 0 => by
    rw [sum_weightedGER_eq_rank, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul]
    have h0 := faceCount_eq_rank_down_add_betti_add_rank_up K hw 0
    rw [weightedDownLaplacian_zero, Matrix.rank_zero, zero_add] at h0
    have h0' : (K.faceCount 0 : ℝ) =
        (K.bettiNumber ℝ 0 : ℝ) + ((weightedUpLaplacian K w 0).rank : ℝ) := by exact_mod_cast h0
    linarith
  | m + 1 => by
    rw [sum_weightedGER_eq_rank]
    have hm := faceCount_eq_rank_down_add_betti_add_rank_up K hw (m + 1)
    rw [rank_weightedDownLaplacian_succ_eq_rank_weightedUpLaplacian K w m] at hm
    have hm' : (K.faceCount (m + 1) : ℝ) =
        ((weightedUpLaplacian K w m).rank : ℝ) + (K.bettiNumber ℝ (m + 1) : ℝ) +
          ((weightedUpLaplacian K w (m + 1)).rank : ℝ) := by exact_mod_cast hm
    have ih := sum_weightedGER_eq_alternating_range hw m
    rw [sum_weightedGER_eq_rank] at ih
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * ((K.faceCount j : ℝ) - (K.bettiNumber ℝ j : ℝ)) =
        -(∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * ((K.faceCount j : ℝ) - (K.bettiNumber ℝ j : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ]; ring
    rw [hshift, ← ih]
    linarith

/-- Repaired Lemma 4.4 (`ex_article.tex`, line 529):
`‖r‖₁ = m_k - ∑_{i=-1}^{k-1} (-1)^{k - 1 - i} (m_i + β_{i+1})`, correcting the sign of `β_{i+1}`
from `-β_{i+1}` to `+β_{i+1}`. -/
theorem sum_weightedGER_eq_alternating_sum
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    ∑ σ : K.RealizationCell (k + 1), weightedGER K w k σ =
      (K.faceCount k : ℝ) -
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
          (-1 : ℝ) ^ ((k : ℤ) - 1 - i).toNat *
            (signedSimplexCount K i + (K.bettiNumber ℝ (i + 1).toNat : ℝ)) := by
  rw [sum_weightedGER_eq_alternating_range K hw k]
  induction k with
  | zero => simp [Finset.Icc_self]
  | succ m ih =>
    have hIcc : Finset.Icc (-1 : ℤ) (((m + 1 : ℕ) : ℤ) - 1) =
        insert (m : ℤ) (Finset.Icc (-1 : ℤ) ((m : ℤ) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (m : ℤ) ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem,
      show (((m + 1 : ℕ) : ℤ) - 1 - (m : ℤ)).toNat = 0 by omega,
      show ((m : ℤ) + 1).toNat = m + 1 by omega, pow_zero, one_mul, signedSimplexCount_nat]
    have htail :
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
          (-1 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 1 - i).toNat *
            (signedSimplexCount K i + (K.bettiNumber ℝ (i + 1).toNat : ℝ)) =
        -(∑ i ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) - 1),
          (-1 : ℝ) ^ ((m : ℤ) - 1 - i).toNat *
            (signedSimplexCount K i + (K.bettiNumber ℝ (i + 1).toNat : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ (m : ℤ) - 1 := (Finset.mem_Icc.mp hi).2
      rw [show (((m + 1 : ℕ) : ℤ) - 1 - i).toNat = ((m : ℤ) - 1 - i).toNat + 1 by omega,
        pow_succ]; ring
    rw [htail, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * ((K.faceCount j : ℝ) - (K.bettiNumber ℝ j : ℝ)) =
        -(∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * ((K.faceCount j : ℝ) - (K.bettiNumber ℝ j : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), pow_succ]; ring
    rw [hshift, ih]; ring

/-- Counterexample to the literal `(m_i - β_{i+1})` sign in Lemma 4.4 (`ex_article.tex`,
line 529): on `fig2Complex` with unit weights at `k = 0`, `β_0 > 0`, so `‖r‖₁ = m_0 - β_0`
differs strictly from `m_0 - (m_{-1} - β_0) = m_0 + β_0`. -/
theorem counterexample_lemma44_betti_sign :
    let w : SimplexWeight fig2Complex := fun _ _ ↦ 1
    fig2Complex.IsPositiveSimplicialWeight w ∧
      ∑ σ : fig2Complex.RealizationCell 1, weightedGER fig2Complex w 0 σ ≠
        (fig2Complex.faceCount 0 : ℝ) -
          ∑ i ∈ Finset.Icc (-1 : ℤ) (((0 : ℕ) : ℤ) - 1),
            (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - 1 - i).toNat *
              (signedSimplexCount fig2Complex i -
                (fig2Complex.bettiNumber ℝ (i + 1).toNat : ℝ)) := by
  intro w
  have hw : fig2Complex.IsPositiveSimplicialWeight w :=
    (fig2Complex.isPositiveSimplicialWeight_iff).mpr fun _ _ ↦ zero_lt_one
  refine ⟨hw, ?_⟩
  rw [sum_weightedGER_eq_alternating_sum fig2Complex hw 0]
  have hβ0_pos : 0 < fig2Complex.bettiNumber ℝ 0 := by
    rw [← finrank_ker_weightedHodgeLaplacian_eq_bettiNumber fig2Complex hw 0]
    set ones : EuclideanSpace ℝ (fig2Complex.RealizationCell 0) :=
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hcard : 0 < Fintype.card (fig2Complex.RealizationCell 0) := by
      rw [card_realizationCell_eq_faceCount fig2Complex 0, faceCount_fig2Complex.1]; omega
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hcard
    have hones_ne : ones ≠ 0 := fun h0 ↦
      one_ne_zero (congrArg (fun x : EuclideanSpace ℝ (fig2Complex.RealizationCell 0) ↦
        x.ofLp v0) h0)
    have hones_ker :
        ones ∈ LinearMap.ker (weightedHodgeLaplacian fig2Complex w 0).toEuclideanLin := by
      rw [LinearMap.mem_ker, weightedHodgeLaplacian_def, weightedDownLaplacian_zero]
      simp only [zero_add]
      rw [weightedUpLaplacian_unitLower_eq fig2Complex hw 0 (fun _ ↦ rfl)]
      have hdiag : Matrix.diagonal (w 1) = 1 := Matrix.diagonal_one
      rw [hdiag, Matrix.mul_one, Matrix.toLpLin_mul_same (p := 2), LinearMap.comp_apply]
      have hBT : (boundaryMatrix fig2Complex 0)ᵀ.toEuclideanLin ones = 0 := by
        ext e
        change ((boundaryMatrix fig2Complex 0)ᵀ *ᵥ (fun _ ↦ (1 : ℝ))) e = 0
        have haug := LinearMap.congr_fun
          (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary (K := fig2Complex) ℝ)
          (.single e 1)
        rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ _ fun _ ↦ zero_smul ℝ 1] at haug
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one,
          boundaryMatrix_apply, smul_eq_mul] using haug
      rw [hBT, map_zero]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨ones, hones_ker⟩, fun h ↦ hones_ne (congrArg Subtype.val h)⟩
  have hIcc0 : Finset.Icc (-1 : ℤ) (((0 : ℕ) : ℤ) - 1) = {-1} := by
    simp only [Nat.cast_zero, zero_sub, Finset.Icc_self]
  rw [hIcc0, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Nat.cast_zero, zero_sub, sub_self, Int.toNat_zero, pow_zero, one_mul,
    signedSimplexCount_neg_one, neg_add_cancel, zero_add]
  have hβ0_pos' : (0 : ℝ) < (fig2Complex.bettiNumber ℝ 0 : ℝ) := by exact_mod_cast hβ0_pos
  linarith

/-- Rank of the `k`-th weighted down-Laplacian is at most `signedSimplexCount K (k - 1)`. -/
theorem rank_weightedDownLaplacian_le_signedSimplexCount (w : SimplexWeight K) :
    ∀ k : ℕ, ((weightedDownLaplacian K w k).rank : ℝ) ≤ signedSimplexCount K ((k : ℤ) - 1)
  | 0 => by simp [weightedDownLaplacian_zero]
  | m + 1 => by
    rw [rank_weightedDownLaplacian_succ_eq_rank_weightedUpLaplacian K w m,
      show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, signedSimplexCount_nat]
    have hle : (weightedUpLaplacian K w m).rank ≤ K.faceCount m := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin, ← card_realizationCell_eq_faceCount,
        ← finrank_euclideanSpace (𝕜 := ℝ)]
      exact Submodule.finrank_le _
    exact_mod_cast hle

/-- Unconditional lower bound on `‖r‖₁` (`ex_article.tex`, line 570):
`m_k - β_k - m_{k-1} ≤ ∑ σ, weightedGER K w k σ`. -/
theorem sum_weightedGER_ge_sub {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w)
    (k : ℕ) :
    (K.faceCount k : ℝ) - (K.bettiNumber ℝ k : ℝ) - signedSimplexCount K ((k : ℤ) - 1) ≤
      ∑ σ : K.RealizationCell (k + 1), weightedGER K w k σ := by
  rw [sum_weightedGER_eq_rank]
  have hdim' : (K.faceCount k : ℝ) =
      ((weightedDownLaplacian K w k).rank : ℝ) + (K.bettiNumber ℝ k : ℝ) +
        ((weightedUpLaplacian K w k).rank : ℝ) := by
    exact_mod_cast faceCount_eq_rank_down_add_betti_add_rank_up K hw k
  have hdown := rank_weightedDownLaplacian_le_signedSimplexCount K w k
  linarith

/-- Density corollary (`ex_article.tex`, line 570): if `m_{k-1} + β_k ≤ m_k / 2`, then
`m_k / 2 ≤ ∑ σ, weightedGER K w k σ`. -/
theorem half_faceCount_le_sum_weightedGER_of_dense {w : SimplexWeight K}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (hdense : signedSimplexCount K ((k : ℤ) - 1) + (K.bettiNumber ℝ k : ℝ) ≤
      (K.faceCount k : ℝ) / 2) :
    (K.faceCount k : ℝ) / 2 ≤
      ∑ σ : K.RealizationCell (k + 1), weightedGER K w k σ := by
  have hge := sum_weightedGER_ge_sub K hw k
  linarith

end SpectralInheritanceLemma44

/-! ### 2. Korovkin–Jackson Chebyshev Polynomial Approximation -/

section KorovkinJacksonChebyshev

/-- Sine weights `a_k = sin((k + 1) π / (M + 2))` generating the degree-`M` Korovkin kernel. -/
def korovkinWeight (M k : ℕ) : ℝ :=
  Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((M + 2 : ℕ) : ℝ))

/-- Definitional formula for `korovkinWeight`. -/
theorem korovkinWeight_def (M k : ℕ) :
    korovkinWeight M k = Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((M + 2 : ℕ) : ℝ)) := by rfl

private lemma korovkinWeight_sum_sq_pos (M : ℕ) :
    0 < ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2 := by
  have h0 : 0 < korovkinWeight M 0 ^ 2 := by
    rw [korovkinWeight_def]; simp only [zero_add, Nat.cast_one, one_mul]
    have hM2 : (1 : ℝ) < ((M + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ (Nat.zero_lt_succ M)
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])))
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M), h0⟩

/-- Korovkin–Jackson damping multiplier `ρ_m`
(`ρ_0 = 1`, `|ρ_m| ≤ 1`, `ρ_1 = cos(π / (M + 2))`). -/
def korovkinCoeff (M m : ℕ) : ℝ :=
  (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = m),
    korovkinWeight M p.1 * korovkinWeight M p.2) /
  ((if m = 0 then (1 : ℝ) else 2) * ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2)

/-- Definitional formula for `korovkinCoeff`. -/
theorem korovkinCoeff_def (M m : ℕ) :
    korovkinCoeff M m =
      (∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = m),
        korovkinWeight M p.1 * korovkinWeight M p.2) /
      ((if m = 0 then (1 : ℝ) else 2) * ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2) := by
  rfl

/-- Zeroth Korovkin multiplier equals `1`. -/
@[simp]
theorem korovkinCoeff_zero (M : ℕ) : korovkinCoeff M 0 = 1 := by
  rw [korovkinCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  have hdiag : ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = 0),
      korovkinWeight M p.1 * korovkinWeight M p.2 =
      ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2 :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h (by
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2; omega))
      (fun j hj ↦
        ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj⟩, by omega⟩, rfl⟩)
      (fun p hp ↦ by
        have h1 := (Finset.mem_filter.mp hp).2
        rw [show p.2 = p.1 by omega, sq])
  rw [hdiag, div_self (korovkinWeight_sum_sq_pos M).ne']

/-- Exact first Korovkin multiplier: `ρ_1 = cos(π / (M + 2))`. -/
theorem korovkinCoeff_one (M : ℕ) :
    korovkinCoeff M 1 = Real.cos (Real.pi / ((M + 2 : ℕ) : ℝ)) := by
  rw [korovkinCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  have hZ : 0 < ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2 := korovkinWeight_sum_sq_pos M
  rw [div_eq_iff (by positivity)]
  set α : ℝ := Real.pi / ((M + 2 : ℕ) : ℝ)
  have hfilt : ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = 1),
      korovkinWeight M p.1 * korovkinWeight M p.2 =
      ∑ k ∈ Finset.range (M + 1), korovkinWeight M k *
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j : ℕ ↦ Int.natAbs ((j : ℤ) - (k : ℤ)) = 1),
          korovkinWeight M j := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hfilt, show Real.cos α * (2 * ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2) =
      ∑ k ∈ Finset.range (M + 1), korovkinWeight M k * (2 * Real.cos α * korovkinWeight M k) by
    rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  refine Finset.sum_congr rfl fun k hk ↦ congrArg (korovkinWeight M k * ·) ?_
  have hkM : k < M + 1 := Finset.mem_range.mp hk
  have htrig : 2 * Real.cos α * korovkinWeight M k =
      Real.sin (((k + 2 : ℕ) : ℝ) * α) + Real.sin ((k : ℝ) * α) := by
    rw [korovkinWeight_def,
      show (((k + 2 : ℕ) : ℝ) * α) = (((k + 1 : ℕ) : ℝ) * α) + α by push_cast; ring,
      show ((k : ℝ) * α) = (((k + 1 : ℕ) : ℝ) * α) - α by push_cast; ring,
      show (((k + 1 : ℕ) : ℝ) * Real.pi / ((M + 2 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * α by
        simp only [α]; ring, Real.sin_add, Real.sin_sub]; ring
  rw [htrig]
  have hsin_M : Real.sin (((M + 2 : ℕ) : ℝ) * α) = 0 := by
    rw [show ((M + 2 : ℕ) : ℝ) * α = Real.pi from mul_div_cancel₀ Real.pi (by positivity),
      Real.sin_pi]
  have hkw : ∀ j : ℕ, korovkinWeight M j = Real.sin (((j + 1 : ℕ) : ℝ) * α) := fun j ↦ by
    rw [korovkinWeight_def, mul_div_assoc]
  by_cases h0 : k = 0
  · subst h0
    by_cases hM0 : M = 0
    · subst hM0
      have hemp : (Finset.range (0 + 1)).filter
          (fun j : ℕ ↦ Int.natAbs ((j : ℤ) - ((0 : ℕ) : ℤ)) = 1) = ∅ := by decide
      rw [hemp, Finset.sum_empty, hsin_M]; simp
    · have hs : (Finset.range (M + 1)).filter
          (fun j : ℕ ↦ Int.natAbs ((j : ℤ) - ((0 : ℕ) : ℤ)) = 1) = ({1} : Finset ℕ) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
      rw [hs, Finset.sum_singleton, hkw 1]; simp
  · by_cases htop : k = M
    · subst htop
      have hs : (Finset.range (k + 1)).filter (fun j : ℕ ↦ Int.natAbs ((j : ℤ) - (k : ℤ)) = 1) =
          ({k - 1} : Finset ℕ) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
      rw [hs, Finset.sum_singleton, hkw (k - 1), hsin_M, zero_add, Nat.sub_add_cancel (by omega)]
    · have hs : (Finset.range (M + 1)).filter (fun j : ℕ ↦ Int.natAbs ((j : ℤ) - (k : ℤ)) = 1) =
          ({k + 1, k - 1} : Finset ℕ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hs, Finset.sum_pair (by omega), hkw (k + 1), hkw (k - 1), Nat.sub_add_cancel (by omega)]

/-- Degree-`M` Korovkin positive cosine polynomial kernel on `ℝ`. -/
def korovkinKernel (M : ℕ) (θ : ℝ) : ℝ :=
  ((∑ k ∈ Finset.range (M + 1), korovkinWeight M k * Real.cos ((k : ℝ) * θ)) ^ 2 +
    (∑ k ∈ Finset.range (M + 1), korovkinWeight M k * Real.sin ((k : ℝ) * θ)) ^ 2) /
  (2 * Real.pi * ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2)

/-- Definitional formula for `korovkinKernel`. -/
theorem korovkinKernel_def (M : ℕ) (θ : ℝ) :
    korovkinKernel M θ =
      ((∑ k ∈ Finset.range (M + 1), korovkinWeight M k * Real.cos ((k : ℝ) * θ)) ^ 2 +
        (∑ k ∈ Finset.range (M + 1), korovkinWeight M k * Real.sin ((k : ℝ) * θ)) ^ 2) /
      (2 * Real.pi * ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2) := by rfl

/-- The Korovkin kernel is everywhere nonnegative. -/
theorem korovkinKernel_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ korovkinKernel M θ := by
  rw [korovkinKernel_def]
  have hZ := korovkinWeight_sum_sq_pos M
  have hpi := Real.pi_pos
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)

/-- Cosine polynomial expansion of `korovkinKernel M`:
`korovkinKernel M θ = (1 / (2 π)) (1 + 2 ∑_{m=1}^M ρ_m cos(m θ))`. -/
theorem korovkinKernel_eq_cosine_sum (M : ℕ) (θ : ℝ) :
    korovkinKernel M θ =
      (1 / (2 * Real.pi)) *
        (1 + 2 * ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m * Real.cos ((m : ℝ) * θ)) := by
  set Z : ℝ := ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2
  have hZ : 0 < Z := korovkinWeight_sum_sq_pos M
  have hpi : 0 < Real.pi := Real.pi_pos
  set S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  have hexp : (∑ k ∈ Finset.range (M + 1), korovkinWeight M k * Real.cos ((k : ℝ) * θ)) ^ 2 +
      (∑ k ∈ Finset.range (M + 1), korovkinWeight M k * Real.sin ((k : ℝ) * θ)) ^ 2 =
      ∑ p ∈ S, korovkinWeight M p.1 * korovkinWeight M p.2 *
        Real.cos ((Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ) * θ) := by
    rw [Finset.sum_product]
    simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hcos : Real.cos ((Int.natAbs ((k : ℤ) - (j : ℤ)) : ℝ) * θ) =
        Real.cos (((k : ℝ) - (j : ℝ)) * θ) := by
      rcases le_or_gt j k with h | h
      · have heq : (Int.natAbs ((k : ℤ) - (j : ℤ)) : ℤ) = (k : ℤ) - (j : ℤ) :=
          Int.natAbs_of_nonneg (by omega)
        have hcast : ((Int.natAbs ((k : ℤ) - (j : ℤ)) : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) heq; simpa using this
        rw [hcast]
      · have heq : (Int.natAbs ((k : ℤ) - (j : ℤ)) : ℤ) = (j : ℤ) - (k : ℤ) := by
          have := Int.ofNat_natAbs_of_nonpos (show (k : ℤ) - (j : ℤ) ≤ 0 by omega); omega
        have hcast : ((Int.natAbs ((k : ℤ) - (j : ℤ)) : ℕ) : ℝ) = -((k : ℝ) - (j : ℝ)) := by
          have h' : ((Int.natAbs ((k : ℤ) - (j : ℤ)) : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := by
            simpa only [Int.cast_natCast, Int.cast_sub] using congrArg (Int.cast (R := ℝ)) heq
          linarith
        rw [hcast, neg_mul, Real.cos_neg]
    rw [hcos, sub_mul, Real.cos_sub]; ring
  have hfib : ∑ p ∈ S, korovkinWeight M p.1 * korovkinWeight M p.2 *
        Real.cos ((Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ) * θ) =
      ∑ m ∈ Finset.range (M + 1),
        (∑ p ∈ S.filter (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = m),
          korovkinWeight M p.1 * korovkinWeight M p.2) * Real.cos ((m : ℝ) * θ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (M + 1))
      (g := fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ))) (fun p hp ↦ by
        have ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_range] at h1 h2 ⊢; omega)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [korovkinKernel_def, hexp, hfib, Finset.sum_range_succ']
  have h0 : (∑ p ∈ S.filter (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = 0),
      korovkinWeight M p.1 * korovkinWeight M p.2) = Z := by
    have := korovkinCoeff_zero M
    rw [korovkinCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      div_eq_iff hZ.ne', one_mul] at this
    exact this
  have hIcc : ∑ m ∈ Finset.range M,
      (∑ p ∈ S.filter (fun p ↦ Int.natAbs ((p.2 : ℤ) - (p.1 : ℤ)) = m + 1),
        korovkinWeight M p.1 * korovkinWeight M p.2) * Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
      (2 * Z) * ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m * Real.cos ((m : ℝ) * θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
      (fun m _ ↦ by
        rw [korovkinCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
        change _ = (2 * Z) * ((_ / (2 * Z)) * Real.cos (((m + 1 : ℕ) : ℝ) * θ))
        field_simp [hZ.ne']; dsimp only [S]; ring)
  rw [h0, hIcc]; simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hZeq : ∑ k ∈ Finset.range (M + 1), korovkinWeight M k ^ 2 = Z := rfl
  rw [hZeq]
  field_simp [hZ.ne', hpi.ne']
  rw [add_comm (1 : ℝ)]
  refine congrArg (· + 1) (congrArg (2 * ·) (Finset.sum_congr rfl fun m _ ↦ ?_))
  rw [mul_comm θ]

private lemma korovkinKernel_even (M : ℕ) (θ : ℝ) :
    korovkinKernel M (-θ) = korovkinKernel M θ := by
  simp only [korovkinKernel_eq_cosine_sum, mul_neg, Real.cos_neg]

private lemma korovkinKernel_periodic (M : ℕ) :
    Function.Periodic (korovkinKernel M) (2 * Real.pi) := fun θ ↦ by
  simp only [korovkinKernel_eq_cosine_sum]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)))
  rw [show (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

private lemma continuous_korovkinKernel (M : ℕ) : Continuous (korovkinKernel M) := by
  rw [show korovkinKernel M = fun θ ↦ (1 / (2 * Real.pi)) *
    (1 + 2 * ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m * Real.cos ((m : ℝ) * θ)) from
    funext (korovkinKernel_eq_cosine_sum M)]
  fun_prop

private lemma intervalIntegral_cos_nat_mul (m : ℕ) (hm : 1 ≤ m) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hm0, integral_cos,
    Real.sin_nat_mul_pi, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, sub_self,
    smul_zero]

private lemma intervalIntegral_odd_pi {f : ℝ → ℝ} (hodd : ∀ θ, f (-θ) = -f θ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 0 := by
  have hcomp : ∫ θ in (-Real.pi)..Real.pi, f (-θ) = ∫ θ in (-Real.pi)..Real.pi, f θ := by
    have := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := Real.pi)
    simpa only [neg_neg] using this
  have hneg : ∫ θ in (-Real.pi)..Real.pi, f (-θ) = -(∫ θ in (-Real.pi)..Real.pi, f θ) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- Total integral of `korovkinKernel M` over `[-π, π]` equals `1`. -/
theorem integral_korovkinKernel (M : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, korovkinKernel M θ = 1 := by
  simp_rw [korovkinKernel_eq_cosine_sum]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun θ ↦ 2 * ∑ m ∈ Finset.Icc 1 M,
        korovkinCoeff M m * Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum_fun fun m _ ↦
      (by fun_prop : Continuous fun θ ↦
        korovkinCoeff M m * Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _]
  have hzero : ∑ m ∈ Finset.Icc 1 M,
      ∫ θ in (-Real.pi)..Real.pi, korovkinCoeff M m * Real.cos ((m : ℝ) * θ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_cos_nat_mul m (Finset.mem_Icc.mp hm).1, mul_zero]
  rw [hzero, mul_zero, add_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring

private lemma integral_one_sub_cos_mul_korovkinKernel (M : ℕ) (hM : 1 ≤ M) :
    ∫ θ in (-Real.pi)..Real.pi, (1 - Real.cos θ) * korovkinKernel M θ =
      1 - Real.cos (Real.pi / ((M + 2 : ℕ) : ℝ)) := by
  have hcos : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * korovkinKernel M θ =
      korovkinCoeff M 1 := by
    have heq : ∀ θ : ℝ, Real.cos θ * korovkinKernel M θ =
        (1 / (2 * Real.pi)) * (Real.cos θ +
          ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m *
            (Real.cos (((m + 1 : ℕ) : ℝ) * θ) + Real.cos (((m - 1 : ℕ) : ℝ) * θ))) := fun θ ↦ by
      rw [korovkinKernel_eq_cosine_sum]
      have hsum : Real.cos θ *
            (2 * ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m * Real.cos ((m : ℝ) * θ)) =
          ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m *
            (Real.cos (((m + 1 : ℕ) : ℝ) * θ) + Real.cos (((m - 1 : ℕ) : ℝ) * θ)) := by
        rw [← mul_assoc, mul_comm (Real.cos θ) 2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring,
          show ((m - 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ - θ by
            rw [Nat.cast_sub (Finset.mem_Icc.mp hm).1]; push_cast; ring,
          Real.cos_add, Real.cos_sub]; ring
      calc Real.cos θ * ((1 / (2 * Real.pi)) *
              (1 + 2 * ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m * Real.cos ((m : ℝ) * θ)))
          = (1 / (2 * Real.pi)) * (Real.cos θ + Real.cos θ *
              (2 * ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m * Real.cos ((m : ℝ) * θ))) := by ring
        _ = _ := by rw [hsum]
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ ↦ ∑ m ∈ Finset.Icc 1 M, korovkinCoeff M m *
          (Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
            Real.cos (((m - 1 : ℕ) : ℝ) * θ))).intervalIntegrable _ _),
      intervalIntegral_finset_sum_fun fun m _ ↦
        (by fun_prop : Continuous fun θ ↦ korovkinCoeff M m *
          (Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
            Real.cos (((m - 1 : ℕ) : ℝ) * θ))).intervalIntegrable _ _,
      show ∫ θ in (-Real.pi)..Real.pi, Real.cos θ = 0 by
        simpa only [Nat.cast_one, one_mul] using intervalIntegral_cos_nat_mul 1 le_rfl, zero_add]
    rw [Finset.sum_eq_single 1]
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun θ ↦
            Real.cos (((1 + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun θ ↦
            Real.cos (((1 - 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _),
        intervalIntegral_cos_nat_mul 2 (by omega)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_add]
      field_simp [Real.pi_ne_zero]; ring
    · intro m hm hne
      have hm1 := (Finset.mem_Icc.mp hm).1
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun θ ↦
            Real.cos (((m + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun θ ↦
            Real.cos (((m - 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _),
        intervalIntegral_cos_nat_mul (m + 1) (by omega),
        intervalIntegral_cos_nat_mul (m - 1) (by omega), add_zero, mul_zero]
    · intro habs; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) habs
  have hKc := continuous_korovkinKernel M
  have hsub : ∀ θ : ℝ, (1 - Real.cos θ) * korovkinKernel M θ =
      korovkinKernel M θ - Real.cos θ * korovkinKernel M θ := fun _ ↦ by ring
  simp_rw [hsub]
  have hint_cos : IntervalIntegrable (fun θ ↦ Real.cos θ * korovkinKernel M θ) volume
      (-Real.pi) Real.pi := (Real.continuous_cos.mul hKc).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hKc.intervalIntegrable _ _) hint_cos,
    integral_korovkinKernel M, hcos, korovkinCoeff_one M]

private lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hid : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [hid]
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

/-- Sharp Korovkin first-moment bound:
`∫_{-π}^{π} |θ| korovkinKernel M θ ≤ π^2 / (2 (M + 2))` for all `1 ≤ M`. -/
theorem integral_abs_mul_korovkinKernel_le {M : ℕ} (hM : 1 ≤ M) :
    ∫ θ in (-Real.pi)..Real.pi, |θ| * korovkinKernel M θ ≤
      Real.pi ^ 2 / (2 * ((M : ℝ) + 2)) := by
  have hKc := continuous_korovkinKernel M
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsq_pt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      θ ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos θ) := fun θ hθ ↦ by
    have habs : |θ| ≤ Real.pi := abs_le.mpr hθ
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith)
    have hsq := pow_le_pow_left₀ (by positivity) hsin 2
    have hsin_abs : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, neg_div, Real.sin_neg, neg_sq]
    have hid : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hsin_abs, show (2 / Real.pi * (|θ| / 2)) ^ 2 = θ ^ 2 / Real.pi ^ 2 by
      rw [show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by ring, div_pow, sq_abs]] at hsq
    have hmul := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hsq
    rw [hid]; nlinarith
  have hsq_int : ∫ θ in (-Real.pi)..Real.pi, θ ^ 2 * korovkinKernel M θ ≤
      Real.pi ^ 4 / (4 * ((M + 2 : ℕ) : ℝ) ^ 2) := by
    calc ∫ θ in (-Real.pi)..Real.pi, θ ^ 2 * korovkinKernel M θ
        ≤ ∫ θ in (-Real.pi)..Real.pi,
            ((Real.pi ^ 2 / 2) * (1 - Real.cos θ)) * korovkinKernel M θ :=
          intervalIntegral.integral_mono_on hpi_le
            (((continuous_pow 2).mul hKc).intervalIntegrable _ _)
            (((continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
              hKc).intervalIntegrable _ _)
            fun θ hθ ↦ mul_le_mul_of_nonneg_right (hsq_pt θ hθ) (korovkinKernel_nonneg M θ)
      _ = (Real.pi ^ 2 / 2) * (1 - Real.cos (Real.pi / ((M + 2 : ℕ) : ℝ))) := by
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul,
            integral_one_sub_cos_mul_korovkinKernel M hM]
      _ ≤ (Real.pi ^ 2 / 2) * ((Real.pi / ((M + 2 : ℕ) : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq _) (by positivity)
      _ = Real.pi ^ 4 / (4 * ((M + 2 : ℕ) : ℝ) ^ 2) := by ring
  set t : ℝ := Real.pi ^ 2 / (2 * ((M + 2 : ℕ) : ℝ))
  have ht_pos : 0 < t := by positivity
  have h1c : Continuous fun θ ↦ (1 / (2 * t)) * (θ ^ 2 * korovkinKernel M θ) :=
    continuous_const.mul ((continuous_pow 2).mul hKc)
  have h2c : Continuous fun θ ↦ (t / 2) * korovkinKernel M θ := continuous_const.mul hKc
  calc ∫ θ in (-Real.pi)..Real.pi, |θ| * korovkinKernel M θ
      ≤ ∫ θ in (-Real.pi)..Real.pi,
          ((1 / (2 * t)) * (θ ^ 2 * korovkinKernel M θ) + (t / 2) * korovkinKernel M θ) :=
        intervalIntegral.integral_mono_on hpi_le
          ((continuous_abs.mul hKc).intervalIntegrable _ _)
          ((h1c.add h2c).intervalIntegrable _ _)
          fun θ _ ↦ by
            have hlin : |θ| ≤ (1 / (2 * t)) * θ ^ 2 + t / 2 := by
              rw [show (1 / (2 * t)) * θ ^ 2 + t / 2 = (θ ^ 2 + t ^ 2) / (2 * t) by
                field_simp [ht_pos.ne'], le_div_iff₀ (by positivity)]
              nlinarith [sq_nonneg (|θ| - t), sq_abs θ]
            have := mul_le_mul_of_nonneg_right hlin (korovkinKernel_nonneg M θ); linarith
    _ = (1 / (2 * t)) * (∫ θ in (-Real.pi)..Real.pi, θ ^ 2 * korovkinKernel M θ) +
          (t / 2) * (∫ θ in (-Real.pi)..Real.pi, korovkinKernel M θ) := by
        rw [intervalIntegral.integral_add (h1c.intervalIntegrable _ _)
            (h2c.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (1 / (2 * t)) * (Real.pi ^ 4 / (4 * ((M + 2 : ℕ) : ℝ) ^ 2)) + (t / 2) * 1 := by
        rw [integral_korovkinKernel M]; gcongr
    _ = Real.pi ^ 2 / (2 * ((M : ℝ) + 2)) := by
        have hM2 : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
        simp only [t, hM2]
        field_simp [show (M : ℝ) + 2 ≠ 0 by positivity, Real.pi_ne_zero]; ring

/-- `m`-th Chebyshev Fourier coefficient
`c_m(g) = (1 / π) ∫_{-π}^{π} g(cos φ) cos(m φ) dφ`. -/
def chebyshevCoeff (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (-Real.pi)..Real.pi, g (Real.cos φ) * Real.cos ((m : ℝ) * φ)

/-- Definitional formula for `chebyshevCoeff`. -/
theorem chebyshevCoeff_def (g : ℝ → ℝ) (m : ℕ) :
    chebyshevCoeff g m =
      (1 / Real.pi) * ∫ φ in (-Real.pi)..Real.pi, g (Real.cos φ) * Real.cos ((m : ℝ) * φ) := by
  rfl

/-- For an odd function `g` on `[-1, 1]`, all even-order Chebyshev coefficients vanish. -/
theorem chebyshevCoeff_even_eq_zero_of_odd {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) {m : ℕ} (hm : Even m) :
    chebyshevCoeff g m = 0 := by
  rw [chebyshevCoeff_def]
  set F : ℝ → ℝ := fun φ ↦ g (Real.cos φ) * Real.cos ((m : ℝ) * φ)
  have hper : Function.Periodic F (2 * Real.pi) := fun φ ↦ by
    dsimp only [F]
    rw [Real.cos_add_two_pi,
      show (m : ℝ) * (φ + 2 * Real.pi) = (m : ℝ) * φ + (m : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hshift : ∫ φ in (-Real.pi)..Real.pi, F (φ + Real.pi) =
      ∫ φ in (-Real.pi)..Real.pi, F φ := by
    rw [intervalIntegral.integral_comp_add_right F Real.pi,
      show (-Real.pi + Real.pi) = (0 : ℝ) by ring,
      show (Real.pi + Real.pi) = (0 : ℝ) + 2 * Real.pi by ring,
      hper.intervalIntegral_add_eq 0 (-Real.pi), show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
  obtain ⟨k, rfl⟩ := hm
  have hneg : ∀ φ : ℝ, F (φ + Real.pi) = -F φ := fun φ ↦ by
    dsimp only [F]
    rw [Real.cos_add_pi, hg (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩,
      show ((k + k : ℕ) : ℝ) * (φ + Real.pi) =
        ((k + k : ℕ) : ℝ) * φ + (k : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]; ring
  have hI : ∫ φ in (-Real.pi)..Real.pi, F φ = 0 := by
    have hneg_int : ∫ φ in (-Real.pi)..Real.pi, F (φ + Real.pi) =
        -(∫ φ in (-Real.pi)..Real.pi, F φ) := by simp_rw [hneg, intervalIntegral.integral_neg]
    linarith
  rw [hI, mul_zero]

/-- Degree-`≤ M` Korovkin–Jackson damped Chebyshev polynomial approximation of `g : ℝ → ℝ`. -/
def korovkinChebyshevPoly (M : ℕ) (g : ℝ → ℝ) : ℝ[X] :=
  Polynomial.C ((1 / 2 : ℝ) * chebyshevCoeff g 0) +
    ∑ m ∈ Finset.Icc 1 M,
      Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) * Polynomial.Chebyshev.T ℝ m

/-- Definitional formula for `korovkinChebyshevPoly`. -/
theorem korovkinChebyshevPoly_def (M : ℕ) (g : ℝ → ℝ) :
    korovkinChebyshevPoly M g =
      Polynomial.C ((1 / 2 : ℝ) * chebyshevCoeff g 0) +
        ∑ m ∈ Finset.Icc 1 M,
          Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) * Polynomial.Chebyshev.T ℝ m := by
  rfl

/-- `korovkinChebyshevPoly M g` has degree at most `M`. -/
theorem natDegree_korovkinChebyshevPoly_le (M : ℕ) (g : ℝ → ℝ) :
    (korovkinChebyshevPoly M g).natDegree ≤ M := by
  rw [korovkinChebyshevPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le M
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le M, fun m hm ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.Chebyshev.natDegree_T]; exact (Finset.mem_Icc.mp hm).2)⟩

private lemma korovkinChebyshevPoly_eval_cos {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (M : ℕ) (θ : ℝ) :
    (korovkinChebyshevPoly M g).eval (Real.cos θ) =
      ∫ u in (-Real.pi)..Real.pi, g (Real.cos (θ - u)) * korovkinKernel M u := by
  have hg_cos : Continuous (fun φ ↦ g (Real.cos φ)) :=
    hg.comp_continuous Real.continuous_cos (fun φ ↦ ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩)
  have hconv : ∫ u in (-Real.pi)..Real.pi, g (Real.cos (θ - u)) * korovkinKernel M u =
      ∫ φ in (-Real.pi)..Real.pi, g (Real.cos φ) * korovkinKernel M (θ - φ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun φ ↦ g (Real.cos φ) * korovkinKernel M (θ - φ)) θ (a := -Real.pi) (b := Real.pi)
    simp only [sub_sub_cancel, sub_neg_eq_add] at hsub
    rw [hsub]
    have hper : Function.Periodic (fun φ ↦ g (Real.cos φ) * korovkinKernel M (θ - φ))
        (2 * Real.pi) := fun φ ↦ by
      dsimp only
      have hKper : korovkinKernel M ((θ - φ) - 2 * Real.pi) = korovkinKernel M (θ - φ) := by
        simpa [sub_add_cancel] using (korovkinKernel_periodic M ((θ - φ) - 2 * Real.pi)).symm
      rw [Real.cos_add_two_pi, show θ - (φ + 2 * Real.pi) = (θ - φ) - 2 * Real.pi by ring, hKper]
    rw [show θ + Real.pi = (θ - Real.pi) + 2 * Real.pi by ring,
      hper.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi),
      show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
  rw [hconv]
  have hexpand : ∀ φ : ℝ, g (Real.cos φ) * korovkinKernel M (θ - φ) =
      (1 / (2 * Real.pi)) * g (Real.cos φ) +
        ∑ m ∈ Finset.Icc 1 M,
          ((korovkinCoeff M m / Real.pi) * Real.cos ((m : ℝ) * θ) *
            (g (Real.cos φ) * Real.cos ((m : ℝ) * φ)) +
           (korovkinCoeff M m / Real.pi) * Real.sin ((m : ℝ) * θ) *
            (g (Real.cos φ) * Real.sin ((m : ℝ) * φ))) := fun φ ↦ by
    rw [korovkinKernel_eq_cosine_sum, mul_add, mul_one, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_sub, Real.cos_sub]; ring
  simp_rw [hexpand]
  have hc_term : ∀ m : ℕ, Continuous fun φ ↦
      (korovkinCoeff M m / Real.pi) * Real.cos ((m : ℝ) * θ) *
        (g (Real.cos φ) * Real.cos ((m : ℝ) * φ)) := fun m ↦
    continuous_const.mul (hg_cos.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hs_term : ∀ m : ℕ, Continuous fun φ ↦
      (korovkinCoeff M m / Real.pi) * Real.sin ((m : ℝ) * θ) *
        (g (Real.cos φ) * Real.sin ((m : ℝ) * φ)) := fun m ↦
    continuous_const.mul (hg_cos.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have heval_sum : Polynomial.eval (Real.cos θ) (∑ m ∈ Finset.Icc 1 M,
      Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) * Polynomial.Chebyshev.T ℝ m) =
      ∑ m ∈ Finset.Icc 1 M,
        (Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) *
          Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) :=
    map_sum (Polynomial.evalRingHom (Real.cos θ)) _ _
  have hint0 : IntervalIntegrable (fun φ ↦ (1 / (2 * Real.pi)) * g (Real.cos φ)) volume
      (-Real.pi) Real.pi := (continuous_const.mul hg_cos).intervalIntegrable _ _
  have hintS : IntervalIntegrable (fun φ ↦ ∑ m ∈ Finset.Icc 1 M,
      ((korovkinCoeff M m / Real.pi) * Real.cos ((m : ℝ) * θ) *
        (g (Real.cos φ) * Real.cos ((m : ℝ) * φ)) +
       (korovkinCoeff M m / Real.pi) * Real.sin ((m : ℝ) * θ) *
        (g (Real.cos φ) * Real.sin ((m : ℝ) * φ)))) volume (-Real.pi) Real.pi :=
    (continuous_finsetSum _ fun m _ ↦ (hc_term m).add (hs_term m)).intervalIntegrable _ _
  have hintS_sum :
      ∫ φ in (-Real.pi)..Real.pi, ∑ m ∈ Finset.Icc 1 M,
        ((korovkinCoeff M m / Real.pi) * Real.cos ((m : ℝ) * θ) *
          (g (Real.cos φ) * Real.cos ((m : ℝ) * φ)) +
         (korovkinCoeff M m / Real.pi) * Real.sin ((m : ℝ) * θ) *
          (g (Real.cos φ) * Real.sin ((m : ℝ) * φ))) =
      ∑ m ∈ Finset.Icc 1 M, ∫ φ in (-Real.pi)..Real.pi,
        ((korovkinCoeff M m / Real.pi) * Real.cos ((m : ℝ) * θ) *
          (g (Real.cos φ) * Real.cos ((m : ℝ) * φ)) +
         (korovkinCoeff M m / Real.pi) * Real.sin ((m : ℝ) * θ) *
          (g (Real.cos φ) * Real.sin ((m : ℝ) * φ))) :=
    intervalIntegral_finset_sum_fun fun m _ ↦
      ((hc_term m).add (hs_term m)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint0 hintS, hintS_sum,
    korovkinChebyshevPoly_def, Polynomial.eval_add, Polynomial.eval_C, heval_sum]
  congr 1
  · rw [chebyshevCoeff_def, intervalIntegral.integral_const_mul]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]; ring
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos,
      intervalIntegral.integral_add ((hc_term m).intervalIntegrable _ _)
        ((hs_term m).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_odd_pi (f := fun φ ↦ g (Real.cos φ) * Real.sin ((m : ℝ) * φ))
        fun φ ↦ by rw [Real.cos_neg, mul_neg, Real.sin_neg]; ring,
      mul_zero, add_zero, chebyshevCoeff_def, Int.cast_natCast]; ring

/-- Every Lipschitz function on `[-1, 1]` is continuous on `[-1, 1]`. -/
theorem continuousOn_of_lipschitz_Icc {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|) :
    ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |g y - g x| ≤ L * |y - x| := hg_lip y hy x hx
    _ ≤ (L + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Uniform Korovkin–Jackson Chebyshev error bound on `[-1, 1]`: for every `L`-Lipschitz function
`g` on `[-1, 1]` (`0 ≤ L`) and every `1 ≤ M`,
`|g x - (korovkinChebyshevPoly M g).eval x| ≤ 6 * L / M`. -/
theorem abs_sub_korovkinChebyshevPoly_eval_le {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_lip : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g x - g y| ≤ L * |x - y|)
    {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |g x - (korovkinChebyshevPoly M g).eval x| ≤ 6 * L / (M : ℝ) := by
  have hKc := continuous_korovkinKernel M
  have hg_cont := continuousOn_of_lipschitz_Icc hL hg_lip
  set θ : ℝ := Real.arccos x
  have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcosθ, korovkinChebyshevPoly_eval_cos hg_cont M θ]
  have hcont_g : Continuous fun u ↦ g (Real.cos (θ - u)) :=
    hg_cont.comp_continuous (by fun_prop) fun u ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hdiff : g (Real.cos θ) -
      ∫ u in (-Real.pi)..Real.pi, g (Real.cos (θ - u)) * korovkinKernel M u =
      ∫ u in (-Real.pi)..Real.pi,
        (g (Real.cos θ) - g (Real.cos (θ - u))) * korovkinKernel M u := by
    have h1 : g (Real.cos θ) =
        ∫ u in (-Real.pi)..Real.pi, g (Real.cos θ) * korovkinKernel M u := by
      rw [intervalIntegral.integral_const_mul, integral_korovkinKernel M, mul_one]
    have hi1 : IntervalIntegrable (fun u ↦ g (Real.cos θ) * korovkinKernel M u) volume
        (-Real.pi) Real.pi := (continuous_const.mul hKc).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u ↦ g (Real.cos (θ - u)) * korovkinKernel M u) volume
        (-Real.pi) Real.pi := (hcont_g.mul hKc).intervalIntegrable _ _
    conv_lhs => rw [h1]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hdiff]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  calc |∫ u in (-Real.pi)..Real.pi,
          (g (Real.cos θ) - g (Real.cos (θ - u))) * korovkinKernel M u|
      ≤ ∫ u in (-Real.pi)..Real.pi,
          |(g (Real.cos θ) - g (Real.cos (θ - u))) * korovkinKernel M u| :=
        intervalIntegral.abs_integral_le_integral_abs hpi_le
    _ ≤ ∫ u in (-Real.pi)..Real.pi, L * (|u| * korovkinKernel M u) :=
        intervalIntegral.integral_mono_on hpi_le
          (((continuous_const.sub hcont_g).mul hKc).abs.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_abs.mul hKc)).intervalIntegrable _ _)
          fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (korovkinKernel_nonneg M u), ← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (korovkinKernel_nonneg M u)
            calc |g (Real.cos θ) - g (Real.cos (θ - u))|
                ≤ L * |Real.cos θ - Real.cos (θ - u)| :=
                  hg_lip _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ _
                    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
              _ ≤ L * |θ - (θ - u)| := mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) hL
              _ = L * |u| := by simp
    _ = L * ∫ u in (-Real.pi)..Real.pi, |u| * korovkinKernel M u :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ L * (Real.pi ^ 2 / (2 * ((M : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left (integral_abs_mul_korovkinKernel_le hM) hL
    _ ≤ 6 * L / (M : ℝ) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
        have hpi_sq : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
        have hfrac : Real.pi ^ 2 / (2 * ((M : ℝ) + 2)) ≤ 6 / (M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hM_pos]; nlinarith
        calc L * (Real.pi ^ 2 / (2 * ((M : ℝ) + 2))) ≤ L * (6 / (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac hL
          _ = 6 * L / (M : ℝ) := by ring

/-- Pointwise upper bound on `[-1, 1]` for Korovkin–Jackson polynomial approximation: if
`g x ≤ B` for all `x ∈ [-1, 1]` and `g` is continuous on `[-1, 1]`, then
`(korovkinChebyshevPoly M g).eval x ≤ B`. -/
theorem korovkinChebyshevPoly_eval_le {g : ℝ → ℝ} {B : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x ≤ B) (M : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (korovkinChebyshevPoly M g).eval x ≤ B := by
  have hKc := continuous_korovkinKernel M
  set θ : ℝ := Real.arccos x
  rw [← Real.cos_arccos hx.1 hx.2, korovkinChebyshevPoly_eval_cos hg_cont M θ]
  have hcont_g : Continuous fun u ↦ g (Real.cos (θ - u)) :=
    hg_cont.comp_continuous (by fun_prop) fun u ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  calc ∫ u in (-Real.pi)..Real.pi, g (Real.cos (θ - u)) * korovkinKernel M u
      ≤ ∫ u in (-Real.pi)..Real.pi, B * korovkinKernel M u :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hcont_g.mul hKc).intervalIntegrable _ _)
          ((continuous_const.mul hKc).intervalIntegrable _ _)
          fun u _ ↦ mul_le_mul_of_nonneg_right
            (hg_le _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (korovkinKernel_nonneg M u)
    _ = B := by rw [intervalIntegral.integral_const_mul, integral_korovkinKernel M, mul_one]

/-- Pointwise uniform `L^∞` bound on `[-1, 1]` for Korovkin–Jackson polynomial approximation:
if `g` is continuous on `[-1, 1]` and `|g x| ≤ K_inf` for all `x ∈ [-1, 1]`, then
`|(korovkinChebyshevPoly M g).eval x| ≤ K_inf` for all `x ∈ [-1, 1]`. -/
theorem abs_korovkinChebyshevPoly_eval_le {g : ℝ → ℝ} {K_inf : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ K_inf) (M : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(korovkinChebyshevPoly M g).eval x| ≤ K_inf := by
  have hKc := continuous_korovkinKernel M
  set θ : ℝ := Real.arccos x
  rw [← Real.cos_arccos hx.1 hx.2, korovkinChebyshevPoly_eval_cos hg_cont M θ]
  have hcont_g : Continuous fun u ↦ g (Real.cos (θ - u)) :=
    hg_cont.comp_continuous (by fun_prop) fun u ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  calc |∫ u in (-Real.pi)..Real.pi, g (Real.cos (θ - u)) * korovkinKernel M u|
      ≤ ∫ u in (-Real.pi)..Real.pi, |g (Real.cos (θ - u)) * korovkinKernel M u| :=
        intervalIntegral.abs_integral_le_integral_abs hpi_le
    _ ≤ ∫ u in (-Real.pi)..Real.pi, K_inf * korovkinKernel M u :=
        intervalIntegral.integral_mono_on hpi_le
          ((hcont_g.mul hKc).abs.intervalIntegrable _ _)
          ((continuous_const.mul hKc).intervalIntegrable _ _)
          fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (korovkinKernel_nonneg M u)]
            exact mul_le_mul_of_nonneg_right
              (hg_bd _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (korovkinKernel_nonneg M u)
    _ = K_inf := by rw [intervalIntegral.integral_const_mul, integral_korovkinKernel M, mul_one]

/-- Nonnegativity margin for Korovkin–Jackson polynomial approximation on `[0, 1]`: if `g` is
continuous and odd on `[-1, 1]`, monotone and bounded above by `K_inf ≥ 0` on `[0, 1]`, and
`1 ≤ M`, then `-(4 / π - 1) * K_inf ≤ (korovkinChebyshevPoly M g).eval x` for all `x ∈ [0, 1]`.
-/
theorem korovkinChebyshevPoly_eval_ge_neg_margin {g : ℝ → ℝ} {K_inf : ℝ} (hK : 0 ≤ K_inf)
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x)
    (hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1))
    (hg_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ K_inf)
    {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -(4 / Real.pi - 1) * K_inf ≤ (korovkinChebyshevPoly M g).eval x := by
  have hKc := continuous_korovkinKernel M
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg0 : g 0 = 0 := by
    have := hg_odd 0 ⟨by norm_num, by norm_num⟩; simp only [neg_zero] at this; linarith
  have hg_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g y := fun y hy ↦ by
    have := hg_mono ⟨le_rfl, zero_le_one⟩ hy hy.1; rwa [hg0] at this
  have hg_all_mono : MonotoneOn g (Set.Icc (-1 : ℝ) 1) := fun a ha b hb hab ↦ by
    rcases le_or_gt 0 a with ha0 | ha0
    · exact hg_mono ⟨ha0, ha.2⟩ ⟨ha0.trans hab, hb.2⟩ hab
    · rcases le_or_gt 0 b with hb0 | hb0
      · have h1 := hg_nn (-a) ⟨by linarith, by linarith [ha.1]⟩
        rw [hg_odd a ha] at h1; linarith [hg_nn b ⟨hb0, hb.2⟩]
      · have h1 : g (-b) ≤ g (-a) :=
          hg_mono ⟨by linarith, by linarith [hb.1]⟩ ⟨by linarith, by linarith [ha.1]⟩
            (by linarith)
        rw [hg_odd b hb, hg_odd a ha] at h1; linarith
  by_cases hM3 : M < 3
  · rw [korovkinChebyshevPoly_def, chebyshevCoeff_even_eq_zero_of_odd hg_odd Even.zero]
    simp only [mul_zero, map_zero, zero_add]
    have heval_sum : Polynomial.eval x (∑ m ∈ Finset.Icc 1 M,
        Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) * Polynomial.Chebyshev.T ℝ m) =
        ∑ m ∈ Finset.Icc 1 M,
          korovkinCoeff M m * chebyshevCoeff g m * (Polynomial.Chebyshev.T ℝ m).eval x := by
      have hms := map_sum (Polynomial.evalRingHom x) (fun m : ℕ ↦
        Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) * Polynomial.Chebyshev.T ℝ m)
        (Finset.Icc 1 M)
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using hms
    rw [heval_sum]
    have h1_only : ∑ m ∈ Finset.Icc 1 M,
        korovkinCoeff M m * chebyshevCoeff g m * (Polynomial.Chebyshev.T ℝ m).eval x =
        korovkinCoeff M 1 * chebyshevCoeff g 1 * x := by
      have : M = 1 ∨ M = 2 := by omega
      rcases this with rfl | rfl
      · rw [Finset.Icc_self, Finset.sum_singleton]
        simp [Polynomial.Chebyshev.T_one]
      · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
          chebyshevCoeff_even_eq_zero_of_odd hg_odd ⟨1, rfl⟩]
        simp [Polynomial.Chebyshev.T_one]
    rw [h1_only]
    have hρ1 : 0 ≤ korovkinCoeff M 1 := by
      rw [korovkinCoeff_one]
      have harg_nn : (0 : ℝ) ≤ Real.pi / ((M + 2 : ℕ) : ℝ) := by positivity
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith,
        div_le_div_of_nonneg_left hpi_pos.le (by norm_num)
          (by exact_mod_cast Nat.le_add_left 2 M)⟩
    have hc1 : 0 ≤ chebyshevCoeff g 1 := by
      rw [chebyshevCoeff_def]
      refine mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun φ _ ↦ ?_)
      simp only [Nat.cast_one, one_mul]
      rcases le_or_gt 0 (Real.cos φ) with hc | hc
      · exact mul_nonneg (hg_nn _ ⟨hc, Real.cos_le_one φ⟩) hc
      · have hle0 := hg_nn (-Real.cos φ) ⟨by linarith, by linarith [Real.neg_one_le_cos φ]⟩
        rw [hg_odd _ ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩] at hle0
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hc.le
    have hmargin : 0 ≤ (4 / Real.pi - 1) * K_inf :=
      mul_nonneg (sub_nonneg.mpr ((one_le_div hpi_pos).mpr (by linarith [Real.pi_lt_d2]))) hK
    have hp_nn : 0 ≤ korovkinCoeff M 1 * chebyshevCoeff g 1 * x :=
      mul_nonneg (mul_nonneg hρ1 hc1) hx.1
    linarith
  · have hM_ge3 : 3 ≤ M := by omega
    set η : ℝ := Real.arcsin x
    have hη0 : 0 ≤ η := Real.arcsin_nonneg.mpr hx.1
    have hη_le : η ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
    set θ : ℝ := Real.pi / 2 - η
    have hcosθ : Real.cos θ = x := by
      rw [show θ = Real.pi / 2 - η from rfl, Real.cos_pi_div_two_sub,
        Real.sin_arcsin (by linarith [hx.1]) hx.2]
    rw [← hcosθ, korovkinChebyshevPoly_eval_cos hg_cont M θ]
    have hcs : Continuous fun u ↦ g (Real.cos (θ - u)) * korovkinKernel M u :=
      (hg_cont.comp_continuous (by fun_prop)
        fun u ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).mul hKc
    have hca : Continuous fun u ↦ g (Real.cos (θ + u)) * korovkinKernel M u :=
      (hg_cont.comp_continuous (by fun_prop)
        fun u ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩).mul hKc
    have hfold : ∫ u in (-Real.pi)..Real.pi, g (Real.cos (θ - u)) * korovkinKernel M u =
        ∫ u in (0 : ℝ)..Real.pi,
          (g (Real.sin (η + u)) + g (Real.sin (η - u))) * korovkinKernel M u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcs.intervalIntegrable (-Real.pi) 0) (hcs.intervalIntegrable 0 Real.pi)]
      have hneg : ∫ u in (-Real.pi)..(0 : ℝ), g (Real.cos (θ - u)) * korovkinKernel M u =
          ∫ u in (0 : ℝ)..Real.pi, g (Real.cos (θ + u)) * korovkinKernel M u := by
        have hcomp := intervalIntegral.integral_comp_neg
          (fun u ↦ g (Real.cos (θ + u)) * korovkinKernel M u) (a := -Real.pi) (b := 0)
        simp only [neg_zero, neg_neg] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun u _ ↦ by
          rw [show θ + -u = θ - u by ring, korovkinKernel_even]
      rw [hneg, add_comm, ← intervalIntegral.integral_add
        (hcs.intervalIntegrable 0 Real.pi) (hca.intervalIntegrable 0 Real.pi)]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        have h1 : Real.cos (θ - u) = Real.sin (η + u) := by
          rw [show θ - u = Real.pi / 2 - (η + u) by simp only [θ]; ring, Real.cos_pi_div_two_sub]
        have h2 : Real.cos (θ + u) = Real.sin (η - u) := by
          rw [show θ + u = Real.pi / 2 - (η - u) by simp only [θ]; ring, Real.cos_pi_div_two_sub]
        rw [h1, h2]; ring
    rw [hfold]
    have hcf : Continuous fun u ↦
        (g (Real.sin (η + u)) + g (Real.sin (η - u))) * korovkinKernel M u :=
      ((hg_cont.comp_continuous (by fun_prop)
          fun u ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩).add
       (hg_cont.comp_continuous (by fun_prop)
          fun u ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)).mul hKc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable 0 (Real.pi / 2)) (hcf.intervalIntegrable (Real.pi / 2) Real.pi)]
    have hfirst : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 2),
        (g (Real.sin (η + u)) + g (Real.sin (η - u))) * korovkinKernel M u :=
      intervalIntegral.integral_nonneg (by positivity) fun u hu ↦ mul_nonneg (by
        have hsum_nn : 0 ≤ Real.sin (η + u) + Real.sin (η - u) := by
          rw [Real.sin_add, Real.sin_sub]
          nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hη0 (by linarith),
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩]
        have hm : g (-Real.sin (η - u)) ≤ g (Real.sin (η + u)) :=
          hg_all_mono ⟨by linarith [Real.sin_le_one (η - u)],
              by linarith [Real.neg_one_le_sin (η - u)]⟩
            ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ (by linarith)
        rw [hg_odd (Real.sin (η - u)) ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩] at hm; linarith)
        (korovkinKernel_nonneg M u)
    have hg_ge : ∀ y ∈ Set.Icc (-1 : ℝ) 1, -K_inf ≤ g y := fun y hy ↦ by
      rcases le_or_gt 0 y with hy0 | hy0
      · linarith [hg_nn y ⟨hy0, hy.2⟩]
      · have hle := hg_bound (-y) ⟨by linarith, by linarith [hy.1]⟩
        rw [hg_odd y hy] at hle; linarith
    have htail : -(2 * K_inf) * (∫ u in (Real.pi / 2)..Real.pi, korovkinKernel M u) ≤
        ∫ u in (Real.pi / 2)..Real.pi,
          (g (Real.sin (η + u)) + g (Real.sin (η - u))) * korovkinKernel M u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hKc).intervalIntegrable _ _)
        (hcf.intervalIntegrable _ _) fun u _ ↦ mul_le_mul_of_nonneg_right
          (by linarith [hg_ge _ ⟨Real.neg_one_le_sin (η + u), Real.sin_le_one _⟩,
            hg_ge _ ⟨Real.neg_one_le_sin (η - u), Real.sin_le_one _⟩]) (korovkinKernel_nonneg M u)
    have hmarkov : 2 * ∫ u in (Real.pi / 2)..Real.pi, korovkinKernel M u ≤
        1 - Real.cos (Real.pi / ((M + 2 : ℕ) : ℝ)) := by
      rw [← integral_one_sub_cos_mul_korovkinKernel M hM]
      have h1c : Continuous fun u ↦ (1 - Real.cos u) * korovkinKernel M u :=
        (continuous_const.sub Real.continuous_cos).mul hKc
      have heven : ∫ u in (-Real.pi)..Real.pi, (1 - Real.cos u) * korovkinKernel M u =
          2 * ∫ u in (0 : ℝ)..Real.pi, (1 - Real.cos u) * korovkinKernel M u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (h1c.intervalIntegrable (-Real.pi) 0) (h1c.intervalIntegrable 0 Real.pi)]
        have hcomp := intervalIntegral.integral_comp_neg
          (fun u ↦ (1 - Real.cos u) * korovkinKernel M u) (a := -Real.pi) (b := 0)
        simp only [neg_zero, neg_neg, Real.cos_neg] at hcomp
        have heq : ∫ u in (-Real.pi)..(0 : ℝ), (1 - Real.cos u) * korovkinKernel M u =
            ∫ u in (0 : ℝ)..Real.pi, (1 - Real.cos u) * korovkinKernel M u := by
          rw [← hcomp]
          exact intervalIntegral.integral_congr fun u _ ↦ by rw [korovkinKernel_even]
        linarith
      rw [heven, ← intervalIntegral.integral_add_adjacent_intervals
        (h1c.intervalIntegrable 0 (Real.pi / 2)) (h1c.intervalIntegrable (Real.pi / 2) Real.pi)]
      have hpos1 : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 2), (1 - Real.cos u) * korovkinKernel M u :=
        intervalIntegral.integral_nonneg (by positivity) fun u _ ↦
          mul_nonneg (by linarith [Real.cos_le_one u]) (korovkinKernel_nonneg M u)
      have htail_le : ∫ u in (Real.pi / 2)..Real.pi, korovkinKernel M u ≤
          ∫ u in (Real.pi / 2)..Real.pi, (1 - Real.cos u) * korovkinKernel M u :=
        intervalIntegral.integral_mono_on (by linarith)
          (hKc.intervalIntegrable _ _) (h1c.intervalIntegrable _ _)
          fun u hu ↦ by
            have := Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])
            nlinarith [korovkinKernel_nonneg M u]
      linarith
    have hcos_bnd : 1 - Real.cos (Real.pi / ((M + 2 : ℕ) : ℝ)) ≤ 4 / Real.pi - 1 := by
      have hdiv : Real.pi / ((M + 2 : ℕ) : ℝ) ≤ Real.pi / 5 :=
        div_le_div_of_nonneg_left hpi_pos.le (by norm_num)
          (by exact_mod_cast Nat.add_le_add_right hM_ge3 2)
      have hsq : (Real.pi / ((M + 2 : ℕ) : ℝ)) ^ 2 / 2 ≤ Real.pi ^ 2 / 50 := by
        have := pow_le_pow_left₀ (by positivity) hdiv 2; linarith
      have hnum : Real.pi ^ 2 / 50 ≤ 4 / Real.pi - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hpi_pos]; nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
      exact (one_sub_cos_le_half_sq _).trans (hsq.trans hnum)
    have := mul_le_mul_of_nonneg_left (hmarkov.trans hcos_bnd) hK
    linarith

end KorovkinJacksonChebyshev

end Papers.arxiv_2502_07558
