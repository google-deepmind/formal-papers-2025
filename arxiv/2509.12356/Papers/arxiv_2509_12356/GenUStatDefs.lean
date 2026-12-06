module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Generalized U-Statistics, Delete-$d$ Overlap Combinatorics, and Jackknife Variance Estimators

Core definitions and finite-sample identities for complete and incomplete (Bernoulli-sampled)
randomized generalized $U$-statistics, delete-$d$ overlap strata on strictly increasing index
tuples $\mathrm{Fin}\,j \hookrightarrow_o \mathrm{Fin}\,n$, delete-$d$ jackknife variance
estimators, and i.i.d.\ randomized/Bernoulli design predicates.

## Main declarations

- `overlapCard`, `overlapStratum`, `avoidingTuples`, `hittingTuples`: overlap size
  $|\iota \cap \ell|$ and partition $\mathcal{O}_{j,a}(\ell)$ on `Fin j ↪o Fin n`.
- `card_overlapStratum`, `card_avoidingTuples`, `card_hittingTuples`,
  `sum_card_overlapStratum_eq`, `sum_overlapProb_eq_one`: exact overlap combinatorics and
  Vandermonde partition identities.
- `completeGenUStat`, `genUStat`, `htGenUStat`, `completeGenUStatDel`, `genUStatDel`,
  `htGenUStatDel`: complete, Bernoulli-sampled (with zero-count convention), Horvitz--Thompson,
  and delete-$\ell$ generalized $U$-statistics.
- `genUStatDeleteDiff`, `jkdVarEst`, `completeJkdVarEst`, `jkVarEst`,
  `jkdVarEst_one_eq_jkVarEst`: delete-$d$ and ordinary ($d = 1$) jackknife variance estimators.
- `IsCompleteGenUStatDesign`, `IsGenUStatDesign`: probabilistic independence and marginal law
  structures, zero-count exponential bounds, and nontrivial product-space witness.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_Intro.tex`, `Parts/Main_GenUStat.tex`,
`Parts/Supp_VarEst_Notation.tex`):

- `Parts/Main_Intro.tex` (Notation, eq. `(1)`): `Fin s ↪o Fin n` for $L_{n,s}$.
- Definition 1, Eq. (2.1): `completeGenUStat`, `genUStat`, `realizedCount`,
  `measureReal_realizedCount_eq_zero_le_exp`.
- Definition 3, Eq. (3.8), Eq. (3.9):
  `jkVarEst`, `jkdVarEst`, `realizedAvoidCount`, `avoidingTuples`,
  `jkdVarEst_one_eq_jkVarEst`, `measureReal_realizedAvoidCount_eq_zero_le_exp`.
- Remark 7: `overlapStratum`, `card_overlapStratum`, `overlapProb`,
  `deleteDiffHitCoeff`, `deleteDiffAvoidCoeff`, `sum_overlapProb_eq_one`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2509_12356

/-! ### 1. Increasing-Tuple Overlap Strata and Coefficients -/

section OverlapCombinatorics

/-- Overlap cardinality $|\iota \cap \ell|$ between increasing tuples
$\iota : \mathrm{Fin}\,j \hookrightarrow_o \mathrm{Fin}\,n$ and
$\ell : \mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n$. -/
def overlapCard {j d n : ℕ} (ι : Fin j ↪o Fin n) (ℓ : Fin d ↪o Fin n) : ℕ :=
  (Finset.univ.image ι ∩ Finset.univ.image ℓ).card

/-- Unfolding lemma for `overlapCard`. -/
lemma overlapCard_def {j d n : ℕ} (ι : Fin j ↪o Fin n) (ℓ : Fin d ↪o Fin n) :
    overlapCard ι ℓ = (Finset.univ.image ι ∩ Finset.univ.image ℓ).card := (rfl)

/-- Overlap stratum $\mathcal{O}_{j,a}(\ell) = \{\iota \in L_{n,j} : |\iota \cap \ell| = a\}$. -/
noncomputable def overlapStratum (j d n a : ℕ) (ℓ : Fin d ↪o Fin n) :
    Finset (Fin j ↪o Fin n) :=
  Finset.univ.filter fun ι ↦ overlapCard ι ℓ = a

/-- Unfolding lemma for `overlapStratum`. -/
lemma overlapStratum_def (j d n a : ℕ) (ℓ : Fin d ↪o Fin n) :
    overlapStratum j d n a ℓ = Finset.univ.filter fun ι ↦ overlapCard ι ℓ = a := (rfl)

@[simp, grind =]
lemma mem_overlapStratum_iff {j d n a : ℕ} {ℓ : Fin d ↪o Fin n} {ι : Fin j ↪o Fin n} :
    ι ∈ overlapStratum j d n a ℓ ↔ overlapCard ι ℓ = a := by
  simp [overlapStratum_def]

/-- Zero-overlap stratum $\mathcal{O}_{j,0}(\ell)$ of $j$-tuples disjoint from delete set $\ell$. -/
noncomputable def avoidingTuples (j d n : ℕ) (ℓ : Fin d ↪o Fin n) :
    Finset (Fin j ↪o Fin n) :=
  overlapStratum j d n 0 ℓ

/-- Unfolding lemma for `avoidingTuples`. -/
lemma avoidingTuples_def (j d n : ℕ) (ℓ : Fin d ↪o Fin n) :
    avoidingTuples j d n ℓ = overlapStratum j d n 0 ℓ := (rfl)

@[simp, grind =]
lemma mem_avoidingTuples_iff {j d n : ℕ} {ℓ : Fin d ↪o Fin n} {ι : Fin j ↪o Fin n} :
    ι ∈ avoidingTuples j d n ℓ ↔ Disjoint (Finset.univ.image ι) (Finset.univ.image ℓ) := by
  rw [avoidingTuples_def, mem_overlapStratum_iff, overlapCard_def, Finset.card_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

/-- Hitting stratum $\mathcal{O}_{s,1}^{\mathrm{hit}}(\ell) = \{\iota \in L_{n,s} :
\iota \cap \ell \neq \emptyset\}$. -/
noncomputable def hittingTuples (s d n : ℕ) (ℓ : Fin d ↪o Fin n) :
    Finset (Fin s ↪o Fin n) :=
  Finset.univ.filter fun ι ↦ 0 < overlapCard ι ℓ

/-- Unfolding lemma for `hittingTuples`. -/
lemma hittingTuples_def (s d n : ℕ) (ℓ : Fin d ↪o Fin n) :
    hittingTuples s d n ℓ = Finset.univ.filter fun ι ↦ 0 < overlapCard ι ℓ := (rfl)

@[simp, grind =]
lemma mem_hittingTuples_iff {s d n : ℕ} {ℓ : Fin d ↪o Fin n} {ι : Fin s ↪o Fin n} :
    ι ∈ hittingTuples s d n ℓ ↔ ¬ Disjoint (Finset.univ.image ι) (Finset.univ.image ℓ) := by
  rw [hittingTuples_def, Finset.mem_filter, and_iff_right (Finset.mem_univ _), overlapCard_def,
    Nat.pos_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

private lemma card_image_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n) :
    (Finset.univ.image e).card = m := by
  rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]

private lemma image_orderEmbOfFin_eq {m n : ℕ} {s : Finset (Fin n)} (hs : s.card = m) :
    Finset.univ.image (s.orderEmbOfFin hs) = s := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin]

theorem overlapCard_le_left {j d n : ℕ} (ι : Fin j ↪o Fin n) (ℓ : Fin d ↪o Fin n) :
    overlapCard ι ℓ ≤ j := by
  rw [overlapCard_def]
  exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_image_orderEmb ι)

theorem overlapCard_le_right {j d n : ℕ} (ι : Fin j ↪o Fin n) (ℓ : Fin d ↪o Fin n) :
    overlapCard ι ℓ ≤ d := by
  rw [overlapCard_def]
  exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_image_orderEmb ℓ)

/-- Exact stratum count $|\mathcal{O}_{j,a}(\ell)| = \binom{d}{a}\binom{n - d}{j - a}$ for
$a \le j$. -/
theorem card_overlapStratum {j d n a : ℕ} (ha : a ≤ j) (ℓ : Fin d ↪o Fin n) :
    (overlapStratum j d n a ℓ).card = d.choose a * (n - d).choose (j - a) := by
  let L := Finset.univ.image ℓ
  let R := (Finset.univ : Finset (Fin n)) \ L
  have hL : L.card = d := card_image_orderEmb ℓ
  have hR : R.card = n - d := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hL]
  have hprod : d.choose a * (n - d).choose (j - a) =
      (L.powersetCard a ×ˢ R.powersetCard (j - a)).card := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hL, hR]
  rw [hprod]
  refine Finset.card_nbij (fun ι ↦ (Finset.univ.image ι ∩ L, Finset.univ.image ι \ L))
    (fun ι hι ↦ ?_) (fun ι₁ hι₁ ι₂ hι₂ hEq ↦ ?_) (fun p hp ↦ ?_)
  · rw [Finset.mem_coe, mem_overlapStratum_iff, overlapCard_def] at hι
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hι⟩, ⟨fun x hx ↦ ?_, ?_⟩⟩
    · rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ x, hx.2⟩
    · rw [Finset.card_sdiff, card_image_orderEmb, Finset.inter_comm, hι]
  · have himg : Finset.univ.image ι₁ = Finset.univ.image ι₂ := by
      have h1 : Finset.univ.image ι₁ ∩ L = Finset.univ.image ι₂ ∩ L := congrArg Prod.fst hEq
      have h2 : Finset.univ.image ι₁ \ L = Finset.univ.image ι₂ \ L := congrArg Prod.snd hEq
      ext x
      by_cases hx : x ∈ L
      · have hx1 := Finset.ext_iff.mp h1 x
        simpa [hx] using hx1
      · have hx2 := Finset.ext_iff.mp h2 x
        simpa [hx] using hx2
    refine (Finset.orderEmbOfFin_unique' (card_image_orderEmb ι₁) fun k ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ k)).trans ?_
    exact (Finset.orderEmbOfFin_unique' (card_image_orderEmb ι₁) fun k ↦ by
      rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)).symm
  · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hp1L, hp1c⟩, ⟨hp2R, hp2c⟩⟩
    have hdisj : Disjoint p.1 p.2 :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (hp2R hx2)).2 (hp1L hx1)
    have hcard : (p.1 ∪ p.2).card = j := by
      rw [Finset.card_union_of_disjoint hdisj, hp1c, hp2c, Nat.add_sub_cancel' ha]
    refine ⟨(p.1 ∪ p.2).orderEmbOfFin hcard, Finset.mem_coe.mpr ?_, ?_⟩
    · rw [mem_overlapStratum_iff, overlapCard_def, image_orderEmbOfFin_eq hcard,
        Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1L,
        (Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun x hx2 hxL ↦
          (Finset.mem_sdiff.mp (hp2R hx2)).2 hxL)), Finset.union_empty, hp1c]
    · dsimp only
      rw [image_orderEmbOfFin_eq hcard, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hp1L,
        (Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun x hx2 hxL ↦
          (Finset.mem_sdiff.mp (hp2R hx2)).2 hxL)), Finset.union_empty]
      ext1
      · rfl
      · rw [Finset.union_sdiff_distrib,
          Finset.sdiff_eq_empty_iff_subset.mpr hp1L, Finset.empty_union,
          Finset.sdiff_eq_self_iff_disjoint]
        exact Finset.disjoint_left.mpr fun x hx2 hxL ↦ (Finset.mem_sdiff.mp (hp2R hx2)).2 hxL

/-- Cardinality of the zero-overlap stratum $|\mathcal{O}_{j,0}(\ell)| = \binom{n - d}{j}$. -/
@[simp, grind =]
theorem card_avoidingTuples {j d n : ℕ} (ℓ : Fin d ↪o Fin n) :
    (avoidingTuples j d n ℓ).card = (n - d).choose j := by
  simpa [avoidingTuples_def] using card_overlapStratum (Nat.zero_le j) ℓ

/-- Cardinality of the hitting stratum $|\mathcal{O}_{s,1}^{\mathrm{hit}}(\ell)| =
\binom{n}{s} - \binom{n - d}{s}$. -/
@[simp, grind =]
theorem card_hittingTuples {s d n : ℕ} (ℓ : Fin d ↪o Fin n) :
    (hittingTuples s d n ℓ).card = n.choose s - (n - d).choose s := by
  classical
  have hpart : Disjoint (avoidingTuples s d n ℓ) (hittingTuples s d n ℓ) :=
    Finset.disjoint_left.mpr fun ι h1 h2 ↦
      (mem_hittingTuples_iff.mp h2) (mem_avoidingTuples_iff.mp h1)
  have hunion : avoidingTuples s d n ℓ ∪ hittingTuples s d n ℓ = Finset.univ := by
    ext ι
    simp only [Finset.mem_union, mem_avoidingTuples_iff, mem_hittingTuples_iff,
      Finset.mem_univ, iff_true]
    exact em _
  have hsum : (avoidingTuples s d n ℓ).card + (hittingTuples s d n ℓ).card = n.choose s := by
    rw [← Finset.card_union_of_disjoint hpart, hunion, Finset.card_univ, card_orderEmbedding_fin]
  rw [card_avoidingTuples] at hsum
  omega

/-- Vandermonde stratum sum $\sum_{a=1}^{\min(j,d)} |\mathcal{O}_{j,a}(\ell)| =
\binom{n}{j} - \binom{n-d}{j}$. -/
theorem sum_card_overlapStratum_eq {j d n : ℕ} (ℓ : Fin d ↪o Fin n) :
    ∑ a ∈ Finset.Icc 1 (min j d), (overlapStratum j d n a ℓ).card =
      n.choose j - (n - d).choose j := by
  classical
  have hdisj : (Finset.Icc 1 (min j d) : Set ℕ).PairwiseDisjoint
      (fun a ↦ overlapStratum j d n a ℓ) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun ι ha hb ↦
      hab ((mem_overlapStratum_iff.mp ha).symm.trans (mem_overlapStratum_iff.mp hb))
  rw [← Finset.card_biUnion hdisj]
  have hEq : (Finset.Icc 1 (min j d)).biUnion (fun a ↦ overlapStratum j d n a ℓ) =
      hittingTuples j d n ℓ := by
    ext ι
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_overlapStratum_iff,
      hittingTuples_def, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ⟨ha1, _⟩, haEq⟩ ↦ haEq ▸ ha1, fun hpos ↦ ⟨overlapCard ι ℓ, ⟨hpos, ?_⟩, rfl⟩⟩
    exact le_min (overlapCard_le_left ι ℓ) (overlapCard_le_right ι ℓ)
  rw [hEq, card_hittingTuples]

/-- Stratum probability $p_{j,a}^{(n,d)} = \binom{d}{a}\binom{n-d}{j-a}/\binom{n}{j}$. -/
noncomputable def overlapProb (j a n d : ℕ) : ℝ :=
  ((d.choose a * (n - d).choose (j - a) : ℕ) : ℝ) / (n.choose j : ℝ)

/-- Unfolding lemma for `overlapProb`. -/
lemma overlapProb_def (j a n d : ℕ) :
    overlapProb j a n d =
      ((d.choose a * (n - d).choose (j - a) : ℕ) : ℝ) / (n.choose j : ℝ) := (rfl)

/-- Hit-stratum delete-difference coefficient $q_j^{(n,d)} = \binom{n}{j}^{-1}$. -/
noncomputable def deleteDiffHitCoeff (j n : ℕ) : ℝ :=
  (n.choose j : ℝ)⁻¹

/-- Unfolding lemma for `deleteDiffHitCoeff`. -/
lemma deleteDiffHitCoeff_def (j n : ℕ) :
    deleteDiffHitCoeff j n = (n.choose j : ℝ)⁻¹ := (rfl)

/-- Zero-overlap delete-difference coefficient $r_j^{(n,d)} = \binom{n}{j}^{-1} -
\binom{n-d}{j}^{-1}$. -/
noncomputable def deleteDiffAvoidCoeff (j n d : ℕ) : ℝ :=
  (n.choose j : ℝ)⁻¹ - ((n - d).choose j : ℝ)⁻¹

/-- Unfolding lemma for `deleteDiffAvoidCoeff`. -/
lemma deleteDiffAvoidCoeff_def (j n d : ℕ) :
    deleteDiffAvoidCoeff j n d = (n.choose j : ℝ)⁻¹ - ((n - d).choose j : ℝ)⁻¹ := (rfl)

/-- Normalization identity $\sum_{a=0}^{\min(j,d)} p_{j,a}^{(n,d)} = 1$ for $j \le n$ and
$d \le n$. -/
theorem sum_overlapProb_eq_one {j n d : ℕ} (hjn : j ≤ n) (hdn : d ≤ n) :
    ∑ a ∈ Finset.range (min j d + 1), overlapProb j a n d = 1 := by
  have hpos : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  simp_rw [overlapProb_def, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hpos]
  norm_cast
  have hvan := Nat.add_choose_eq d (n - d) j
  rw [Nat.add_sub_cancel' hdn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ d.choose a * (n - d).choose b)] at hvan
  have hsub : ∀ a ∈ Finset.range (j + 1),
      a ∉ Finset.range (min j d + 1) → d.choose a * (n - d).choose (j - a) = 0 := by
    intro a ha ha_not
    rw [Finset.mem_range] at ha
    rw [Finset.mem_range, not_lt] at ha_not
    have hda : d < a := by omega
    rw [Nat.choose_eq_zero_of_lt hda, zero_mul]
  rw [hvan]
  exact Finset.sum_subset (Finset.range_mono (by omega : min j d + 1 ≤ j + 1)) hsub

end OverlapCombinatorics

/-! ### 2. Generalized U-Statistics and Jackknife Variance Estimators -/

section UStatAndJackknifeDefs

/-- Complete randomized generalized $U$-statistic
$U_{n,s,\omega}(D_{[n]}) = \binom{n}{s}^{-1}\sum_{\ell \in L_{n,s}} h(D_\ell; W_\ell)$. -/
noncomputable def completeGenUStat {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) : ℝ :=
  (n.choose s : ℝ)⁻¹ * ∑ e : Fin s ↪o Fin n, h (Z ∘ e) (W e)

/-- Unfolding lemma for `completeGenUStat`. -/
lemma completeGenUStat_def {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) :
    completeGenUStat s n h Z W =
      (n.choose s : ℝ)⁻¹ * ∑ e : Fin s ↪o Fin n, h (Z ∘ e) (W e) := (rfl)

/-- Realized selected-subsample count $\hat{N} = \sum_{\ell \in L_{n,s}} \rho_\ell$. -/
noncomputable def realizedCount {s n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool) : ℕ :=
  (Finset.univ.filter fun e ↦ ρ e = true).card

/-- Unfolding lemma for `realizedCount`. -/
lemma realizedCount_def {s n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool) :
    realizedCount ρ = (Finset.univ.filter fun e ↦ ρ e = true).card := (rfl)

lemma realizedCount_eq_sum {s n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool) :
    (realizedCount ρ : ℝ) = ∑ e : Fin s ↪o Fin n, if ρ e then (1 : ℝ) else 0 := by
  rw [realizedCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases ρ e <;> simp

/-- Incomplete Bernoulli-sampled generalized $U$-statistic $U_{n,s,N,\omega}(D_{[n]})$, returning
$0$ on the zero-count event $\hat{N} = 0$. -/
noncomputable def genUStat {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) : ℝ :=
  if realizedCount ρ = 0 then 0
  else (realizedCount ρ : ℝ)⁻¹ * ∑ e : Fin s ↪o Fin n, if ρ e then h (Z ∘ e) (W e) else 0

/-- Unfolding lemma for `genUStat`. -/
lemma genUStat_def {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    genUStat s n h Z W ρ =
      if realizedCount ρ = 0 then 0
      else (realizedCount ρ : ℝ)⁻¹ *
        ∑ e : Fin s ↪o Fin n, if ρ e then h (Z ∘ e) (W e) else 0 := (rfl)

@[simp, grind =]
lemma genUStat_true {α β : Type*} {s n : ℕ} (hsn : s ≤ n) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) :
    genUStat s n h Z W (fun _ ↦ true) = completeGenUStat s n h Z W := by
  have hpos : realizedCount (fun _ : Fin s ↪o Fin n ↦ true) = n.choose s := by
    simp [realizedCount_def, card_orderEmbedding_fin]
  have hne : realizedCount (fun _ : Fin s ↪o Fin n ↦ true) ≠ 0 := by
    rw [hpos]; exact (Nat.choose_pos hsn).ne'
  rw [genUStat_def, completeGenUStat_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, hpos]
  simp

/-- Horvitz--Thompson normalized generalized $U$-statistic
$\overline{U}_{n,s,\rho,\omega}(D_{[n]}) =
N^{-1}\sum_{\ell \in L_{n,s}} \rho_\ell h(D_\ell; W_\ell)$. -/
noncomputable def htGenUStat {α β : Type*} (s n : ℕ) (N : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) : ℝ :=
  N⁻¹ * ∑ e : Fin s ↪o Fin n, if ρ e then h (Z ∘ e) (W e) else 0

/-- Unfolding lemma for `htGenUStat`. -/
lemma htGenUStat_def {α β : Type*} (s n : ℕ) (N : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    htGenUStat s n N h Z W ρ =
      N⁻¹ * ∑ e : Fin s ↪o Fin n, if ρ e then h (Z ∘ e) (W e) else 0 := (rfl)

/-- Complete generalized $U$-statistic evaluated on the delete-$\ell$ sample $D_{[n],-\ell}$. -/
noncomputable def completeGenUStatDel {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ℓ : Fin d ↪o Fin n) : ℝ :=
  ((n - d).choose s : ℝ)⁻¹ * ∑ e ∈ avoidingTuples s d n ℓ, h (Z ∘ e) (W e)

/-- Unfolding lemma for `completeGenUStatDel`. -/
lemma completeGenUStatDel_def {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ℓ : Fin d ↪o Fin n) :
    completeGenUStatDel s d n h Z W ℓ =
      ((n - d).choose s : ℝ)⁻¹ * ∑ e ∈ avoidingTuples s d n ℓ, h (Z ∘ e) (W e) := (rfl)

/-- Realized retained-subsample count $\hat{N}_\ell^\circ = \sum_{\iota \in \mathcal{O}_{s,0}(\ell)}
\rho_\iota$. -/
noncomputable def realizedAvoidCount {s d n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) : ℕ :=
  ((avoidingTuples s d n ℓ).filter fun e ↦ ρ e = true).card

/-- Unfolding lemma for `realizedAvoidCount`. -/
lemma realizedAvoidCount_def {s d n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) :
    realizedAvoidCount ρ ℓ = ((avoidingTuples s d n ℓ).filter fun e ↦ ρ e = true).card := (rfl)

lemma realizedAvoidCount_eq_sum {s d n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    (realizedAvoidCount ρ ℓ : ℝ) =
      ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then (1 : ℝ) else 0 := by
  rw [realizedAvoidCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases ρ e <;> simp

/-- Realized hitting-subsample count $H_1 = \sum_{\iota \in \mathcal{O}_{s,1}^{\mathrm{hit}}(\ell)}
\rho_\iota$. -/
noncomputable def realizedHitCount {s d n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) : ℕ :=
  ((hittingTuples s d n ℓ).filter fun e ↦ ρ e = true).card

/-- Unfolding lemma for `realizedHitCount`. -/
lemma realizedHitCount_def {s d n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) :
    realizedHitCount ρ ℓ = ((hittingTuples s d n ℓ).filter fun e ↦ ρ e = true).card := (rfl)

lemma realizedCount_eq_avoid_add_hit {s d n : ℕ} (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    realizedCount ρ = realizedAvoidCount ρ ℓ + realizedHitCount ρ ℓ := by
  classical
  simp only [realizedCount_def, realizedAvoidCount_def, realizedHitCount_def]
  have hpart : Disjoint ((avoidingTuples s d n ℓ).filter fun e ↦ ρ e = true)
      ((hittingTuples s d n ℓ).filter fun e ↦ ρ e = true) :=
    Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun e h1 h2 ↦
      (mem_hittingTuples_iff.mp h2) (mem_avoidingTuples_iff.mp h1))
  rw [← Finset.card_union_of_disjoint hpart]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_avoidingTuples_iff, mem_hittingTuples_iff]
  tauto

/-- Incomplete generalized $U$-statistic on the delete-$\ell$ sample, reusing the same Bernoulli
draws and auxiliary randomness and taking value $0$ on $\hat{N}_\ell^\circ = 0$. -/
noncomputable def genUStatDel {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  if realizedAvoidCount ρ ℓ = 0 then 0
  else (realizedAvoidCount ρ ℓ : ℝ)⁻¹ *
    ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0

/-- Unfolding lemma for `genUStatDel`. -/
lemma genUStatDel_def {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    genUStatDel s d n h Z W ρ ℓ =
      if realizedAvoidCount ρ ℓ = 0 then 0
      else (realizedAvoidCount ρ ℓ : ℝ)⁻¹ *
        ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0 := (rfl)

@[simp, grind =]
lemma genUStatDel_true {α β : Type*} {s d n : ℕ} (hsd : s + d ≤ n) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ℓ : Fin d ↪o Fin n) :
    genUStatDel s d n h Z W (fun _ ↦ true) ℓ = completeGenUStatDel s d n h Z W ℓ := by
  have hpos : realizedAvoidCount (fun _ : Fin s ↪o Fin n ↦ true) ℓ = (n - d).choose s := by
    simp [realizedAvoidCount_def]
  have hne : realizedAvoidCount (fun _ : Fin s ↪o Fin n ↦ true) ℓ ≠ 0 := by
    rw [hpos]; exact (Nat.choose_pos (by omega)).ne'
  rw [genUStatDel_def, completeGenUStatDel_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, hpos]
  simp

/-- Horvitz--Thompson normalized delete-$\ell$ generalized $U$-statistic. -/
noncomputable def htGenUStatDel {α β : Type*} (s d n : ℕ) (Nd : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  Nd⁻¹ * ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0

/-- Unfolding lemma for `htGenUStatDel`. -/
lemma htGenUStatDel_def {α β : Type*} (s d n : ℕ) (Nd : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    htGenUStatDel s d n Nd h Z W ρ ℓ =
      Nd⁻¹ * ∑ e ∈ avoidingTuples s d n ℓ, if ρ e then h (Z ∘ e) (W e) else 0 := (rfl)

/-- Delete-$d$ difference $\Delta_\ell[U_{n,s,N,\omega}] = U_{n,s,N,\omega}(D_{[n]}) -
U_{n,s,N,\omega}(D_{[n],-\ell})$. -/
noncomputable def genUStatDeleteDiff {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) : ℝ :=
  genUStat s n h Z W ρ - genUStatDel s d n h Z W ρ ℓ

/-- Unfolding lemma for `genUStatDeleteDiff`. -/
lemma genUStatDeleteDiff_def {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool)
    (ℓ : Fin d ↪o Fin n) :
    genUStatDeleteDiff s d n h Z W ρ ℓ =
      genUStat s n h Z W ρ - genUStatDel s d n h Z W ρ ℓ := (rfl)

/-- Delete-$d$ jackknife variance estimator
$\hat{\sigma}_{JKD}^2(D_{[n]}; d, \omega) = \frac{n - d}{d}\binom{n}{d}^{-1}
\sum_{\ell \in L_{n,d}} (U(D_{[n],-\ell}) - U(D_{[n]}))^2$. -/
noncomputable def jkdVarEst {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) : ℝ :=
  ((n - d : ℕ) : ℝ) / (d : ℝ) * (n.choose d : ℝ)⁻¹ *
    ∑ ℓ : Fin d ↪o Fin n, (genUStatDeleteDiff s d n h Z W ρ ℓ) ^ 2

/-- Unfolding lemma for `jkdVarEst`. -/
lemma jkdVarEst_def {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    jkdVarEst s d n h Z W ρ =
      ((n - d : ℕ) : ℝ) / (d : ℝ) * (n.choose d : ℝ)⁻¹ *
        ∑ ℓ : Fin d ↪o Fin n, (genUStatDeleteDiff s d n h Z W ρ ℓ) ^ 2 := (rfl)

/-- Complete-case delete-$d$ jackknife variance estimator. -/
noncomputable def completeJkdVarEst {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) : ℝ :=
  jkdVarEst s d n h Z W (fun _ ↦ true)

/-- Unfolding lemma for `completeJkdVarEst`. -/
lemma completeJkdVarEst_def {α β : Type*} (s d n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) :
    completeJkdVarEst s d n h Z W = jkdVarEst s d n h Z W (fun _ ↦ true) := (rfl)

/-- Canonical singleton order embedding `Fin 1 ↪o Fin n` selecting index `i`. -/
def singletonOrderEmb {n : ℕ} (i : Fin n) : Fin 1 ↪o Fin n where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b
  map_rel_iff' {a b} := by simp [Subsingleton.elim a b]

@[simp, grind =]
lemma singletonOrderEmb_apply {n : ℕ} (i : Fin n) (k : Fin 1) :
    singletonOrderEmb i k = i := (rfl)

lemma singletonOrderEmb_bijective (n : ℕ) :
    Function.Bijective (singletonOrderEmb (n := n)) := by
  refine ⟨fun i j hij ↦ by simpa using congrArg (fun f ↦ f 0) hij, fun e ↦ ⟨e 0, ?_⟩⟩
  ext k; simp [Subsingleton.elim k 0]

/-- Ordinary delete-$1$ jackknife variance estimator
$\hat{\sigma}_{JK}^2(D_{[n]}; \omega) = \frac{n - 1}{n}\sum_{i=1}^n
(U(D_{[n],-i}) - U(D_{[n]}))^2$. -/
noncomputable def jkVarEst {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) : ℝ :=
  ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
    ∑ i : Fin n, (genUStatDeleteDiff s 1 n h Z W ρ (singletonOrderEmb i)) ^ 2

/-- Unfolding lemma for `jkVarEst`. -/
lemma jkVarEst_def {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    jkVarEst s n h Z W ρ =
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
        ∑ i : Fin n, (genUStatDeleteDiff s 1 n h Z W ρ (singletonOrderEmb i)) ^ 2 := (rfl)

/-- Specialization of `jkdVarEst` at $d = 1$ equals `jkVarEst`. -/
@[simp, grind =]
theorem jkdVarEst_one_eq_jkVarEst {α β : Type*} (s n : ℕ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    jkdVarEst s 1 n h Z W ρ = jkVarEst s n h Z W ρ := by
  rw [jkdVarEst_def, jkVarEst_def, Nat.cast_one, div_one, Nat.choose_one_right, ← div_eq_mul_inv]
  congr 1
  symm
  let equivSingleton : Fin n ≃ (Fin 1 ↪o Fin n) :=
    Equiv.ofBijective singletonOrderEmb (singletonOrderEmb_bijective n)
  exact Fintype.sum_equiv equivSingleton
    (fun i ↦ (genUStatDeleteDiff s 1 n h Z W ρ (singletonOrderEmb i)) ^ 2)
    (fun ℓ ↦ (genUStatDeleteDiff s 1 n h Z W ρ ℓ) ^ 2) fun _ ↦ rfl

end UStatAndJackknifeDefs

/-! ### 3. Probabilistic Design Predicates and Zero-Count Exponential Bounds -/

section ProbabilisticDesign

/-- Probabilistic setup for a complete randomized generalized $U$-statistic row with i.i.d.\ data
$Z_1, \ldots, Z_n \sim \mu$ and independent i.i.d.\ subsample randomness $W_\ell \sim \nu$. -/
structure IsCompleteGenUStatDesign {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) (μ : Measure α) (ν : Measure β) (s n : ℕ)
    (Z : Fin n → Ω → α) (W : (Fin s ↪o Fin n) → Ω → β) : Prop where
  prob_P : IsProbabilityMeasure P
  prob_μ : IsProbabilityMeasure μ
  prob_ν : IsProbabilityMeasure ν
  hasLaw_Z : ∀ i, HasLaw (Z i) μ P
  hasLaw_W : ∀ e, HasLaw (W e) ν P
  indep_Z : iIndepFun Z P
  indep_W : iIndepFun W P
  indep_ZW : IndepFun (fun ω i ↦ Z i ω) (fun ω e ↦ W e ω) P

/-- Probabilistic setup for an incomplete Bernoulli-sampled generalized $U$-statistic row extending
`IsCompleteGenUStatDesign` with independent i.i.d.\ $\mathrm{Bernoulli}(p)$ selection variables
$\rho_\ell$. -/
structure IsGenUStatDesign {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) (μ : Measure α) (ν : Measure β) (s n : ℕ)
    (p : unitInterval) (Z : Fin n → Ω → α) (W : (Fin s ↪o Fin n) → Ω → β)
    (ρ : (Fin s ↪o Fin n) → Ω → Bool) : Prop extends
    IsCompleteGenUStatDesign P μ ν s n Z W where
  hasLaw_ρ : ∀ e, HasLaw (ρ e) (bernoulliMeasure true false p) P
  indep_ρ : iIndepFun ρ P
  indep_ZW_ρ : IndepFun (fun ω ↦ (fun i ↦ Z i ω, fun e ↦ W e ω)) (fun ω e ↦ ρ e ω) P

lemma IsCompleteGenUStatDesign.hasLaw_joint {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) :
    HasLaw (fun ω ↦ (fun i ↦ Z i ω, fun e ↦ W e ω))
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin s ↪o Fin n ↦ ν)) P := by
  have := hD.prob_P
  have := hD.prob_μ
  have := hD.prob_ν
  have hZ_aem : AEMeasurable (fun ω i ↦ Z i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hD.hasLaw_Z i).aemeasurable
  have hW_aem : AEMeasurable (fun ω e ↦ W e ω) P :=
    AEMeasurable.of_eval fun e ↦ (hD.hasLaw_W e).aemeasurable
  have hZ_law : P.map (fun ω i ↦ Z i ω) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hD.hasLaw_Z i).aemeasurable).mp hD.indep_Z,
      show (fun i : Fin n ↦ P.map (Z i)) = fun _ ↦ μ from funext fun i ↦ (hD.hasLaw_Z i).map_eq]
  have hW_law : P.map (fun ω e ↦ W e ω) = Measure.pi fun _ : Fin s ↪o Fin n ↦ ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hD.hasLaw_W e).aemeasurable).mp hD.indep_W,
      show (fun e : Fin s ↪o Fin n ↦ P.map (W e)) = fun _ ↦ ν from
        funext fun e ↦ (hD.hasLaw_W e).map_eq]
  refine ⟨hZ_aem.prodMk hW_aem, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hZ_aem hW_aem).mp hD.indep_ZW, hZ_law, hW_law]

lemma IsGenUStatDesign.hasLaw_rho_nat {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (e : Fin s ↪o Fin n) :
    HasLaw (fun ω ↦ if ρ e ω then (1 : ℕ) else 0) (bernoulliMeasure (1 : ℕ) 0 p) P := by
  let f : Bool → ℕ := fun b ↦ if b then 1 else 0
  have hf : HasLaw f ((bernoulliMeasure true false p).map f) (bernoulliMeasure true false p) :=
    ⟨(measurable_of_finite f).aemeasurable, rfl⟩
  have hcomp := hf.comp (hD.hasLaw_ρ e)
  simpa [f, Function.comp_def, map_bernoulliMeasure] using hcomp

lemma IsGenUStatDesign.hasLaw_realizedCount {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ) :
    HasLaw (fun ω ↦ realizedCount (fun e ↦ ρ e ω)) Bin(n.choose s, p) P := by
  have := hD.prob_P
  let Y : (Fin s ↪o Fin n) → Ω → ℕ := fun e ω ↦ if ρ e ω then 1 else 0
  have hind : iIndepFun Y P := hD.indep_ρ.comp (fun _ b ↦ if b then 1 else 0)
    fun _ ↦ measurable_of_finite _
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hD.hasLaw_rho_nat
  rw [Fintype.card_congr (Equiv.refl _), card_orderEmbedding_fin] at hsum
  refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Y]
  rw [realizedCount_def, Finset.card_filter]

lemma IsGenUStatDesign.hasLaw_realizedAvoidCount {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ)
    (ℓ : Fin d ↪o Fin n) :
    HasLaw (fun ω ↦ realizedAvoidCount (fun e ↦ ρ e ω) ℓ) Bin((n - d).choose s, p) P := by
  have := hD.prob_P
  let Y : {e : Fin s ↪o Fin n // e ∈ avoidingTuples s d n ℓ} → Ω → ℕ :=
    fun e ω ↦ if ρ e.1 ω then 1 else 0
  have hind : iIndepFun Y P := (hD.indep_ρ.precomp Subtype.val_injective).comp
    (fun _ b ↦ if b then 1 else 0) fun _ ↦ measurable_of_finite _
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind
    (fun e ↦ hD.hasLaw_rho_nat e.1)
  have hcard : Fintype.card {e : Fin s ↪o Fin n // e ∈ avoidingTuples s d n ℓ} =
      (n - d).choose s := by
    rw [Fintype.card_coe, card_avoidingTuples]
  rw [hcard] at hsum
  refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Y]
  rw [realizedAvoidCount_def, Finset.card_filter]
  exact (Finset.sum_coe_sort (avoidingTuples s d n ℓ)
    fun e ↦ if ρ e ω = true then 1 else 0).symm

/-- Exact zero-count probability $\mathbb{P}(\hat{N} = 0) = (1 - p)^{\binom{n}{s}}$ and
exponential bound $\le \exp(-N)$ for $N = p \binom{n}{s}$. -/
theorem IsGenUStatDesign.measureReal_realizedCount_eq_zero_le_exp {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α}
    {ν : Measure β} {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} {ρ : (Fin s ↪o Fin n) → Ω → Bool}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ) :
    P.real {ω | realizedCount (fun e ↦ ρ e ω) = 0} = (1 - (p : ℝ)) ^ (n.choose s) ∧
      P.real {ω | realizedCount (fun e ↦ ρ e ω) = 0} ≤
        Real.exp (-((p : ℝ) * (n.choose s : ℝ))) := by
  have := hD.prob_P
  have hlaw := hD.hasLaw_realizedCount
  have h0 : P.real {ω | realizedCount (fun e ↦ ρ e ω) = 0} = (1 - (p : ℝ)) ^ (n.choose s) := by
    rw [show {ω | realizedCount (fun e ↦ ρ e ω) = 0} =
        (fun ω ↦ realizedCount (fun e ↦ ρ e ω)) ⁻¹' Set.Iic 0 by ext ω; simp,
      measureReal_def, ← Measure.map_apply₀ hlaw.aemeasurable measurableSet_Iic.nullMeasurableSet,
      hlaw.map_eq, ← measureReal_def, binomial_real_Iic_eq_sum]
    simp
  refine ⟨h0, h0.symm ▸ ?_⟩
  have hle : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hnn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  calc
    (1 - (p : ℝ)) ^ (n.choose s)
        ≤ (Real.exp (-(p : ℝ))) ^ (n.choose s) := pow_le_pow_left₀ hnn hle _
    _ = Real.exp (-((p : ℝ) * (n.choose s : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf

/-- Exponential zero-count bound $\mathbb{P}(\hat{N}_\ell^\circ = 0) =
(1 - p)^{\binom{n-d}{s}} \le \exp(-N_d^\circ)$ for $N_d^\circ = p\binom{n-d}{s}$. -/
theorem IsGenUStatDesign.measureReal_realizedAvoidCount_eq_zero_le_exp {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α}
    {ν : Measure β} {s d n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} {ρ : (Fin s ↪o Fin n) → Ω → Bool}
    (hD : IsGenUStatDesign P μ ν s n p Z W ρ) (ℓ : Fin d ↪o Fin n) :
    P.real {ω | realizedAvoidCount (fun e ↦ ρ e ω) ℓ = 0} =
        (1 - (p : ℝ)) ^ ((n - d).choose s) ∧
      P.real {ω | realizedAvoidCount (fun e ↦ ρ e ω) ℓ = 0} ≤
        Real.exp (-((p : ℝ) * ((n - d).choose s : ℝ))) := by
  have := hD.prob_P
  have hlaw := hD.hasLaw_realizedAvoidCount ℓ
  have h0 : P.real {ω | realizedAvoidCount (fun e ↦ ρ e ω) ℓ = 0} =
      (1 - (p : ℝ)) ^ ((n - d).choose s) := by
    rw [show {ω | realizedAvoidCount (fun e ↦ ρ e ω) ℓ = 0} =
        (fun ω ↦ realizedAvoidCount (fun e ↦ ρ e ω) ℓ) ⁻¹' Set.Iic 0 by ext ω; simp,
      measureReal_def, ← Measure.map_apply₀ hlaw.aemeasurable measurableSet_Iic.nullMeasurableSet,
      hlaw.map_eq, ← measureReal_def, binomial_real_Iic_eq_sum]
    simp
  refine ⟨h0, h0.symm ▸ ?_⟩
  have hle : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by linarith [Real.add_one_le_exp (-(p : ℝ))]
  have hnn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  calc
    (1 - (p : ℝ)) ^ ((n - d).choose s)
        ≤ (Real.exp (-(p : ℝ))) ^ ((n - d).choose s) := pow_le_pow_left₀ hnn hle _
    _ = Real.exp (-((p : ℝ) * ((n - d).choose s : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf

/-- Non-vacuity witness: `IsGenUStatDesign` is inhabited on a nontrivial product space for $n = 4$,
$s = 2$, and $p = 1/2$ with non-constant symmetric pair kernel
$h(y, w) = y_0 y_1 + \mathbf{1}_w - \mathbf{1}_{\neg w}$. -/
theorem exists_isGenUStatDesign_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (μ : Measure ℝ) (ν : Measure Bool)
      (Z : Fin 4 → Ω → ℝ) (W : (Fin 2 ↪o Fin 4) → Ω → Bool)
      (ρ : (Fin 2 ↪o Fin 4) → Ω → Bool) (h : (Fin 2 → ℝ) → Bool → ℝ),
      IsGenUStatDesign P μ ν 2 4 ⟨1 / 2, by norm_num⟩ Z W ρ ∧
        IsSymmetricKernel (fun y w ↦ h y w) := by
  let μ : Measure ℝ := bernoulliMeasure 1 (-1) ⟨1 / 2, by norm_num⟩
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let ν : Measure Bool := bernoulliMeasure true false p
  let P_Z : Measure (Fin 4 → ℝ) := Measure.pi fun _ ↦ μ
  let P_W : Measure ((Fin 2 ↪o Fin 4) → Bool) := Measure.pi fun _ ↦ ν
  let P_ρ : Measure ((Fin 2 ↪o Fin 4) → Bool) := Measure.pi fun _ ↦ bernoulliMeasure true false p
  let Ω := ((Fin 4 → ℝ) × ((Fin 2 ↪o Fin 4) → Bool)) × ((Fin 2 ↪o Fin 4) → Bool)
  let P : Measure Ω := (P_Z.prod P_W).prod P_ρ
  let Z : Fin 4 → Ω → ℝ := fun i ω ↦ ω.1.1 i
  let W : (Fin 2 ↪o Fin 4) → Ω → Bool := fun e ω ↦ ω.1.2 e
  let ρ : (Fin 2 ↪o Fin 4) → Ω → Bool := fun e ω ↦ ω.2 e
  let h : (Fin 2 → ℝ) → Bool → ℝ := fun y w ↦ y 0 * y 1 + if w then 1 else -1
  have : IsProbabilityMeasure μ := inferInstance
  have : IsProbabilityMeasure ν := inferInstance
  have : IsProbabilityMeasure (bernoulliMeasure true false p) := inferInstance
  have : IsProbabilityMeasure P_Z := inferInstance
  have : IsProbabilityMeasure P_W := inferInstance
  have : IsProbabilityMeasure P_ρ := inferInstance
  have : IsProbabilityMeasure (P_Z.prod P_W) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have mp_ZW : MeasurePreserving (Prod.fst : Ω → (Fin 4 → ℝ) × ((Fin 2 ↪o Fin 4) → Bool))
      P (P_Z.prod P_W) := measurePreserving_fst
  have mp_Z : MeasurePreserving (fun ω : Ω ↦ ω.1.1) P P_Z :=
    (measurePreserving_fst (μ := P_Z) (ν := P_W)).comp mp_ZW
  have mp_W : MeasurePreserving (fun ω : Ω ↦ ω.1.2) P P_W :=
    (measurePreserving_snd (μ := P_Z) (ν := P_W)).comp mp_ZW
  have mp_ρ : MeasurePreserving (Prod.snd : Ω → (Fin 2 ↪o Fin 4) → Bool) P P_ρ :=
    measurePreserving_snd
  have hLaw_Z : ∀ i, HasLaw (Z i) μ P := fun i ↦
    ((measurePreserving_eval (fun _ ↦ μ) i).comp mp_Z).hasLaw
  have hLaw_W : ∀ e, HasLaw (W e) ν P := fun e ↦
    ((measurePreserving_eval (fun _ ↦ ν) e).comp mp_W).hasLaw
  have hLaw_ρ : ∀ e, HasLaw (ρ e) (bernoulliMeasure true false p) P := fun e ↦
    ((measurePreserving_eval (fun _ ↦ bernoulliMeasure true false p) e).comp mp_ρ).hasLaw
  refine ⟨Ω, inferInstance, P, μ, ν, Z, W, ρ, h, ⟨⟨inferInstance, inferInstance, inferInstance,
    hLaw_Z, hLaw_W, (iIndepFun_iff_hasLaw_pi_pi hLaw_Z).mpr mp_Z.hasLaw,
    (iIndepFun_iff_hasLaw_pi_pi hLaw_W).mpr mp_W.hasLaw,
    (indepFun_iff_hasLaw_prodMk_prod mp_Z.hasLaw mp_W.hasLaw).mpr mp_ZW.hasLaw⟩,
    hLaw_ρ, (iIndepFun_iff_hasLaw_pi_pi hLaw_ρ).mpr mp_ρ.hasLaw,
    (indepFun_iff_hasLaw_prodMk_prod mp_ZW.hasLaw mp_ρ.hasLaw).mpr HasLaw.id⟩, ?_⟩
  intro e y
  ext w
  dsimp only [h, Function.comp_apply]
  have hne : e 0 ≠ e 1 := fun heq ↦ absurd (e.injective heq) Fin.zero_ne_one
  rcases (by omega : (e 0).1 = 0 ∨ (e 0).1 = 1) with h0 | h0 <;>
    rcases (by omega : (e 1).1 = 0 ∨ (e 1).1 = 1) with h1 | h1
  · exact absurd (Fin.ext (h0.trans h1.symm)) hne
  · rw [show e 0 = 0 from Fin.ext h0, show e 1 = 1 from Fin.ext h1]
  · rw [show e 0 = 1 from Fin.ext h0, show e 1 = 0 from Fin.ext h1, mul_comm]
  · exact absurd (Fin.ext (h0.trans h1.symm)) hne

end ProbabilisticDesign

end Papers.arxiv_2509_12356
