module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.PairCorrelation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Metric Poissonian Pair Correlation and Additive Energy

This module establishes the foundational definitions and elementary combinatorial identities for
the formalization of Bera–Malavika (*Metric Poissonian pair correlation and additive energy*,
`arXiv:2506.15274v2`):

- **Pair correlation statistics, PPC, and MPPC**: `pairCorrelation` ($R_2(s, (x_n), N)$),
  `HasPPC`, `HasMPPC` (reusing `Real.pairCorrelationCount`,
  `Real.HasPoissonianPairCorrelation`, and `Real.IsMetricPoissonian` from
  `PaperLib.NumberTheory.Equidistribution.PairCorrelation`), and `pairCorrelationVar`
  ($\mathrm{Var}(R_2(s, \cdot, N))$), using `Real.distInt` for nearest-integer distance and
  `MeasureTheory.volume` on $\mathbb{R}$.
- **Additive energy, prefix sets, and representation functions**: `prefixSet` ($A_N$), `repFun`
  ($r_A(v)$), the identity $\sum_v r_A(v)^2 = E[A]$ via `Finset.addEnergy`, cardinality bounds
  $|A|^2 \le E[A] \le |A|^3$, and the positive-difference total
  $\sum_{v > 0} r_A(v) = |A|(|A|-1)/2$.
- **GCD sums, $\ell^1$/$\ell^2$ weights, and the constant $\beta$**: `gcdSum`, `gcdSumReal`,
  `l1Norm`, `l2NormSq`, `multEnergySum`, and `betaConst`
  ($\beta = -2\sqrt{3} - 6\log(1 - 1/\sqrt{3})$).

## Main declarations

- `Papers.arxiv_2506_15274.pairCorrelation`, `Papers.arxiv_2506_15274.HasPPC`,
  `Papers.arxiv_2506_15274.HasMPPC`, `Papers.arxiv_2506_15274.pairCorrelationVar`.
- `Papers.arxiv_2506_15274.prefixSet`, `Papers.arxiv_2506_15274.repFun`,
  `Papers.arxiv_2506_15274.sum_repFun_sq_eq_addEnergy`,
  `Papers.arxiv_2506_15274.card_sq_le_addEnergy`,
  `Papers.arxiv_2506_15274.addEnergy_le_card_cube`,
  `Papers.arxiv_2506_15274.sum_pos_repFun_eq`.
- `Papers.arxiv_2506_15274.gcdSum`, `Papers.arxiv_2506_15274.gcdSumReal`,
  `Papers.arxiv_2506_15274.l1Norm`, `Papers.arxiv_2506_15274.l2NormSq`,
  `Papers.arxiv_2506_15274.multEnergySum`, `Papers.arxiv_2506_15274.betaConst`.

## Source correspondence

- Section 1 (`MPPC_and_additive_energy.tex`, lines 110–145): `pairCorrelation`, `HasPPC`,
  `HasMPPC`, `prefixSet`, `repFun`, `sum_repFun_sq_eq_addEnergy`, `card_sq_le_addEnergy`,
  `addEnergy_le_card_cube`, `betaConst`.
- Section 3 (`MPPC_and_additive_energy.tex`, lines 279–289): `gcdSum`, `gcdSumReal`, `l1Norm`,
  `l2NormSq`, `multEnergySum`.
- Section 4 (`MPPC_and_additive_energy.tex`, lines 361–363): `pairCorrelationVar`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Combinatorics.Additive Topology

namespace Papers.arxiv_2506_15274

/-! ### 1. Pair Correlation, PPC, MPPC, and Variance -/

/-- The pair correlation function $R_2(s, (x_n), N) = \frac{1}{N} \#\{1 \le n \ne m \le N :
\|x_n - x_m\| \le s / N\}$ for a real sequence `x : ℕ → ℝ`, scale `s : ℝ`, and cutoff `N : ℕ`.
Reuses `Real.pairCorrelationCount x N s` (when `N = 0`, Lean's division totalizes this to `0`). -/
noncomputable abbrev pairCorrelation (s : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pairCorrelationCount x N s

/-- Definitional expansion of `pairCorrelation`. -/
theorem pairCorrelation_def (s : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    pairCorrelation s x N =
      (((Finset.Icc 1 N).offDiag.filter fun p ↦
        Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ) := by
  rw [pairCorrelation, Real.pairCorrelationCount_def, Real.pairCorrelationPairs_def]
  refine congrArg (fun S : Finset (ℕ × ℕ) ↦ (S.card : ℝ) / (N : ℝ)) ?_
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Real.distInt_sub_comm]
  tauto

/-- Evaluating `pairCorrelation` on the fractional-part sequence $n \mapsto \{a_n \alpha\}$ replaces
$\|\{a_n \alpha\} - \{a_m \alpha\}\|$ by $\|((a_n : \mathbb{Z}) - (a_m : \mathbb{Z})) \alpha\|$. -/
theorem pairCorrelation_fract_mul (s : ℝ) (a : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N =
      (((Finset.Icc 1 N).offDiag.filter fun p ↦
        Real.distInt ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) ≤ s / (N : ℝ)).card : ℝ) /
          (N : ℝ) := by
  rw [pairCorrelation_def]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (congrArg Finset.card ?_)
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hdiff : Int.fract ((a p.1 : ℝ) * α) - Int.fract ((a p.2 : ℝ) * α) =
      ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) -
        ((⌊(a p.1 : ℝ) * α⌋ - ⌊(a p.2 : ℝ) * α⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hdiff, Real.distInt_sub_intCast]

/-- Periodicity $R_2(s, \{a_n (\alpha + 1)\}, N) = R_2(s, \{a_n \alpha\}, N)$ of the pair
correlation function in $\alpha \in \mathbb{R}$. -/
theorem pairCorrelation_fract_mul_add_one (s : ℝ) (a : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * (α + 1))) N =
      pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N := by
  rw [pairCorrelation_fract_mul, pairCorrelation_fract_mul]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (congrArg Finset.card ?_)
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hmul : ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * (α + 1)) =
      ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) +
        (((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) := by ring
  rw [hmul, Real.distInt_add_intCast]

/-- A sequence `x : ℕ → ℝ` has Poissonian pair correlation (PPC) if for every `s > 0`,
`R_2(s, x, N) → 2 * s` as `N → ∞`. Reuses `Real.HasPoissonianPairCorrelation`. -/
abbrev HasPPC (x : ℕ → ℝ) : Prop :=
  Real.HasPoissonianPairCorrelation x

/-- Definitional unfolding of `HasPPC`. -/
theorem hasPPC_def (x : ℕ → ℝ) :
    HasPPC x = (∀ s : ℝ, 0 < s → Tendsto (fun N ↦ pairCorrelation s x N) atTop (𝓝 (2 * s))) := by
  apply propext
  constructor
  · intro hx s hs
    exact (Real.hasPoissonianPairCorrelation_iff x).mp hx s hs.le
  · intro hx
    dsimp only [HasPPC]
    rw [Real.hasPoissonianPairCorrelation_iff_rat_pos]
    intro q hq
    exact hx (q : ℝ) (Rat.cast_pos.mpr hq)

/-- An integer sequence `a : ℕ → ℕ` has metric Poissonian pair correlation (MPPC) if for
Lebesgue-almost every $\alpha \in \mathbb{R}$, for every `s > 0`, the fractional-part sequence
$n \mapsto \{a_n \alpha\}$ satisfies $R_2(s, \{a_n \alpha\}, N) \to 2s$ as $N \to \infty$.
Reuses `Real.IsMetricPoissonian`. -/
abbrev HasMPPC (a : ℕ → ℕ) : Prop :=
  Real.IsMetricPoissonian (fun n ↦ (a n : ℝ))

/-- Definitional unfolding of `HasMPPC`. -/
theorem hasMPPC_def (a : ℕ → ℕ) :
    HasMPPC a =
      (∀ᵐ α : ℝ ∂volume, ∀ s : ℝ, 0 < s →
        Tendsto (fun N ↦ pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N) atTop
          (𝓝 (2 * s))) := by
  apply propext
  simp only [HasMPPC, Real.isMetricPoissonian_iff]
  refine ⟨fun h ↦ h.mono fun α hα ↦ ?_, fun h ↦ h.mono fun α hα ↦ ?_⟩
  · have h' : HasPPC (fun n ↦ Int.fract ((a n : ℝ) * α)) := by
      change Real.HasPoissonianPairCorrelation (fun n ↦ Int.fract ((a n : ℝ) * α))
      rw [Real.hasPoissonianPairCorrelation_fract_iff]
      simpa only [mul_comm] using hα
    rwa [hasPPC_def] at h'
  · have h' : HasPPC (fun n ↦ Int.fract ((a n : ℝ) * α)) := (hasPPC_def _).mpr hα
    change Real.HasPoissonianPairCorrelation (fun n ↦ Int.fract ((a n : ℝ) * α)) at h'
    rw [Real.hasPoissonianPairCorrelation_fract_iff] at h'
    simpa only [mul_comm] using h'

/-- The variance $\mathrm{Var}(R_2(s, \cdot, N)) = \int_0^1 (R_2(s, \alpha, N) - 2 s (N - 1)/N)^2
\, d\alpha$ of the pair correlation function on $[0, 1]$. -/
noncomputable def pairCorrelationVar (s : ℝ) (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∫ α in (0 : ℝ)..1,
    (pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
      2 * s * (((N : ℝ) - 1) / (N : ℝ))) ^ 2

/-- Definitional expansion of `pairCorrelationVar`. -/
theorem pairCorrelationVar_def (s : ℝ) (a : ℕ → ℕ) (N : ℕ) :
    pairCorrelationVar s a N =
      ∫ α in (0 : ℝ)..1,
        (pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
          2 * s * (((N : ℝ) - 1) / (N : ℝ))) ^ 2 := by
  rfl

/-- Nonnegativity of `pairCorrelationVar s a N`. -/
theorem pairCorrelationVar_nonneg (s : ℝ) (a : ℕ → ℕ) (N : ℕ) :
    0 ≤ pairCorrelationVar s a N := by
  rw [pairCorrelationVar_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-! ### 2. Prefix Sets, Representation Functions, and Additive Energy -/

/-- The prefix set $A_N = \{a_n : 1 \le n \le N\}$ of the first `N` positive-indexed terms of
`a : ℕ → ℕ`. -/
def prefixSet (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).image a

/-- Definitional expansion of `prefixSet`. -/
theorem prefixSet_def (a : ℕ → ℕ) (N : ℕ) : prefixSet a N = (Finset.Icc 1 N).image a := by rfl

/-- Membership characterization for `prefixSet a N`. -/
@[simp, grind =]
theorem mem_prefixSet {a : ℕ → ℕ} {N x : ℕ} :
    x ∈ prefixSet a N ↔ ∃ n ∈ Finset.Icc 1 N, a n = x :=
  Finset.mem_image

/-- When `a : ℕ → ℕ` is strictly monotone, `prefixSet a N` has cardinality `N`. -/
theorem card_prefixSet_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) :
    (prefixSet a N).card = N := by
  rw [prefixSet_def, Finset.card_image_of_injective _ ha.injective, Nat.card_Icc]
  omega

/-- When `a : ℕ → ℕ` is strictly monotone, every element of `prefixSet a N` is positive. -/
theorem pos_of_mem_prefixSet {a : ℕ → ℕ} (ha : StrictMono a) {N x : ℕ}
    (hx : x ∈ prefixSet a N) : 0 < x := by
  obtain ⟨n, hn, rfl⟩ := mem_prefixSet.mp hx
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact lt_of_le_of_lt (Nat.zero_le (a 0)) (ha (by omega))

/-- Difference representation function $r_A(v) = \#\{(a, b) \in A \times A : a - b = v\}$ for
$v \in \mathbb{Z}$. -/
def repFun (A : Finset ℕ) (v : ℤ) : ℕ :=
  ((A ×ˢ A).filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = v).card

/-- Definitional expansion of `repFun`. -/
theorem repFun_def (A : Finset ℕ) (v : ℤ) :
    repFun A v = ((A ×ˢ A).filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = v).card := by rfl

/-- Symmetry $r_A(-v) = r_A(v)$ of the difference representation function. -/
@[simp, grind =]
theorem repFun_neg (A : Finset ℕ) (v : ℤ) : repFun A (-v) = repFun A v := by
  rw [repFun_def, repFun_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
      by omega⟩, rfl⟩

/-- The representation function `repFun A 0` at `0` equals `A.card`. -/
@[simp]
theorem repFun_zero (A : Finset ℕ) : repFun A 0 = A.card := by
  rw [repFun_def]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p₁ h₁ p₂ h₂ h
    simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have h1 : p₁.1 = p₁.2 := by omega
    have h2 : p₂.1 = p₂.2 := by omega
    exact Prod.ext h (h1.symm.trans (h.trans h2))
  · intro a ha
    exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, sub_self _⟩, rfl⟩

/-- Finite support of `repFun A`: if `repFun A v ≠ 0`, then `|v| ≤ A.sup id`. -/
theorem abs_le_sup_of_repFun_ne_zero {A : Finset ℕ} {v : ℤ} (hv : repFun A v ≠ 0) :
    |v| ≤ ((A.sup id : ℕ) : ℤ) := by
  rw [repFun_def, Finset.card_ne_zero] at hv
  obtain ⟨p, hp⟩ := hv
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  have h1 : p.1 ≤ A.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hp.1.1
  have h2 : p.2 ≤ A.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hp.1.2
  rw [← hp.2, abs_le]
  omega

/-- Finite support of `repFun A` on `ℤ`: `(Function.support (repFun A)).Finite`. -/
theorem finite_support_repFun (A : Finset ℕ) : (Function.support (repFun A)).Finite := by
  refine (Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ)).finite_toSet.subset ?_
  intro v hv
  simp only [Function.mem_support, ne_eq] at hv
  have habs := abs_le_sup_of_repFun_ne_zero hv
  simp only [Finset.coe_Icc, Set.mem_Icc]
  exact abs_le.mp habs

/-- Total sum of `repFun A` over its supporting interval equals `A.card ^ 2`. -/
theorem sum_repFun_eq_card_sq (A : Finset ℕ) :
    ∑ v ∈ Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ),
      repFun A v = A.card ^ 2 := by
  have hpart :
      ∑ v ∈ Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ), repFun A v =
        (A ×ˢ A).card := by
    simp_rw [repFun_def]
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
      have h1 : p.1 ≤ A.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hp.1
      have h2 : p.2 ≤ A.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hp.2
      exact ⟨(p.1 : ℤ) - (p.2 : ℤ), ⟨by omega, by omega⟩, hp, rfl⟩
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hpu hpv
      simp only [Finset.mem_filter] at hpu hpv
      exact huv (hpu.2.symm.trans hpv.2)
  rw [hpart, Finset.card_product, sq]

/-- Total positive-difference sum $\sum_{v = 1}^{\max A} r_A(v) = |A|(|A| - 1)/2$. -/
theorem sum_pos_repFun_eq (A : Finset ℕ) :
    ∑ v ∈ Finset.Icc 1 (A.sup (id : ℕ → ℕ)), repFun A (v : ℤ) = A.card * (A.card - 1) / 2 := by
  have hsplit :
      ∑ v ∈ Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ), repFun A v =
        repFun A 0 + 2 * ∑ v ∈ Finset.Icc 1 (A.sup (id : ℕ → ℕ)), repFun A (v : ℤ) := by
    have hIcc :
        Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ) =
          insert 0 ((Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ (v : ℤ)) ∪
            (Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ -(v : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy z 0 with hz | rfl | hz
        · right; right
          refine ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left
          refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> omega
    have hdisj1 :
        Disjoint ((Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ (v : ℤ)))
          ((Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ -(v : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_image, Finset.mem_Icc] at hz1 hz2
      obtain ⟨v1, hv1, rfl⟩ := hz1
      obtain ⟨v2, hv2, h2⟩ := hz2
      omega
    have hnotmem :
        (0 : ℤ) ∉ (Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ (v : ℤ)) ∪
          (Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ -(v : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro v hv <;> omega
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_union hdisj1,
      Finset.sum_image (fun x _ y _ h ↦ by exact_mod_cast h),
      Finset.sum_image (fun x _ y _ h ↦ by omega)]
    simp only [repFun_neg]
    ring
  rw [sum_repFun_eq_card_sq, repFun_zero] at hsplit
  have hmul : 2 * ∑ v ∈ Finset.Icc 1 (A.sup (id : ℕ → ℕ)), repFun A (v : ℤ) =
      A.card * (A.card - 1) := by
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · rw [h0] at hsplit ⊢; simpa using hsplit.symm
    · have hsq : A.card ^ 2 - A.card = A.card * (A.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]
      omega
  omega

/-- The additive energy identity $E[A] = \sum_{v \in \mathbb{Z}} r_A(v)^2$. -/
theorem sum_repFun_sq_eq_addEnergy (A : Finset ℕ) :
    ∑ v ∈ Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ),
      repFun A v ^ 2 = E[A] := by
  have hcard :
      E[A] = ((A ×ˢ A ×ˢ A ×ˢ A).filter fun q ↦
        (q.1 : ℤ) - (q.2.1 : ℤ) = (q.2.2.1 : ℤ) - (q.2.2.2 : ℤ)).card := by
    rw [Finset.addEnergy]
    refine Finset.card_bij (fun q _ ↦ (q.1.1, q.1.2, q.2.2, q.2.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.1.1, hq.1.1.2, hq.1.2.2, hq.1.2.1⟩, by omega⟩
    · intro q₁ _ q₂ _ h
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨((q.1, q.2.1), (q.2.2.2, q.2.2.1)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq.1.1, hq.1.2.1⟩,
          Finset.mem_product.mpr ⟨hq.1.2.2.2, hq.1.2.2.1⟩⟩, by dsimp; omega⟩, rfl⟩
  rw [hcard]
  have hsum :
      ∑ v ∈ Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ), repFun A v ^ 2 =
        ∑ v ∈ Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ),
          ((A ×ˢ A ×ˢ A ×ˢ A).filter fun q ↦
            (q.1 : ℤ) - (q.2.1 : ℤ) = v ∧ (q.2.2.1 : ℤ) - (q.2.2.2 : ℤ) = v).card := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [repFun_def, sq, ← Finset.card_product]
    refine Finset.card_bij (fun p _ ↦ (p.1.1, p.1.2, p.2.1, p.2.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter] at hp ⊢
      exact ⟨⟨hp.1.1.1, hp.1.1.2, hp.2.1.1, hp.2.1.2⟩, hp.1.2, hp.2.2⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases p₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨((q.1, q.2.1), (q.2.2.1, q.2.2.2)),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.1, hq.1.2.1⟩,
          hq.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2.2.1, hq.1.2.2.2⟩,
          hq.2.2⟩⟩, rfl⟩
  rw [hsum, ← Finset.card_biUnion]
  · congr 1
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨_, _, ⟨hq, h1, h2⟩⟩ ↦ ⟨hq, h1.trans h2.symm⟩, fun ⟨hq, heq⟩ ↦ ?_⟩
    have h1 : q.1 ≤ A.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hq.1
    have h2 : q.2.1 ≤ A.sup (id : ℕ → ℕ) := Finset.le_sup (f := id) hq.2.1
    exact ⟨(q.1 : ℤ) - (q.2.1 : ℤ), ⟨by omega, by omega⟩, hq, rfl, heq.symm⟩
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hqu hqv
    simp only [Finset.mem_filter] at hqu hqv
    exact huv (hqu.2.1.symm.trans hqv.2.1)

/-- Elementary lower bound $|A|^2 \le E[A]$. -/
theorem card_sq_le_addEnergy (A : Finset ℕ) : A.card ^ 2 ≤ E[A] :=
  Finset.le_addEnergy_self

/-- Elementary upper bound $E[A] \le |A|^3$. -/
theorem addEnergy_le_card_cube (A : Finset ℕ) : E[A] ≤ A.card ^ 3 := by
  rw [Finset.addEnergy]
  have hcard :
      (((A ×ˢ A) ×ˢ A ×ˢ A).filter fun x ↦ x.1.1 + x.2.1 = x.1.2 + x.2.2).card ≤
        (A ×ˢ A ×ˢ A).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ (x.1.1, x.1.2, x.2.1)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2.1⟩
    · intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
      have h1 : x.1.1 = y.1.1 := congrArg (fun p ↦ p.1) heq
      have h2 : x.1.2 = y.1.2 := congrArg (fun p ↦ p.2.1) heq
      have h3 : x.2.1 = y.2.1 := congrArg (fun p ↦ p.2.2) heq
      have h4 : x.2.2 = y.2.2 := by linarith [hx.2, hy.2]
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  simpa only [Finset.card_product, pow_three, mul_assoc] using hcard

/-! ### 3. GCD Sums, Weight Norms, and the Constant $\beta$ -/

/-- Complex GCD sum
$S_f(\sigma) = \sum_{a, b \ge 1} f(a) \overline{f(b)} \frac{\gcd(a, b)^{2\sigma}}{(ab)^\sigma}$. -/
noncomputable def gcdSum (f : ℕ → ℂ) (σ : ℝ) : ℂ :=
  ∑' a : ℕ, ∑' b : ℕ,
    if a = 0 ∨ b = 0 then 0
    else f a * star (f b) *
      (((Nat.gcd a b : ℂ) ^ (2 * σ : ℂ)) / (((a * b : ℕ) : ℂ) ^ (σ : ℂ)))

/-- Definitional expansion of `gcdSum`. -/
theorem gcdSum_def (f : ℕ → ℂ) (σ : ℝ) :
    gcdSum f σ =
      ∑' a : ℕ, ∑' b : ℕ,
        if a = 0 ∨ b = 0 then 0
        else f a * star (f b) *
          (((Nat.gcd a b : ℂ) ^ (2 * σ : ℂ)) / (((a * b : ℕ) : ℂ) ^ (σ : ℂ))) := by
  rfl

/-- Real GCD sum
$S_f(\sigma) = \sum_{a, b \ge 1} f(a) f(b) \frac{\gcd(a, b)^{2\sigma}}{(ab)^\sigma}$ for
real-valued weights `f : ℕ → ℝ`. -/
noncomputable def gcdSumReal (f : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ∑' a : ℕ, ∑' b : ℕ,
    if a = 0 ∨ b = 0 then 0
    else f a * f b *
      (((Nat.gcd a b : ℝ) ^ (2 * σ)) / (((a * b : ℕ) : ℝ) ^ σ))

/-- Definitional expansion of `gcdSumReal`. -/
theorem gcdSumReal_def (f : ℕ → ℝ) (σ : ℝ) :
    gcdSumReal f σ =
      ∑' a : ℕ, ∑' b : ℕ,
        if a = 0 ∨ b = 0 then 0
        else f a * f b *
          (((Nat.gcd a b : ℝ) ^ (2 * σ)) / (((a * b : ℕ) : ℝ) ^ σ)) := by
  rfl

/-- Compatibility between `gcdSumReal` and the real part of `gcdSum` for real weights. -/
theorem gcdSum_ofReal (f : ℕ → ℝ) (σ : ℝ) (hf : (Function.support f).Finite) :
    gcdSum (fun n ↦ (f n : ℂ)) σ = (gcdSumReal f σ : ℂ) := by
  obtain ⟨S, hS⟩ := hf.exists_finset_coe
  have hS' : ∀ n, f n ≠ 0 → n ∈ S := fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn
  have houter1 :
      gcdSum (fun n ↦ (f n : ℂ)) σ =
        ∑ a ∈ S, ∑ b ∈ S,
          if a = 0 ∨ b = 0 then 0
          else (f a : ℂ) * star (f b : ℂ) *
            (((Nat.gcd a b : ℂ) ^ (2 * σ : ℂ)) / (((a * b : ℕ) : ℂ) ^ (σ : ℂ))) := by
    rw [gcdSum_def, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun a _ ↦ tsum_eq_sum (s := S) fun b hb ↦ ?_
      have hfb : f b = 0 := by_contra fun hn ↦ hb (hS' b hn)
      simp [hfb]
    · intro a ha
      have hfa : f a = 0 := by_contra fun hn ↦ ha (hS' a hn)
      simp [hfa]
  have houter2 :
      gcdSumReal f σ =
        ∑ a ∈ S, ∑ b ∈ S,
          if a = 0 ∨ b = 0 then 0
          else f a * f b *
            (((Nat.gcd a b : ℝ) ^ (2 * σ)) / (((a * b : ℕ) : ℝ) ^ σ)) := by
    rw [gcdSumReal_def, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun a _ ↦ tsum_eq_sum (s := S) fun b hb ↦ ?_
      have hfb : f b = 0 := by_contra fun hn ↦ hb (hS' b hn)
      simp [hfb]
    · intro a ha
      have hfa : f a = 0 := by_contra fun hn ↦ ha (hS' a hn)
      simp [hfa]
  rw [houter1, houter2]
  push_cast
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with h
  · rfl
  · push Not at h
    have hg : (Nat.gcd a b : ℝ) ≥ 0 := Nat.cast_nonneg _
    have hab : ((a * b : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    rw [Complex.star_def, Complex.conj_ofReal,
      show (2 * σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_natCast (Nat.gcd a b),
      ← Complex.ofReal_cpow hg,
      show (((a : ℂ) * (b : ℂ)) ^ (σ : ℂ)) = (((((a * b : ℕ) : ℝ) : ℂ)) ^ (σ : ℂ)) by
        push_cast; rfl,
      ← Complex.ofReal_cpow hab]
    push_cast
    rfl

/-- Finite-sum formula for `gcdSumReal` when `Function.support f ⊆ S`. -/
theorem gcdSumReal_eq_sum {f : ℕ → ℝ} {S : Finset ℕ}
    (hS : ∀ n, f n ≠ 0 → n ∈ S) (σ : ℝ) :
    gcdSumReal f σ =
      ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0,
        f a * f b * (((Nat.gcd a b : ℝ) ^ (2 * σ)) / (((a * b : ℕ) : ℝ) ^ σ)) := by
  rw [gcdSumReal_def, tsum_eq_sum (s := S.erase 0)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [tsum_eq_sum (s := S.erase 0)]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      simp [ha0, hb0]
    · intro b hb
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hfb : f b = 0 := by_contra fun hn ↦ hb (Finset.mem_erase.mpr ⟨hb0, hS b hn⟩)
        simp [hfb]
  · intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hfa : f a = 0 := by_contra fun hn ↦ ha (Finset.mem_erase.mpr ⟨ha0, hS a hn⟩)
      simp [hfa]

/-- At $\sigma = 1/2$, `gcdSumReal f (1/2)` matches the classical form
$\sum_{a, b \ge 1} f(a) f(b) \frac{\gcd(a, b)}{\sqrt{ab}}$. -/
theorem gcdSumReal_half_eq_sum {f : ℕ → ℝ} {S : Finset ℕ}
    (hS : ∀ n, f n ≠ 0 → n ∈ S) :
    gcdSumReal f (1 / 2) =
      ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0,
        f a * f b * ((Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  rw [gcdSumReal_eq_sum hS]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h2 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [h2, Real.rpow_one, Real.sqrt_eq_rpow]

/-- The $\ell^1$ norm $\|f\|_1 = \sum_{n \ge 0} |f(n)|$ of a sequence `f : ℕ → ℝ`. -/
noncomputable def l1Norm (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, |f n|

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def (f : ℕ → ℝ) : l1Norm f = ∑' n : ℕ, |f n| := by rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (f : ℕ → ℝ) : 0 ≤ l1Norm f := tsum_nonneg fun _ ↦ abs_nonneg _

/-- Finite-sum evaluation of `l1Norm` when `Function.support f ⊆ S`. -/
theorem l1Norm_eq_sum {f : ℕ → ℝ} {S : Finset ℕ} (hS : ∀ n, f n ≠ 0 → n ∈ S)
    (hnn : ∀ n, 0 ≤ f n) :
    l1Norm f = ∑ n ∈ S, f n := by
  rw [l1Norm_def, tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun n _ ↦ abs_of_nonneg (hnn n)
  · intro n hn
    have hfn : f n = 0 := by_contra fun hne ↦ hn (hS n hne)
    simp [hfn]

/-- The squared $\ell^2$ norm $\|f\|_2^2 = \sum_{n \ge 0} f(n)^2$ of a sequence `f : ℕ → ℝ`. -/
noncomputable def l2NormSq (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, f n ^ 2

/-- Definitional expansion of `l2NormSq`. -/
theorem l2NormSq_def (f : ℕ → ℝ) : l2NormSq f = ∑' n : ℕ, f n ^ 2 := by rfl

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg (f : ℕ → ℝ) : 0 ≤ l2NormSq f := tsum_nonneg fun _ ↦ sq_nonneg _

/-- Finite-sum evaluation of `l2NormSq` when `Function.support f ⊆ S`. -/
theorem l2NormSq_eq_sum {f : ℕ → ℝ} {S : Finset ℕ} (hS : ∀ n, f n ≠ 0 → n ∈ S) :
    l2NormSq f = ∑ n ∈ S, f n ^ 2 := by
  rw [l2NormSq_def, tsum_eq_sum (s := S)]
  intro n hn
  have hfn : f n = 0 := by_contra fun hne ↦ hn (hS n hne)
  simp [hfn]

/-- Multiplicative fourth-moment sum $\sum_{ab = cd,\, a,b,c,d \ge 1} f(a) f(b) f(c) f(d)$
for a finitely supported real sequence `f : ℕ → ℝ`. -/
noncomputable def multEnergySum (f : ℕ → ℝ) : ℝ :=
  ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ, ∑' d : ℕ,
    if a * b = c * d ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d then f a * f b * f c * f d else 0

/-- Definitional expansion of `multEnergySum`. -/
theorem multEnergySum_def (f : ℕ → ℝ) :
    multEnergySum f =
      ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ, ∑' d : ℕ,
        if a * b = c * d ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d then f a * f b * f c * f d else 0 := by
  rfl

/-- Finite-sum formula for `multEnergySum` when `Function.support f ⊆ S`. -/
theorem multEnergySum_eq_sum {f : ℕ → ℝ} {S : Finset ℕ}
    (hS : ∀ n, f n ≠ 0 → n ∈ S) :
    multEnergySum f =
      ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, ∑ c ∈ S.erase 0, ∑ d ∈ S.erase 0,
        if a * b = c * d then f a * f b * f c * f d else 0 := by
  have hz : ∀ n ∉ S.erase 0, n ≠ 0 → f n = 0 := fun n hn hn0 ↦
    by_contra fun hne ↦ hn (Finset.mem_erase.mpr ⟨hn0, hS n hne⟩)
  rw [multEnergySum_def, tsum_eq_sum (s := S.erase 0)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    rw [tsum_eq_sum (s := S.erase 0)]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb0 : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
      rw [tsum_eq_sum (s := S.erase 0)]
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc0 : 0 < c := Nat.pos_of_ne_zero (Finset.mem_erase.mp hc).1
        rw [tsum_eq_sum (s := S.erase 0)]
        · refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd0 : 0 < d := Nat.pos_of_ne_zero (Finset.mem_erase.mp hd).1
          simp [ha0, hb0, hc0, hd0]
        · intro d hd
          by_cases hd0 : d = 0
          · simp [hd0]
          · simp [hz d hd hd0]
      · intro c hc
        by_cases hc0 : c = 0
        · simp [hc0]
        · simp [hz c hc hc0]
    · intro b hb
      by_cases hb0 : b = 0
      · simp [hb0]
      · simp [hz b hb hb0]
  · intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · simp [hz a ha ha0]

/-- The constant $\beta = -2\sqrt{3} - 6 \log(1 - 1/\sqrt{3}) \approx 1.7032$ from the
exponential-cosine moment estimate. -/
noncomputable def betaConst : ℝ :=
  -2 * Real.sqrt 3 - 6 * Real.log (1 - 1 / Real.sqrt 3)

/-- Definitional expansion of `betaConst`. -/
theorem betaConst_def :
    betaConst = -2 * Real.sqrt 3 - 6 * Real.log (1 - 1 / Real.sqrt 3) := by
  rfl

/-- Concrete two-sided numerical enclosure `1.703 < betaConst < 1.7035`. -/
theorem betaConst_bounds : 1.703 < betaConst ∧ betaConst < 1.7035 := by
  have hsq3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq3_pos : 0 < Real.sqrt 3 := by linarith
  have harg_lo : (0.422646 : ℝ) < 1 - 1 / Real.sqrt 3 := by
    have : 1 / Real.sqrt 3 < 1 / (1.73205 : ℝ) :=
      one_div_lt_one_div_of_lt (by norm_num) hsq3_lo
    linarith
  have harg_hi : 1 - 1 / Real.sqrt 3 < (0.422653 : ℝ) := by
    have : 1 / (1.73206 : ℝ) < 1 / Real.sqrt 3 :=
      one_div_lt_one_div_of_lt hsq3_pos hsq3_hi
    linarith
  have harg_pos : 0 < 1 - 1 / Real.sqrt 3 := by linarith
  have hexp_lo : Real.exp (-0.86123 : ℝ) < 0.422646 := by
    have h1 := Real.exp_bound (x := (-0.86123 : ℝ)) (by norm_num) (n := 10) (by decide)
    rw [abs_le] at h1
    have hsum : (∑ m ∈ Finset.range 10, (-0.86123 : ℝ) ^ m / m.factorial) +
        |(-0.86123 : ℝ)| ^ 10 * (11 / ((10 : ℕ).factorial * 10)) < 0.422646 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [h1.2]
  have hexp_hi : (0.422653 : ℝ) < Real.exp (-0.86119 : ℝ) := by
    have h1 := Real.exp_bound (x := (-0.86119 : ℝ)) (by norm_num) (n := 10) (by decide)
    rw [abs_le] at h1
    have hsum : (0.422653 : ℝ) <
        (∑ m ∈ Finset.range 10, (-0.86119 : ℝ) ^ m / m.factorial) -
          |(-0.86119 : ℝ)| ^ 10 * (11 / ((10 : ℕ).factorial * 10)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [h1.1]
  have hlog_lo : (-0.86123 : ℝ) < Real.log (1 - 1 / Real.sqrt 3) := by
    rw [Real.lt_log_iff_exp_lt harg_pos]
    linarith
  have hlog_hi : Real.log (1 - 1 / Real.sqrt 3) < (-0.86119 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp harg_pos]
    linarith
  rw [betaConst_def]
  constructor <;> linarith

/-- Coarse numerical bounds `1.7 < betaConst ∧ betaConst < 1.71`. -/
theorem one_point_seven_lt_betaConst : 1.7 < betaConst ∧ betaConst < 1.71 :=
  ⟨by linarith [betaConst_bounds.1], by linarith [betaConst_bounds.2]⟩

end Papers.arxiv_2506_15274
