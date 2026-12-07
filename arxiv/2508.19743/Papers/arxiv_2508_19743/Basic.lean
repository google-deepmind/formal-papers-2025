module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Contraction
public import PaperLib.Algebra.ContinuedFractions.DiophantineOptimality
public import PaperLib.Algebra.GeneralisedGaussKuzmin.Entropy
public import PaperLib.Algebra.GeneralisedGaussKuzmin.NakadaErgodicity
public import PaperLib.Dynamics.Flow.SuspensionMeasure.InducedEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.FiniteFactorEntropy

/-!
# Foundations of Superoptimal Continued Fractions and Induced Nakada Systems

Formalizes the core definitions and structural results of Sections 1, 2.1, 2.2, and 2.3 of
S. Sanderson, *Superoptimal continued fractions* (`arXiv:2508.19743v2`):

1. **Superoptimal continued fractions (`\S 1`)**: the unique regular continued-fraction denominator
   index `rcfDenIndex x Q` satisfying `q_n ≤ Q < q_{n+1}` for irrational `x` and `Q ≥ 1`,
   generalized continued-fraction expansions `IsGcfExpansion`, and `(\varepsilon, C)`-superoptimal
   continued fractions `IsSuperoptimal` using `EReal`-valued `Filter.liminf` so divergence
   `n(k) / k → +∞` maps cleanly to `⊤`.
2. **Induced transformations of Nakada's natural extension (`\S 2.2`)**: the hitting time
   `hittingTime`, induced map `inducedNakadaMap`, conditional probability measure
   `inducedNakadaMeasure`, induced orbits `inducedOrbit`, cumulative hitting-time sums `hitTimeSum`,
   the infinite-entry predicate `EntersInfinitelyOften` with its visit-enumeration API,
   ergodicity `ergodic_inducedNakadaMap` of `(\Delta, \bar\nu_\Delta, \G_\Delta)`, and Abramov's
   metric entropy formula `kolmogorovSinaiEntropy_inducedNakadaMap`.
3. **Matrix representation of `\G^n` (`\S 2.3`)**: the sharp guarded Möbius identity
   `iterate_nakadaMap_eq_mobius` (`\eqref{G^n_in_M}`) and explicit coordinatewise fraction formulas
   for `(\G^n(z)).1`, `(\G^n(z)).2`, and `(\G^n(x, 0)).2`.
4. **Inducing contractions of RCFs (`\S 2.3`)**: induced index sequence `inducedIndex`
   (`n_k = j_{k+1} - 1`), induced contraction `inducedContraction`, induced block matrices
   `inducedMatrix` and entries `inducedR`, `inducedP`, `inducedS`, `inducedQ`, Möbius formula
   `inducedNakadaMap_eq_mobius` (`\eqref{G_Delta}`), Seidel convergent and GCF-expansion theorems,
   and `induced_determines_cf_alg` (`Proposition \ref{prop: induced_determines_cf_alg}`).
5. **Domain-authentic witnesses**: exact `rcfDenIndex` values and an end-to-end non-vacuity and
   separation witness on `(√5 - 1) / 2` over `[0, 1) × [0, (√5 - 1) / 2)`.

## Main declarations

- **Superoptimal continued fractions**: `rcfDenIndex`,
  `cfDenSeq_rcfDenIndex_le`, `lt_cfDenSeq_rcfDenIndex_succ`,
  `rcfDenIndex_eq_iff`, `rcfDenIndex_cfDenSeq_eq`,
  `rcfDenIndex_mono`, `IsGcfExpansion`,
  `IsSuperoptimal`, `isSuperoptimal_of_tendsto`,
  `isSuperoptimal_of_tendsto_atTop`.
- **Induced Nakada system**: `hittingTime`, `inducedNakadaMap`,
  `inducedNakadaMeasure`, `inducedOrbit`,
  `hitTimeSum`, `EntersInfinitelyOften`,
  `hitTimeSum_ne_top_of_entersInfinitelyOften`,
  `inducedOrbit_eq_iterate_nakadaMap_hitTimeSum`,
  `strictMono_hitTimeSum_toNat`, `one_le_hitTimeSum_toNat_succ`,
  `inducedOrbit_succ_mem`, `hitTimeSum_toNat_sub_eq_hittingTime`,
  `measurePreserving_inducedNakadaMap`, `ergodic_inducedNakadaMap`,
  `kolmogorovSinaiEntropy_inducedNakadaMap`,
  `kolmogorovSinaiEntropy_inducedNakadaMap_toReal`.
- **Matrix bridges & induced contractions**: `iterate_nakadaMap_eq_mobius`,
  `iterate_nakadaMap_fst_eq_div`, `iterate_nakadaMap_snd_eq_div`,
  `iterate_nakadaMap_zero_snd_eq_div`, `inducedIndex`,
  `inducedContraction`, `inducedMatrix`, `inducedR`,
  `inducedP`, `inducedS`, `inducedQ`,
  `inducedAlpha`, `inducedBeta`,
  `inducedNakadaMap_eq_mobius`, `strictMono_inducedIndex`,
  `inducedContraction_convs`, `inducedContraction_convs_den`,
  `isGcfExpansion_inducedContraction`, `induced_determines_cf_alg`.
- **Witnesses**: `goldenRatio_rcfDenIndex_witness`,
  `goldenRatio_even_induced_witness`, `not_isGcfExpansion_zero_den_witness`.

## Source correspondence

From `superoptimal_continued_fractions.tex`:

- `\label{Introduction}` (`\label{gcf}`, `\label{defn: socf}`): `rcfDenIndex`,
  `IsGcfExpansion`, `IsSuperoptimal`.
- `\label{Induced transformations and equidistribution}` (`\label{remark: entropy}`):
  `hittingTime`, `inducedNakadaMap`, `inducedNakadaMeasure`, `inducedOrbit`, `hitTimeSum`,
  `ergodic_inducedNakadaMap`, `kolmogorovSinaiEntropy_inducedNakadaMap`,
  `kolmogorovSinaiEntropy_inducedNakadaMap_toReal`.
- `\label{Inducing contractions of rcfs}` (`\label{G^n_in_M}`, `\label{G_Delta}`,
  `\label{alpha_Delta,beta_Delta}`, `\label{prop: induced_determines_cf_alg}`):
  `iterate_nakadaMap_eq_mobius`, `inducedIndex`,
  `inducedContraction`, `inducedMatrix`,
  `inducedNakadaMap_eq_mobius`, `inducedAlpha`,
  `inducedBeta`, `induced_determines_cf_alg`.
-/

@[expose] public section

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal Matrix ProbabilityTheory

namespace Papers.arxiv_2508_19743

/-! ### 1. Denominator Index and Superoptimal Continued Fractions -/

section SuperoptimalDefs

/-- The unique index `n : ℕ` satisfying `q_n ≤ Q < q_{n + 1}` for the RCF denominator sequence
`q_m = cfDenSeq (cfDigit (Int.fract x)) m` of an irrational `x` and `Q ≥ 1` (totalized to `0` when
no `n` satisfies `Q < q_{n + 1}`). -/
noncomputable def rcfDenIndex (x : ℝ) (Q : ℕ) : ℕ :=
  @dite ℕ (∃ n : ℕ, Q < cfDenSeq (cfDigit (Int.fract x)) (n + 1)) (Classical.dec _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

theorem rcfDenIndex_def (x : ℝ) (Q : ℕ) :
    rcfDenIndex x Q =
      @dite ℕ (∃ n : ℕ, Q < cfDenSeq (cfDigit (Int.fract x)) (n + 1)) (Classical.dec _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := rfl

private lemma exists_lt_cfDenSeq_succ {x : ℝ} (hx : Irrational x) (Q : ℕ) :
    ∃ n : ℕ, Q < cfDenSeq (cfDigit (Int.fract x)) (n + 1) := by
  refine ⟨Q, ?_⟩
  have hle : Q + 1 ≤ cfDenSeq (cfDigit (Int.fract x)) (Q + 1) :=
    le_cfDenSeq fun j hj _ ↦ one_le_cfDigit_fract hx hj
  omega

private lemma rcfDenIndex_eq_find {x : ℝ} (hx : Irrational x) (Q : ℕ) :
    rcfDenIndex x Q = @Nat.find _ (Classical.decPred _) (exists_lt_cfDenSeq_succ hx Q) := by
  rw [rcfDenIndex_def, dite_eq_left (exists_lt_cfDenSeq_succ hx Q)]

/-- Strict upper bracket `Q < cfDenSeq (cfDigit (Int.fract x)) (rcfDenIndex x Q + 1)` for every
irrational `x` and `Q : ℕ`. -/
theorem lt_cfDenSeq_rcfDenIndex_succ {x : ℝ} (hx : Irrational x) (Q : ℕ) :
    Q < cfDenSeq (cfDigit (Int.fract x)) (rcfDenIndex x Q + 1) := by
  rw [rcfDenIndex_eq_find hx Q]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_lt_cfDenSeq_succ hx Q)

/-- Lower bracket `cfDenSeq (cfDigit (Int.fract x)) (rcfDenIndex x Q) ≤ Q` for every irrational
`x` and positive integer `Q ≥ 1`. -/
theorem cfDenSeq_rcfDenIndex_le {x : ℝ} (hx : Irrational x) {Q : ℕ} (hQ : 1 ≤ Q) :
    cfDenSeq (cfDigit (Int.fract x)) (rcfDenIndex x Q) ≤ Q := by
  rw [rcfDenIndex_eq_find hx Q]
  cases hn : @Nat.find _ (Classical.decPred _) (exists_lt_cfDenSeq_succ hx Q) with
  | zero => simpa using hQ
  | succ m =>
    have hmin := @Nat.find_min _ (Classical.decPred _) (exists_lt_cfDenSeq_succ hx Q) m (by omega)
    exact Nat.le_of_not_lt hmin

/-- Uniqueness characterization of `rcfDenIndex x Q` for irrational `x` and `1 ≤ Q`:
`rcfDenIndex x Q = n` if and only if `q_n ≤ Q < q_{n + 1}`. -/
theorem rcfDenIndex_eq_iff {x : ℝ} (hx : Irrational x) {Q : ℕ} (hQ : 1 ≤ Q) {n : ℕ} :
    rcfDenIndex x Q = n ↔
      cfDenSeq (cfDigit (Int.fract x)) n ≤ Q ∧ Q < cfDenSeq (cfDigit (Int.fract x)) (n + 1) := by
  constructor
  · rintro rfl
    exact ⟨cfDenSeq_rcfDenIndex_le hx hQ, lt_cfDenSeq_rcfDenIndex_succ hx Q⟩
  · rintro ⟨hle, hlt⟩
    set m := rcfDenIndex x Q
    have hm_le : cfDenSeq (cfDigit (Int.fract x)) m ≤ Q := cfDenSeq_rcfDenIndex_le hx hQ
    have hm_lt : Q < cfDenSeq (cfDigit (Int.fract x)) (m + 1) := lt_cfDenSeq_rcfDenIndex_succ hx Q
    have hmono : ∀ {i j : ℕ}, i ≤ j →
        cfDenSeq (cfDigit (Int.fract x)) i ≤ cfDenSeq (cfDigit (Int.fract x)) j := fun hij ↦
      cfDenSeq_mono (fun r hr _ ↦ one_le_cfDigit_fract hx hr) hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · have h1 := hmono (show m + 1 ≤ n by omega); omega
    · have h1 := hmono (show n + 1 ≤ m by omega); omega

/-- Exact recovery `rcfDenIndex x (cfDenSeq (cfDigit (Int.fract x)) m) = m` for irrational `x`
and `1 ≤ m`. -/
theorem rcfDenIndex_cfDenSeq_eq {x : ℝ} (hx : Irrational x) {m : ℕ} (hm : 1 ≤ m) :
    rcfDenIndex x (cfDenSeq (cfDigit (Int.fract x)) m) = m := by
  have hpos : 1 ≤ cfDenSeq (cfDigit (Int.fract x)) m :=
    one_le_cfDenSeq fun j hj _ ↦ one_le_cfDigit_fract hx hj
  refine (rcfDenIndex_eq_iff hx hpos).mpr ⟨le_rfl, ?_⟩
  exact cfDenSeq_strictMono_of_pos (fun j hj _ ↦ one_le_cfDigit_fract hx hj) hm (Nat.lt_succ_self m)

/-- Monotonicity of `rcfDenIndex x` in the denominator bound `Q` for irrational `x`. -/
theorem rcfDenIndex_mono {x : ℝ} (hx : Irrational x) : Monotone (rcfDenIndex x) := by
  intro Q₁ Q₂ hQ
  rw [rcfDenIndex_eq_find hx Q₁, rcfDenIndex_eq_find hx Q₂]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_lt_cfDenSeq_succ hx Q₁) _
    (lt_of_le_of_lt hQ (@Nat.find_spec _ (Classical.decPred _) (exists_lt_cfDenSeq_succ hx Q₂)))

/-- For an irrational real number `x`, the reduced denominator `(x.convergent n).den` equals
`cfDenSeq (cfDigit (Int.fract x)) n`. -/
theorem den_convergent_eq_cfDenSeq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (x.convergent n).den = cfDenSeq (cfDigit (Int.fract x)) n := by
  apply Nat.cast_injective (R := ℝ)
  rw [Real.den_convergent, of_dens_eq_cfDenSeq hx n]

/-- For an irrational real number `x` and `1 ≤ m`, `rcfDenIndex x (x.convergent m).den = m`. -/
theorem rcfDenIndex_convergent_den {x : ℝ} (hx : Irrational x) {m : ℕ} (hm : 1 ≤ m) :
    rcfDenIndex x (x.convergent m).den = m := by
  rw [den_convergent_eq_cfDenSeq hx m, rcfDenIndex_cfDenSeq_eq hx hm]

/-- A generalized continued fraction `g : GenContFract ℚ` is a *GCF-expansion* of `x : ℝ` when it
has infinitely many nonzero rational partial numerators, all denominators `g.dens k` are nonzero
(so no convergent evaluates `1 / 0 = ∞`), recursive and direct evaluations agree (`convs = convs'`),
and its convergents converge to `x`. -/
def IsGcfExpansion (x : ℝ) (g : GenContFract ℚ) : Prop :=
  (∀ k : ℕ, ∃ p, g.s.get? k = some p ∧ p.a ≠ 0) ∧
    (∀ k : ℕ, g.dens k ≠ 0) ∧
    (∀ k : ℕ, g.convs k = g.convs' k) ∧
    Tendsto (fun k : ℕ ↦ (g.convs k : ℝ)) atTop (𝓝 x)

theorem isGcfExpansion_def (x : ℝ) (g : GenContFract ℚ) :
    IsGcfExpansion x g ↔
      (∀ k : ℕ, ∃ p, g.s.get? k = some p ∧ p.a ≠ 0) ∧
        (∀ k : ℕ, g.dens k ≠ 0) ∧
        (∀ k : ℕ, g.convs k = g.convs' k) ∧
        Tendsto (fun k : ℕ ↦ (g.convs k : ℝ)) atTop (𝓝 x) := Iff.rfl

@[simp, grind =]
theorem isGcfExpansion_iff {x : ℝ} {g : GenContFract ℚ} :
    IsGcfExpansion x g ↔
      (∀ k : ℕ, ∃ p, g.s.get? k = some p ∧ p.a ≠ 0) ∧
        (∀ k : ℕ, g.dens k ≠ 0) ∧
        (∀ k : ℕ, g.convs k = g.convs' k) ∧
        Tendsto (fun k : ℕ ↦ (g.convs k : ℝ)) atTop (𝓝 x) := Iff.rfl

/-- A generalized continued fraction `g : GenContFract ℚ` is *`(ε, C)`-superoptimal* for `x : ℝ`
if `g` is a GCF-expansion of `x`, every convergent satisfies `Real.approxCoeff x (g.convs k) ≤ ε`,
and the `EReal`-valued lower limit of `rcfDenIndex x (g.convs k).den / k` is at least `C`. -/
def IsSuperoptimal (ε C : ℝ) (x : ℝ) (g : GenContFract ℚ) : Prop :=
  IsGcfExpansion x g ∧
    (∀ k : ℕ, Real.approxCoeff x (g.convs k) ≤ ε) ∧
    ((C : ℝ) : EReal) ≤
      Filter.liminf
        (fun k : ℕ ↦ (((rcfDenIndex x (g.convs k).den : ℝ) / (k : ℝ) : ℝ) : EReal)) atTop

theorem isSuperoptimal_def (ε C : ℝ) (x : ℝ) (g : GenContFract ℚ) :
    IsSuperoptimal ε C x g ↔
      IsGcfExpansion x g ∧
        (∀ k : ℕ, Real.approxCoeff x (g.convs k) ≤ ε) ∧
        ((C : ℝ) : EReal) ≤
          Filter.liminf
            (fun k : ℕ ↦ (((rcfDenIndex x (g.convs k).den : ℝ) / (k : ℝ) : ℝ) : EReal)) atTop :=
  Iff.rfl

@[simp, grind =]
theorem isSuperoptimal_iff {ε C : ℝ} {x : ℝ} {g : GenContFract ℚ} :
    IsSuperoptimal ε C x g ↔
      IsGcfExpansion x g ∧
        (∀ k : ℕ, Real.approxCoeff x (g.convs k) ≤ ε) ∧
        ((C : ℝ) : EReal) ≤
          Filter.liminf
            (fun k : ℕ ↦ (((rcfDenIndex x (g.convs k).den : ℝ) / (k : ℝ) : ℝ) : EReal)) atTop :=
  Iff.rfl

/-- Monotonicity of `IsSuperoptimal`: relaxing `ε ≤ ε'` and `C' ≤ C` preserves superoptimality. -/
theorem IsSuperoptimal.mono {ε ε' C C' x : ℝ} {g : GenContFract ℚ}
    (h : IsSuperoptimal ε C x g) (hε : ε ≤ ε') (hC : C' ≤ C) :
    IsSuperoptimal ε' C' x g :=
  ⟨h.1, fun k ↦ (h.2.1 k).trans hε, (EReal.coe_le_coe_iff.mpr hC).trans h.2.2⟩

/-- Sufficient convergence criterion for `IsSuperoptimal`: if `rcfDenIndex x (g.convs k).den / k`
converges to a finite real limit `L ≥ C`, then the `EReal` `liminf` bound holds. -/
theorem isSuperoptimal_of_tendsto {ε C L x : ℝ} {g : GenContFract ℚ}
    (hg : IsGcfExpansion x g) (happrox : ∀ k : ℕ, Real.approxCoeff x (g.convs k) ≤ ε)
    (hlim : Tendsto (fun k : ℕ ↦ (rcfDenIndex x (g.convs k).den : ℝ) / (k : ℝ)) atTop (𝓝 L))
    (hC : C ≤ L) : IsSuperoptimal ε C x g := by
  refine ⟨hg, happrox, ?_⟩
  rw [(EReal.tendsto_coe.mpr hlim).liminf_eq]
  exact EReal.coe_le_coe_iff.mpr hC

/-- Divergence-to-`+∞` criterion for `IsSuperoptimal`: if `rcfDenIndex x (g.convs k).den / k → +∞`,
then `g` satisfies the `liminf` bound for every `C : ℝ`. -/
theorem isSuperoptimal_of_tendsto_atTop {ε C x : ℝ} {g : GenContFract ℚ}
    (hg : IsGcfExpansion x g) (happrox : ∀ k : ℕ, Real.approxCoeff x (g.convs k) ≤ ε)
    (hlim : Tendsto (fun k : ℕ ↦ (rcfDenIndex x (g.convs k).den : ℝ) / (k : ℝ)) atTop atTop) :
    IsSuperoptimal ε C x g := by
  refine ⟨hg, happrox, ?_⟩
  rw [(EReal.tendsto_coe_nhds_top_iff.mpr hlim).liminf_eq]
  exact le_top

end SuperoptimalDefs

/-! ### 2. Induced Transformations of Nakada's Natural Extension -/

section InducedNakadaSystem

/-- First hitting time `j_Δ(z) = inf {n > 0 | 𝒢^n(z) ∈ Δ}` of `z` to `Δ` under `nakadaMap`. -/
noncomputable def hittingTime (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℕ∞ :=
  MeasureTheory.firstReturnTime nakadaMap Δ z

theorem hittingTime_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    hittingTime Δ z = MeasureTheory.firstReturnTime nakadaMap Δ z := rfl

theorem one_le_hittingTime (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : 1 ≤ hittingTime Δ z :=
  MeasureTheory.one_le_firstReturnTime nakadaMap Δ z

theorem hittingTime_eq_top_iff {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} :
    hittingTime Δ z = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → nakadaMap^[n] z ∉ Δ :=
  MeasureTheory.firstReturnTime_eq_top_iff

theorem hittingTime_ne_top_iff {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} :
    hittingTime Δ z ≠ ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ nakadaMap^[n] z ∈ Δ :=
  MeasureTheory.firstReturnTime_ne_top_iff

theorem hittingTime_eq_nat_iff {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} {n : ℕ} :
    hittingTime Δ z = (n : ℕ∞) ↔
      1 ≤ n ∧ nakadaMap^[n] z ∈ Δ ∧ ∀ m : ℕ, 1 ≤ m → m < n → nakadaMap^[m] z ∉ Δ :=
  MeasureTheory.firstReturnTime_eq_nat_iff

theorem measurable_hittingTime {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable (hittingTime Δ) :=
  MeasureTheory.measurable_firstReturnTime measurable_nakadaMap hΔ

/-- Kakutani's induced transformation `𝒢_Δ` of `nakadaMap` on `Δ`. -/
noncomputable def inducedNakadaMap (Δ : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ × ℝ :=
  MeasureTheory.inducedMap nakadaMap Δ

theorem inducedNakadaMap_def (Δ : Set (ℝ × ℝ)) :
    inducedNakadaMap Δ = MeasureTheory.inducedMap nakadaMap Δ := rfl

@[simp, grind ←]
theorem inducedNakadaMap_of_hittingTime_eq_nat {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} {n : ℕ}
    (h : hittingTime Δ z = (n : ℕ∞)) : inducedNakadaMap Δ z = nakadaMap^[n] z :=
  MeasureTheory.inducedMap_of_firstReturnTime_eq_nat h

@[simp, grind =]
theorem inducedNakadaMap_of_hittingTime_eq_top {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (h : hittingTime Δ z = ⊤) : inducedNakadaMap Δ z = z :=
  MeasureTheory.inducedMap_of_firstReturnTime_eq_top h

theorem inducedNakadaMap_eq_iterate_toNat {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hfin : hittingTime Δ z ≠ ⊤) :
    inducedNakadaMap Δ z = nakadaMap^[(hittingTime Δ z).toNat] z :=
  inducedNakadaMap_of_hittingTime_eq_nat (ENat.natCast_toNat hfin).symm

theorem inducedNakadaMap_mem_of_ne_top {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hfin : hittingTime Δ z ≠ ⊤) : inducedNakadaMap Δ z ∈ Δ := by
  have hnat : hittingTime Δ z = ((hittingTime Δ z).toNat : ℕ∞) := (ENat.natCast_toNat hfin).symm
  rw [inducedNakadaMap_of_hittingTime_eq_nat hnat]
  exact (hittingTime_eq_nat_iff.mp hnat).2.1

theorem mapsTo_inducedNakadaMap (Δ : Set (ℝ × ℝ)) : MapsTo (inducedNakadaMap Δ) Δ Δ :=
  MeasureTheory.mapsTo_inducedMap nakadaMap Δ

theorem measurable_inducedNakadaMap {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable (inducedNakadaMap Δ) :=
  MeasureTheory.measurable_inducedMap measurable_nakadaMap hΔ

/-- Conditional induced probability measure `ν̄_Δ = ν̄_G[|Δ]` on `ℝ × ℝ`. -/
noncomputable def inducedNakadaMeasure (Δ : Set (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  nakadaMeasure[|Δ]

theorem inducedNakadaMeasure_def (Δ : Set (ℝ × ℝ)) :
    inducedNakadaMeasure Δ = nakadaMeasure[|Δ] := rfl

theorem inducedNakadaMeasure_apply {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) (S : Set (ℝ × ℝ)) :
    inducedNakadaMeasure Δ S = (nakadaMeasure Δ)⁻¹ * nakadaMeasure (Δ ∩ S) :=
  ProbabilityTheory.cond_apply hΔ nakadaMeasure S

theorem isProbabilityMeasure_inducedNakadaMeasure {Δ : Set (ℝ × ℝ)} (hΔ : nakadaMeasure Δ ≠ 0) :
    IsProbabilityMeasure (inducedNakadaMeasure Δ) :=
  ProbabilityTheory.cond_isProbabilityMeasure hΔ

/-- Induced orbit `z_n^Δ = 𝒢_Δ^n(z)` of `z` under `inducedNakadaMap Δ`. -/
noncomputable def inducedOrbit (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (inducedNakadaMap Δ)^[n] z

theorem inducedOrbit_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) :
    inducedOrbit Δ z n = (inducedNakadaMap Δ)^[n] z := rfl

@[simp, grind =]
theorem inducedOrbit_zero (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : inducedOrbit Δ z 0 = z := rfl

@[simp, grind =]
theorem inducedOrbit_succ (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) :
    inducedOrbit Δ z (n + 1) = inducedNakadaMap Δ (inducedOrbit Δ z n) :=
  Function.iterate_succ_apply' (inducedNakadaMap Δ) n z

/-- Cumulative hitting-time sum `j_n^Δ(z) = ∑_{k=0}^{n-1} j_Δ(z_k^Δ)` in `ℕ∞`. -/
noncomputable def hitTimeSum (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) : ℕ∞ :=
  nakadaReturnTimeSum Δ z n

theorem hitTimeSum_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) :
    hitTimeSum Δ z n = nakadaReturnTimeSum Δ z n := rfl

@[simp, grind =]
theorem hitTimeSum_zero (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : hitTimeSum Δ z 0 = 0 :=
  nakadaReturnTimeSum_zero Δ z

@[simp, grind =]
theorem hitTimeSum_succ (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) (n : ℕ) :
    hitTimeSum Δ z (n + 1) = hitTimeSum Δ z n + hittingTime Δ (inducedOrbit Δ z n) :=
  nakadaReturnTimeSum_succ Δ z n

@[grind =]
theorem hitTimeSum_one (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    hitTimeSum Δ z 1 = hittingTime Δ z := by
  rw [hitTimeSum_succ, hitTimeSum_zero, zero_add, inducedOrbit_zero]

/-- Predicate asserting that the forward `nakadaMap`-orbit of `z` enters `Δ` infinitely often. -/
def EntersInfinitelyOften (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M < m ∧ nakadaMap^[m] z ∈ Δ

theorem entersInfinitelyOften_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    EntersInfinitelyOften Δ z ↔ ∀ M : ℕ, ∃ m : ℕ, M < m ∧ nakadaMap^[m] z ∈ Δ := Iff.rfl

@[simp, grind =]
theorem entersInfinitelyOften_iff {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} :
    EntersInfinitelyOften Δ z ↔ ∀ M : ℕ, ∃ m : ℕ, M < m ∧ nakadaMap^[m] z ∈ Δ := Iff.rfl

private lemma hitTimeSum_step_aux {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) :
    hitTimeSum Δ z n ≠ ⊤ ∧
      inducedOrbit Δ z n = nakadaMap^[(hitTimeSum Δ z n).toNat] z ∧
      hittingTime Δ (inducedOrbit Δ z n) ≠ ⊤ := by
  have hmain : ∀ k : ℕ,
      hitTimeSum Δ z k ≠ ⊤ ∧ inducedOrbit Δ z k = nakadaMap^[(hitTimeSum Δ z k).toNat] z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases ih with ⟨hk_ne, hiter⟩
      set j := (hitTimeSum Δ z k).toNat
      obtain ⟨m, hm_gt, hmΔ⟩ := hinf j
      have hhit : nakadaMap^[m - j] (inducedOrbit Δ z k) ∈ Δ := by
        rw [hiter, ← Function.iterate_add_apply, Nat.sub_add_cancel hm_gt.le]; exact hmΔ
      have hfr_ne : hittingTime Δ (inducedOrbit Δ z k) ≠ ⊤ :=
        hittingTime_ne_top_iff.mpr ⟨m - j, Nat.sub_pos_of_lt hm_gt, hhit⟩
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfr_ne
      have hne_succ : hitTimeSum Δ z (k + 1) ≠ ⊤ := by
        rw [hitTimeSum_succ, ← hd]
        exact WithTop.add_ne_top.mpr ⟨hk_ne, ENat.natCast_ne_top d⟩
      have htoNat : (hitTimeSum Δ z (k + 1)).toNat = j + d := by
        rw [hitTimeSum_succ, ← ENat.natCast_toNat hk_ne, ← hd, ← Nat.cast_add, ENat.toNat_natCast]
      refine ⟨hne_succ, ?_⟩
      rw [inducedOrbit_succ, inducedNakadaMap_of_hittingTime_eq_nat hd.symm, hiter,
        ← Function.iterate_add_apply, add_comm, htoNat]
  obtain ⟨hn_ne, hiter⟩ := hmain n
  obtain ⟨m, hm_gt, hmΔ⟩ := hinf (hitTimeSum Δ z n).toNat
  have hfr_ne : hittingTime Δ (inducedOrbit Δ z n) ≠ ⊤ := by
    refine hittingTime_ne_top_iff.mpr ⟨m - (hitTimeSum Δ z n).toNat, Nat.sub_pos_of_lt hm_gt, ?_⟩
    rw [hiter, ← Function.iterate_add_apply, Nat.sub_add_cancel hm_gt.le]; exact hmΔ
  exact ⟨hn_ne, hiter, hfr_ne⟩

/-- When `z` enters `Δ` infinitely often, every cumulative hitting time `hitTimeSum Δ z n` is
finite. -/
theorem hitTimeSum_ne_top_of_entersInfinitelyOften {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) : hitTimeSum Δ z n ≠ ⊤ :=
  (hitTimeSum_step_aux hinf n).1

/-- When `z` enters `Δ` infinitely often, the hitting time along every induced iterate
`inducedOrbit Δ z n` is finite. -/
theorem hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) : hittingTime Δ (inducedOrbit Δ z n) ≠ ⊤ :=
  (hitTimeSum_step_aux hinf n).2.2

/-- When `z` enters `Δ` infinitely often, each step hitting time `(hittingTime Δ (z_n^Δ)).toNat`
is at least `1`. -/
theorem one_le_hittingTime_inducedOrbit_toNat {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) :
    1 ≤ (hittingTime Δ (inducedOrbit Δ z n)).toNat := by
  have hfin := hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften hinf n
  have h1 := one_le_hittingTime Δ (inducedOrbit Δ z n)
  rw [← ENat.natCast_toNat hfin] at h1
  exact_mod_cast h1

/-- Orbit bridge `z_n^Δ = 𝒢^{j_n}(z)` for points entering `Δ` infinitely often. -/
theorem inducedOrbit_eq_iterate_nakadaMap_hitTimeSum {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) :
    inducedOrbit Δ z n = nakadaMap^[(hitTimeSum Δ z n).toNat] z :=
  (hitTimeSum_step_aux hinf n).2.1

/-- Additive recurrence `j_{n + 1} = j_n + j(z_n^Δ)` on `ℕ`-valued cumulative hitting times. -/
theorem hitTimeSum_toNat_succ {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) :
    (hitTimeSum Δ z (n + 1)).toNat =
      (hitTimeSum Δ z n).toNat + (hittingTime Δ (inducedOrbit Δ z n)).toNat := by
  have h1 := hitTimeSum_ne_top_of_entersInfinitelyOften hinf n
  have h2 := hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften hinf n
  conv_lhs =>
    rw [hitTimeSum_succ, ← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, ← Nat.cast_add,
      ENat.toNat_natCast]

/-- Step difference identity `j_{n + 1} - j_n = j(z_n^Δ)`. -/
theorem hitTimeSum_toNat_sub_eq_hittingTime {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) :
    (hitTimeSum Δ z (n + 1)).toNat - (hitTimeSum Δ z n).toNat =
      (hittingTime Δ (inducedOrbit Δ z n)).toNat := by
  rw [hitTimeSum_toNat_succ hinf n, Nat.add_sub_cancel_left]

/-- Strict monotonicity of the cumulative hitting-time sequence `n ↦ (hitTimeSum Δ z n).toNat`. -/
theorem strictMono_hitTimeSum_toNat {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) :
    StrictMono fun n : ℕ ↦ (hitTimeSum Δ z n).toNat := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [hitTimeSum_toNat_succ hinf n]
  have hd := one_le_hittingTime_inducedOrbit_toNat hinf n
  omega

/-- Linear lower bound `n ≤ (hitTimeSum Δ z n).toNat`. -/
theorem le_hitTimeSum_toNat {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) : n ≤ (hitTimeSum Δ z n).toNat :=
  (strictMono_hitTimeSum_toNat hinf).id_le n

/-- Every positive cumulative hitting time satisfies `1 ≤ (hitTimeSum Δ z (n + 1)).toNat`. -/
theorem one_le_hitTimeSum_toNat_succ {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) : 1 ≤ (hitTimeSum Δ z (n + 1)).toNat :=
  (Nat.succ_pos n).trans_le (le_hitTimeSum_toNat hinf (n + 1))

/-- Every positive induced iterate `inducedOrbit Δ z (n + 1)` lies in `Δ`. -/
theorem inducedOrbit_succ_mem {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) : inducedOrbit Δ z (n + 1) ∈ Δ := by
  rw [inducedOrbit_succ]
  exact inducedNakadaMap_mem_of_ne_top
    (hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften hinf n)

/-- Exact enumeration of positive visit times: for `1 ≤ m ≤ j_n`, `nakadaMap^[m] z ∈ Δ` if and
only if `m = j_k` for some `k ∈ {1, …, n}`. -/
theorem iterate_nakadaMap_mem_iff_exists_hitTimeSum {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hinf : EntersInfinitelyOften Δ z) (n : ℕ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm_le : m ≤ (hitTimeSum Δ z n).toNat) :
    nakadaMap^[m] z ∈ Δ ↔ ∃ k ∈ Finset.Icc 1 n, m = (hitTimeSum Δ z k).toNat := by
  induction n generalizing m with
  | zero =>
    simp only [hitTimeSum_zero, ENat.toNat_zero] at hm_le; omega
  | succ n ih =>
    have hsucc := hitTimeSum_toNat_succ hinf n
    have hmono := strictMono_hitTimeSum_toNat hinf
    have hlt_n := hmono (show n < n + 1 by omega)
    dsimp only at hlt_n
    rcases le_or_gt m (hitTimeSum Δ z n).toNat with hle | hgt
    · rw [ih hm1 hle]
      refine ⟨fun ⟨k, hk, hmk⟩ ↦ ?_, fun ⟨k, hk, hmk⟩ ↦ ?_⟩
      · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
        exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn.trans (Nat.le_succ n)⟩, hmk⟩
      · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn1⟩
        rcases lt_or_eq_of_le hkn1 with hlt | rfl
        · exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.lt_succ_iff.mp hlt⟩, hmk⟩
        · omega
    · have hfr_ne := hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften hinf n
      have hd_spec := hittingTime_eq_nat_iff.mp (ENat.natCast_toNat hfr_ne).symm
      rcases (by omega : m - (hitTimeSum Δ z n).toNat ≤
          (hittingTime Δ (inducedOrbit Δ z n)).toNat).eq_or_lt with hsub_eq | hsub_lt
      · have hm_eq : m = (hitTimeSum Δ z (n + 1)).toNat := by omega
        rw [hm_eq]
        refine ⟨fun _ ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩, rfl⟩, fun _ ↦ ?_⟩
        rw [← inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf (n + 1)]
        exact inducedOrbit_succ_mem hinf n
      · have hnot : nakadaMap^[m] z ∉ Δ := by
          rw [show m = (m - (hitTimeSum Δ z n).toNat) + (hitTimeSum Δ z n).toNat by omega,
            Function.iterate_add_apply, ← inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf n]
          exact hd_spec.2.2 _ (by omega) hsub_lt
        refine ⟨fun h ↦ False.elim (hnot h), fun ⟨k, hk, hmk⟩ ↦ False.elim ?_⟩
        rcases lt_or_eq_of_le (Finset.mem_Icc.mp hk).2 with hlt | rfl
        · have hle_k := hmono.monotone (Nat.lt_succ_iff.mp hlt); omega
        · omega

private lemma ergodic_congr_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → X}
    (hf : Ergodic f μ) (hg_meas : Measurable g) (hfg : f =ᵐ[μ] g) : Ergodic g μ := by
  refine ⟨hf.toMeasurePreserving.congr hg_meas hfg, ⟨fun s hs hgs ↦ ?_⟩⟩
  refine hf.aeconst_set hs ?_
  filter_upwards [hfg, hgs] with x hx hgx
  change f x ∈ s ↔ x ∈ s
  rw [hx]
  exact hgx

private lemma inducedMap_nakadaIrrEquiv_ae_eq (Δ : Set (ℝ × ℝ)) :
    MeasureTheory.inducedMap (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) Δ =ᵐ[nakadaMeasure]
      inducedNakadaMap Δ := by
  have hiter : ∀ k : ℕ,
      (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ)^[k] =ᵐ[nakadaMeasure] nakadaMap^[k] := by
    intro k
    induction k with
    | zero => exact EventuallyEq.rfl
    | succ k ih =>
      have hcomp := (measurePreserving_nakadaMap.iterate k).quasiMeasurePreserving.ae_eq_comp
        nakadaIrrEquiv_ae_eq_nakadaMap
      filter_upwards [ih, hcomp] with z hz hzc
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hz]; exact hzc
  filter_upwards [ae_all_iff.mpr hiter] with z hz
  have hfr : MeasureTheory.firstReturnTime (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) Δ z =
      MeasureTheory.firstReturnTime nakadaMap Δ z := by
    rw [MeasureTheory.firstReturnTime_def, MeasureTheory.firstReturnTime_def]
    congr 2; ext n; simp [hz n]
  rw [inducedNakadaMap_def, MeasureTheory.inducedMap_def, MeasureTheory.inducedMap_def, hfr]
  cases MeasureTheory.firstReturnTime nakadaMap Δ z using ENat.recTopCoe with
  | top => rfl
  | coe n => exact hz n

/-- **Ergodicity of the induced Nakada system** `(Δ, ν̄_Δ, 𝒢_Δ)` for every Borel measurable subset
`Δ ⊆ ℝ × ℝ`. -/
theorem ergodic_inducedNakadaMap {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Ergodic (inducedNakadaMap Δ) (inducedNakadaMeasure Δ) := by
  have hErgEquiv : Ergodic (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) nakadaMeasure :=
    ergodic_congr_ae ergodic_nakadaMap nakadaIrrEquiv.measurable nakadaIrrEquiv_ae_eq_nakadaMap.symm
  have hae_cond :
      MeasureTheory.inducedMap (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) Δ =ᵐ[inducedNakadaMeasure Δ]
        inducedNakadaMap Δ :=
    ProbabilityTheory.cond_absolutelyContinuous (inducedMap_nakadaIrrEquiv_ae_eq Δ)
  exact ergodic_congr_ae (hErgEquiv.inducedMap_cond hΔ) (measurable_inducedNakadaMap hΔ) hae_cond

/-- Measure preservation of `inducedNakadaMap Δ` with respect to `inducedNakadaMeasure Δ` for
every Borel measurable `Δ`. -/
theorem measurePreserving_inducedNakadaMap {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    MeasurePreserving (inducedNakadaMap Δ) (inducedNakadaMeasure Δ) (inducedNakadaMeasure Δ) :=
  (ergodic_inducedNakadaMap hΔ).toMeasurePreserving

/-- **Abramov's entropy formula for the induced Nakada system**: for every Borel measurable subset
`Δ ⊆ ℝ × ℝ` with `nakadaMeasure Δ ≠ 0`, the Kolmogorov–Sinai entropy of
`(inducedNakadaMap Δ, inducedNakadaMeasure Δ)` equals
`ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) / nakadaMeasure Δ`. -/
theorem kolmogorovSinaiEntropy_inducedNakadaMap {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_pos : nakadaMeasure Δ ≠ 0) :
    kolmogorovSinaiEntropy (inducedNakadaMap Δ) (inducedNakadaMeasure Δ) =
      ENNReal.ofReal (Real.pi ^ 2 / (6 * Real.log 2)) / nakadaMeasure Δ := by
  have hErgEquiv : Ergodic (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) nakadaMeasure :=
    ergodic_congr_ae ergodic_nakadaMap nakadaIrrEquiv.measurable nakadaIrrEquiv_ae_eq_nakadaMap.symm
  have hmpEquiv : MeasurePreserving (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) nakadaMeasure nakadaMeasure :=
    hErgEquiv.toMeasurePreserving
  have hae_cond :
      MeasureTheory.inducedMap (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) Δ =ᵐ[inducedNakadaMeasure Δ]
        inducedNakadaMap Δ :=
    ProbabilityTheory.cond_absolutelyContinuous (inducedMap_nakadaIrrEquiv_ae_eq Δ)
  have hcongr_ind :
      kolmogorovSinaiEntropy (MeasureTheory.inducedMap (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) Δ)
          (inducedNakadaMeasure Δ) =
        kolmogorovSinaiEntropy (inducedNakadaMap Δ) (inducedNakadaMeasure Δ) :=
    Dynamics.kolmogorovSinaiEntropy_congr_ae (hmpEquiv.inducedMap_cond hΔ) hae_cond
  have hcongr_nak :
      kolmogorovSinaiEntropy (nakadaIrrEquiv : ℝ × ℝ → ℝ × ℝ) nakadaMeasure =
        kolmogorovSinaiEntropy nakadaMap nakadaMeasure :=
    Dynamics.kolmogorovSinaiEntropy_congr_ae hmpEquiv nakadaIrrEquiv_ae_eq_nakadaMap
  rw [← hcongr_ind, inducedNakadaMeasure_def,
    MeasureTheory.kolmogorovSinaiEntropy_inducedMap_cond hErgEquiv hΔ hΔ_pos, hcongr_nak,
    kolmogorovSinaiEntropy_nakadaMap]

/-- Real-valued form of Abramov's entropy formula for the induced Nakada system: for every Borel
measurable subset `Δ ⊆ ℝ × ℝ` with `0 < nakadaMeasure.real Δ`,
`h(𝒢_Δ, ν̄_Δ) = π ^ 2 / (6 * log 2 * ν̄_G(Δ))`. -/
theorem kolmogorovSinaiEntropy_inducedNakadaMap_toReal {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_pos : 0 < nakadaMeasure.real Δ) :
    (kolmogorovSinaiEntropy (inducedNakadaMap Δ) (inducedNakadaMeasure Δ)).toReal =
      Real.pi ^ 2 / (6 * Real.log 2 * nakadaMeasure.real Δ) := by
  have hΔ_ne : nakadaMeasure Δ ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hΔ_pos; exact lt_irrefl 0 hΔ_pos
  have hnonneg : 0 ≤ Real.pi ^ 2 / (6 * Real.log 2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
  rw [kolmogorovSinaiEntropy_inducedNakadaMap hΔ hΔ_ne, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hnonneg, Measure.real, div_div]

end InducedNakadaSystem

/-! ### 3. Matrix Representation of `nakadaMap^[n]` (`\eqref{G^n_in_M}`) -/

section NakadaMatrixBridge

private lemma one_le_cfDigit_of_gaussMap_ne_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hgz : ∀ k < n, gaussMap^[k] x ≠ 0) :
    ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j := by
  intro j hj1 hjn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [one_le_cfDigit_succ_iff hx k]
  exact lt_of_le_of_ne (iterate_gaussMap_mem_Ico hx k).1 (Ne.symm (hgz k (by omega)))

private lemma cfBlockMatrix_cfDigit_map_real (x : ℝ) (m n : ℕ) :
    (cfBlockMatrix (fun i ↦ (cfDigit x i : ℤ)) m n).map (Int.cast : ℤ → ℝ) =
      cfBlockMatrix (fun i ↦ (cfDigit x i : ℝ)) m n := by
  simpa using map_cfBlockMatrix (Int.castRingHom ℝ) (fun i ↦ (cfDigit x i : ℤ)) m n

private lemma cfBlockMatrix_cfDigit_eq_cfFullMatrix (x : ℝ) (n : ℕ) :
    cfBlockMatrix (fun i ↦ (cfDigit x i : ℤ)) 1 n =
      cfFullMatrix 0 (fun i ↦ (cfDigit x i : ℤ)) n := by
  ext i j
  rw [cfFullMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma cfBlockMatrix_cfDigit_entries (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    let M := cfBlockMatrix (fun i ↦ (cfDigit x i : ℤ)) 1 n
    M 0 0 = (cfNumSeq (cfDigit x) (n - 1) : ℤ) ∧
      M 0 1 = (cfNumSeq (cfDigit x) n : ℤ) ∧
      M 1 0 = (cfDenSeq (cfDigit x) (n - 1) : ℤ) ∧
      M 1 1 = (cfDenSeq (cfDigit x) n : ℤ) := by
  have hnum (m : ℕ) : cfNumSeqInt 0 (cfDigit x) m = (cfNumSeq (cfDigit x) m : ℤ) := by
    rw [show (0 : ℤ) = (cfDigit x 0 : ℤ) by simp, cfNumSeqInt_natCast]
  dsimp only
  rw [cfBlockMatrix_cfDigit_eq_cfFullMatrix x n]
  exact ⟨(cfFullMatrix_zero_zero 0 (cfDigit x) hn).trans (hnum (n - 1)),
    (cfFullMatrix_zero_one 0 (cfDigit x) n).trans (hnum n),
    cfFullMatrix_one_zero 0 (cfDigit x) hn,
    cfFullMatrix_one_one 0 (cfDigit x) n⟩

private lemma iterate_nakadaMap_snd_eq_foldr {z : ℝ × ℝ} (hx : z.1 ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hgz : ∀ k < n, gaussMap^[k] z.1 ≠ 0) :
    (nakadaMap^[n] z).2 =
      ((List.Ico 1 (n + 1)).map fun i ↦ (cfDigit z.1 i : ℝ)).reverse.foldr gaussBranch z.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (nakadaMap^[n] z).1 ≠ 0 := by
      rw [iterate_nakadaMap_fst]; exact hgz n (Nat.lt_succ_self n)
    rw [Function.iterate_succ_apply', nakadaMap_snd_eq_gaussBranch hne, iterate_nakadaMap_fst,
      ← cfDigit_succ_cast_real hx n, ih fun k hk ↦ hgz k (Nat.lt_succ_of_lt hk),
      List.Ico.succ_top (Nat.succ_le_succ (Nat.zero_le n)), List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldr_cons]

/-- Block-matrix Möbius formula for Nakada iterates with sharp nonvanishing-orbit guard: for
`z = (x, y)` with `x ∈ [0, 1)`, `0 ≤ y`, and `gaussMap^[k] x ≠ 0` for all `k < n`,
`nakadaMap^[n] z = (mobius M_{[1, n]}⁻¹ x, mobius M_{[1, n]}ᵀ y)`. -/
theorem iterate_nakadaMap_eq_mobius {z : ℝ × ℝ} (hx : z.1 ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ z.2)
    {n : ℕ} (hgz : ∀ k < n, gaussMap^[k] z.1 ≠ 0) :
    nakadaMap^[n] z =
      (mobius ((cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℤ)) 1 n).map (Int.cast : ℤ → ℝ))⁻¹ z.1,
       mobius ((cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℤ)) 1 n)ᵀ.map (Int.cast : ℤ → ℝ)) z.2) := by
  have hd := one_le_cfDigit_of_gaussMap_ne_zero hx hgz
  have hpos : ∀ b ∈ (List.Ico 1 (n + 1)).map fun i ↦ (cfDigit z.1 i : ℝ), (0 : ℝ) < b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    rw [List.Ico.mem] at hi
    exact Nat.cast_pos.mpr (hd i hi.1 (by omega))
  refine Prod.ext ?_ ?_
  · rw [iterate_nakadaMap_fst, cfBlockMatrix_cfDigit_map_real,
      mobius_inv_cfBlockMatrix_cfDigit hx hd]
  · dsimp only
    have htr :
        ((cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℤ)) 1 n)ᵀ.map (Int.cast : ℤ → ℝ)) =
          (cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℝ)) 1 n)ᵀ := by
      rw [Matrix.transpose_map, cfBlockMatrix_cfDigit_map_real]
    rw [htr, cfBlockMatrix_def, mobius_transpose_cfMatrixProd_eq_foldr hpos hy,
      iterate_nakadaMap_snd_eq_foldr hx hgz]

/-- Explicit fraction formula for the first coordinate `(nakadaMap^[n] z).1` when `1 ≤ n` and the
Gauss orbit avoids `0` before step `n`. -/
theorem iterate_nakadaMap_fst_eq_div {z : ℝ × ℝ} (hx : z.1 ∈ Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (hgz : ∀ k < n, gaussMap^[k] z.1 ≠ 0) :
    (nakadaMap^[n] z).1 =
      ((cfDenSeq (cfDigit z.1) n : ℝ) * z.1 - cfNumSeq (cfDigit z.1) n) /
        (cfNumSeq (cfDigit z.1) (n - 1) - cfDenSeq (cfDigit z.1) (n - 1) * z.1) := by
  have hmob := congrArg Prod.fst (iterate_nakadaMap_eq_mobius (z := (z.1, 0)) hx le_rfl hgz)
  simp only [iterate_nakadaMap_fst] at hmob
  rw [iterate_nakadaMap_fst, hmob]
  set M := (cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℤ)) 1 n).map (Int.cast : ℤ → ℝ)
  have hdet : M.det ≠ 0 := by
    rw [show M = cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℝ)) 1 n from
        cfBlockMatrix_cfDigit_map_real z.1 1 n, det_cfBlockMatrix]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨h00, h01, h10, h11⟩ := cfBlockMatrix_cfDigit_entries z.1 hn
  rw [← mobius_adjugate_eq_inv hdet, mobius_def, Matrix.adjugate_fin_two]
  simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.map_apply, h00, h01, h10, h11, Int.cast_natCast]
  ring

/-- Explicit fraction formula for the second coordinate `(nakadaMap^[n] z).2` when `1 ≤ n`,
`0 ≤ z.2`, and the Gauss orbit avoids `0` before step `n`. -/
theorem iterate_nakadaMap_snd_eq_div {z : ℝ × ℝ} (hx : z.1 ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ z.2)
    {n : ℕ} (hn : 1 ≤ n) (hgz : ∀ k < n, gaussMap^[k] z.1 ≠ 0) :
    (nakadaMap^[n] z).2 =
      ((cfNumSeq (cfDigit z.1) (n - 1) : ℝ) * z.2 + cfDenSeq (cfDigit z.1) (n - 1)) /
        ((cfNumSeq (cfDigit z.1) n : ℝ) * z.2 + cfDenSeq (cfDigit z.1) n) := by
  have hmob := congrArg Prod.snd (iterate_nakadaMap_eq_mobius hx hy hgz)
  dsimp only at hmob
  rw [hmob, mobius_def]
  obtain ⟨h00, h01, h10, h11⟩ := cfBlockMatrix_cfDigit_entries z.1 hn
  simp only [Matrix.map_apply, Matrix.transpose_apply, h00, h01, h10, h11, Int.cast_natCast]

/-- Explicit denominator-ratio formula `(nakadaMap^[n] (x, 0)).2 = q_{n - 1}(x) / q_n(x)` for
`1 ≤ n` and `x ∈ [0, 1)` avoiding `0` under `gaussMap^[k]` (`k < n`). -/
theorem iterate_nakadaMap_zero_snd_eq_div {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (hgz : ∀ k < n, gaussMap^[k] x ≠ 0) :
    (nakadaMap^[n] (x, 0)).2 = (cfDenSeq (cfDigit x) (n - 1) : ℝ) / cfDenSeq (cfDigit x) n := by
  simpa using iterate_nakadaMap_snd_eq_div (z := (x, 0)) hx le_rfl hn hgz

end NakadaMatrixBridge

/-! ### 4. Inducing Contractions of RCFs and `Proposition \ref{prop: induced_determines_cf_alg}` -/

section InducedContractions

/-- Induced contraction index sequence `n_k = j_{k + 1}^Δ(x, 0) - 1`. -/
noncomputable def inducedIndex (Δ : Set (ℝ × ℝ)) (x : ℝ) (k : ℕ) : ℕ :=
  (hitTimeSum Δ (x, 0) (k + 1)).toNat - 1

theorem inducedIndex_def (Δ : Set (ℝ × ℝ)) (x : ℝ) (k : ℕ) :
    inducedIndex Δ x k = (hitTimeSum Δ (x, 0) (k + 1)).toNat - 1 := rfl

theorem inducedIndex_add_one {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedIndex Δ x k + 1 = (hitTimeSum Δ (x, 0) (k + 1)).toNat :=
  Nat.sub_add_cancel (one_le_hitTimeSum_toNat_succ hinf k)

/-- Strict monotonicity of the induced contraction index sequence `k ↦ n_k`. -/
theorem strictMono_inducedIndex {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) : StrictMono (inducedIndex Δ x) := by
  intro k₁ k₂ hk
  have hlt := strictMono_hitTimeSum_toNat hinf (show k₁ + 1 < k₂ + 1 by omega)
  dsimp only at hlt
  have h1 := one_le_hitTimeSum_toNat_succ hinf k₁
  rw [inducedIndex_def, inducedIndex_def]
  omega

/-- Linear lower bound `k ≤ inducedIndex Δ x k`. -/
theorem le_inducedIndex {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) : k ≤ inducedIndex Δ x k :=
  (strictMono_inducedIndex hinf).id_le k

/-- Seidel contraction of `x` induced by `Δ`: `contractionReal ℚ x (inducedIndex Δ x)`. -/
noncomputable def inducedContraction (Δ : Set (ℝ × ℝ)) (x : ℝ) : GenContFract ℚ :=
  contractionReal ℚ x (inducedIndex Δ x)

theorem inducedContraction_def (Δ : Set (ℝ × ℝ)) (x : ℝ) :
    inducedContraction Δ x = contractionReal ℚ x (inducedIndex Δ x) := rfl

/-- **Seidel's convergent formula** for `inducedContraction`: the `k`-th convergent equals
`x.convergent (inducedIndex Δ x k)` (`p_{j_{k+1} - 1} / q_{j_{k+1} - 1}`). -/
theorem inducedContraction_convs {Δ : Set (ℝ × ℝ)} {x : ℝ} (hx : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    (inducedContraction Δ x).convs k = x.convergent (inducedIndex Δ x k) :=
  convs_contractionReal_rat hx (strictMono_inducedIndex hinf) k

/-- Exact reduced denominator `((inducedContraction Δ x).convs k).den = q_{n_k}(x)` for irrational
`x` entering `Δ` infinitely often. -/
theorem inducedContraction_convs_den {Δ : Set (ℝ × ℝ)} {x : ℝ} (hx : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    ((inducedContraction Δ x).convs k).den =
      cfDenSeq (cfDigit (Int.fract x)) (inducedIndex Δ x k) := by
  rw [inducedContraction_convs hx hinf k, den_convergent_eq_cfDenSeq hx]

/-- For irrational `x` with `(x, 0)` entering `Δ` infinitely often, `inducedContraction Δ x` is a
valid GCF-expansion of `x` by Seidel's contraction theorem. -/
theorem isGcfExpansion_inducedContraction {Δ : Set (ℝ × ℝ)} {x : ℝ} (hx : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) :
    IsGcfExpansion x (inducedContraction Δ x) := by
  have ha : ∀ j, 1 ≤ j → 1 ≤ Dynamics.cfPartQuotNat x j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact Dynamics.one_le_cfPartQuotNat_succ hx m
  have hsm := strictMono_inducedIndex hinf
  refine ⟨fun k ↦ ⟨⟨contractionPartNum ℚ (Dynamics.cfPartQuotNat x) (inducedIndex Δ x) k,
      contractionPartDen ℚ ⌊x⌋ (Dynamics.cfPartQuotNat x) (inducedIndex Δ x) (k + 1)⟩, ?_, ?_⟩,
    fun k ↦ (dens_contraction_pos ⌊x⌋ hsm fun j hj _ ↦ ha j hj).ne',
    fun k ↦ convs_contraction_eq_convs' ⌊x⌋ hsm fun j hj _ ↦ ha j hj, ?_⟩
  · rw [inducedContraction_def, contractionReal_def, contraction_s_get?]
  · exact contractionPartNum_ne_zero k ha
  · have hcongr : (fun k : ℕ ↦ ((inducedContraction Δ x).convs k : ℝ)) =
        (contractionReal ℝ x (inducedIndex Δ x)).convs := funext fun k ↦ by
      rw [inducedContraction_convs hx hinf k, ← Real.convs_eq_convergent,
        convs_contractionReal hx hsm k]
    rw [hcongr]
    exact tendsto_convs_contractionReal hx hsm

/-- Induced block transfer matrix `M_Δ(z) = M_{[1, j_Δ(z)]}(z.1) ∈ GL_2(ℤ)`. -/
noncomputable def inducedMatrix (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℤ :=
  cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℤ)) 1 (hittingTime Δ z).toNat

theorem inducedMatrix_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    inducedMatrix Δ z =
      cfBlockMatrix (fun i ↦ (cfDigit z.1 i : ℤ)) 1 (hittingTime Δ z).toNat := rfl

/-- Determinant `(inducedMatrix Δ z).det = (-1) ^ j_Δ(z)` when `hittingTime Δ z ≠ ⊤`. -/
theorem det_inducedMatrix {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hfin : hittingTime Δ z ≠ ⊤) :
    (inducedMatrix Δ z).det = (-1 : ℤ) ^ (hittingTime Δ z).toNat := by
  have h1 : 1 ≤ (hittingTime Δ z).toNat := by
    have hle := one_le_hittingTime Δ z
    rw [← ENat.natCast_toNat hfin] at hle
    exact_mod_cast hle
  rw [inducedMatrix_def, det_cfBlockMatrix, Nat.add_sub_cancel]

/-- Top-left entry `r_Δ(z)` of `inducedMatrix Δ z`. -/
noncomputable def inducedR (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℤ := inducedMatrix Δ z 0 0

theorem inducedR_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : inducedR Δ z = inducedMatrix Δ z 0 0 := rfl

/-- Top-right entry `p_Δ(z)` of `inducedMatrix Δ z`. -/
noncomputable def inducedP (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℤ := inducedMatrix Δ z 0 1

theorem inducedP_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : inducedP Δ z = inducedMatrix Δ z 0 1 := rfl

/-- Bottom-left entry `s_Δ(z)` of `inducedMatrix Δ z`. -/
noncomputable def inducedS (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℤ := inducedMatrix Δ z 1 0

theorem inducedS_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : inducedS Δ z = inducedMatrix Δ z 1 0 := rfl

/-- Bottom-right entry `q_Δ(z)` of `inducedMatrix Δ z`. -/
noncomputable def inducedQ (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℤ := inducedMatrix Δ z 1 1

theorem inducedQ_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : inducedQ Δ z = inducedMatrix Δ z 1 1 := rfl

/-- Möbius action formula for the induced Nakada map `inducedNakadaMap Δ z`. -/
theorem inducedNakadaMap_eq_mobius {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hx : z.1 ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ z.2) (hfin : hittingTime Δ z ≠ ⊤)
    (hgz : ∀ k < (hittingTime Δ z).toNat, gaussMap^[k] z.1 ≠ 0) :
    inducedNakadaMap Δ z =
      (mobius ((inducedMatrix Δ z).map (Int.cast : ℤ → ℝ))⁻¹ z.1,
       mobius ((inducedMatrix Δ z)ᵀ.map (Int.cast : ℤ → ℝ)) z.2) := by
  rw [inducedNakadaMap_eq_iterate_toNat hfin, inducedMatrix_def]
  exact iterate_nakadaMap_eq_mobius hx hy hgz

/-- Evaluation of `inducedS Δ z = q_{j(z) - 1}(z.1)` when `hittingTime Δ z ≠ ⊤`. -/
theorem inducedS_eq_cfDenSeq {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hfin : hittingTime Δ z ≠ ⊤) :
    inducedS Δ z = (cfDenSeq (cfDigit z.1) ((hittingTime Δ z).toNat - 1) : ℤ) := by
  have h1 : 1 ≤ (hittingTime Δ z).toNat := by
    have hle := one_le_hittingTime Δ z
    rw [← ENat.natCast_toNat hfin] at hle
    exact_mod_cast hle
  rw [inducedS_def, inducedMatrix_def]
  exact (cfBlockMatrix_cfDigit_entries z.1 h1).2.2.1

/-- Positivity `1 ≤ inducedS Δ z` when `z.1 ∈ [0, 1)`, `hittingTime Δ z ≠ ⊤`, and the Gauss orbit
of `z.1` avoids `0` before `hittingTime Δ z`. -/
theorem one_le_inducedS {Δ : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hx : z.1 ∈ Ico (0 : ℝ) 1) (hfin : hittingTime Δ z ≠ ⊤)
    (hgz : ∀ k < (hittingTime Δ z).toNat, gaussMap^[k] z.1 ≠ 0) :
    1 ≤ inducedS Δ z := by
  rw [inducedS_eq_cfDenSeq hfin]
  have hd := one_le_cfDigit_of_gaussMap_ne_zero hx hgz
  exact_mod_cast one_le_cfDenSeq fun j hj1 hjn ↦ hd j hj1 (by omega)

/-- Induced partial-numerator map
`α_Δ(z) = (-1)^{j(𝒢_Δ(z)) + 1} s_Δ(z) / s_Δ(𝒢_Δ(z))`. -/
noncomputable def inducedAlpha (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℚ :=
  ((-1 : ℚ) ^ ((hittingTime Δ (inducedNakadaMap Δ z)).toNat + 1) * (inducedS Δ z : ℚ)) /
    (inducedS Δ (inducedNakadaMap Δ z) : ℚ)

theorem inducedAlpha_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    inducedAlpha Δ z =
      ((-1 : ℚ) ^ ((hittingTime Δ (inducedNakadaMap Δ z)).toNat + 1) * (inducedS Δ z : ℚ)) /
        (inducedS Δ (inducedNakadaMap Δ z) : ℚ) := rfl

/-- Induced partial-denominator map
`β_Δ(z) = q_Δ(z) + s_Δ(z) r_Δ(𝒢_Δ(z)) / s_Δ(𝒢_Δ(z))`. -/
noncomputable def inducedBeta (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ℚ :=
  (inducedQ Δ z : ℚ) +
    ((inducedS Δ z : ℚ) * (inducedR Δ (inducedNakadaMap Δ z) : ℚ)) /
      (inducedS Δ (inducedNakadaMap Δ z) : ℚ)

theorem inducedBeta_def (Δ : Set (ℝ × ℝ)) (z : ℝ × ℝ) :
    inducedBeta Δ z =
      (inducedQ Δ z : ℚ) +
        ((inducedS Δ z : ℚ) * (inducedR Δ (inducedNakadaMap Δ z) : ℚ)) /
          (inducedS Δ (inducedNakadaMap Δ z) : ℚ) := rfl

private lemma cfDigit_iterate_gaussMap (x : ℝ) (d : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    cfDigit (gaussMap^[d] x) i = cfDigit x (d + i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [cfDigit_succ, ← Function.iterate_add_apply, add_comm m d, ← Nat.add_assoc, cfDigit_succ]

private lemma cfBlockMatrix_one_zero_natCast {a : ℕ → ℕ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    cfBlockMatrix (fun i ↦ (a i : ℤ)) m n 1 0 = (cfBlockDen a m (n - 1) : ℤ) := by
  rw [cfBlockMatrix_one_zero hmn, cfBlockDen_natCast, Nat.sub_add_cancel (by omega : 1 ≤ n)]

private lemma cfBlockMatrix_zero_zero_natCast {a : ℕ → ℕ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    cfBlockMatrix (fun i ↦ (a i : ℤ)) m n 0 0 = (cfBlockNum a m (n - 1) : ℤ) := by
  rw [cfBlockMatrix_zero_zero hmn]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp only [↓reduceIte]
    rw [cfBlockNum_eq_zero_of_lt a (by omega : m - 1 < m), Nat.cast_zero]
  · simp only [hlt.ne, ↓reduceIte]
    rw [cfBlockNum_eq_cfBlockDen a (by omega : m ≤ n - 1), cfBlockDen_natCast,
      Nat.sub_add_cancel (by omega : 1 ≤ n)]

/-- Block-matrix shift identity along the induced orbit:
`M_Δ(z_k^Δ) = M_{[j_k + 1, j_{k + 1}]}(x)`. -/
theorem inducedMatrix_inducedOrbit {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedMatrix Δ (inducedOrbit Δ (x, 0) k) =
      cfBlockMatrix (fun i ↦ (cfDigit x i : ℤ))
        ((hitTimeSum Δ (x, 0) k).toNat + 1) (hitTimeSum Δ (x, 0) (k + 1)).toNat := by
  set j := (hitTimeSum Δ (x, 0) k).toNat
  set d := (hittingTime Δ (inducedOrbit Δ (x, 0) k)).toNat
  have hfst : (inducedOrbit Δ (x, 0) k).1 = gaussMap^[j] x := by
    rw [inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf k, iterate_nakadaMap_fst]
  have hj_succ : (hitTimeSum Δ (x, 0) (k + 1)).toNat = j + d := hitTimeSum_toNat_succ hinf k
  rw [inducedMatrix_def, hj_succ, hfst, cfBlockMatrix_def,
    ← cfBlockMatrix_shift (fun i ↦ (cfDigit x i : ℤ)) j 1 d, cfBlockMatrix_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.Ico.mem] at hi
  rw [cfDigit_iterate_gaussMap x j hi.1]

/-- Entry identification along the induced orbit for `r_Δ(z_k^Δ)`. -/
theorem inducedR_inducedOrbit {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedR Δ (inducedOrbit Δ (x, 0) k) =
      (cfBlockNum (cfDigit x) ((hitTimeSum Δ (x, 0) k).toNat + 1) (inducedIndex Δ x k) : ℤ) := by
  have hle : (hitTimeSum Δ (x, 0) k).toNat + 1 ≤ (hitTimeSum Δ (x, 0) (k + 1)).toNat :=
    strictMono_hitTimeSum_toNat hinf (Nat.lt_succ_self k)
  rw [inducedR_def, inducedMatrix_inducedOrbit hinf k,
    cfBlockMatrix_zero_zero_natCast (Nat.succ_pos _) hle, inducedIndex_def]

/-- Entry identification along the induced orbit for `p_Δ(z_k^Δ)`. -/
theorem inducedP_inducedOrbit {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedP Δ (inducedOrbit Δ (x, 0) k) =
      (cfBlockNum (cfDigit x) ((hitTimeSum Δ (x, 0) k).toNat + 1)
        (hitTimeSum Δ (x, 0) (k + 1)).toNat : ℤ) := by
  rw [inducedP_def, inducedMatrix_inducedOrbit hinf k, cfBlockMatrix_natCast_zero_one]

/-- Entry identification along the induced orbit for `s_Δ(z_k^Δ)`. -/
theorem inducedS_inducedOrbit {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedS Δ (inducedOrbit Δ (x, 0) k) =
      (cfBlockDen (cfDigit x) ((hitTimeSum Δ (x, 0) k).toNat + 1) (inducedIndex Δ x k) : ℤ) := by
  have hle : (hitTimeSum Δ (x, 0) k).toNat + 1 ≤ (hitTimeSum Δ (x, 0) (k + 1)).toNat :=
    strictMono_hitTimeSum_toNat hinf (Nat.lt_succ_self k)
  rw [inducedS_def, inducedMatrix_inducedOrbit hinf k,
    cfBlockMatrix_one_zero_natCast (Nat.succ_pos _) hle, inducedIndex_def]

/-- Entry identification along the induced orbit for `q_Δ(z_k^Δ)`. -/
theorem inducedQ_inducedOrbit {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedQ Δ (inducedOrbit Δ (x, 0) k) =
      (cfBlockDen (cfDigit x) ((hitTimeSum Δ (x, 0) k).toNat + 1)
        (hitTimeSum Δ (x, 0) (k + 1)).toNat : ℤ) := by
  rw [inducedQ_def, inducedMatrix_inducedOrbit hinf k, cfBlockMatrix_natCast_one_one]

/-- Exact identification `s_Δ(z_k^Δ) = contractionSpanDen (cfDigit x) (inducedIndex Δ x) k`. -/
theorem inducedS_inducedOrbit_eq_contractionSpanDen {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    inducedS Δ (inducedOrbit Δ (x, 0) k) =
      (contractionSpanDen (cfDigit x) (inducedIndex Δ x) k : ℤ) := by
  rw [inducedS_inducedOrbit hinf k]
  cases k with
  | zero => simp
  | succ m =>
    rw [contractionSpanDen_succ, ← inducedIndex_add_one hinf m, add_assoc]

private lemma cfBlockDen_congr_pos {a b : ℕ → ℕ} {m n : ℕ} (hm : 1 ≤ m)
    (hab : ∀ j, 1 ≤ j → a j = b j) : cfBlockDen a m n = cfBlockDen b m n := by
  rw [cfBlockDen_def, cfBlockDen_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.Ico.mem] at hi
  exact hab i (hm.trans hi.1)

private lemma inducedContraction_eq_cfDigit {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    inducedContraction Δ x = contraction ℚ 0 (cfDigit x) (inducedIndex Δ x) := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num [hx.1.le], by norm_num [hx.2]⟩
  have hdig : ∀ j, 1 ≤ j → Dynamics.cfPartQuotNat x j = cfDigit x j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact (cfDigit_eq_cfPartQuotNat hx_ico m).symm
  have hspan : ∀ k : ℕ,
      contractionSpanDen (Dynamics.cfPartQuotNat x) (inducedIndex Δ x) k =
        contractionSpanDen (cfDigit x) (inducedIndex Δ x) k := fun k ↦ by
    cases k with
    | zero => exact cfBlockDen_congr_pos le_rfl hdig
    | succ m => exact cfBlockDen_congr_pos (by omega) hdig
  have hnum0 : ∀ k : ℕ,
      contractionPartNum ℚ (Dynamics.cfPartQuotNat x) (inducedIndex Δ x) k =
        contractionPartNum ℚ (cfDigit x) (inducedIndex Δ x) k := fun k ↦ by
    cases k with
    | zero => rw [contractionPartNum_zero, contractionPartNum_zero, hspan 0]
    | succ m => rw [contractionPartNum_succ, contractionPartNum_succ, hspan m, hspan (m + 1)]
  have hden0 : ∀ k : ℕ,
      contractionPartDen ℚ 0 (Dynamics.cfPartQuotNat x) (inducedIndex Δ x) k =
        contractionPartDen ℚ 0 (cfDigit x) (inducedIndex Δ x) k := fun k ↦ by
    rcases k with _ | _ | m
    · rw [contractionPartDen_zero, contractionPartDen_zero, hspan 0,
        ← cfBlockNum_one_eq_cfNumSeqInt, ← cfBlockNum_one_eq_cfNumSeqInt]
      congr 2
      rw [cfBlockNum_def, cfBlockNum_def]
      split_ifs
      · rfl
      · exact congrArg (Nat.cast : ℕ → ℤ) (cfBlockDen_congr_pos (Nat.le_add_left 1 1) hdig)
    · rw [contractionPartDen_one, contractionPartDen_one, hspan 1,
        cfBlockDen_congr_pos le_rfl hdig]
    · rw [contractionPartDen_add_two, contractionPartDen_add_two, hspan (m + 2),
        cfBlockDen_congr_pos (by omega) hdig]
  rw [inducedContraction_def, contractionReal_def, hfl]
  refine GenContFract.ext (by simp [hden0 0]) (Subtype.ext (funext fun k ↦ ?_))
  change (contraction ℚ 0 (Dynamics.cfPartQuotNat x) (inducedIndex Δ x)).s.get? k =
    (contraction ℚ 0 (cfDigit x) (inducedIndex Δ x)).s.get? k
  rw [contraction_s_get?, contraction_s_get?, hnum0 k, hden0 (k + 1)]

/-- Leading partial denominator `β_0^Δ = r_Δ(z_0^Δ) / s_Δ(z_0^Δ)`. -/
theorem inducedContraction_h {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hinf : EntersInfinitelyOften Δ (x, 0)) :
    (inducedContraction Δ x).h = (inducedR Δ (x, 0) : ℚ) / (inducedS Δ (x, 0) : ℚ) := by
  rw [inducedContraction_eq_cfDigit hx, contraction_h, contractionPartDen_zero,
    ← cfBlockNum_one_eq_cfNumSeqInt]
  have hR := inducedR_inducedOrbit hinf 0
  have hS := inducedS_inducedOrbit_eq_contractionSpanDen hinf 0
  simp only [inducedOrbit_zero, hitTimeSum_zero, ENat.toNat_zero, zero_add] at hR hS
  rw [hR, hS]; push_cast; rfl

/-- Initial partial numerator `α_0^Δ = (-1)^{j(z_0^Δ) + 1} / s_Δ(z_0^Δ)`. -/
theorem inducedContraction_partNums_zero {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hinf : EntersInfinitelyOften Δ (x, 0)) :
    (inducedContraction Δ x).partNums.get? 0 =
      some ((-1 : ℚ) ^ ((hittingTime Δ (x, 0)).toNat + 1) / (inducedS Δ (x, 0) : ℚ)) := by
  rw [inducedContraction_eq_cfDigit hx, contraction_partNums_get?, contractionPartNum_zero]
  congr 1
  have hS := inducedS_inducedOrbit_eq_contractionSpanDen hinf 0
  simp only [inducedOrbit_zero] at hS
  have h1 : 1 ≤ (hittingTime Δ (x, 0)).toNat := by
    simpa using one_le_hittingTime_inducedOrbit_toNat hinf 0
  have hn0 : inducedIndex Δ x 0 + 2 = (hittingTime Δ (x, 0)).toNat + 1 := by
    rw [inducedIndex_def, hitTimeSum_one]; omega
  rw [hS, ← hn0, pow_add, show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one]; push_cast; rfl

/-- Higher partial numerators `α_{k + 1}^Δ = α_Δ(z_k^Δ)` for all `k ≥ 0`. -/
theorem inducedContraction_partNums_succ {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    (inducedContraction Δ x).partNums.get? (k + 1) =
      some (inducedAlpha Δ (inducedOrbit Δ (x, 0) k)) := by
  rw [inducedContraction_eq_cfDigit hx, contraction_partNums_get?, contractionPartNum_succ]
  congr 1
  have hSk := inducedS_inducedOrbit_eq_contractionSpanDen hinf k
  have hSk1 := inducedS_inducedOrbit_eq_contractionSpanDen hinf (k + 1)
  have hsub : inducedIndex Δ x (k + 1) - inducedIndex Δ x k =
      (hittingTime Δ (inducedOrbit Δ (x, 0) (k + 1))).toNat := by
    have h1 := one_le_hitTimeSum_toNat_succ hinf k
    have h2 := one_le_hitTimeSum_toNat_succ hinf (k + 1)
    have hdiff := hitTimeSum_toNat_sub_eq_hittingTime hinf (k + 1)
    rw [inducedIndex_def, inducedIndex_def]; omega
  rw [inducedAlpha_def, ← inducedOrbit_succ, hSk, hSk1, hsub]; push_cast; rfl

/-- Positive-index partial denominators `β_{k + 1}^Δ = β_Δ(z_k^Δ)` for all `k ≥ 0`. -/
theorem inducedContraction_partDens {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    (inducedContraction Δ x).partDens.get? k =
      some (inducedBeta Δ (inducedOrbit Δ (x, 0) k)) := by
  have hd_all : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hx_irr
  rw [inducedContraction_eq_cfDigit hx, contraction_partDens_get?]
  congr 1
  set j₀ := (hitTimeSum Δ (x, 0) k).toNat
  set j₁ := (hitTimeSum Δ (x, 0) (k + 1)).toNat
  set j₂ := (hitTimeSum Δ (x, 0) (k + 2)).toNat
  have hlt1 : j₀ < j₁ := strictMono_hitTimeSum_toNat hinf (Nat.lt_succ_self k)
  have hlt2 : j₁ < j₂ := strictMono_hitTimeSum_toNat hinf (Nat.lt_succ_self (k + 1))
  have hmul := cfBlockMatrix_mul_cfBlockMatrix (fun i ↦ (cfDigit x i : ℤ))
    (m := j₀ + 1) (k := j₁) (n := j₂) (by omega) (by omega)
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) hmul
  rw [Matrix.mul_apply, Fin.sum_univ_two,
    ← inducedMatrix_inducedOrbit hinf k, ← inducedMatrix_inducedOrbit hinf (k + 1),
    cfBlockMatrix_one_zero_natCast (Nat.succ_pos j₀) (by omega : j₀ + 1 ≤ j₂)] at h10
  have hsplit : (cfBlockDen (cfDigit x) (j₀ + 1) (inducedIndex Δ x (k + 1)) : ℤ) =
      inducedS Δ (inducedOrbit Δ (x, 0) k) * inducedR Δ (inducedOrbit Δ (x, 0) (k + 1)) +
        inducedQ Δ (inducedOrbit Δ (x, 0) k) * inducedS Δ (inducedOrbit Δ (x, 0) (k + 1)) := by
    simpa only [inducedIndex_def, inducedS_def, inducedR_def, inducedQ_def] using h10.symm
  have hSk1 := inducedS_inducedOrbit_eq_contractionSpanDen hinf (k + 1)
  have hSk1_ne : (inducedS Δ (inducedOrbit Δ (x, 0) (k + 1)) : ℚ) ≠ 0 := by
    rw [hSk1]; exact_mod_cast (contractionSpanDen_pos fun j hj _ ↦ hd_all j hj).ne'
  have hnum_eq :
      contractionPartDen ℚ 0 (cfDigit x) (inducedIndex Δ x) (k + 1) =
        (cfBlockDen (cfDigit x) (j₀ + 1) (inducedIndex Δ x (k + 1)) : ℚ) /
          (inducedS Δ (inducedOrbit Δ (x, 0) (k + 1)) : ℚ) := by
    cases k with
    | zero => rw [contractionPartDen_one, hSk1]; simp [j₀]
    | succ m =>
      rw [contractionPartDen_add_two, hSk1]
      have hidx : inducedIndex Δ x m + 2 = j₀ + 1 := by
        dsimp [j₀]; rw [← inducedIndex_add_one hinf m, add_assoc]
      rw [hidx]; push_cast; rfl
  rw [hnum_eq, inducedBeta_def, ← inducedOrbit_succ]
  have hsplitQ : (cfBlockDen (cfDigit x) (j₀ + 1) (inducedIndex Δ x (k + 1)) : ℚ) =
      (inducedS Δ (inducedOrbit Δ (x, 0) k) : ℚ) *
          (inducedR Δ (inducedOrbit Δ (x, 0) (k + 1)) : ℚ) +
        (inducedQ Δ (inducedOrbit Δ (x, 0) k) : ℚ) *
          (inducedS Δ (inducedOrbit Δ (x, 0) (k + 1)) : ℚ) := by
    exact_mod_cast hsplit
  rw [hsplitQ]; field_simp [hSk1_ne]; ring

/-- Index-`0` partial-fraction pair of `inducedContraction Δ x`. -/
theorem inducedContraction_s_get?_zero {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) :
    (inducedContraction Δ x).s.get? 0 =
      some ⟨(-1 : ℚ) ^ ((hittingTime Δ (x, 0)).toNat + 1) / (inducedS Δ (x, 0) : ℚ),
        inducedBeta Δ (x, 0)⟩ := by
  have ha := inducedContraction_partNums_zero hx hinf
  have hb := inducedContraction_partDens hx hx_irr hinf 0
  rw [inducedContraction_def, contractionReal_def, contraction_s_get?] at *
  rw [contraction_partNums_get?] at ha
  rw [contraction_partDens_get?, inducedOrbit_zero] at hb
  rw [Option.some.inj ha, Option.some.inj hb]

/-- Index-`(k + 1)` partial-fraction pair of `inducedContraction Δ x`. -/
theorem inducedContraction_s_get?_succ {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) (k : ℕ) :
    (inducedContraction Δ x).s.get? (k + 1) =
      some ⟨inducedAlpha Δ (inducedOrbit Δ (x, 0) k),
        inducedBeta Δ (inducedOrbit Δ (x, 0) (k + 1))⟩ := by
  have ha := inducedContraction_partNums_succ hx hinf k
  have hb := inducedContraction_partDens hx hx_irr hinf (k + 1)
  rw [inducedContraction_def, contractionReal_def, contraction_s_get?] at *
  rw [contraction_partNums_get?] at ha
  rw [contraction_partDens_get?] at hb
  rw [Option.some.inj ha, Option.some.inj hb]

/-- The partial numerators and partial denominators of `inducedContraction Δ x` are determined
entirely by the induced orbit `z_k^Δ = 𝒢_Δ^k(x, 0)` and the induced maps `inducedR`, `inducedS`,
`inducedAlpha`, `inducedBeta`. -/
theorem induced_determines_cf_alg {Δ : Set (ℝ × ℝ)} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x)
    (hinf : EntersInfinitelyOften Δ (x, 0)) :
    (inducedContraction Δ x).h = (inducedR Δ (x, 0) : ℚ) / (inducedS Δ (x, 0) : ℚ) ∧
      (inducedContraction Δ x).partNums.get? 0 =
        some ((-1 : ℚ) ^ ((hittingTime Δ (x, 0)).toNat + 1) / (inducedS Δ (x, 0) : ℚ)) ∧
      (∀ k : ℕ, (inducedContraction Δ x).partNums.get? (k + 1) =
        some (inducedAlpha Δ (inducedOrbit Δ (x, 0) k))) ∧
      (∀ k : ℕ, (inducedContraction Δ x).partDens.get? k =
        some (inducedBeta Δ (inducedOrbit Δ (x, 0) k))) :=
  ⟨inducedContraction_h hx hinf,
   inducedContraction_partNums_zero hx hinf,
   inducedContraction_partNums_succ hx hinf,
   inducedContraction_partDens hx hx_irr hinf⟩

end InducedContractions

/-! ### 5. Domain-Authentic Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Benchmark `rcfDenIndex` witness on `x = (√5 - 1) / 2 = [0; 1, 1, …]`, exercising the
`q_0 = q_1 = 1` boundary case (`rcfDenIndex x 1 = 1`), exact denominator recovery
(`rcfDenIndex x 2 = 2`), and intermediate bracket (`q_3 = 3 ≤ 4 < 5 = q_4`). -/
theorem goldenRatio_rcfDenIndex_witness :
    let x : ℝ := (√5 - 1) / 2
    rcfDenIndex x 1 = 1 ∧ rcfDenIndex x 2 = 2 ∧ rcfDenIndex x 4 = 3 := by
  set x : ℝ := (√5 - 1) / 2 with hx_def
  obtain ⟨heval, _, hlo, hhi, hirr_inf, hdig⟩ := golden_ratio_infEval_witness
  rw [← hx_def] at heval hdig
  rw [heval] at hlo hhi hirr_inf
  have hx_fr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, hhi⟩
  have ha : ∀ n, 1 ≤ n → cfDigit (Int.fract x) n = 1 := fun n hn ↦ by rw [hx_fr]; exact hdig n hn
  have hq1 : cfDenSeq (cfDigit (Int.fract x)) 1 = 1 := by rw [cfDenSeq_one, ha 1 le_rfl]
  have hq2 : cfDenSeq (cfDigit (Int.fract x)) 2 = 2 := by
    rw [cfDenSeq_add_two, ha 2 (by omega), hq1, cfDenSeq_zero]
  have hq3 : cfDenSeq (cfDigit (Int.fract x)) 3 = 3 := by
    rw [cfDenSeq_add_two, ha 3 (by omega), hq2, hq1]
  have hq4 : cfDenSeq (cfDigit (Int.fract x)) 4 = 5 := by
    rw [cfDenSeq_add_two, ha 4 (by omega), hq3, hq2]
  refine ⟨(rcfDenIndex_eq_iff hirr_inf le_rfl).mpr ⟨by rw [hq1], by rw [hq2]; omega⟩,
    (rcfDenIndex_eq_iff hirr_inf (by omega)).mpr ⟨by rw [hq2], by rw [hq3]; omega⟩,
    (rcfDenIndex_eq_iff hirr_inf (by omega)).mpr ⟨by rw [hq3]; omega, by rw [hq4]; omega⟩⟩

private lemma goldenRatio_orbit_mem_iff_even (n : ℕ) (hn : 1 ≤ n) :
    nakadaMap^[n] (((√5 - 1) / 2 : ℝ), 0) ∈
      Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) ((√5 - 1) / 2) ↔ Even n := by
  set x : ℝ := (√5 - 1) / 2 with hx_def
  obtain ⟨heval, _, hlo, hhi, _, hdig⟩ := golden_ratio_infEval_witness
  rw [← hx_def] at heval hdig
  rw [heval] at hlo hhi
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have ha1 : ∀ i, 1 ≤ i → 1 ≤ (fun _ : ℕ ↦ 1) i := fun _ _ ↦ le_rfl
  have hgm_fixed : ∀ m : ℕ, gaussMap^[m] x = x := fun m ↦ by
    rw [← heval]; simpa using iterate_gaussMap_infEvalInt_zero ha1 m
  have hfst : (nakadaMap^[n] (x, 0)).1 = x := by rw [iterate_nakadaMap_fst, hgm_fixed n]
  have hsnd : (nakadaMap^[n] (x, 0)).2 = finEvalInt 0 (fun _ ↦ 1) n := by
    have hq_congr : ∀ m : ℕ, cfDenSeq (cfDigit x) m = cfDenSeq (fun _ ↦ 1) m := fun m ↦
      cfDenSeq_congr fun j hj _ ↦ hdig j hj
    have hp_eq : cfNumSeqInt 0 (fun _ ↦ 1) n = (cfDenSeq (fun _ ↦ 1) (n - 1) : ℤ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel, cfNumSeqInt_def, zero_mul, zero_add, cfNum_succ_eq_cfDen_shift,
        cfDenSeq_def]
    rw [iterate_nakadaMap_zero_snd_eq_div hx_ico hn fun k _ ↦ by rw [hgm_fixed k]; linarith,
      hq_congr (n - 1), hq_congr n, finEvalInt_eq_div 0 fun j hj _ ↦ ha1 j hj, hp_eq,
      Int.cast_natCast]
  have hsnd_nn : 0 ≤ (nakadaMap^[n] (x, 0)).2 :=
    (iterate_nakadaMap_mem_nakadaDomain ⟨hx_ico, le_rfl, zero_le_one⟩ n).2.1
  change (nakadaMap^[n] (x, 0)).1 ∈ Ico (0 : ℝ) 1 ∧ (nakadaMap^[n] (x, 0)).2 ∈ Ico (0 : ℝ) x ↔
    Even n
  rw [hfst, hsnd]
  simp only [hx_ico, true_and, mem_Ico, hsnd ▸ hsnd_nn]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hlt : finEvalInt 0 (fun _ ↦ 1) n < x := by
      rw [hm, ← two_mul, ← heval]; exact finEvalInt_even_lt_infEvalInt 0 ha1 m
    exact ⟨fun _ ↦ ⟨m, hm⟩, fun _ ↦ hlt⟩
  · have hgt : x < finEvalInt 0 (fun _ ↦ 1) n := by
      rw [hm, ← heval]; exact infEvalInt_lt_finEvalInt_odd 0 ha1 m
    exact ⟨fun h ↦ False.elim (lt_asymm h hgt), fun ⟨r, hr⟩ ↦ by omega⟩

private lemma goldenRatio_odd_convergent_approxCoeff_le (k : ℕ) :
    Real.approxCoeff ((√5 - 1) / 2) (((√5 - 1) / 2 : ℝ).convergent (2 * k + 1)) ≤ 1 / √5 := by
  set x : ℝ := (√5 - 1) / 2 with hx_def
  obtain ⟨heval, _, hlo, hhi, hx_irr, hdig⟩ := golden_ratio_infEval_witness
  rw [← hx_def] at heval hdig
  rw [heval] at hlo hhi hx_irr
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx_oo
  have hgm_fixed : ∀ m : ℕ, gaussMap^[m] x = x := fun m ↦ by
    rw [← heval]; simpa using iterate_gaussMap_infEvalInt_zero (a := fun _ ↦ 1) (fun _ _ ↦ le_rfl) m
  set n : ℕ := 2 * k + 1 with hn_def
  have hn_pos : 1 ≤ n := by omega
  have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num [hx_oo.1.le], by norm_num [hx_oo.2]⟩
  rw [convergent_eq_cfNumSeqInt_div_cfDenSeq hx_irr, Int.fract_eq_self.mpr hx_ico, hfl0,
    Real.approxCoeff_cfConvergent_eq x 0 (cfDigit x)
      (cfDenSeq_pos fun j hj _ ↦ by rw [hdig j hj])]
  have hnum_eq : cfNumSeqInt 0 (cfDigit x) n = (cfNumSeq (cfDigit x) n : ℤ) := by
    rw [show (0 : ℤ) = (cfDigit x 0 : ℤ) by simp, cfNumSeqInt_natCast]
  rw [hnum_eq, Int.cast_natCast,
    sub_cfNumSeq_div_cfDenSeq_eq_gaussMap hx_ico hn_pos fun j hj _ ↦ by rw [hdig j hj],
    hgm_fixed]
  set qn : ℝ := (cfDenSeq (cfDigit x) n : ℝ)
  set qn1 : ℝ := (cfDenSeq (cfDigit x) (n - 1) : ℝ)
  have hqn_pos : 0 < qn := Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ by rw [hdig j hj])
  have hqn1_nn : 0 ≤ qn1 := Nat.cast_nonneg _
  have hden_pos : 0 < qn + x * qn1 := by nlinarith [hx_oo.1]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hx_oo.1,
    abs_of_pos (mul_pos hqn_pos hden_pos)]
  have hy_gt : x < qn1 / qn := by
    have hnot : nakadaMap^[n] (x, 0) ∉ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) x := by
      rw [goldenRatio_orbit_mem_iff_even n hn_pos, hn_def]; rintro ⟨r, hr⟩; omega
    have hsnd := iterate_nakadaMap_zero_snd_eq_div hx_ico hn_pos fun j _ ↦ by
      rw [hgm_fixed j]; exact hx_oo.1.ne'
    have hfst : (nakadaMap^[n] (x, 0)).1 = x := by rw [iterate_nakadaMap_fst, hgm_fixed n]
    have hsnd_nn : 0 ≤ (nakadaMap^[n] (x, 0)).2 :=
      (iterate_nakadaMap_mem_nakadaDomain ⟨hx_ico, le_rfl, zero_le_one⟩ n).2.1
    by_contra hle
    refine hnot ⟨by rwa [hfst], hsnd_nn, ?_⟩
    rw [hsnd]
    exact lt_of_le_of_ne (not_lt.mp hle) fun heq ↦
      hx_irr.ne_rat ((cfDenSeq (cfDigit x) (n - 1) : ℚ) / cfDenSeq (cfDigit x) n)
        (by push_cast; exact heq.symm)
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hsimp : qn ^ 2 * (x / (qn * (qn + x * qn1))) = x / (1 + x * (qn1 / qn)) := by
    have hden' : 1 + x * (qn1 / qn) ≠ 0 := by positivity
    field_simp [hqn_pos.ne', hden_pos.ne', hden']
  rw [hsimp, div_le_div_iff₀ (by positivity) hs5_pos]
  have hquad : x * √5 = 1 + x ^ 2 := by rw [hx_def]; nlinarith [hsq5]
  nlinarith [hx_oo.1]

/-- **Joint intended-domain non-vacuity and separation witness**: for `x = (√5 - 1) / 2 ∈ (0, 1)`
and the proper Borel subregion `Δ = [0, 1) × [0, x) ⊂ Ω`, we have `0 < ν̄_G(Δ) < 1`, the induced
system `(Δ, ν̄_Δ, 𝒢_Δ)` is ergodic, `(x, 0)` enters `Δ` infinitely often with constant return time
`2`, the induced contraction is `[1; (-1) / 3, (-1) / 3, …]` (`induced_determines_cf_alg`), and it
is `(1 / √5, 2)`-superoptimal while failing `(1 / √5, 3)`-superoptimality. -/
theorem goldenRatio_even_induced_witness :
    let x : ℝ := (√5 - 1) / 2
    let Δ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) x
    0 < nakadaMeasure Δ ∧ nakadaMeasure Δ < 1 ∧
      Ergodic (inducedNakadaMap Δ) (inducedNakadaMeasure Δ) ∧
      EntersInfinitelyOften Δ (x, 0) ∧
      (∀ k : ℕ, hittingTime Δ (inducedOrbit Δ (x, 0) k) = 2) ∧
      (∀ k : ℕ, inducedIndex Δ x k = 2 * k + 1) ∧
      (inducedContraction Δ x).h = 1 ∧
      (inducedContraction Δ x).s.get? 0 = some ⟨-1, 3⟩ ∧
      (∀ k : ℕ, (inducedContraction Δ x).s.get? (k + 1) = some ⟨-1, 3⟩) ∧
      IsSuperoptimal (1 / √5) 2 x (inducedContraction Δ x) ∧
      ¬ IsSuperoptimal (1 / √5) 3 x (inducedContraction Δ x) := by
  set x : ℝ := (√5 - 1) / 2 with hx_def
  set Δ : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) x
  obtain ⟨heval, _, hlo, hhi, hx_irr, hdig⟩ := golden_ratio_infEval_witness
  rw [← hx_def] at heval hdig
  rw [heval] at hlo hhi hx_irr
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hhi⟩
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx_oo
  have hx_fr : Int.fract x = x := Int.fract_eq_self.mpr hx_ico
  have hΔ_meas : MeasurableSet Δ := measurableSet_Ico.prod measurableSet_Ico
  have hΔ_vol_pos : 0 < nakadaMeasure Δ := by
    have hsub : Δ ⊆ nakadaDomain := prod_mono Subset.rfl (Ico_subset_Icc_self.trans
      (Icc_subset_Icc_right hx_oo.2.le))
    have hvol : volume (Δ ∩ nakadaDomain) ≠ 0 := by
      rw [inter_eq_left.mpr hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
        Real.volume_Ico, sub_zero, sub_zero, ENNReal.ofReal_one, one_mul]
      exact (ENNReal.ofReal_pos.mpr hx_oo.1).ne'
    exact pos_iff_ne_zero.mpr (mt nakadaMeasure_eq_zero_iff.mp hvol)
  have hΔ_lt1 : nakadaMeasure Δ < 1 := by
    have hreal_lt : nakadaMeasure.real Δ < 1 := by
      have hle : nakadaMeasure.real Δ ≤ nakadaMeasure.real (Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) x) :=
        measureReal_mono (prod_mono Subset.rfl Ico_subset_Icc_self)
      rw [nakadaMeasure_real_Ico_prod_Icc zero_le_one le_rfl hx_oo.1.le hx_oo.2.le, one_mul] at hle
      exact hle.trans_lt ((div_lt_one (Real.log_pos (by norm_num))).mpr
        (Real.log_lt_log (by linarith [hx_oo.1]) (by linarith [hx_oo.2])))
    by_contra hge
    have heq1 : nakadaMeasure Δ = 1 :=
      le_antisymm (by simpa using prob_le_one (μ := nakadaMeasure) (s := Δ)) (not_lt.mp hge)
    rw [measureReal_def, heq1, ENNReal.toReal_one] at hreal_lt
    linarith
  have hgm_fixed : ∀ n : ℕ, gaussMap^[n] x = x := fun n ↦ by
    rw [← heval]; simpa using iterate_gaussMap_infEvalInt_zero (a := fun _ ↦ 1) (fun _ _ ↦ le_rfl) n
  have hmem_even : ∀ n : ℕ, 1 ≤ n → (nakadaMap^[n] (x, 0) ∈ Δ ↔ Even n) :=
    goldenRatio_orbit_mem_iff_even
  have hinf : EntersInfinitelyOften Δ (x, 0) := fun M ↦
    ⟨2 * (M + 1), by omega, (hmem_even (2 * (M + 1)) (by omega)).mpr ⟨M + 1, by omega⟩⟩
  have hhit_sum : ∀ k : ℕ,
      (hitTimeSum Δ (x, 0) k).toNat = 2 * k ∧ hittingTime Δ (inducedOrbit Δ (x, 0) k) = 2 := by
    have hsum : ∀ k : ℕ, (hitTimeSum Δ (x, 0) k).toNat = 2 * k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hht : hittingTime Δ (inducedOrbit Δ (x, 0) k) = ((2 : ℕ) : ℕ∞) := by
          refine hittingTime_eq_nat_iff.mpr ⟨by omega, ?_, fun m hm1 hmlt ↦ ?_⟩
          · rw [inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf k, ih,
              ← Function.iterate_add_apply]
            exact (hmem_even (2 + 2 * k) (by omega)).mpr ⟨k + 1, by omega⟩
          · obtain rfl : m = 1 := by omega
            rw [inducedOrbit_eq_iterate_nakadaMap_hitTimeSum hinf k, ih,
              ← Function.iterate_add_apply, hmem_even (1 + 2 * k) (by omega)]
            rintro ⟨r, hr⟩; omega
        rw [hitTimeSum_toNat_succ hinf k, ih, hht, ENat.toNat_natCast]; omega
    intro k
    refine ⟨hsum k, ?_⟩
    have hht := hitTimeSum_toNat_sub_eq_hittingTime hinf k
    rw [hsum (k + 1), hsum k] at hht
    rw [← ENat.natCast_toNat (hittingTime_inducedOrbit_ne_top_of_entersInfinitelyOften hinf k),
      show (hittingTime Δ (inducedOrbit Δ (x, 0) k)).toNat = 2 by omega]
    rfl
  have hidx : ∀ k : ℕ, inducedIndex Δ x k = 2 * k + 1 := fun k ↦ by
    rw [inducedIndex_def, (hhit_sum (k + 1)).1]; omega
  have hmat : ∀ k : ℕ,
      inducedMatrix Δ (inducedOrbit Δ (x, 0) k) =
        Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => (1 : ℤ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 := fun k ↦ by
    rw [inducedMatrix_inducedOrbit hinf k, (hhit_sum k).1, (hhit_sum (k + 1)).1,
      cfBlockMatrix_def,
      show List.Ico (2 * k + 1) (2 * (k + 1) + 1) = [2 * k + 1, 2 * k + 2] by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          List.Ico.eq_cons (by omega), List.Ico.succ_singleton],
      List.map_cons, List.map_singleton, hdig (2 * k + 1) (by omega), hdig (2 * k + 2) (by omega),
      Nat.cast_one, cfMatrixProd_cons, cfMatrixProd_singleton]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hR_eq k : inducedR Δ (inducedOrbit Δ (x, 0) k) = 1 := by rw [inducedR_def, hmat k]; rfl
  have hS_eq k : inducedS Δ (inducedOrbit Δ (x, 0) k) = 1 := by rw [inducedS_def, hmat k]; rfl
  have hQ_eq k : inducedQ Δ (inducedOrbit Δ (x, 0) k) = 2 := by rw [inducedQ_def, hmat k]; rfl
  have halpha_eq k : inducedAlpha Δ (inducedOrbit Δ (x, 0) k) = -1 := by
    rw [inducedAlpha_def, ← inducedOrbit_succ, (hhit_sum (k + 1)).2, hS_eq k, hS_eq (k + 1)]
    norm_num
  have hbeta_eq k : inducedBeta Δ (inducedOrbit Δ (x, 0) k) = 3 := by
    rw [inducedBeta_def, ← inducedOrbit_succ, hQ_eq k, hS_eq k, hR_eq (k + 1), hS_eq (k + 1)]
    norm_num
  have hh_eq : (inducedContraction Δ x).h = 1 := by
    rw [inducedContraction_h hx_oo hinf, show (x, (0 : ℝ)) = inducedOrbit Δ (x, 0) 0 from rfl,
      hR_eq 0, hS_eq 0]; norm_num
  have hs0 : (inducedContraction Δ x).s.get? 0 = some ⟨-1, 3⟩ := by
    rw [inducedContraction_s_get?_zero hx_oo hx_irr hinf]
    have := (hhit_sum 0).2; have := hS_eq 0; have := hbeta_eq 0
    simp_all [inducedOrbit_zero]; norm_num
  have hsk : ∀ k : ℕ, (inducedContraction Δ x).s.get? (k + 1) = some ⟨-1, 3⟩ := fun k ↦ by
    rw [inducedContraction_s_get?_succ hx_oo hx_irr hinf k, halpha_eq k, hbeta_eq (k + 1)]
  have happrox : ∀ k : ℕ, Real.approxCoeff x ((inducedContraction Δ x).convs k) ≤ 1 / √5 :=
    fun k ↦ by
      rw [inducedContraction_convs hx_irr hinf k, hidx k]
      exact goldenRatio_odd_convergent_approxCoeff_le k
  have hlim_ratio :
      Tendsto (fun k : ℕ ↦ (rcfDenIndex x ((inducedContraction Δ x).convs k).den : ℝ) / (k : ℝ))
        atTop (𝓝 (2 : ℝ)) := by
    have hbase : Tendsto (fun k : ℕ ↦ (2 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 ((2 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inducedContraction_convs_den hx_irr hinf k,
      rcfDenIndex_cfDenSeq_eq hx_irr (by rw [hidx k]; omega), hidx k]
    push_cast; field_simp [hk_ne]
  have hnot3 : ¬ IsSuperoptimal (1 / √5) 3 x (inducedContraction Δ x) := by
    intro hso
    have hle := hso.2.2
    rw [(EReal.tendsto_coe.mpr hlim_ratio).liminf_eq, EReal.coe_le_coe_iff] at hle
    norm_num at hle
  exact ⟨hΔ_vol_pos, hΔ_lt1, ergodic_inducedNakadaMap hΔ_meas, hinf,
    fun k ↦ (hhit_sum k).2, hidx, hh_eq, hs0, hsk,
    isSuperoptimal_of_tendsto (isGcfExpansion_inducedContraction hx_irr hinf) happrox
      hlim_ratio le_rfl,
    hnot3⟩

/-- Sharpness witness for `g.dens k ≠ 0` in `IsGcfExpansion`: `g₀ = [0; 1/0, 1/0, …]` has nonzero
partial numerators and totalized convergents `g₀.convs k = 0 → 0`, yet `g₀.dens 1 = 0`. -/
theorem not_isGcfExpansion_zero_den_witness :
    let g₀ : GenContFract ℚ := ⟨0, Stream'.Seq.ofStream fun _ ↦ ⟨1, 0⟩⟩
    (∀ k : ℕ, ∃ p, g₀.s.get? k = some p ∧ p.a ≠ 0) ∧
      Tendsto (fun k : ℕ ↦ (g₀.convs k : ℝ)) atTop (𝓝 0) ∧
      g₀.dens 1 = 0 ∧ ¬ IsGcfExpansion 0 g₀ := by
  let g₀ : GenContFract ℚ := ⟨0, Stream'.Seq.ofStream fun _ ↦ ⟨1, 0⟩⟩
  have hc : ∀ m, g₀.contsAux (2 * m) = ⟨1, 0⟩ ∧ g₀.contsAux (2 * m + 1) = ⟨0, 1⟩ := fun m ↦ by
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have h2 : g₀.contsAux (2 * m + 2) = ⟨1, 0⟩ := by
        change nextConts 1 0 (g₀.contsAux (2 * m)) (g₀.contsAux (2 * m + 1)) = _
        rw [ih.1, ih.2]; norm_num [nextConts, nextNum, nextDen]
      exact ⟨h2, by
        change nextConts 1 0 (g₀.contsAux (2 * m + 1)) (g₀.contsAux (2 * m + 2)) = _
        rw [ih.2, h2]; norm_num [nextConts, nextNum, nextDen]⟩
  have hconvs : ∀ k : ℕ, g₀.convs k = 0 := fun k ↦ by
    rw [conv_eq_num_div_den]; change (g₀.contsAux (k + 1)).a / (g₀.contsAux (k + 1)).b = 0
    rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩ <;> simp [hm, hc m]
  have hd1 : g₀.dens 1 = 0 := by change (g₀.contsAux 2).b = 0; rw [(hc 1).1]
  have ht : Tendsto (fun k : ℕ ↦ (g₀.convs k : ℝ)) atTop (𝓝 0) := by
    simp_rw [hconvs, Rat.cast_zero]; exact tendsto_const_nhds
  exact ⟨fun _ ↦ ⟨⟨1, 0⟩, rfl, one_ne_zero⟩, ht, hd1, fun h ↦ absurd hd1 (h.2.1 1)⟩

end Witnesses

end Papers.arxiv_2508_19743
