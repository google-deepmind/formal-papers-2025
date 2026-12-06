module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Hull, Marcus Michelen, Corrine
   Yap, "On random locally flat-foldable origami", arXiv:2502.04279,
   https://arxiv.org/abs/2502.04279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Combinatorics.OrigamiFlatFold.FaceFlip
public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertex
public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertexBounds
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.HittingTimeMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Flat Origami, Markov Chain Mixing, Gibbs Fields, and Face Flips

Formalizes the background theorems and structural lemmas in Section 2 (`\label{sec:background}`) of
Hull, Michelen, and Yap (`arXiv:2502.04279`):

- **Flat origami (`\label{subsec:origami}`)**: Kawasaki's theorem (`\label{thm:kawasaki}`),
  Maekawa's theorem (`\label{thm:maekawa}`), the Big-Little-Big theorem (`\label{thm:blb}`),
  face flips `OrigamiFlatFold.faceFlip`, flippable faces `OrigamiFlatFold.IsFlippableFace`, and
  the origami flip graph `OrigamiFlatFold.origamiFlipGraph`.
- **Markov chain mixing (`\label{subsec:prob}`)**: spectral gap mixing bounds
  (`\label{thm:mixing-via-spectral}`), two-measure Dirichlet form comparison
  (`\label{lem:comparison}`), induced Markov chains (`\label{def:induced-chain}`), and the
  Peres--Sousi hitting-time / mixing-time equivalence (`\label{thm:hitting-time}`).
- **Uniformly random locally flat-foldable Gibbs measures (`\label{subsec:gibbs}`)**: finite
  crease-pattern Gibbs structures `FinCreasePattern` and the domain Markov (DLR) property
  (`\label{lem:DLR}`, with explicit boundary shielding `boundaryEdges S ⊆ T`).
- **The face-flip Markov chain (`\label{subsec:face-flip}`)**: reversibility and uniform
  stationarity of `OrigamiFlatFold.faceFlipMatrix` and `O(d log d)` mixing of the lazy random walk
  on the `d`-dimensional hypercube (`\label{thm:hypercube-mixing}`).

## Main declarations

- `Papers.arxiv_2502_04279.kawasaki_iff`,
  `Papers.arxiv_2502_04279.kawasaki_printed_exponent_counterexample`,
  `Papers.arxiv_2502_04279.maekawa_sum_toInt`,
  `Papers.arxiv_2502_04279.big_little_big`.
- `Papers.arxiv_2502_04279.mixingTime_spectral_bounds`,
  `Papers.arxiv_2502_04279.dirichlet_spectralGap_comparison`,
  `Papers.arxiv_2502_04279.peres_sousi_hitting_mixing`.
- `Papers.arxiv_2502_04279.FinCreasePattern`,
  `Papers.arxiv_2502_04279.FinCreasePattern.IsLocallyValid`,
  `Papers.arxiv_2502_04279.FinCreasePattern.dlr_domain_markov`,
  `Papers.arxiv_2502_04279.stampFinCreasePattern`,
  `Papers.arxiv_2502_04279.dlr_unshielded_stampGrid_counterexample`.
- `Papers.arxiv_2502_04279.faceFlip_reversible_uniform`,
  `Papers.arxiv_2502_04279.faceFlip_stationary_uniform`,
  `Papers.arxiv_2502_04279.hypercube_lazy_walk_mixing`.

## Source correspondence

- `\label{thm:kawasaki}`: `kawasaki_iff`
- `\label{thm:maekawa}`: `maekawa_sum_toInt`
- `\label{thm:blb}`: `big_little_big`
- `\label{thm:mixing-via-spectral}`: `mixingTime_spectral_bounds`
- `\label{lem:comparison}`: `dirichlet_spectralGap_comparison`
- `\label{def:induced-chain}`: `Matrix.inducedChain`
- `\label{thm:hitting-time}`: `peres_sousi_hitting_mixing`
- `\label{lem:DLR}`: `FinCreasePattern.dlr_domain_markov`
- `\label{subsec:face-flip}` Lemma: `faceFlip_reversible_uniform`, `faceFlip_stationary_uniform`
- `\label{thm:hypercube-mixing}`: `hypercube_lazy_walk_mixing`

## Formalization notes

- In `\label{thm:kawasaki}` (`main.tex:225`), the alternating sign is printed as `(-1)^n` rather
  than `(-1)^i` (`kawasaki_printed_exponent_counterexample`); `kawasaki_iff` uses `(-1)^i`.
- In `\label{lem:DLR}` (`main.tex:378-380`), the conditioning subset `T ⊆ E \ S` must contain the
  vertex-interaction boundary `boundaryEdges S` of `S` (`dlr_unshielded_stampGrid_counterexample`).
-/

public section

namespace Papers.arxiv_2502_04279

open Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 2.1 Flat origami preliminaries -/

/-- **Kawasaki's theorem** (`\label{thm:kawasaki}`): a single-vertex crease pattern with `2 * n`
consecutive sector angles `α` is locally flat-foldable if and only if its alternating angle sum
`∑ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) • α i` vanishes. -/
theorem kawasaki_iff {R : Type*} [AddCommGroup R] {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) :
    IsLocallyFlatFoldable hn α ↔ ∑ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) • α i = 0 :=
  isLocallyFlatFoldable_iff_satisfiesKawasaki hn α

/-- **Kawasaki's theorem with geometric MV realization** (`\label{thm:kawasaki}`, `main.tex:225`):
for any positive sector angle sequence `α`, local flat-foldability together with existence of a
geometrically flat-foldable MV assignment `σ` (`IsFoldableFlatVertex hn α σ`) holds if and only if
the alternating angle sum `∑ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) • α i` vanishes. -/
theorem kawasaki_exists_valid_mv_iff {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R}
    (hpos : IsPositiveAngleSeq α) :
    (IsLocallyFlatFoldable hn α ∧ ∃ σ : MVAssignment (Fin (2 * n)), IsFoldableFlatVertex hn α σ) ↔
      ∑ i : Fin (2 * n), (-1 : ℤ) ^ (i : ℕ) • α i = 0 := by
  classical
  rw [kawasaki_iff hn α]
  refine ⟨fun h ↦ h.1, fun hsum ↦ ⟨hsum, ?_⟩⟩
  have hK : SatisfiesKawasaki α := by
    rwa [satisfiesKawasaki_iff, alternatingAngleSum_def]
  have hcnt : 0 < flatVertexFoldCount hn α :=
    lt_of_lt_of_le (pow_pos (by decide : 0 < 2) n) (two_pow_le_flatVertexFoldCount hn hpos hK)
  rw [flatVertexFoldCount_eq_card_filter, Finset.card_pos] at hcnt
  obtain ⟨σ, hσ⟩ := hcnt
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-- Counterexample to the literal `(-1)^n` exponent in `main.tex:225` (`\label{thm:kawasaki}`):
the degree-6 equal-angle vertex `C_6` (`n = 3`, `α i = 60` degrees, summing to `360`) is locally
flat-foldable with `∑ i, (-1)^i • α i = 0`, while `∑ i, (-1)^n • α i = -360 ≠ 0`. -/
theorem kawasaki_printed_exponent_counterexample :
    let α : Fin (2 * 3) → ℤ := fun _ ↦ 60
    IsPositiveAngleSeq α ∧ (∑ i : Fin (2 * 3), α i = 360) ∧
      IsLocallyFlatFoldable (by omega : 0 < 3) α ∧
      (∑ i : Fin (2 * 3), (-1 : ℤ) ^ (3 : ℕ) • α i) ≠ 0 := by
  refine ⟨fun _ ↦ by norm_num, by decide, ?_, by decide⟩
  rw [kawasaki_iff]; decide

/-- **Maekawa's theorem** (`\label{thm:maekawa}`): every geometrically flat-foldable MV assignment
`σ` on a positive Kawasaki single-vertex angle sequence `α` has crease-sign sum `±2`. -/
theorem maekawa_sum_toInt {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R} {σ : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α σ) :
    ∑ i : Fin (2 * n), (σ i).toInt = 2 ∨ ∑ i : Fin (2 * n), (σ i).toInt = -2 := by
  have hM := satisfiesMaekawa_of_isFoldableFlatVertex hn hpos hK hfold
  rwa [MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt] at hM

/-- **Big-Little-Big theorem** (`\label{thm:blb}`): if sector `i` has angle strictly smaller than
both adjacent sectors `i - 1` and `i + 1` around a flat-foldable vertex, then the two creases
bounding sector `i` must receive opposite mountain-valley signs. -/
theorem big_little_big {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R} {σ : MVAssignment (Fin (2 * n))}
    {i : Fin (2 * n)} (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α σ)
    (hlt_pred : α i < α (cyclicPred (by omega) i))
    (hlt_succ : α i < α (cyclicSucc (by omega) i)) :
    σ i ≠ σ (cyclicSucc (by omega) i) :=
  apply_ne_cyclicSucc_of_isStrictLocalMin hn hpos hK hfold ⟨hlt_pred, hlt_succ⟩

/-! ### 2.2 Markov chain spectral bounds, Dirichlet comparison, and Peres--Sousi -/

/-- **Mixing time via spectral gap** (`\label{thm:mixing-via-spectral}`): for a finite,
irreducible, lazy (`1 / 2 ≤ P x x`), reversible Markov chain `(P, π)` and `0 < ε ≤ 1`,
`(1 / γ - 1) * log (1 / (2 * ε)) ≤ t_mix(ε) ≤ (1 / γ) * log (1 / (ε * π_min))` where
`γ = P.spectralGap`. -/
theorem mixingTime_spectral_bounds {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hLazy : ∀ x : S, 1 / 2 ≤ P x x)
    (hRev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    have : Nonempty S := hπ.nonempty
    ((1 / P.spectralGap - 1) * Real.log (1 / (2 * ε)) ≤ (P.mixingTime π ε : ℝ)) ∧
      ((P.mixingTime π ε : ℝ) ≤
        (1 / P.spectralGap) * Real.log (1 / (ε * Finset.univ.inf' Finset.univ_nonempty π))) := by
  have : Nonempty S := hπ.nonempty
  have hπ_pos : ∀ x : S, 0 < π x :=
    hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hRev.isStationaryMeasure hP)
  have hAp : P.IsAperiodic := by
    intro x
    refine ⟨0, fun k _ ↦ ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hx_pos : 0 < P x x := lt_of_lt_of_le (by norm_num) (hLazy x)
      exact lt_of_lt_of_le (mul_pos (ih (Nat.zero_le k)) hx_pos)
        (Finset.single_le_sum (fun z _ ↦ mul_nonneg ((hP.pow k).nonneg x z) (hP.nonneg z x))
          (Finset.mem_univ x))
  have hPrim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hIrr, hAp⟩
  have hgap_eq : P.absSpectralGap = P.spectralGap :=
    Matrix.absSpectralGap_eq_spectralGap_of_half_le_diag hP hRev hπ hπ_pos hLazy
  have hrel_eq : P.relaxationTime = 1 / P.spectralGap := by
    rw [Matrix.relaxationTime_def, hgap_eq]
  have hlow := Matrix.relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime hP hPrim hRev hπ hε0
  have hup :=
    Matrix.mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one hP hPrim hRev hπ hε0 hε1
  rw [hrel_eq, one_div] at hlow hup
  refine ⟨?_, ?_⟩
  · simpa only [one_div] using hlow
  · simpa only [one_div] using hup

/-- **Dirichlet form spectral gap comparison** (`\label{lem:comparison}`): if `P` and `Q` are
reversible Markov chains on `S` with strictly positive stationary distributions `πP`, `πQ` and
`Q.dirichletEnergy πQ f ≤ α * P.dirichletEnergy πP f` for all `f` (`0 ≤ α`), then
`Q.spectralGap ≤ (max_x πP x / πQ x) * α * P.spectralGap`. -/
theorem dirichlet_spectralGap_comparison {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hP : IsStochasticMatrix P) (hPrev : IsReversibleMeasure P πP)
    (hπP_prob : IsProbDist πP) (hπP : ∀ x, 0 < πP x)
    (hQ : IsStochasticMatrix Q) (hQrev : IsReversibleMeasure Q πQ)
    (hπQ_prob : IsProbDist πQ) (hπQ : ∀ x, 0 < πQ x)
    (hdir : ∀ f : S → ℝ, Q.dirichletEnergy πQ f ≤ α * P.dirichletEnergy πP f) :
    Q.spectralGap ≤
      (Finset.univ.sup' Finset.univ_nonempty fun x : S ↦ πP x / πQ x) * α * P.spectralGap :=
  Matrix.spectralGap_le_sup'_div_mul_of_dirichletEnergy_le hα hP hPrev hπP_prob hπP
    hQ hQrev hπQ_prob hπQ hdir

/-- **Peres--Sousi hitting-time / mixing-time equivalence** (`\label{thm:hitting-time}`): for any
`α ∈ (0, 1 / 2)`, there exists `C > 0` depending only on `α` such that every finite irreducible
lazy reversible Markov chain has finite `maxHittingTime` and satisfies
`(1 / C) * (maxHittingTime P hP π α).toReal ≤ P.mixingTime π (1 / 4)` and
`P.mixingTime π (1 / 4) ≤ C * (maxHittingTime P hP π α).toReal`. -/
theorem peres_sousi_hitting_mixing.{u} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ {S : Type u} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
      (hP : IsStochasticMatrix P), P.IsIrreducible → (∀ x : S, 1 / 2 ≤ P x x) →
      IsReversibleMeasure P π → IsProbDist π →
      PaperLib.Probability.MarkovChain.maxHittingTime P hP π α ≠ ⊤ ∧
      (1 / C) * (PaperLib.Probability.MarkovChain.maxHittingTime P hP π α).toReal ≤
        (P.mixingTime π (1 / 4) : ℝ) ∧
      (P.mixingTime π (1 / 4) : ℝ) ≤
        C * (PaperLib.Probability.MarkovChain.maxHittingTime P hP π α).toReal :=
  PaperLib.Probability.MarkovChain.hittingTime_mixingTime_equiv.{u} hα0 hα1

/-! ### 2.3 Gibbs measure and domain Markov property (`\label{lem:DLR}`) -/

/-- A finite crease pattern with edge set `E`, vertex set `V`, incident edge sets `incEdges v`,
and local flat-foldability predicates `localValid v` depending only on the edges in `incEdges v`. -/
structure FinCreasePattern (E V : Type*) where
  /-- Edges incident to each vertex `v : V`. -/
  incEdges : V → Finset E
  /-- Local flat-foldability indicator at vertex `v : V`. -/
  localValidBool : V → MVAssignment E → Bool
  /-- `localValidBool v σ` depends only on `σ` restricted to `incEdges v`. -/
  localValid_depends : ∀ (v : V) (σ τ : MVAssignment E),
    (∀ e ∈ incEdges v, σ e = τ e) → localValidBool v σ = localValidBool v τ

namespace FinCreasePattern

variable {E V : Type*}

/-- Local flat-foldability predicate at vertex `v : V`. -/
@[expose] def localValid (C : FinCreasePattern E V) (v : V) (σ : MVAssignment E) : Prop :=
  C.localValidBool v σ = true

lemma localValid_iff (C : FinCreasePattern E V) (v : V) (σ : MVAssignment E) :
    C.localValid v σ ↔ C.localValidBool v σ = true := Iff.rfl

/-- Global local flat-foldability of `σ : MVAssignment E`: `localValid v σ` holds at every vertex
`v : V`. -/
@[expose] def IsLocallyValid (C : FinCreasePattern E V) (σ : MVAssignment E) : Prop :=
  ∀ v : V, C.localValid v σ

lemma isLocallyValid_def (C : FinCreasePattern E V) (σ : MVAssignment E) :
    C.IsLocallyValid σ = ∀ v : V, C.localValid v σ := rfl

lemma isLocallyValid_iff (C : FinCreasePattern E V) (σ : MVAssignment E) :
    C.IsLocallyValid σ ↔ ∀ v : V, C.localValid v σ := Iff.rfl

/-- The edge neighborhood `N(S)` of `S : Finset E`: all edges belonging to `incEdges v` for at
least one vertex `v` incident to `S`. -/
@[expose] def edgeNeighborhood [Fintype V] [DecidableEq E] (C : FinCreasePattern E V)
    (S : Finset E) : Finset E :=
  Finset.univ.biUnion fun v : V ↦ if (C.incEdges v ∩ S).Nonempty then C.incEdges v else ∅

lemma edgeNeighborhood_def [Fintype V] [DecidableEq E] (C : FinCreasePattern E V) (S : Finset E) :
    C.edgeNeighborhood S =
      Finset.univ.biUnion fun v : V ↦ if (C.incEdges v ∩ S).Nonempty then C.incEdges v else ∅ :=
  rfl

@[simp, grind =]
lemma mem_edgeNeighborhood [Fintype V] [DecidableEq E] (C : FinCreasePattern E V) (S : Finset E)
    (e : E) :
    e ∈ C.edgeNeighborhood S ↔ ∃ v : V, (C.incEdges v ∩ S).Nonempty ∧ e ∈ C.incEdges v := by
  simp only [edgeNeighborhood_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩
    split_ifs at hv with hne
    · exact ⟨v, hne, hv⟩
    · simp at hv
  · rintro ⟨v, hne, he⟩
    refine ⟨v, ?_⟩
    simp [hne, he]

/-- The exterior boundary `N(S) \ S` of an edge subset `S`. -/
@[expose] def boundaryEdges [Fintype V] [DecidableEq E] (C : FinCreasePattern E V) (S : Finset E) :
    Finset E :=
  C.edgeNeighborhood S \ S

lemma boundaryEdges_def [Fintype V] [DecidableEq E] (C : FinCreasePattern E V) (S : Finset E) :
    C.boundaryEdges S = C.edgeNeighborhood S \ S := rfl

section DLR

variable [Fintype E] [DecidableEq E]

/-- Number of locally valid configurations `σ : MVAssignment E` agreeing with `τ` on `A`. -/
noncomputable def validCountOn (C : FinCreasePattern E V) (A : Finset E)
    (τ : MVAssignment E) : ℕ :=
  (@Finset.filter (MVAssignment E)
    (fun σ : MVAssignment E ↦ C.IsLocallyValid σ ∧ ∀ e ∈ A, σ e = τ e)
    (Classical.decPred _) Finset.univ).card

private lemma validCountOn_def (C : FinCreasePattern E V) (A : Finset E)
    (τ : MVAssignment E) :
    C.validCountOn A τ =
      (@Finset.filter (MVAssignment E)
        (fun σ : MVAssignment E ↦ C.IsLocallyValid σ ∧ ∀ e ∈ A, σ e = τ e)
        (Classical.decPred _) Finset.univ).card :=
  rfl

/-- **Domain Markov (DLR) property** (`\label{lem:DLR}`): for a uniformly random locally valid MV
assignment `σ` on a finite crease pattern `C`, if `S ⊆ E` and `T ⊆ E \ S` contains the interaction
boundary `C.boundaryEdges S`, then conditioning on `σ|_T = τ_T` gives the same conditional
distribution for `σ|_S` as conditioning only on `σ|_{T ∩ N(S)} = τ_T|_{T ∩ N(S)}`. -/
theorem dlr_domain_markov [Fintype V] (C : FinCreasePattern E V) {S T : Finset E}
    (hdisj : Disjoint S T) (hbnd : C.boundaryEdges S ⊆ T)
    (τS τT : MVAssignment E) (hpos : 0 < C.validCountOn T τT) :
    (C.validCountOn (S ∪ T) (fun e ↦ if e ∈ S then τS e else τT e) : ℝ) /
        (C.validCountOn T τT : ℝ) =
      (C.validCountOn (S ∪ (T ∩ C.edgeNeighborhood S))
        (fun e ↦ if e ∈ S then τS e else τT e) : ℝ) /
        (C.validCountOn (T ∩ C.edgeNeighborhood S) τT : ℝ) := by
  classical
  let τ : MVAssignment E := fun e ↦ if e ∈ S then τS e else τT e
  let E_in : Finset E := S ∪ (T ∩ C.edgeNeighborhood S)
  let E_out : Finset E := E_inᶜ
  have hE_out_disj_S : Disjoint E_out S := by
    rw [Finset.disjoint_left]
    intro e he_out he_S
    exact Finset.mem_compl.mp he_out (Finset.mem_union_left _ he_S)
  have hV_split : ∀ v : V,
      ((C.incEdges v ∩ S).Nonempty → C.incEdges v ⊆ E_in) ∧
      (¬ (C.incEdges v ∩ S).Nonempty → Disjoint (C.incEdges v) S) := by
    intro v
    refine ⟨fun hne e he ↦ ?_, fun hnot ↦ ?_⟩
    · by_cases heS : e ∈ S
      · exact Finset.mem_union_left _ heS
      · have he_bnd : e ∈ C.boundaryEdges S :=
          Finset.mem_sdiff.mpr ⟨(C.mem_edgeNeighborhood S e).mpr ⟨v, hne, he⟩, heS⟩
        exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hbnd he_bnd, (C.mem_edgeNeighborhood S e).mpr ⟨v, hne, he⟩⟩)
    · rw [Finset.disjoint_left]
      intro e hev heS
      exact hnot ⟨e, Finset.mem_inter.mpr ⟨hev, heS⟩⟩
  let splice : MVAssignment E → MVAssignment E → MVAssignment E :=
    fun σ₁ σ₂ e ↦ if e ∈ E_in then σ₁ e else σ₂ e
  have hsplice_valid (α β : MVAssignment E) (hα : C.IsLocallyValid α)
      (hβ : C.IsLocallyValid β) (hagree : ∀ e ∈ T ∩ C.edgeNeighborhood S, α e = β e) :
      C.IsLocallyValid (splice α β) := by
    intro v
    change C.localValidBool v (splice α β) = true
    by_cases hne : (C.incEdges v ∩ S).Nonempty
    · rw [C.localValid_depends v (splice α β) α]
      · exact hα v
      · intro e he
        have he_in : e ∈ E_in := (hV_split v).1 hne he
        simp [splice, he_in]
    · rw [C.localValid_depends v (splice α β) β]
      · exact hβ v
      · intro e he
        have he_not_S : e ∉ S := Finset.disjoint_left.mp ((hV_split v).2 hne) he
        by_cases he_in : e ∈ E_in
        · have he_TN : e ∈ T ∩ C.edgeNeighborhood S := by
            rcases Finset.mem_union.mp he_in with hS | hTN
            · exact absurd hS he_not_S
            · exact hTN
          simp [splice, he_in, hagree e he_TN]
        · simp [splice, he_in]
  let A_ST := Finset.univ.filter fun σ : MVAssignment E ↦
    C.IsLocallyValid σ ∧ ∀ e ∈ S ∪ T, σ e = τ e
  let A_TN := Finset.univ.filter fun σ : MVAssignment E ↦
    C.IsLocallyValid σ ∧ ∀ e ∈ T ∩ C.edgeNeighborhood S, σ e = τT e
  let A_Ein := Finset.univ.filter fun σ : MVAssignment E ↦
    C.IsLocallyValid σ ∧ ∀ e ∈ E_in, σ e = τ e
  let A_T := Finset.univ.filter fun σ : MVAssignment E ↦
    C.IsLocallyValid σ ∧ ∀ e ∈ T, σ e = τT e
  have hcard : (A_ST ×ˢ A_TN).card = (A_Ein ×ˢ A_T).card := by
    refine Finset.card_bij (fun p _ ↦ (splice p.1 p.2, splice p.2 p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨_, h1v, h1e⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, h2v, h2e⟩
      have hagree : ∀ e ∈ T ∩ C.edgeNeighborhood S, p.1 e = p.2 e := by
        intro e he
        have heT : e ∈ T := (Finset.mem_inter.mp he).1
        have heS : e ∉ S := Finset.disjoint_right.mp hdisj heT
        rw [h1e e (Finset.mem_union_right _ heT), h2e e he]
        simp [τ, heS]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hsplice_valid p.1 p.2 h1v h2v hagree, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hsplice_valid p.2 p.1 h2v h1v (fun e he ↦ (hagree e he).symm), ?_⟩⟩
      · intro e he
        have heST : e ∈ S ∪ T := by
          rcases Finset.mem_union.mp he with hS | hTN
          · exact Finset.mem_union_left _ hS
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hTN).1
        simp [splice, he, h1e e heST]
      · intro e heT
        have heS : e ∉ S := Finset.disjoint_right.mp hdisj heT
        by_cases he_in : e ∈ E_in
        · have heTN : e ∈ T ∩ C.edgeNeighborhood S := by
            rcases Finset.mem_union.mp he_in with hS | hTN
            · exact absurd hS heS
            · exact hTN
          simp [splice, he_in, h2e e heTN]
        · have heST : e ∈ S ∪ T := Finset.mem_union_right _ heT
          simp [splice, he_in, h1e e heST, τ, heS]
    · intro p _ q _ hpq
      have h1 := congrArg Prod.fst hpq
      have h2 := congrArg Prod.snd hpq
      ext e
      · by_cases he : e ∈ E_in
        · simpa [splice, he] using congrFun h1 e
        · simpa [splice, he] using congrFun h2 e
      · by_cases he : e ∈ E_in
        · simpa [splice, he] using congrFun h2 e
        · simpa [splice, he] using congrFun h1 e
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_filter.mp hq1 with ⟨_, h1v, h1e⟩
      rcases Finset.mem_filter.mp hq2 with ⟨_, h2v, h2e⟩
      have hagree : ∀ e ∈ T ∩ C.edgeNeighborhood S, q.1 e = q.2 e := by
        intro e he
        have heT : e ∈ T := (Finset.mem_inter.mp he).1
        have heS : e ∉ S := Finset.disjoint_right.mp hdisj heT
        have he_in : e ∈ E_in := Finset.mem_union_right _ he
        rw [h1e e he_in, h2e e heT]
        simp [τ, heS]
      refine ⟨(splice q.1 q.2, splice q.2 q.1), Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsplice_valid q.1 q.2 h1v h2v hagree, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hsplice_valid q.2 q.1 h2v h1v (fun e he ↦ (hagree e he).symm), ?_⟩⟩, ?_⟩
      · intro e he
        by_cases he_in : e ∈ E_in
        · simp [splice, he_in, h1e e he_in]
        · have heT : e ∈ T := by
            rcases Finset.mem_union.mp he with hS | hT
            · exact absurd (Finset.mem_union_left _ hS) he_in
            · exact hT
          have heS : e ∉ S := Finset.disjoint_right.mp hdisj heT
          simp [splice, he_in, h2e e heT, τ, heS]
      · intro e he
        have he_in : e ∈ E_in := Finset.mem_union_right _ he
        simp [splice, he_in, h2e e (Finset.mem_inter.mp he).1]
      · ext e
        · by_cases he : e ∈ E_in <;> simp [splice, he]
        · by_cases he : e ∈ E_in <;> simp [splice, he]
  rw [Finset.card_product, Finset.card_product] at hcard
  have hT_le_TN : A_T.card ≤ A_TN.card := by
    refine Finset.card_le_card fun σ hσ ↦ ?_
    rcases Finset.mem_filter.mp hσ with ⟨_, hv, he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv,
      fun e heTN ↦ he e (Finset.mem_inter.mp heTN).1⟩
  have hv_ST : C.validCountOn (S ∪ T) τ = A_ST.card := by
    rw [validCountOn_def]; congr 1; ext σ; simp [A_ST]
  have hv_T : C.validCountOn T τT = A_T.card := by
    rw [validCountOn_def]; congr 1; ext σ; simp [A_T]
  have hv_Ein : C.validCountOn E_in τ = A_Ein.card := by
    rw [validCountOn_def]; congr 1; ext σ; simp [A_Ein]
  have hv_TN : C.validCountOn (T ∩ C.edgeNeighborhood S) τT = A_TN.card := by
    rw [validCountOn_def]; congr 1; ext σ; simp [A_TN]
  have hT_pos : 0 < A_T.card := by
    rwa [← hv_T]
  have hTN_ne : (A_TN.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le hT_pos hT_le_TN))
  have hT_ne : (A_T.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hT_pos)
  change (C.validCountOn (S ∪ T) τ : ℝ) / (C.validCountOn T τT : ℝ) =
    (C.validCountOn E_in τ : ℝ) / (C.validCountOn (T ∩ C.edgeNeighborhood S) τT : ℝ)
  rw [hv_ST, hv_T, hv_Ein, hv_TN, div_eq_div_iff hT_ne hTN_ne]
  exact_mod_cast hcard

/-- **Domain Markov (DLR) property in terms of `uniformDist`** (`\label{lem:DLR}`): under the
uniform probability distribution `π = uniformDist (Subtype C.IsLocallyValid)`, conditioning on
`σ|_T = τT` gives the same conditional probability for `σ|_S = τS|_S` as conditioning only on
`σ|_{T ∩ N(S)} = τT|_{T ∩ N(S)}`. -/
theorem dlr_domain_markov_uniformDist [Fintype V] (C : FinCreasePattern E V)
    [DecidablePred C.IsLocallyValid] {S T : Finset E}
    (hdisj : Disjoint S T) (hbnd : C.boundaryEdges S ⊆ T)
    (τS τT : MVAssignment E) (hpos : 0 < C.validCountOn T τT) :
    let π := uniformDist (Subtype C.IsLocallyValid)
    let τ : MVAssignment E := fun e ↦ if e ∈ S then τS e else τT e
    (∑ σ : Subtype C.IsLocallyValid, if ∀ e ∈ S ∪ T, σ.1 e = τ e then π σ else 0) /
        (∑ σ : Subtype C.IsLocallyValid, if ∀ e ∈ T, σ.1 e = τT e then π σ else 0) =
      (∑ σ : Subtype C.IsLocallyValid,
          if ∀ e ∈ S ∪ (T ∩ C.edgeNeighborhood S), σ.1 e = τ e then π σ else 0) /
        (∑ σ : Subtype C.IsLocallyValid,
          if ∀ e ∈ T ∩ C.edgeNeighborhood S, σ.1 e = τT e then π σ else 0) := by
  classical
  intro π τ
  have hcnt : ∀ (A : Finset E) (ρ : MVAssignment E),
      C.validCountOn A ρ =
        (Finset.univ.filter fun σ : MVAssignment E ↦
          C.IsLocallyValid σ ∧ ∀ e ∈ A, σ e = ρ e).card := fun A ρ ↦ by
    rw [validCountOn_def]; congr 1; ext σ; simp
  have hsum : ∀ (A : Finset E) (ρ : MVAssignment E),
      (∑ σ : Subtype C.IsLocallyValid, if ∀ e ∈ A, σ.1 e = ρ e then π σ else 0) =
        (C.validCountOn A ρ : ℝ) * (Fintype.card (Subtype C.IsLocallyValid) : ℝ)⁻¹ := by
    intro A ρ
    simp_rw [π, uniformDist_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1; exact_mod_cast (by
      rw [hcnt A ρ]
      refine Finset.card_bij (fun σ _ ↦ σ.1)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun σ hσ ↦ ⟨⟨σ, (Finset.mem_filter.mp hσ).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.2⟩, rfl⟩))
  have hcard_pos : 0 < Fintype.card (Subtype C.IsLocallyValid) := by
    rw [hcnt T τT, Finset.card_pos] at hpos
    obtain ⟨σ, hσ⟩ := hpos
    exact Fintype.card_pos_iff.mpr ⟨⟨σ, (Finset.mem_filter.mp hσ).2.1⟩⟩
  have hinv_ne : ((Fintype.card (Subtype C.IsLocallyValid) : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne')
  rw [hsum, hsum, hsum, hsum, mul_div_mul_right _ _ hinv_ne, mul_div_mul_right _ _ hinv_ne]
  exact C.dlr_domain_markov hdisj hbnd τS τT hpos

end DLR

end FinCreasePattern

private def stampIncEdges (m n : ℕ) (v : Fin (m - 1) × Fin (n - 1)) : Finset (StampCrease m n) :=
  { .horiz v.1 ⟨v.2.1, Nat.lt_of_lt_of_le v.2.2 (Nat.sub_le n 1)⟩,
    .vert ⟨v.1.1, Nat.lt_of_lt_of_le v.1.2 (Nat.sub_le m 1)⟩ v.2,
    .horiz v.1 ⟨v.2.1 + 1, Nat.add_lt_of_lt_sub v.2.2⟩,
    .vert ⟨v.1.1 + 1, Nat.add_lt_of_lt_sub v.1.2⟩ v.2 }

/-- Canonical `FinCreasePattern` structure on the `m × n` square grid `StampCrease m n`, with
interior vertices `Fin (m - 1) × Fin (n - 1)` and local Maekawa validity at each vertex. -/
def stampFinCreasePattern (m n : ℕ) :
    FinCreasePattern (StampCrease m n) (Fin (m - 1) × Fin (n - 1)) where
  incEdges := stampIncEdges m n
  localValidBool v σ := decide (stampVertexMV σ v.1 v.2).SatisfiesMaekawa
  localValid_depends v σ τ h := by
    have h_eq : stampVertexMV σ v.1 v.2 = stampVertexMV τ v.1 v.2 := by
      ext i
      rcases i with ⟨k, hk⟩
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl
      · change stampVertexMV σ v.1 v.2 0 = stampVertexMV τ v.1 v.2 0
        rw [stampVertexMV_zero, stampVertexMV_zero]
        exact h _ (by simp [stampIncEdges])
      · change stampVertexMV σ v.1 v.2 1 = stampVertexMV τ v.1 v.2 1
        rw [stampVertexMV_one, stampVertexMV_one]
        exact h _ (by simp [stampIncEdges])
      · change stampVertexMV σ v.1 v.2 2 = stampVertexMV τ v.1 v.2 2
        rw [stampVertexMV_two, stampVertexMV_two]
        exact h _ (by simp [stampIncEdges])
      · change stampVertexMV σ v.1 v.2 3 = stampVertexMV τ v.1 v.2 3
        rw [stampVertexMV_three, stampVertexMV_three]
        exact h _ (by simp [stampIncEdges])
    rw [h_eq]

@[simp]
lemma mem_stampFinCreasePattern_incEdges {m n : ℕ} (v : Fin (m - 1) × Fin (n - 1))
    (e : StampCrease m n) :
    e ∈ (stampFinCreasePattern m n).incEdges v ↔
      e = .horiz v.1 ⟨v.2.1, by omega⟩ ∨
      e = .vert ⟨v.1.1, by omega⟩ v.2 ∨
      e = .horiz v.1 ⟨v.2.1 + 1, by omega⟩ ∨
      e = .vert ⟨v.1.1 + 1, by omega⟩ v.2 := by
  simp [stampFinCreasePattern, stampIncEdges]

lemma isLocallyValid_stampFinCreasePattern {m n : ℕ} (σ : MVAssignment (StampCrease m n)) :
    (stampFinCreasePattern m n).IsLocallyValid σ ↔ IsLocallyMaekawaGrid σ := by
  simp only [FinCreasePattern.IsLocallyValid, FinCreasePattern.localValid, stampFinCreasePattern,
    decide_eq_true_eq]
  exact ⟨fun h r c ↦ h (r, c), fun h ⟨r, c⟩ ↦ h r c⟩

/-- Counterexample on the `2 × 3` square grid `S_{2,3}` showing that `boundaryEdges S ⊆ T` is
necessary in `\label{lem:DLR}` (`main.tex:378-380`): taking `S` to be the three outer creases at
vertex `(0, 0)` and `T` to be the three outer creases at `(0, 1)` (leaving the shared crease
`horiz 0 1` outside `S ∪ T`), we have `Disjoint S T`, `T ∩ edgeNeighborhood S = ∅`, and
`0 < validCountOn T τT`, yet conditioning on `σ|_T = τT` gives conditional probability `0` whereas
conditioning on `σ|_{T ∩ N(S)}` gives `1 / 8 ≠ 0`. -/
theorem dlr_unshielded_stampGrid_counterexample :
    let C := stampFinCreasePattern 2 3
    let S : Finset (StampCrease 2 3) := {.horiz 0 0, .vert 0 0, .vert 1 0}
    let T : Finset (StampCrease 2 3) := {.horiz 0 2, .vert 0 1, .vert 1 1}
    let τS : MVAssignment (StampCrease 2 3) := fun _ ↦ .mountain
    let τT : MVAssignment (StampCrease 2 3) := fun _ ↦ .valley
    Disjoint S T ∧ T ∩ C.edgeNeighborhood S = ∅ ∧ 0 < C.validCountOn T τT ∧
      (C.validCountOn (S ∪ T) (fun e ↦ if e ∈ S then τS e else τT e) : ℝ) /
          (C.validCountOn T τT : ℝ) ≠
        (C.validCountOn (S ∪ (T ∩ C.edgeNeighborhood S))
          (fun e ↦ if e ∈ S then τS e else τT e) : ℝ) /
          (C.validCountOn (T ∩ C.edgeNeighborhood S) τT : ℝ) := by
  intro C S T τS τT
  have hcount (A : Finset (StampCrease 2 3)) (τ : MVAssignment (StampCrease 2 3)) :
      C.validCountOn A τ =
        (Finset.univ.filter fun σ : MVAssignment (StampCrease 2 3) ↦
          IsLocallyMaekawaGrid σ ∧ ∀ e ∈ A, σ e = τ e).card := by
    rw [FinCreasePattern.validCountOn_def]
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C,
      isLocallyValid_stampFinCreasePattern]
  have hdisj : Disjoint S T := by decide
  have hinter : T ∩ C.edgeNeighborhood S = ∅ := by
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and,
      FinCreasePattern.mem_edgeNeighborhood]
    rintro heT ⟨v, ⟨x, hx⟩, hev⟩
    revert e v x heT hx hev; decide
  have hcT : C.validCountOn T τT = 4 := by rw [hcount]; decide
  have hcST : C.validCountOn (S ∪ T) (fun e ↦ if e ∈ S then τS e else τT e) = 0 := by
    rw [hcount]; decide
  have hcS : C.validCountOn (S ∪ ∅) (fun e ↦ if e ∈ S then τS e else τT e) = 4 := by
    rw [hcount]; decide
  have hc0 : C.validCountOn ∅ τT = 32 := by rw [hcount]; decide
  refine ⟨hdisj, hinter, by omega, ?_⟩
  rw [hinter, hcT, hcST, hcS, hc0]
  norm_num

/-! ### 2.4 Face-flip Markov chain and hypercube mixing -/

/-- **Reversibility of the face-flip Markov chain** (`\label{subsec:face-flip}`): for any finite
crease pattern, `faceFlipMatrix P boundary` satisfies detailed balance with respect to the
uniform distribution over all locally valid MV assignments. -/
theorem faceFlip_reversible_uniform {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F]
    (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E) :
    IsReversibleMeasure (faceFlipMatrix P boundary) (uniformDist (Subtype P)) :=
  isReversibleMeasure_faceFlipMatrix_uniformDist P boundary

/-- **Uniform stationarity of the face-flip Markov chain** (`\label{subsec:face-flip}`): for any
finite crease pattern with at least one face, `uniformDist (Subtype P)` is stationary for
`faceFlipMatrix P boundary`. -/
theorem faceFlip_stationary_uniform {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F]
    [Nonempty F] (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E) :
    IsStationaryMeasure (faceFlipMatrix P boundary) (uniformDist (Subtype P)) :=
  isStationaryMeasure_faceFlipMatrix_uniformDist P boundary

/-- **Mixing time of the lazy random walk on the `d`-dimensional hypercube**
(`\label{thm:hypercube-mixing}`): for `2 ≤ d`, the lazy simple random walk on `{0, 1}^d` mixes to
total-variation distance `1 / 4` in at most `5 * d * Real.log d` steps (`O(d log d)`). -/
theorem hypercube_lazy_walk_mixing {d : ℕ} (hd : 2 ≤ d) :
    ((coordFlipLazyMatrix d d).mixingTime (uniformDist (Fin d → Bool)) (1 / 4) : ℝ) ≤
      5 * (d : ℝ) * Real.log d :=
  mixingTime_coordFlipLazyMatrix_quarter_le hd le_rfl

end Papers.arxiv_2502_04279
