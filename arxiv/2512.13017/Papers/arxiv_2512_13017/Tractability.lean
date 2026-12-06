module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_13017.Basic

/-!
# Tractability, Scalar Dual Bisection, and Closed-Form Updates for Hinge-Proximal Steps

Epigraph reformulation, scalar dual maximization on `[0, 1]`, `O(log(1 / ε))` bisection oracle
complexity using the proximal operator of `h`, closed-form proximal updates for `h = 0`, and the
Polyak halfspace-projection specialization for convex feasibility problems in Rajoriya, Pradhan,
and Rajawat, *Hinge-Proximal Stochastic Gradient Methods for Convex Optimization with Functional
Constraints* (`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.affineHingePenalty`,
  `Papers.arxiv_2512_13017.isProper_affineHingePenalty`,
  `Papers.arxiv_2512_13017.convex_epigraph_affineHingePenalty`,
  `Papers.arxiv_2512_13017.lowerSemicontinuous_affineHingePenalty`,
  `Papers.arxiv_2512_13017.linearizedPenalty_eq_affineHingePenalty`,
  `Papers.arxiv_2512_13017.hingeProxStep_eq_proximalMap_affineHingePenalty`,
  `Papers.arxiv_2512_13017.affineHinge_moreauYosida_eq_iInf_slack`: the affine-hinge penalty
  `u ↦ h u + [⟪a, u⟫_ℝ + b]_+`, its regularity API, its identification with `linearizedPenalty`,
  and the epigraph slack-variable infimum identity.
* `Papers.arxiv_2512_13017.hingeDualObj`, `Papers.arxiv_2512_13017.hingeDualCandidate`,
  `Papers.arxiv_2512_13017.coe_hingeDualObj_eq_iInf`,
  `Papers.arxiv_2512_13017.hingeDualObj_le_primal`,
  `Papers.arxiv_2512_13017.hingeDualObj_le_moreauEnvelope`: the scalar dual objective `ϱ(λ)`
  via `TauCeti.moreauEnvelope h η`, its variational formula, and weak duality on `[0, 1]`.
* `Papers.arxiv_2512_13017.hasDerivAt_hingeDualObj`,
  `Papers.arxiv_2512_13017.continuous_hingeDualObj`,
  `Papers.arxiv_2512_13017.antitone_hingeDualDeriv`,
  `Papers.arxiv_2512_13017.concaveOn_hingeDualObj`,
  `Papers.arxiv_2512_13017.exists_isMaxOn_hingeDualObj`,
  `Papers.arxiv_2512_13017.proximalMap_affineHingePenalty_eq_hingeDualCandidate`,
  `Papers.arxiv_2512_13017.hingeDualObj_eq_moreauEnvelope`: differentiability, concavity,
  dual attainment on `[0, 1]`, primal recovery `prox_{η (h + [⟪a, ·⟫ + b]_+)}(z) =
  prox_{η h}(z - η λ⋆ a)`, and strong duality.
* `Papers.arxiv_2512_13017.hingeDualBisectionInterval`,
  `Papers.arxiv_2512_13017.hingeDualBisectionMid`,
  `Papers.arxiv_2512_13017.norm_hingeDualBisection_sub_proximalMap_le`,
  `Papers.arxiv_2512_13017.norm_hingeDualBisection_sub_proximalMap_le_of_log_le`: scalar
  bisection on `[0, 1]` querying one `TauCeti.proximalMap h η` evaluation per step with
  `η ‖a‖ / 2 ^ k` primal accuracy and `O(log(1 / ε))` iteration complexity.
* `Papers.arxiv_2512_13017.hingeDualClosedFormLam`,
  `Papers.arxiv_2512_13017.hingeDualObj_zero_reg`,
  `Papers.arxiv_2512_13017.isMaxOn_hingeDualClosedFormLam`,
  `Papers.arxiv_2512_13017.isMaxOn_hingeDualClosedFormLam_iff`,
  `Papers.arxiv_2512_13017.not_isMaxOn_hingeDualClosedFormLam_of_zero_of_pos`,
  `Papers.arxiv_2512_13017.proximalMap_affineHingePenalty_zero_reg`,
  `Papers.arxiv_2512_13017.hingeProxStep_zero_reg`: explicit quadratic dual objective and
  closed-form primal update when `h = 0`.
* `Papers.arxiv_2512_13017.feasibilityHingeProxStep_eq`,
  `Papers.arxiv_2512_13017.feasibilityHingeProxStep_eq_polyakProj`,
  `Papers.arxiv_2512_13017.feasibilityHingeProxStep_mem_linearizedHalfspace`,
  `Papers.arxiv_2512_13017.isMinOn_norm_sub_feasibilityHingeProxStep`: single-step Nested HPS
  feasibility update (`f = 0, h = 0, τ_t = 1, β_t = 1`) and Euclidean projection onto the
  linearized halfspace `{u | linearizedConstraint g dg j u x ≤ 0}`.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Section 3 (`\eqref{xupdate-sgd}`, lines 393–399) and Supplementary Section A `\label{tractable}`
  (`\eqref{hlincon}`, lines 1042–1049): `affineHingePenalty`,
  `linearizedPenalty_eq_affineHingePenalty`, `hingeProxStep_eq_proximalMap_affineHingePenalty`,
  `affineHinge_moreauYosida_eq_iInf_slack`.
* Supplementary Section A `\label{tractable}` (scalar dual `\varrho(\lambda)` and bisection,
  lines 1050–1057): `hingeDualObj`, `hingeDualCandidate`, `coe_hingeDualObj_eq_iInf`,
  `hingeDualObj_le_primal`, `hingeDualObj_le_moreauEnvelope`, `hasDerivAt_hingeDualObj`,
  `concaveOn_hingeDualObj`, `exists_isMaxOn_hingeDualObj`,
  `proximalMap_affineHingePenalty_eq_hingeDualCandidate`, `hingeDualObj_eq_moreauEnvelope`,
  `hingeDualBisectionInterval`, `hingeDualBisectionMid`,
  `norm_hingeDualBisection_sub_proximalMap_le`,
  `norm_hingeDualBisection_sub_proximalMap_le_of_log_le`.
* Supplementary Section A (`\eqref{closedform}`, lines 1058–1062): `hingeDualClosedFormLam`,
  `hingeDualObj_zero_reg`, `isMaxOn_hingeDualClosedFormLam`, `isMaxOn_hingeDualClosedFormLam_iff`,
  `proximalMap_affineHingePenalty_zero_reg`, `hingeProxStep_zero_reg`.
* Supplementary Section D (`N-HPS for Feasibility Problems`, lines 1115–1128):
  `feasibilityHingeProxStep_eq`, `feasibilityHingeProxStep_eq_polyakProj`,
  `feasibilityHingeProxStep_mem_linearizedHalfspace`, `isMinOn_norm_sub_feasibilityHingeProxStep`.

## Formalization notes

None.
-/
@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace
namespace Papers.arxiv_2512_13017

/-! ### Section 1: Affine-Hinge Penalty and Epigraph Slack Reformulation -/

section AffineHinge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The composite affine-hinge penalty functional `u ↦ h u + [⟪a, u⟫_ℝ + b]_+` in `EReal`. -/
def affineHingePenalty (h : H → EReal) (a : H) (b : ℝ) (u : H) : EReal :=
  h u + ((hinge (⟪a, u⟫_ℝ + b) : ℝ) : EReal)
/-- Defining formula for `affineHingePenalty`. -/
theorem affineHingePenalty_def (h : H → EReal) (a : H) (b : ℝ) (u : H) :
    affineHingePenalty h a b u = h u + ((hinge (⟪a, u⟫_ℝ + b) : ℝ) : EReal) := rfl
/-- `affineHingePenalty` never takes `⊥` when `h u ≠ ⊥`. -/
theorem affineHingePenalty_ne_bot {h : H → EReal} {a : H} {b : ℝ} {u : H} (hu : h u ≠ ⊥) :
    affineHingePenalty h a b u ≠ ⊥ := by
  rw [affineHingePenalty_def]
  exact fun hbot ↦ (EReal.add_eq_bot_iff.1 hbot).elim hu (EReal.coe_ne_bot _)
/-- `affineHingePenalty h a b u ≠ ⊤` iff `h u ≠ ⊤`. -/
@[simp, grind =] theorem affineHingePenalty_ne_top_iff {h : H → EReal} {a : H} {b : ℝ} {u : H} :
    affineHingePenalty h a b u ≠ ⊤ ↔ h u ≠ ⊤ := by
  rw [affineHingePenalty_def]
  exact ⟨fun hne htop ↦ hne (by rw [htop, EReal.top_add_coe]),
    fun hne ↦ EReal.add_ne_top hne (EReal.coe_ne_top _)⟩
/-- Real value of `affineHingePenalty` at any point where `h` is finite. -/
theorem affineHingePenalty_toReal {h : H → EReal} {a : H} {b : ℝ} {u : H}
    (htop : h u ≠ ⊤) (hbot : h u ≠ ⊥) :
    (affineHingePenalty h a b u).toReal = (h u).toReal + hinge (⟪a, u⟫_ℝ + b) := by
  rw [affineHingePenalty_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe,
    EReal.toReal_coe]

private lemma affineHingePenalty_eq_linearizedPenalty_one (h : H → EReal) (a : H) (b : ℝ) :
    affineHingePenalty h a b =
      linearizedPenalty h 1 (fun (_ : Fin 1) (_ : H) ↦ b) (fun _ _ ↦ a) 0 0 := by
  ext u; rw [affineHingePenalty_def, linearizedPenalty_def, linearizedConstraint_def]
  simp [add_comm]

/-- If `h` is proper, then `affineHingePenalty h a b` is proper. -/
theorem isProper_affineHingePenalty {h : H → EReal} (hh : TauCeti.IsProper h) (a : H) (b : ℝ) :
    TauCeti.IsProper (affineHingePenalty h a b) := by
  rw [affineHingePenalty_eq_linearizedPenalty_one]; exact isProper_linearizedPenalty hh 1 _ _ 0 0
/-- If `h` has convex real epigraph, then `affineHingePenalty h a b` has convex real epigraph. -/
theorem convex_epigraph_affineHingePenalty {h : H → EReal} (a : H) (b : ℝ)
    (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) :
    Convex ℝ {p : H × ℝ | affineHingePenalty h a b p.1 ≤ p.2} := by
  rw [affineHingePenalty_eq_linearizedPenalty_one]
  exact convex_epigraph_linearizedPenalty _ _ 0 0 hh zero_le_one
/-- If `h` is lower semicontinuous and never `⊥`, then `affineHingePenalty h a b` is lower
semicontinuous. -/
theorem lowerSemicontinuous_affineHingePenalty {h : H → EReal} (a : H) (b : ℝ)
    (hh : LowerSemicontinuous h) (hbot : ∀ u, h u ≠ ⊥) :
    LowerSemicontinuous (affineHingePenalty h a b) := by
  rw [affineHingePenalty_eq_linearizedPenalty_one]
  exact lowerSemicontinuous_linearizedPenalty 1 _ _ 0 0 hh hbot

/-- For `0 ≤ γ`, `linearizedPenalty h γ g dg j x` coincides with
`affineHingePenalty h (γ • dg j x) (γ * (g j x - ⟪dg j x, x⟫_ℝ))`. -/
theorem linearizedPenalty_eq_affineHingePenalty {m : ℕ} (h : H → EReal) {γ : ℝ} (hγ : 0 ≤ γ)
    (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m) (x u : H) :
    linearizedPenalty h γ g dg j x u =
      affineHingePenalty h (γ • dg j x) (γ * (g j x - ⟪dg j x, x⟫_ℝ)) u := by
  rw [linearizedPenalty_def, linearizedConstraint_def, affineHingePenalty_def,
    ← hinge_mul_nonneg hγ]
  have hlin : γ * (g j x + ⟪dg j x, u - x⟫_ℝ) =
      ⟪γ • dg j x, u⟫_ℝ + γ * (g j x - ⟪dg j x, x⟫_ℝ) := by
    rw [inner_sub_right, real_inner_smul_left]; ring
  rw [hlin]
/-- For `0 ≤ γ`, `hingeProxStep` is the Hilbert proximal operator of `affineHingePenalty` with
`a = γ • dg j x` and `b = γ * (g j x - ⟪dg j x, x⟫_ℝ)`. -/
theorem hingeProxStep_eq_proximalMap_affineHingePenalty {m : ℕ} (h : H → EReal) {γ : ℝ}
    (hγ : 0 ≤ γ) (g : Fin m → H → ℝ) (dg : Fin m → H → H) (j : Fin m) (η : ℝ≥0) (x z : H) :
    hingeProxStep h γ g dg j η x z =
      TauCeti.proximalMap
        (affineHingePenalty h (γ • dg j x) (γ * (g j x - ⟪dg j x, x⟫_ℝ))) η z := by
  rw [hingeProxStep_def, funext (linearizedPenalty_eq_affineHingePenalty h hγ g dg j x)]

private lemma ereal_add_coe_add_coe (w : EReal) (r s : ℝ) :
    w + (r : EReal) + (s : EReal) = w + ((r + s : ℝ) : EReal) := by
  induction w using EReal.rec with | bot => simp | top => simp | coe t => norm_cast; ring

/-- Epigraph slack-variable reformulation of `moreauYosida (affineHingePenalty h a b) η z` for
`0 < η` as an infimum over pairs `(u, v)` satisfying `0 ≤ v` and `⟪a, u⟫_ℝ + b ≤ v`. -/
theorem affineHinge_moreauYosida_eq_iInf_slack (h : H → EReal) (a : H) (b : ℝ) {η : ℝ≥0}
    (hη : 0 < η) (z : H) :
    TauCeti.moreauYosida (affineHingePenalty h a b) η z =
      ⨅ p : {uv : H × ℝ // 0 ≤ uv.2 ∧ ⟪a, uv.1⟫_ℝ + b ≤ uv.2},
        (h p.1.1 + ((p.1.2 + ‖z - p.1.1‖ ^ 2 / (2 * (η : ℝ)) : ℝ) : EReal)) := by
  rw [TauCeti.moreauYosida_eq_iInf]
  have hterm (u : H) :
      affineHingePenalty h a b u + (edist z u ^ 2 / (2 * η) : ℝ≥0∞) =
        h u + ((hinge (⟪a, u⟫_ℝ + b) + ‖z - u‖ ^ 2 / (2 * (η : ℝ)) : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη, dist_eq_norm, affineHingePenalty_def,
      ereal_add_coe_add_coe]
  simp_rw [hterm]
  refine le_antisymm (le_iInf fun p ↦ ?_) (le_iInf fun u ↦ ?_)
  · refine (iInf_le _ p.1.1).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 ?_))
    rw [hinge_def]; exact add_le_add_left (max_le p.2.1 p.2.2) _
  · let q : {uv : H × ℝ // 0 ≤ uv.2 ∧ ⟪a, uv.1⟫_ℝ + b ≤ uv.2} :=
      ⟨(u, hinge (⟪a, u⟫_ℝ + b)), hinge_nonneg _, le_hinge _⟩
    exact iInf_le _ q

end AffineHinge

/-! ### Section 2: Scalar Dual Objective, Strong Duality, Primal Recovery, and Bisection -/

section DualDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scalar dual objective `ϱ(λ)` associated with the affine-hinge proximal subproblem:
`λ b + λ ⟪a, z⟫_ℝ - (1 / 2) η λ ^ 2 ‖a‖ ^ 2 + moreauEnvelope h η (z - (η λ) • a)`. -/
def hingeDualObj (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) (lam : ℝ) : ℝ :=
  lam * b + lam * ⟪a, z⟫_ℝ - (1 / 2) * (η : ℝ) * lam ^ 2 * ‖a‖ ^ 2 +
    TauCeti.moreauEnvelope h η (z - ((η : ℝ) * lam) • a)
/-- Defining formula for `hingeDualObj`. -/
theorem hingeDualObj_def (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) (lam : ℝ) :
    hingeDualObj h a b η z lam =
      lam * b + lam * ⟪a, z⟫_ℝ - (1 / 2) * (η : ℝ) * lam ^ 2 * ‖a‖ ^ 2 +
        TauCeti.moreauEnvelope h η (z - ((η : ℝ) * lam) • a) := rfl

/-- Primal candidate `u(λ) := proximalMap h η (z - (η λ) • a)` at dual multiplier `λ`. -/
def hingeDualCandidate (h : H → EReal) (a : H) (η : ℝ≥0) (z : H) (lam : ℝ) : H :=
  TauCeti.proximalMap h η (z - ((η : ℝ) * lam) • a)
/-- Defining formula for `hingeDualCandidate`. -/
theorem hingeDualCandidate_def (h : H → EReal) (a : H) (η : ℝ≥0) (z : H) (lam : ℝ) :
    hingeDualCandidate h a η z lam = TauCeti.proximalMap h η (z - ((η : ℝ) * lam) • a) := rfl

/-- Interval sequence `(lo_k, hi_k) ⊆ [0, 1]` produced by scalar bisection on the derivative
`λ ↦ b + ⟪a, hingeDualCandidate h a η z λ⟫_ℝ`, making one call to `proximalMap h η` per step. -/
def hingeDualBisectionInterval (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) :
    ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let p := hingeDualBisectionInterval h a b η z k
    let mid := (p.1 + p.2) / 2
    by classical exact
      if 0 ≤ b + ⟪a, hingeDualCandidate h a η z mid⟫_ℝ then (mid, p.2) else (p.1, mid)
/-- Initial bisection interval `[0, 1]`. -/
@[simp, grind =]
theorem hingeDualBisectionInterval_zero (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) :
    hingeDualBisectionInterval h a b η z 0 = (0, 1) := rfl
/-- One step of `hingeDualBisectionInterval`, halving the interval according to the sign of the
dual derivative at the midpoint. -/
theorem hingeDualBisectionInterval_succ (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H)
    (k : ℕ) :
    hingeDualBisectionInterval h a b η z (k + 1) =
      let p := hingeDualBisectionInterval h a b η z k
      let mid := (p.1 + p.2) / 2
      @ite (ℝ × ℝ) (0 ≤ b + ⟪a, hingeDualCandidate h a η z mid⟫_ℝ)
        (Classical.propDecidable _) (mid, p.2) (p.1, mid) := rfl

/-- Midpoint `mid_k = (lo_k + hi_k) / 2` of the `k`-th scalar bisection interval. -/
def hingeDualBisectionMid (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) (k : ℕ) : ℝ :=
  ((hingeDualBisectionInterval h a b η z k).1 + (hingeDualBisectionInterval h a b η z k).2) / 2
/-- Defining formula for `hingeDualBisectionMid`. -/
theorem hingeDualBisectionMid_def (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) (k : ℕ) :
    hingeDualBisectionMid h a b η z k =
      ((hingeDualBisectionInterval h a b η z k).1 +
        (hingeDualBisectionInterval h a b η z k).2) / 2 := rfl
/-- At `k = 0`, the bisection midpoint is `1 / 2`. -/
@[simp, grind =]
theorem hingeDualBisectionMid_zero (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) :
    hingeDualBisectionMid h a b η z 0 = 1 / 2 := by
  rw [hingeDualBisectionMid_def, hingeDualBisectionInterval_zero]; norm_num

private lemma hingeDualBisectionInterval_invariant {h : H → EReal} (a : H) (b : ℝ) (η : ℝ≥0)
    (z : H) (k : ℕ) :
    let p := hingeDualBisectionInterval h a b η z k
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.2 - p.1 = 1 / (2 : ℝ) ^ k ∧
      (p.1 = 0 ∨ 0 ≤ b + ⟪a, hingeDualCandidate h a η z p.1⟫_ℝ) ∧
      (p.2 = 1 ∨ b + ⟪a, hingeDualCandidate h a η z p.2⟫_ℝ ≤ 0) := by
  induction k with
  | zero => rw [hingeDualBisectionInterval_zero]; norm_num
  | succ k ih =>
    rcases ih with ⟨hlo0, hlohi, hhi1, hlen, hleft, hright⟩
    rw [hingeDualBisectionInterval_succ]; dsimp only
    set lo := (hingeDualBisectionInterval h a b η z k).1
    set hi := (hingeDualBisectionInterval h a b η z k).2
    set mid := (lo + hi) / 2
    have hhalf : (hi - lo) / 2 = 1 / (2 : ℝ) ^ (k + 1) := by rw [hlen, pow_succ]; ring
    split_ifs with hcond
    · exact ⟨by simp only [mid]; linarith, by simp only [mid]; linarith, hhi1,
        by simp only [mid]; linarith, Or.inr hcond, hright⟩
    · exact ⟨hlo0, by simp only [mid]; linarith, by simp only [mid]; linarith,
        by simp only [mid]; linarith, hleft, Or.inr (le_of_not_ge hcond)⟩

/-- Every bisection midpoint `hingeDualBisectionMid h a b η z k` belongs to `[0, 1]`. -/
theorem hingeDualBisectionMid_mem_Icc (h : H → EReal) (a : H) (b : ℝ) (η : ℝ≥0) (z : H) (k : ℕ) :
    hingeDualBisectionMid h a b η z k ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, hle, h1, -⟩ := hingeDualBisectionInterval_invariant (h := h) a b η z k
  rw [hingeDualBisectionMid_def]; exact ⟨by linarith, by linarith⟩

private lemma shifted_prox_quad_eq (a z u : H) {η : ℝ≥0} (hη : 0 < η) (lam : ℝ) :
    lam * ⟪a, z⟫_ℝ - (1 / 2) * (η : ℝ) * lam ^ 2 * ‖a‖ ^ 2 +
        ‖z - ((η : ℝ) * lam) • a - u‖ ^ 2 / (2 * (η : ℝ)) =
      lam * ⟪a, u⟫_ℝ + ‖z - u‖ ^ 2 / (2 * (η : ℝ)) := by
  have hη_ne : (2 : ℝ) * (η : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
    positivity
  have hnorm : ‖z - ((η : ℝ) * lam) • a - u‖ ^ 2 =
      ‖z - u‖ ^ 2 - 2 * ((η : ℝ) * lam) * (⟪a, z⟫_ℝ - ⟪a, u⟫_ℝ) +
        ((η : ℝ) * lam) ^ 2 * ‖a‖ ^ 2 := by
    rw [show z - ((η : ℝ) * lam) • a - u = (z - u) - ((η : ℝ) * lam) • a by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm a (z - u), inner_sub_right]; ring
  rw [hnorm]; field_simp [hη_ne]; ring

end DualDefs

private lemma mul_le_hinge_of_mem_Icc {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    lam * t ≤ hinge t :=
  (mul_le_mul_of_nonneg_left (le_hinge t) hlam.1).trans
    ((mul_le_mul_of_nonneg_right hlam.2 (hinge_nonneg t)).trans_eq (one_mul _))
private lemma coe_add_neg_coe_add (c : ℝ) (x : EReal) :
    ((c : ℝ) : EReal) + (((-c : ℝ) : EReal) + x) = x := by
  induction x using EReal.rec with | bot => simp | top => simp | coe r => norm_cast; ring
private lemma neg_coe_add_coe_add (c : ℝ) (x : EReal) :
    ((-c : ℝ) : EReal) + (((c : ℝ) : EReal) + x) = x := by
  induction x using EReal.rec with | bot => simp | top => simp | coe r => norm_cast; ring
private lemma coe_add_iInf {ι : Sort*} (c : ℝ) (φ : ι → EReal) :
    ((c : ℝ) : EReal) + ⨅ i, φ i = ⨅ i, (((c : ℝ) : EReal) + φ i) := by
  refine le_antisymm (le_iInf fun i ↦ add_le_add le_rfl (iInf_le φ i)) ?_
  have h : (((-c : ℝ) : EReal) + ⨅ i, (((c : ℝ) : EReal) + φ i)) ≤ ⨅ i, φ i :=
    le_iInf fun i ↦ by
      have hi := add_le_add (le_refl ((-c : ℝ) : EReal))
        (iInf_le (fun j ↦ ((c : ℝ) : EReal) + φ j) i)
      rwa [neg_coe_add_coe_add c] at hi
  calc ⨅ i, (((c : ℝ) : EReal) + φ i)
      = ((c : ℝ) : EReal) + (((-c : ℝ) : EReal) + ⨅ i, (((c : ℝ) : EReal) + φ i)) :=
        (coe_add_neg_coe_add c _).symm
    _ ≤ ((c : ℝ) : EReal) + ⨅ i, φ i := add_le_add le_rfl h
private lemma coe_add_ereal_add_coe (c : ℝ) (w : EReal) (r : ℝ) :
    ((c : ℝ) : EReal) + (w + (r : EReal)) = w + ((c + r : ℝ) : EReal) := by
  induction w using EReal.rec with | bot => simp | top => simp | coe t => norm_cast; ring
private lemma le_zero_of_quad_upper {g K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (h : ∀ δ, 0 < δ → δ ≤ c → δ * g ≤ K * δ ^ 2) : g ≤ 0 := by
  by_contra! hpos
  set δ := min c (g / (2 * K + 1))
  have hdenom : 0 < 2 * K + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min hc (div_pos hpos hdenom)
  have hδK : δ * (2 * K + 1) ≤ g := (le_div_iff₀ hdenom).1 (min_le_right _ _)
  have hstep := h δ hδ_pos (min_le_left _ _)
  have hg_le : g ≤ K * δ := le_of_mul_le_mul_left (by linarith) hδ_pos
  nlinarith

section DualTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Variational representation of `hingeDualObj`: `((hingeDualObj h a b η z lam : ℝ) : EReal)`
equals `(lam * b : EReal)` plus the infimum of `h u + lam * ⟪a, u⟫_ℝ + ‖z - u‖ ^ 2 / (2 * η)`. -/
theorem coe_hingeDualObj_eq_iInf {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) (lam : ℝ) :
    ((hingeDualObj h a b η z lam : ℝ) : EReal) =
      ((lam * b : ℝ) : EReal) +
        ⨅ u : H, (h u + ((lam * ⟪a, u⟫_ℝ + ‖z - u‖ ^ 2 / (2 * (η : ℝ)) : ℝ) : EReal)) := by
  set c := lam * ⟪a, z⟫_ℝ - (1 / 2) * (η : ℝ) * lam ^ 2 * ‖a‖ ^ 2
  set w := z - ((η : ℝ) * lam) • a
  have hsplit : ((hingeDualObj h a b η z lam : ℝ) : EReal) =
      ((lam * b : ℝ) : EReal) + (((c : ℝ) : EReal) +
        ((TauCeti.moreauEnvelope h η w : ℝ) : EReal)) := by
    rw [hingeDualObj_def]; norm_cast; ring
  rw [hsplit, TauCeti.coe_moreauEnvelope_eq_moreauYosida hh_prop hh_conv hh_lsc hη w,
    TauCeti.moreauYosida_eq_iInf, coe_add_iInf]
  congr 1; refine iInf_congr fun u ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη, dist_eq_norm, coe_add_ereal_add_coe]
  congr 2; exact shifted_prox_quad_eq a z u hη lam

/-- **Weak duality (pointwise primal form):** for any `lam ∈ [0, 1]` and `u : H` with `h u ≠ ⊤`,
`hingeDualObj h a b η z lam ≤ (h u).toReal + hinge (⟪a, u⟫_ℝ + b) + ‖z - u‖ ^ 2 / (2 * η)`. -/
theorem hingeDualObj_le_primal {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {u : H} (hu : h u ≠ ⊤) :
    hingeDualObj h a b η z lam ≤
      (h u).toReal + hinge (⟪a, u⟫_ℝ + b) + ‖z - u‖ ^ 2 / (2 * (η : ℝ)) := by
  have hme := TauCeti.moreauEnvelope_le_toReal_add_div hh_prop hh_conv hh_lsc hη
    (z - ((η : ℝ) * lam) • a) hu
  have hquad := shifted_prox_quad_eq a z u hη lam
  have hhinge := mul_le_hinge_of_mem_Icc hlam (⟪a, u⟫_ℝ + b)
  rw [hingeDualObj_def]; linarith
/-- **Weak duality (envelope form):** for any `lam ∈ [0, 1]`, `hingeDualObj h a b η z lam` never
exceeds `moreauEnvelope (affineHingePenalty h a b) η z`. -/
theorem hingeDualObj_le_moreauEnvelope {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    hingeDualObj h a b η z lam ≤ TauCeti.moreauEnvelope (affineHingePenalty h a b) η z := by
  have hprop := isProper_affineHingePenalty hh_prop a b
  have hconv := convex_epigraph_affineHingePenalty a b hh_conv
  have hlsc := lowerSemicontinuous_affineHingePenalty a b hh_lsc hh_prop.ne_bot
  set uStar := TauCeti.proximalMap (affineHingePenalty h a b) η z
  have hu_top : h uStar ≠ ⊤ :=
    affineHingePenalty_ne_top_iff.1 (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc hη z)
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hη z,
    affineHingePenalty_toReal hu_top (hh_prop.ne_bot uStar)]
  exact hingeDualObj_le_primal hh_prop hh_conv hh_lsc a b hη z hlam hu_top

private lemma hingeDualObj_taylor_bounds {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) (lam δ : ℝ) :
    -(1 / 2) * (η : ℝ) * ‖a‖ ^ 2 * δ ^ 2 ≤
        hingeDualObj h a b η z (lam + δ) - hingeDualObj h a b η z lam -
          δ * (b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ) ∧
      hingeDualObj h a b η z (lam + δ) - hingeDualObj h a b η z lam -
          δ * (b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ) ≤ 0 := by
  have hη_ne : (η : ℝ) ≠ 0 := (NNReal.coe_pos.2 hη).ne'
  set w := z - ((η : ℝ) * lam) • a
  set v := -(((η : ℝ) * δ) • a)
  set p := TauCeti.proximalMap h η w
  have hwv : z - ((η : ℝ) * (lam + δ)) • a = w + v := by
    simp only [w, v, mul_add, add_smul]; abel
  have hsand := TauCeti.moreauEnvelope_sub_sandwich hh_prop hh_conv hh_lsc hη w v
  have h0_le := hsand.1.trans hsand.2.1
  have hle_quad : TauCeti.moreauEnvelope h η (w + v) - TauCeti.moreauEnvelope h η w -
      ⟪(η : ℝ)⁻¹ • (w - p), v⟫_ℝ ≤ (1 / 2) * (η : ℝ) * ‖a‖ ^ 2 * δ ^ 2 := by
    refine hsand.2.2.trans_eq ?_
    simp only [v, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hη_ne]
  have hinner : ⟪(η : ℝ)⁻¹ • (w - p), v⟫_ℝ =
      -δ * ⟪a, z⟫_ℝ + (η : ℝ) * lam * δ * ‖a‖ ^ 2 + δ * ⟪a, p⟫_ℝ := by
    simp only [v, w, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm a z, real_inner_comm a p]
    field_simp [hη_ne]; ring
  have hrem : hingeDualObj h a b η z (lam + δ) - hingeDualObj h a b η z lam -
      δ * (b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ) =
      (TauCeti.moreauEnvelope h η (w + v) - TauCeti.moreauEnvelope h η w -
        ⟪(η : ℝ)⁻¹ • (w - p), v⟫_ℝ) - (1 / 2) * (η : ℝ) * ‖a‖ ^ 2 * δ ^ 2 := by
    rw [hingeDualObj_def, hingeDualObj_def, hwv, hingeDualCandidate_def]
    simp only [w, p] at hinner ⊢; linarith
  exact ⟨by linarith, by linarith⟩

/-- **Derivative of the scalar dual objective:** at every `lam : ℝ`, `hingeDualObj h a b η z` has
derivative `b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ`. -/
theorem hasDerivAt_hingeDualObj {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) (lam : ℝ) :
    HasDerivAt (hingeDualObj h a b η z) (b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ) lam := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set M := (1 / 2) * (η : ℝ) * ‖a‖ ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hM_pos)] with δ hδ
  have hδ_abs : |δ| ≤ c / M := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hδ).le
  have htb := hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z lam δ
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have hquad_le : (1 / 2) * (η : ℝ) * ‖a‖ ^ 2 * δ ^ 2 ≤ c * |δ| := by
    calc (1 / 2) * (η : ℝ) * ‖a‖ ^ 2 * δ ^ 2
        ≤ M * |δ| ^ 2 := by rw [sq_abs]; simp only [M]; nlinarith [sq_nonneg δ]
      _ = (M * |δ|) * |δ| := by ring
      _ ≤ c * |δ| := by gcongr; exact (le_div_iff₀' hM_pos).1 hδ_abs
  exact ⟨by linarith [htb.1, abs_nonneg δ], by linarith [htb.2, mul_nonneg hc.le (abs_nonneg δ)]⟩
/-- The scalar dual objective `hingeDualObj h a b η z` is globally continuous on `ℝ`. -/
theorem continuous_hingeDualObj {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) :
    Continuous (hingeDualObj h a b η z) :=
  Differentiable.continuous fun lam ↦
    (hasDerivAt_hingeDualObj hh_prop hh_conv hh_lsc a b hη z lam).differentiableAt

/-- By firm nonexpansiveness of `proximalMap`, `lam ↦ b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ`
is antitone on `ℝ`. -/
theorem antitone_hingeDualDeriv {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) :
    Antitone (fun lam ↦ b + ⟪a, hingeDualCandidate h a η z lam⟫_ℝ) := by
  intro lam₁ lam₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  set w₁ := z - ((η : ℝ) * lam₁) • a
  set w₂ := z - ((η : ℝ) * lam₂) • a
  have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner hh_prop hh_conv hh_lsc hη w₁ w₂
  have hdiff : w₁ - w₂ = ((η : ℝ) * (lam₂ - lam₁)) • a := by
    simp only [w₁, w₂, sub_sub_sub_cancel_left, ← sub_smul, ← mul_sub]
  rw [hdiff, real_inner_smul_right] at hfirm
  have hpos : 0 < (η : ℝ) * (lam₂ - lam₁) := mul_pos (NNReal.coe_pos.2 hη) (sub_pos.2 hlt)
  have hinner_nonneg : 0 ≤ ⟪TauCeti.proximalMap h η w₁ - TauCeti.proximalMap h η w₂, a⟫_ℝ :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hfirm) hpos
  rw [inner_sub_left, real_inner_comm a _, real_inner_comm a _] at hinner_nonneg
  change b + ⟪a, hingeDualCandidate h a η z lam₂⟫_ℝ ≤ b + ⟪a, hingeDualCandidate h a η z lam₁⟫_ℝ
  simp only [hingeDualCandidate_def, w₁, w₂] at hinner_nonneg ⊢; linarith
/-- The scalar dual objective `hingeDualObj h a b η z` is concave on `Set.univ`. -/
theorem concaveOn_hingeDualObj {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) :
    ConcaveOn ℝ univ (hingeDualObj h a b η z) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  set m := α * x + β * y
  set gm := b + ⟪a, hingeDualCandidate h a η z m⟫_ℝ
  have hx : hingeDualObj h a b η z x ≤ hingeDualObj h a b η z m + (x - m) * gm := by
    have h1 := (hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z m (x - m)).2
    rw [add_sub_cancel] at h1; linarith
  have hy : hingeDualObj h a b η z y ≤ hingeDualObj h a b η z m + (y - m) * gm := by
    have h1 := (hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z m (y - m)).2
    rw [add_sub_cancel] at h1; linarith
  have hαx := mul_le_mul_of_nonneg_left hx hα
  have hβy := mul_le_mul_of_nonneg_left hy hβ
  have hlin : α * ((x - m) * gm) + β * ((y - m) * gm) = 0 := by
    calc α * ((x - m) * gm) + β * ((y - m) * gm)
        = (1 - (α + β)) * m * gm := by simp only [m]; ring
      _ = 0 := by rw [hαβ, sub_self, zero_mul, zero_mul]
  have hsum : (α + β) * hingeDualObj h a b η z m = hingeDualObj h a b η z m := by
    rw [hαβ, one_mul]
  linarith
/-- Dual attainment: `hingeDualObj h a b η z` attains its maximum on `[0, 1]`. -/
theorem exists_isMaxOn_hingeDualObj {h : H → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) :
    ∃ lamStar ∈ Icc (0 : ℝ) 1, IsMaxOn (hingeDualObj h a b η z) (Icc 0 1) lamStar :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (continuous_hingeDualObj hh_prop hh_conv hh_lsc a b hη z).continuousOn

private lemma hinge_hingeDualDeriv_eq_mul_of_isMaxOn {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H)
    {lamStar : ℝ} (hlam : lamStar ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (hingeDualObj h a b η z) (Icc 0 1) lamStar) :
    hinge (b + ⟪a, hingeDualCandidate h a η z lamStar⟫_ℝ) =
      lamStar * (b + ⟪a, hingeDualCandidate h a η z lamStar⟫_ℝ) := by
  set gStar := b + ⟪a, hingeDualCandidate h a η z lamStar⟫_ℝ
  have hK : 0 ≤ (1 / 2) * (η : ℝ) * ‖a‖ ^ 2 := by positivity
  have hle_zero (hlt1 : lamStar < 1) : gStar ≤ 0 :=
    le_zero_of_quad_upper hK (sub_pos.2 hlt1) fun δ hδ hδ1 ↦ by
      have hmax_le : hingeDualObj h a b η z (lamStar + δ) ≤ hingeDualObj h a b η z lamStar :=
        hmax ⟨by linarith [hlam.1], by linarith⟩
      have htb := (hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z lamStar δ).1
      simp only [gStar] at htb ⊢; linarith
  have hge_zero (hgt0 : 0 < lamStar) : 0 ≤ gStar := by
    suffices -gStar ≤ 0 by linarith
    exact le_zero_of_quad_upper hK hgt0 fun δ hδ hδ0 ↦ by
      have hmax_le : hingeDualObj h a b η z (lamStar + (-δ)) ≤ hingeDualObj h a b η z lamStar :=
        hmax ⟨by linarith, by linarith [hlam.2]⟩
      have htb := (hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z lamStar (-δ)).1
      simp only [gStar, neg_sq] at htb ⊢; linarith
  rcases eq_or_lt_of_le hlam.1 with rfl | hgt0
  · rw [hinge_of_nonpos (hle_zero zero_lt_one), zero_mul]
  · rcases eq_or_lt_of_le hlam.2 with rfl | hlt1
    · rw [hinge_of_nonneg (hge_zero zero_lt_one), one_mul]
    · have hzero : gStar = 0 := le_antisymm (hle_zero hlt1) (hge_zero hgt0)
      rw [hzero, hinge_zero, mul_zero]
/-- **Primal recovery from any scalar dual maximizer:** if `lamStar ∈ [0, 1]` maximizes
`hingeDualObj h a b η z` on `[0, 1]`, then `proximalMap (affineHingePenalty h a b) η z` equals
`hingeDualCandidate h a η z lamStar`. -/
theorem proximalMap_affineHingePenalty_eq_hingeDualCandidate {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H)
    {lamStar : ℝ} (hlam : lamStar ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (hingeDualObj h a b η z) (Icc 0 1) lamStar) :
    TauCeti.proximalMap (affineHingePenalty h a b) η z =
      hingeDualCandidate h a η z lamStar := by
  have hη_ne : (η : ℝ) ≠ 0 := (NNReal.coe_pos.2 hη).ne'
  have hprop := isProper_affineHingePenalty hh_prop a b
  have hconv := convex_epigraph_affineHingePenalty a b hh_conv
  have hlsc := lowerSemicontinuous_affineHingePenalty a b hh_lsc hh_prop.ne_bot
  set wStar := z - ((η : ℝ) * lamStar) • a
  set uStar := hingeDualCandidate h a η z lamStar
  have hu_top : h uStar ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hh_prop hh_conv hh_lsc hη wStar
  have hsub_h : ((η : ℝ)⁻¹ • (wStar - uStar)) ∈ TauCeti.subdifferential (innerₗ H) h uStar :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hh_prop hh_conv hh_lsc hη wStar
  have hcomp := hinge_hingeDualDeriv_eq_mul_of_isMaxOn hh_prop hh_conv hh_lsc a b hη z hlam hmax
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hη,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hη]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hprop.ne_bot
    (affineHingePenalty_ne_top_iff.2 hu_top)).2 fun u hu_pen ↦ ?_
  have hu : h u ≠ ⊤ := affineHingePenalty_ne_top_iff.1 hu_pen
  have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_h hu
  rw [innerₗ_apply_apply] at hh_ineq ⊢
  rw [affineHingePenalty_toReal hu_top (hh_prop.ne_bot uStar),
    affineHingePenalty_toReal hu (hh_prop.ne_bot u)]
  have hw_decomp : (η : ℝ)⁻¹ • (z - uStar) =
      (η : ℝ)⁻¹ • (wStar - uStar) + lamStar • a := by
    have h1 : z - uStar = (wStar - uStar) + (η : ℝ) • (lamStar • a) := by
      simp only [wStar, mul_smul]; abel
    rw [h1, smul_add, inv_smul_smul₀ hη_ne]
  have hinner_a : ⟪u - uStar, lamStar • a⟫_ℝ = lamStar * (⟪a, u⟫_ℝ - ⟪a, uStar⟫_ℝ) := by
    rw [real_inner_smul_right, real_inner_comm a (u - uStar), inner_sub_right]
  rw [hw_decomp, inner_add_right, hinner_a]
  have hhinge_u := mul_le_hinge_of_mem_Icc hlam (⟪a, u⟫_ℝ + b)
  have hcomp' : hinge (⟪a, uStar⟫_ℝ + b) = lamStar * (⟪a, uStar⟫_ℝ + b) := by
    simpa only [uStar, add_comm] using hcomp
  linarith
/-- **Strong duality:** for any `lamStar ∈ [0, 1]` maximizing `hingeDualObj h a b η z` on `[0, 1]`,
`hingeDualObj h a b η z lamStar = moreauEnvelope (affineHingePenalty h a b) η z`. -/
theorem hingeDualObj_eq_moreauEnvelope {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H)
    {lamStar : ℝ} (hlam : lamStar ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (hingeDualObj h a b η z) (Icc 0 1) lamStar) :
    hingeDualObj h a b η z lamStar = TauCeti.moreauEnvelope (affineHingePenalty h a b) η z := by
  have hprop := isProper_affineHingePenalty hh_prop a b
  have hconv := convex_epigraph_affineHingePenalty a b hh_conv
  have hlsc := lowerSemicontinuous_affineHingePenalty a b hh_lsc hh_prop.ne_bot
  have hrec := proximalMap_affineHingePenalty_eq_hingeDualCandidate hh_prop hh_conv hh_lsc a b
    hη z hlam hmax
  have hcomp := hinge_hingeDualDeriv_eq_mul_of_isMaxOn hh_prop hh_conv hh_lsc a b hη z hlam hmax
  set wStar := z - ((η : ℝ) * lamStar) • a
  set uStar := hingeDualCandidate h a η z lamStar
  have hu_top : h uStar ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hh_prop hh_conv hh_lsc hη wStar
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hη z, hrec,
    affineHingePenalty_toReal hu_top (hh_prop.ne_bot uStar), hingeDualObj_def,
    TauCeti.moreauEnvelope_eq_toReal_add_div hh_prop hh_conv hh_lsc hη wStar]
  have hquad := shifted_prox_quad_eq a z uStar hη lamStar
  have hcomp' : hinge (⟪a, uStar⟫_ℝ + b) = lamStar * (⟪a, uStar⟫_ℝ + b) := by
    simpa only [uStar, add_comm] using hcomp
  simp only [wStar, uStar, hingeDualCandidate_def] at hquad hcomp' ⊢; linarith
private lemma exists_isMaxOn_in_hingeDualBisectionInterval {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) (k : ℕ) :
    let p := hingeDualBisectionInterval h a b η z k
    ∃ lamStar ∈ Icc p.1 p.2, IsMaxOn (hingeDualObj h a b η z) (Icc 0 1) lamStar := by
  obtain ⟨h0, hle, h1, -, hleft, hright⟩ :=
    hingeDualBisectionInterval_invariant (h := h) a b η z k
  set lo := (hingeDualBisectionInterval h a b η z k).1
  set hi := (hingeDualBisectionInterval h a b η z k).2
  obtain ⟨lamStar, hmem, hmax_sub⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hle)
    (continuous_hingeDualObj hh_prop hh_conv hh_lsc a b hη z).continuousOn
  refine ⟨lamStar, hmem, fun x hx ↦ ?_⟩
  change hingeDualObj h a b η z x ≤ hingeDualObj h a b η z lamStar
  rcases lt_or_ge x lo with hx_lt | hx_ge
  · have hg_lo : 0 ≤ b + ⟪a, hingeDualCandidate h a η z lo⟫_ℝ :=
      hleft.resolve_left (by linarith [hx.1])
    have htan := (hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z lo (x - lo)).2
    rw [add_sub_cancel] at htan
    have hlo_le : hingeDualObj h a b η z lo ≤ hingeDualObj h a b η z lamStar :=
      hmax_sub ⟨le_rfl, hle⟩
    have hprod : (x - lo) * (b + ⟪a, hingeDualCandidate h a η z lo⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx_lt.le) hg_lo
    linarith
  · rcases le_or_gt x hi with hx_le | hx_gt
    · exact hmax_sub ⟨hx_ge, hx_le⟩
    · have hg_hi : b + ⟪a, hingeDualCandidate h a η z hi⟫_ℝ ≤ 0 :=
        hright.resolve_left (by linarith [hx.2])
      have htan := (hingeDualObj_taylor_bounds hh_prop hh_conv hh_lsc a b hη z hi (x - hi)).2
      rw [add_sub_cancel] at htan
      have hhi_le : hingeDualObj h a b η z hi ≤ hingeDualObj h a b η z lamStar :=
        hmax_sub ⟨hle, le_rfl⟩
      have hprod : (x - hi) * (b + ⟪a, hingeDualCandidate h a η z hi⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx_gt.le) hg_hi
      linarith
/-- **Primal accuracy of scalar dual bisection:** after `k` bisection steps (making `k` calls to
`proximalMap h η`), `hingeDualCandidate h a η z (hingeDualBisectionMid h a b η z k)` approximates
`proximalMap (affineHingePenalty h a b) η z` within `(η : ℝ) * ‖a‖ / 2 ^ k`. -/
theorem norm_hingeDualBisection_sub_proximalMap_le {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) (k : ℕ) :
    ‖hingeDualCandidate h a η z (hingeDualBisectionMid h a b η z k) -
        TauCeti.proximalMap (affineHingePenalty h a b) η z‖ ≤
      (η : ℝ) * ‖a‖ / 2 ^ k := by
  obtain ⟨h0, hle, h1, hlen, -⟩ := hingeDualBisectionInterval_invariant (h := h) a b η z k
  obtain ⟨lamStar, hmem, hmax⟩ :=
    exists_isMaxOn_in_hingeDualBisectionInterval hh_prop hh_conv hh_lsc a b hη z k
  have hlam01 : lamStar ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hmem.1, hmem.2.trans h1⟩
  rw [proximalMap_affineHingePenalty_eq_hingeDualCandidate hh_prop hh_conv hh_lsc a b hη z
    hlam01 hmax, hingeDualCandidate_def, hingeDualCandidate_def]
  set mid := hingeDualBisectionMid h a b η z k
  have hlip := (TauCeti.lipschitzWith_proximalMap hh_prop hh_conv hh_lsc hη).dist_le_mul
    (z - ((η : ℝ) * mid) • a) (z - ((η : ℝ) * lamStar) • a)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  have hdiff : (z - ((η : ℝ) * mid) • a) - (z - ((η : ℝ) * lamStar) • a) =
      ((η : ℝ) * (lamStar - mid)) • a := by rw [sub_sub_sub_cancel_left, ← sub_smul, ← mul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg η)] at hlip
  have hmid_def : mid = ((hingeDualBisectionInterval h a b η z k).1 +
      (hingeDualBisectionInterval h a b η z k).2) / 2 := rfl
  have habs : |lamStar - mid| ≤ 1 / (2 : ℝ) ^ k := by
    rw [abs_le]
    have hpow : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
    constructor <;> linarith [hmem.1, hmem.2, hmid_def, hlen]
  calc ‖TauCeti.proximalMap h η (z - ((η : ℝ) * mid) • a) -
          TauCeti.proximalMap h η (z - ((η : ℝ) * lamStar) • a)‖
      ≤ (η : ℝ) * |lamStar - mid| * ‖a‖ := hlip
    _ ≤ (η : ℝ) * (1 / (2 : ℝ) ^ k) * ‖a‖ := by gcongr
    _ = (η : ℝ) * ‖a‖ / 2 ^ k := by ring
/-- **`O(log(1 / ε))` oracle complexity of scalar dual bisection:** for any `0 < ε` and any step
count `k` satisfying `Real.log ((η : ℝ) * ‖a‖ / ε) / Real.log 2 ≤ k`, the bisection iterate
achieves `ε`-accurate primal approximation of `proximalMap (affineHingePenalty h a b) η z`. -/
theorem norm_hingeDualBisection_sub_proximalMap_le_of_log_le {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : Real.log ((η : ℝ) * ‖a‖ / ε) / Real.log 2 ≤ k) :
    ‖hingeDualCandidate h a η z (hingeDualBisectionMid h a b η z k) -
        TauCeti.proximalMap (affineHingePenalty h a b) η z‖ ≤ ε := by
  refine (norm_hingeDualBisection_sub_proximalMap_le hh_prop hh_conv hh_lsc a b hη z k).trans ?_
  rcases le_or_gt ((η : ℝ) * ‖a‖) ε with hsmall | hlarge
  · exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hsmall
  · have hratio_pos : 0 < (η : ℝ) * ‖a‖ / ε := div_pos (hε.trans hlarge) hε
    have hlog_le : Real.log ((η : ℝ) * ‖a‖ / ε) ≤ Real.log ((2 : ℝ) ^ k) := by
      rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos one_lt_two)).1 hk
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hle_pow := (Real.log_le_log_iff hratio_pos hpow_pos).1 hlog_le
    rw [div_le_iff₀ hpow_pos]; linarith [(div_le_iff₀ hε).1 hle_pow]
end DualTheory
/-! ### Section 3: Closed-Form Update for `h = 0` and Feasibility Specialization -/
private lemma moreauEnvelope_zero_reg {H : Type*} [NormedAddCommGroup H] (η : ℝ≥0) (w : H) :
    TauCeti.moreauEnvelope (fun _ : H ↦ (0 : EReal)) η w = 0 := by
  have hmy : TauCeti.moreauYosida (fun _ : H ↦ (0 : EReal)) η w = 0 :=
    le_antisymm (by simpa using TauCeti.moreauYosida_le_self (fun _ : H ↦ (0 : EReal)) η w)
      (TauCeti.le_moreauYosida_iff.2 fun _ _ ↦ by rw [zero_add]; exact EReal.coe_ennreal_nonneg _)
  rw [TauCeti.moreauEnvelope_def, hmy, EReal.toReal_zero]
private lemma min_max_div_compl {c D : ℝ} (hD : 0 < D) :
    let lamStar := min (max (c / D) 0) 1
    hinge (c - lamStar * D) = lamStar * (c - lamStar * D) ∧
      ∀ lam ∈ Icc (0 : ℝ) 1, 0 ≤ (lamStar - lam) * (c - D * lamStar) := by
  intro lamStar
  rcases le_or_gt (c / D) 0 with hc0 | hc0
  · have hls : lamStar = 0 := by
      simp only [lamStar]; rw [max_eq_right hc0, min_eq_left zero_le_one]
    have hc_le : c ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hc0 hD.le
      rwa [mul_zero, mul_div_cancel₀ _ hD.ne'] at this
    simp only [hls, zero_mul, mul_zero, sub_zero, hinge_of_nonpos hc_le, true_and]
    exact fun lam hlam ↦ by nlinarith [hlam.1]
  · rcases le_or_gt 1 (c / D) with hc1 | hc1
    · have hls : lamStar = 1 := by
        simp only [lamStar]; rw [max_eq_left hc0.le, min_eq_right hc1]
      have hD_le : D ≤ c := by linarith [(le_div_iff₀ hD).1 hc1]
      simp only [hls, one_mul, mul_one, hinge_of_nonneg (sub_nonneg.2 hD_le), true_and]
      exact fun lam hlam ↦ by nlinarith [hlam.2]
    · have hls : lamStar = c / D := by
        simp only [lamStar]; rw [max_eq_left hc0.le, min_eq_left hc1.le]
      rw [hls, div_mul_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', sub_self, hinge_zero, mul_zero]
      exact ⟨rfl, fun _ _ ↦ by simp⟩
section ClosedFormAndFeasibility
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Closed-form scalar dual multiplier `min (max ((b + ⟪a, z⟫_ℝ) / (η * ‖a‖ ^ 2)) 0) 1` for the
unregularized (`h = 0`) affine-hinge proximal problem. -/
def hingeDualClosedFormLam (a : H) (b : ℝ) (η : ℝ≥0) (z : H) : ℝ :=
  min (max ((b + ⟪a, z⟫_ℝ) / ((η : ℝ) * ‖a‖ ^ 2)) 0) 1
/-- Defining formula for `hingeDualClosedFormLam`. -/
theorem hingeDualClosedFormLam_def (a : H) (b : ℝ) (η : ℝ≥0) (z : H) :
    hingeDualClosedFormLam a b η z =
      min (max ((b + ⟪a, z⟫_ℝ) / ((η : ℝ) * ‖a‖ ^ 2)) 0) 1 := rfl
/-- `hingeDualClosedFormLam a b η z` always belongs to `[0, 1]`. -/
theorem hingeDualClosedFormLam_mem_Icc (a : H) (b : ℝ) (η : ℝ≥0) (z : H) :
    hingeDualClosedFormLam a b η z ∈ Icc (0 : ℝ) 1 := by
  rw [hingeDualClosedFormLam_def]
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
/-- For `h = 0`, `hingeDualObj` simplifies to the quadratic polynomial
`b * lam - (1 / 2) * η * lam ^ 2 * ‖a‖ ^ 2 + lam * ⟪a, z⟫_ℝ`. -/
theorem hingeDualObj_zero_reg (a : H) (b : ℝ) (η : ℝ≥0) (z : H) (lam : ℝ) :
    hingeDualObj (fun _ ↦ 0) a b η z lam =
      b * lam - (1 / 2) * (η : ℝ) * lam ^ 2 * ‖a‖ ^ 2 + lam * ⟪a, z⟫_ℝ := by
  rw [hingeDualObj_def, moreauEnvelope_zero_reg]; ring
/-- When `a ≠ 0` and `0 < η`, `hingeDualClosedFormLam a b η z` maximizes the quadratic dual
objective `hingeDualObj (fun _ ↦ 0) a b η z` on `[0, 1]`. -/
theorem isMaxOn_hingeDualClosedFormLam {a : H} (ha : a ≠ 0) (b : ℝ) {η : ℝ≥0} (hη : 0 < η)
    (z : H) :
    IsMaxOn (hingeDualObj (fun _ ↦ 0) a b η z) (Icc 0 1) (hingeDualClosedFormLam a b η z) := by
  intro lam hlam
  simp only [Set.mem_ofPred_eq, hingeDualObj_zero_reg]
  set c := b + ⟪a, z⟫_ℝ
  set D := (η : ℝ) * ‖a‖ ^ 2
  have hD : 0 < D := mul_pos (NNReal.coe_pos.2 hη) (pow_pos (norm_pos_iff.2 ha) 2)
  set lamStar := hingeDualClosedFormLam a b η z
  have hid : (b * lamStar - (1 / 2) * (η : ℝ) * lamStar ^ 2 * ‖a‖ ^ 2 + lamStar * ⟪a, z⟫_ℝ) -
      (b * lam - (1 / 2) * (η : ℝ) * lam ^ 2 * ‖a‖ ^ 2 + lam * ⟪a, z⟫_ℝ) =
      (lamStar - lam) * (c - D * lamStar) + (1 / 2) * D * (lamStar - lam) ^ 2 := by
    simp only [c, D]; ring
  have hterm : 0 ≤ (lamStar - lam) * (c - D * lamStar) :=
    (min_max_div_compl (c := c) hD).2 lam hlam
  have hsq : 0 ≤ (1 / 2) * D * (lamStar - lam) ^ 2 := by positivity
  linarith
/-- Exact characterization of when `hingeDualClosedFormLam a b η z` maximizes
`hingeDualObj (fun _ ↦ 0) a b η z` on `[0, 1]` for `0 < η`: maximization holds iff
`a ≠ 0 ∨ b ≤ 0`. -/
theorem isMaxOn_hingeDualClosedFormLam_iff (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) :
    IsMaxOn (hingeDualObj (fun _ ↦ 0) a b η z) (Icc 0 1) (hingeDualClosedFormLam a b η z) ↔
      a ≠ 0 ∨ b ≤ 0 := by
  rcases ne_or_eq a 0 with ha | rfl
  · exact iff_of_true (isMaxOn_hingeDualClosedFormLam ha b hη z) (Or.inl ha)
  · simp only [ne_eq, not_true_eq_false, false_or]
    have hls : hingeDualClosedFormLam (0 : H) b η z = 0 := by simp [hingeDualClosedFormLam_def]
    rw [hls]
    refine ⟨fun hmax ↦ ?_, fun hb lam hlam ↦ ?_⟩
    · have h1 : hingeDualObj (fun _ ↦ 0) (0 : H) b η z 1 ≤
          hingeDualObj (fun _ ↦ 0) (0 : H) b η z 0 := hmax ⟨zero_le_one, le_rfl⟩
      simp only [hingeDualObj_zero_reg, norm_zero, inner_zero_left] at h1; linarith
    · change hingeDualObj (fun _ ↦ 0) (0 : H) b η z lam ≤ hingeDualObj (fun _ ↦ 0) (0 : H) b η z 0
      simp only [hingeDualObj_zero_reg, norm_zero, inner_zero_left]; nlinarith [hlam.1]
/-- When `a = 0` and `0 < b`, `hingeDualClosedFormLam 0 b η z = 0` fails to maximize
`hingeDualObj (fun _ ↦ 0) 0 b η z` on `[0, 1]` (whose unique maximizer is `1`). -/
theorem not_isMaxOn_hingeDualClosedFormLam_of_zero_of_pos {b : ℝ} (hb : 0 < b) {η : ℝ≥0}
    (hη : 0 < η) (z : H) :
    ¬ IsMaxOn (hingeDualObj (fun _ ↦ 0) 0 b η z) (Icc 0 1) (hingeDualClosedFormLam 0 b η z) := by
  rw [isMaxOn_hingeDualClosedFormLam_iff 0 b hη z]; push Not; exact ⟨rfl, hb⟩
/-- Closed-form proximal operator of `affineHingePenalty (fun _ ↦ 0) a b` for `0 < η`, valid for
all `a : H` (both `a = 0` and `a ≠ 0`). -/
theorem proximalMap_affineHingePenalty_zero_reg (a : H) (b : ℝ) {η : ℝ≥0} (hη : 0 < η) (z : H) :
    TauCeti.proximalMap (affineHingePenalty (fun _ ↦ 0) a b) η z =
      z - ((η : ℝ) * hingeDualClosedFormLam a b η z) • a := by
  have hη_ne : (η : ℝ) ≠ 0 := (NNReal.coe_pos.2 hη).ne'
  have h0_prop : TauCeti.IsProper (fun _ : H ↦ (0 : EReal)) :=
    TauCeti.isProper_coe (fun _ : H ↦ (0 : ℝ))
  have h0_conv : Convex ℝ {p : H × ℝ | (0 : EReal) ≤ p.2} := fun p hp q hq α β hα hβ _ ↦ by
    simp only [Set.mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg hα hp) (mul_nonneg hβ hq)
  have hprop := isProper_affineHingePenalty h0_prop a b
  have hconv := convex_epigraph_affineHingePenalty (h := fun _ ↦ 0) a b h0_conv
  set lamStar := hingeDualClosedFormLam a b η z
  set p₀ := z - ((η : ℝ) * lamStar) • a
  have hp₀_mem : p₀ ∈ TauCeti.moreauYosidaResolvent (affineHingePenalty (fun _ ↦ 0) a b) η z := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hη]
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hprop.ne_bot
      (affineHingePenalty_ne_top_iff.2 (EReal.coe_ne_top 0))).2 fun u _ ↦ ?_
    rw [innerₗ_apply_apply,
      affineHingePenalty_toReal (h := fun _ ↦ 0) (EReal.coe_ne_top 0) (EReal.coe_ne_bot 0),
      affineHingePenalty_toReal (h := fun _ ↦ 0) (EReal.coe_ne_top 0) (EReal.coe_ne_bot 0),
      EReal.toReal_zero, zero_add, zero_add]
    have hinner : ⟪u - p₀, (η : ℝ)⁻¹ • (z - p₀)⟫_ℝ = lamStar * (⟪a, u⟫_ℝ - ⟪a, p₀⟫_ℝ) := by
      have hz_sub : (η : ℝ)⁻¹ • (z - p₀) = lamStar • a := by
        simp only [p₀, sub_sub_cancel, mul_smul, inv_smul_smul₀ hη_ne]
      rw [hz_sub, real_inner_smul_right, real_inner_comm a (u - p₀), inner_sub_right]
    rw [hinner]
    have hhinge_u : lamStar * (⟪a, u⟫_ℝ + b) ≤ hinge (⟪a, u⟫_ℝ + b) :=
      mul_le_hinge_of_mem_Icc (hingeDualClosedFormLam_mem_Icc a b η z) (⟪a, u⟫_ℝ + b)
    rcases eq_or_ne a 0 with rfl | ha
    · simp [p₀]
    · set c := b + ⟪a, z⟫_ℝ
      set D := (η : ℝ) * ‖a‖ ^ 2
      have hD : 0 < D := mul_pos (NNReal.coe_pos.2 hη) (pow_pos (norm_pos_iff.2 ha) 2)
      have hs : ⟪a, p₀⟫_ℝ + b = c - lamStar * D := by
        simp only [p₀, c, D, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hcomp : hinge (⟪a, p₀⟫_ℝ + b) = lamStar * (⟪a, p₀⟫_ℝ + b) := by
        rw [hs]; exact (min_max_div_compl (c := c) hD).1
      linarith
  exact TauCeti.subsingleton_moreauYosidaResolvent hprop hconv hη z
    (TauCeti.proximalMap_mem_of_nonempty ⟨p₀, hp₀_mem⟩) hp₀_mem
/-- Closed-form hinge-proximal update when `h = 0`: for `0 ≤ γ` and `0 < η`,
`hingeProxStep (fun _ ↦ 0) γ g dg j η x z =
  z - (η * γ * min (hinge (linearizedConstraint g dg j z x) / (γ * η * ‖dg j x‖ ^ 2)) 1) • dg j x`.
-/
theorem hingeProxStep_zero_reg {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) {η : ℝ≥0} (hη : 0 < η) (x z : H) :
    hingeProxStep (fun _ ↦ 0) γ g dg j η x z =
      z - ((η : ℝ) * γ *
        min (hinge (linearizedConstraint g dg j z x) / (γ * (η : ℝ) * ‖dg j x‖ ^ 2)) 1) •
          dg j x := by
  rw [hingeProxStep_eq_proximalMap_affineHingePenalty (fun _ ↦ 0) hγ g dg j η x z,
    proximalMap_affineHingePenalty_zero_reg _ _ hη z]
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp
  rcases eq_or_ne (dg j x) 0 with hdg0 | hdg
  · simp [hdg0]
  set a := γ • dg j x
  set b := γ * (g j x - ⟪dg j x, x⟫_ℝ)
  have hsmul : ((η : ℝ) * hingeDualClosedFormLam a b η z) • a =
      ((η : ℝ) * γ * hingeDualClosedFormLam a b η z) • dg j x := by
    simp only [a, smul_smul]; congr 1; ring
  rw [hsmul]; congr 2
  have hnum : b + ⟪a, z⟫_ℝ = γ * linearizedConstraint g dg j z x := by
    simp only [a, b, linearizedConstraint_def, real_inner_smul_left, inner_sub_right]; ring
  have hden : (η : ℝ) * ‖a‖ ^ 2 = γ * (γ * (η : ℝ) * ‖dg j x‖ ^ 2) := by
    simp only [a, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]; ring
  have hD : 0 < γ * (η : ℝ) * ‖dg j x‖ ^ 2 :=
    mul_pos (mul_pos hγ_pos (NNReal.coe_pos.2 hη)) (pow_pos (norm_pos_iff.2 hdg) 2)
  rw [hingeDualClosedFormLam_def, hnum, hden, mul_div_mul_left _ _ hγ_pos.ne']
  have hmax : max (linearizedConstraint g dg j z x / (γ * (η : ℝ) * ‖dg j x‖ ^ 2)) 0 =
      hinge (linearizedConstraint g dg j z x) / (γ * (η : ℝ) * ‖dg j x‖ ^ 2) := by
    rw [hinge_def, max_comm, div_eq_mul_inv, div_eq_mul_inv,
      max_mul_of_nonneg 0 _ (inv_nonneg.2 hD.le), zero_mul]
  rw [hmax]
/-- Single-step Nested HPS update for convex feasibility problems (`f = 0, h = 0, τ_t = 1,
β_t = 1`, so `z = x`): for `0 < γ` and `0 < η`,
`hingeProxStep (fun _ ↦ 0) γ g dg j η x x =
  x - (η * γ * min (hinge (g j x) / (γ * η * ‖dg j x‖ ^ 2)) 1) • dg j x`. -/
theorem feasibilityHingeProxStep_eq {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) {η : ℝ≥0} (hη : 0 < η) (x : H) :
    hingeProxStep (fun _ ↦ 0) γ g dg j η x x =
      x - ((η : ℝ) * γ * min (hinge (g j x) / (γ * (η : ℝ) * ‖dg j x‖ ^ 2)) 1) • dg j x := by
  simpa only [linearizedConstraint_self] using hingeProxStep_zero_reg hγ.le g dg j hη x x
/-- When `0 < η`, `dg j x ≠ 0`, and `hinge (g j x) / (η * ‖dg j x‖ ^ 2) ≤ γ`, the feasibility
hinge-proximal step reduces to the Polyak halfspace-projection step
`x - (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x`. -/
theorem feasibilityHingeProxStep_eq_polyakProj {m : ℕ} {γ : ℝ} (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) {η : ℝ≥0} (hη : 0 < η) {x : H} (hdg : dg j x ≠ 0)
    (hγ : hinge (g j x) / ((η : ℝ) * ‖dg j x‖ ^ 2) ≤ γ) :
    hingeProxStep (fun _ ↦ 0) γ g dg j η x x =
      x - (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x := by
  have hden_pos : 0 < (η : ℝ) * ‖dg j x‖ ^ 2 :=
    mul_pos (NNReal.coe_pos.2 hη) (pow_pos (norm_pos_iff.2 hdg) 2)
  have hγ_nonneg : 0 ≤ γ := (div_nonneg (hinge_nonneg _) hden_pos.le).trans hγ
  rw [hingeProxStep_zero_reg hγ_nonneg g dg j hη x x, linearizedConstraint_self]
  rcases eq_or_lt_of_le hγ_nonneg with rfl | hγ_pos
  · have hh0 : hinge (g j x) = 0 :=
      le_antisymm (by linarith [(div_le_iff₀ hden_pos).1 hγ]) (hinge_nonneg _)
    simp [hh0]
  · have hmul : hinge (g j x) ≤ γ * (η : ℝ) * ‖dg j x‖ ^ 2 := by
      linarith [(div_le_iff₀ hden_pos).1 hγ]
    have hle1 : hinge (g j x) / (γ * (η : ℝ) * ‖dg j x‖ ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).2 hmul
    rw [min_eq_left hle1]; congr 2
    have hη_ne : (η : ℝ) ≠ 0 := (NNReal.coe_pos.2 hη).ne'
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    field_simp [hη_ne, hγ_ne]
/-- Under `0 < η`, `dg j x ≠ 0`, and `hinge (g j x) / (η * ‖dg j x‖ ^ 2) ≤ γ`, the feasibility
hinge-proximal update lies in `{u | linearizedConstraint g dg j u x ≤ 0}`. -/
theorem feasibilityHingeProxStep_mem_linearizedHalfspace {m : ℕ} {γ : ℝ} (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) {η : ℝ≥0} (hη : 0 < η) {x : H} (hdg : dg j x ≠ 0)
    (hγ : hinge (g j x) / ((η : ℝ) * ‖dg j x‖ ^ 2) ≤ γ) :
    hingeProxStep (fun _ ↦ 0) γ g dg j η x x ∈
      {u : H | linearizedConstraint g dg j u x ≤ 0} := by
  rw [feasibilityHingeProxStep_eq_polyakProj g dg j hη hdg hγ, mem_ofPred_eq,
    linearizedConstraint_def, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hdg))]
  linarith [le_hinge (g j x)]
/-- Under `0 < η`, `dg j x ≠ 0`, and `hinge (g j x) / (η * ‖dg j x‖ ^ 2) ≤ γ`, the feasibility
hinge-proximal update minimizes `u ↦ ‖u - x‖` over `{u | linearizedConstraint g dg j u x ≤ 0}`. -/
theorem isMinOn_norm_sub_feasibilityHingeProxStep {m : ℕ} {γ : ℝ} (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (j : Fin m) {η : ℝ≥0} (hη : 0 < η) {x : H} (hdg : dg j x ≠ 0)
    (hγ : hinge (g j x) / ((η : ℝ) * ‖dg j x‖ ^ 2) ≤ γ) :
    IsMinOn (fun u ↦ ‖u - x‖) {u : H | linearizedConstraint g dg j u x ≤ 0}
      (hingeProxStep (fun _ ↦ 0) γ g dg j η x x) := by
  set p := hingeProxStep (fun _ ↦ 0) γ g dg j η x x
  have hp_eq : p = x - (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x :=
    feasibilityHingeProxStep_eq_polyakProj g dg j hη hdg hγ
  intro u hu
  simp only [mem_ofPred_eq] at hu ⊢
  have hnorm_sq_ne : ‖dg j x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hdg)
  have hobtuse : ⟪x - p, u - p⟫_ℝ ≤ 0 := by
    have hxp : x - p = (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x := by rw [hp_eq, sub_sub_cancel]
    have hup : u - p = (u - x) + (hinge (g j x) / ‖dg j x‖ ^ 2) • dg j x := by rw [hp_eq]; abel
    rw [hxp, hup, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm_sq_ne]
    rcases le_or_gt (g j x) 0 with hgx | hgx
    · rw [hinge_of_nonpos hgx, zero_div, zero_mul]
    · rw [hinge_of_nonneg hgx.le]; rw [linearizedConstraint_def] at hu
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hpyth : ‖p - x‖ ^ 2 ≤ ‖u - x‖ ^ 2 := by
    rw [show u - x = (u - p) + (p - x) by abel, norm_add_sq_real,
      show ⟪u - p, p - x⟫_ℝ = -⟪x - p, u - p⟫_ℝ by
        rw [← inner_neg_left, neg_sub, real_inner_comm]]
    nlinarith [sq_nonneg ‖u - p‖]
  exact (abs_le_of_sq_le_sq' hpyth (norm_nonneg _)).2

end ClosedFormAndFeasibility
end Papers.arxiv_2512_13017
end
end
