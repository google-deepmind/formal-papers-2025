module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.CutoffTestBridge

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symbolic Jet Polynomial Calculus for Hyperbolic Relaxations

Builds a symbolic jet polynomial calculus in the relaxation parameter `τ` for periodic Sobolev
solutions `u ∈ W^{m,∞}((0, T) × AddCircle L)` (`MemPeriodicWkp L T ⊤ m u`) with compatible initial
data `u₀ ∈ W^{m,∞}(AddCircle L)` (`MemPeriodicSpaceWkp L ⊤ m u₀` and `HasInitialL2Trace L u u₀`),
supporting Section 3 of Giesselmann and Ranocha (`arXiv:2508.04112v2`).

## Main declarations
* `JetMonom`, `JetPoly`, and operations `JetPoly.{single, scale, neg, add, sub, dx, dt, tauDt,
  mulTau, antiDx, tauZeroPart, tauRemPart, MaxOrder, MinXOrder, TauZeroPureSpace}`.
* `evalJetPoly`, `evalJetInit`: evaluation on `(0, T) × AddCircle L` and at `t = 0`.
* `memLp_top_evalJetPoly`, `memLp_two_evalJetPoly`, `memLinfL2_evalJetPoly`,
  `exists_uniform_bound_evalJetPoly`, `hasPeriodicWeakTimeDeriv_evalJetPoly`,
  `hasPeriodicWeakSpaceDeriv_evalJetPoly`, `hasInitialL2Trace_evalJetPoly`,
  `isBoundedSmoothApproxTestField_evalJetPoly`, `exists_tau_error_bound_evalJetPoly`.

## Source correspondence
* Section 3, Theorem 3.2, Theorem 3.3,
  Theorem 3.5, Theorem 3.7.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Symbolic jet monomials, polynomials, and order predicates -/

/-- A symbolic jet monomial representing `coeff * τ ^ tauPow * ∂_t ^ tOrd ∂_x ^ xOrd u`. -/
@[ext]
structure JetMonom where
  /-- Power of the relaxation parameter `τ`. -/
  tauPow : ℕ
  /-- Order of time differentiation `∂_t`. -/
  tOrd : ℕ
  /-- Order of spatial differentiation `∂_x`. -/
  xOrd : ℕ
  /-- Real scalar coefficient. -/
  coeff : ℝ

/-- A symbolic jet polynomial represented as a formal list of `JetMonom`s. -/
abbrev JetPoly := List JetMonom

namespace JetPoly

/-- Single-monomial jet polynomial `c * τ^d * ∂_t^α ∂_x^β u`. -/
def single (d α β : ℕ) (c : ℝ) : JetPoly := [⟨d, α, β, c⟩]
theorem single_def (d α β : ℕ) (c : ℝ) : single d α β c = [⟨d, α, β, c⟩] := by rfl

/-- Scalar multiplication of a symbolic jet polynomial by `c : ℝ`. -/
def scale (c : ℝ) (P : JetPoly) : JetPoly := P.map fun mon ↦ { mon with coeff := c * mon.coeff }
theorem scale_def (c : ℝ) (P : JetPoly) :
    scale c P = P.map fun mon ↦ { mon with coeff := c * mon.coeff } := by rfl
@[simp] theorem scale_nil (c : ℝ) : scale c [] = [] := by rfl
@[simp] theorem scale_cons (c : ℝ) (mon : JetMonom) (P : JetPoly) :
    scale c (mon :: P) = { mon with coeff := c * mon.coeff } :: scale c P := by rfl

/-- Formal negation `-P` of a symbolic jet polynomial. -/
def neg (P : JetPoly) : JetPoly := scale (-1) P
theorem neg_def (P : JetPoly) : neg P = scale (-1) P := by rfl
/-- Formal sum `P + Q` of two symbolic jet polynomials. -/
def add (P Q : JetPoly) : JetPoly := P ++ Q
theorem add_def (P Q : JetPoly) : add P Q = P ++ Q := by rfl
/-- Formal difference `P - Q` of two symbolic jet polynomials. -/
def sub (P Q : JetPoly) : JetPoly := P ++ neg Q
theorem sub_def (P Q : JetPoly) : sub P Q = P ++ neg Q := by rfl

/-- Formal spatial derivative `∂_x P` incrementing `xOrd` on every monomial. -/
def dx (P : JetPoly) : JetPoly := P.map fun mon ↦ { mon with xOrd := mon.xOrd + 1 }
theorem dx_def (P : JetPoly) : dx P = P.map fun mon ↦ { mon with xOrd := mon.xOrd + 1 } := by rfl
@[simp] theorem dx_nil : dx [] = [] := by rfl
@[simp] theorem dx_cons (mon : JetMonom) (P : JetPoly) :
    dx (mon :: P) = { mon with xOrd := mon.xOrd + 1 } :: dx P := by rfl
/-- Formal time derivative `∂_t P` incrementing `tOrd` on every monomial. -/
def dt (P : JetPoly) : JetPoly := P.map fun mon ↦ { mon with tOrd := mon.tOrd + 1 }
theorem dt_def (P : JetPoly) : dt P = P.map fun mon ↦ { mon with tOrd := mon.tOrd + 1 } := by rfl
@[simp] theorem dt_nil : dt [] = [] := by rfl
@[simp] theorem dt_cons (mon : JetMonom) (P : JetPoly) :
    dt (mon :: P) = { mon with tOrd := mon.tOrd + 1 } :: dt P := by rfl
/-- Formal operator `τ ∂_t P` incrementing both `tauPow` and `tOrd` on every monomial. -/
def tauDt (P : JetPoly) : JetPoly :=
  P.map fun mon ↦ { mon with tauPow := mon.tauPow + 1, tOrd := mon.tOrd + 1 }
theorem tauDt_def (P : JetPoly) : tauDt P =
    P.map fun mon ↦ { mon with tauPow := mon.tauPow + 1, tOrd := mon.tOrd + 1 } := by rfl
@[simp] theorem tauDt_nil : tauDt [] = [] := by rfl
@[simp] theorem tauDt_cons (mon : JetMonom) (P : JetPoly) : tauDt (mon :: P) =
    { mon with tauPow := mon.tauPow + 1, tOrd := mon.tOrd + 1 } :: tauDt P := by rfl
/-- Formal multiplication `τ P` incrementing `tauPow` on every monomial. -/
def mulTau (P : JetPoly) : JetPoly := P.map fun mon ↦ { mon with tauPow := mon.tauPow + 1 }
theorem mulTau_def (P : JetPoly) :
    mulTau P = P.map fun mon ↦ { mon with tauPow := mon.tauPow + 1 } := by rfl
@[simp] theorem mulTau_nil : mulTau [] = [] := by rfl
@[simp] theorem mulTau_cons (mon : JetMonom) (P : JetPoly) :
    mulTau (mon :: P) = { mon with tauPow := mon.tauPow + 1 } :: mulTau P := by rfl
/-- Formal spatial anti-derivative decrementing `xOrd` by `1` on every monomial. -/
def antiDx (P : JetPoly) : JetPoly := P.map fun mon ↦ { mon with xOrd := mon.xOrd - 1 }
theorem antiDx_def (P : JetPoly) :
    antiDx P = P.map fun mon ↦ { mon with xOrd := mon.xOrd - 1 } := by rfl
@[simp] theorem antiDx_nil : antiDx [] = [] := by rfl
@[simp] theorem antiDx_cons (mon : JetMonom) (P : JetPoly) :
    antiDx (mon :: P) = { mon with xOrd := mon.xOrd - 1 } :: antiDx P := by rfl
theorem tauDt_eq_mulTau_dt (P : JetPoly) : P.tauDt = P.dt.mulTau := by
  simp [tauDt_def, mulTau_def, dt_def]

/-- Total derivative order bound `tOrd + xOrd ≤ k` on all monomials of `P`. -/
def MaxOrder (k : ℕ) (P : JetPoly) : Prop := ∀ mon ∈ P, mon.tOrd + mon.xOrd ≤ k
theorem maxOrder_def (k : ℕ) (P : JetPoly) :
    MaxOrder k P = ∀ mon ∈ P, mon.tOrd + mon.xOrd ≤ k := by rfl
@[simp] theorem maxOrder_iff {k : ℕ} {P : JetPoly} :
    MaxOrder k P ↔ ∀ mon ∈ P, mon.tOrd + mon.xOrd ≤ k := by rfl
/-- Lower spatial derivative order bound `r ≤ xOrd` on all monomials of `P`. -/
def MinXOrder (r : ℕ) (P : JetPoly) : Prop := ∀ mon ∈ P, r ≤ mon.xOrd
theorem minXOrder_def (r : ℕ) (P : JetPoly) : MinXOrder r P = ∀ mon ∈ P, r ≤ mon.xOrd := by rfl
@[simp] theorem minXOrder_iff {r : ℕ} {P : JetPoly} :
    MinXOrder r P ↔ ∀ mon ∈ P, r ≤ mon.xOrd := by rfl
/-- Predicate stating that every `τ^0` monomial in `P` has zero time-derivative order. -/
def TauZeroPureSpace (P : JetPoly) : Prop := ∀ mon ∈ P, mon.tauPow = 0 → mon.tOrd = 0
theorem tauZeroPureSpace_def (P : JetPoly) :
    TauZeroPureSpace P = ∀ mon ∈ P, mon.tauPow = 0 → mon.tOrd = 0 := by rfl
@[simp] theorem tauZeroPureSpace_iff {P : JetPoly} :
    TauZeroPureSpace P ↔ ∀ mon ∈ P, mon.tauPow = 0 → mon.tOrd = 0 := by rfl
/-- Sub-polynomial of `τ^0` monomials (`tauPow = 0`) in `P`. -/
def tauZeroPart (P : JetPoly) : JetPoly := P.filter fun mon ↦ mon.tauPow == 0
theorem tauZeroPart_def (P : JetPoly) :
    tauZeroPart P = P.filter fun mon ↦ mon.tauPow == 0 := by rfl
/-- Remainder jet polynomial obtained from `1 ≤ tauPow` monomials after decrementing `tauPow`. -/
def tauRemPart (P : JetPoly) : JetPoly :=
  (P.filter fun mon ↦ mon.tauPow != 0).map fun mon ↦ { mon with tauPow := mon.tauPow - 1 }
theorem tauRemPart_def (P : JetPoly) : tauRemPart P =
    (P.filter fun mon ↦ mon.tauPow != 0).map fun mon ↦ { mon with tauPow := mon.tauPow - 1 } :=
  by rfl

/-- Right-inverse identity `(antiDx P).dx = P` whenever every monomial of `P` has `1 ≤ xOrd`. -/
theorem dx_antiDx_eq {P : JetPoly} (h : MinXOrder 1 P) : (antiDx P).dx = P := by
  induction P with
  | nil => rfl
  | cons mon Q ih =>
    have hmon : 1 ≤ mon.xOrd := h mon List.mem_cons_self
    simp only [antiDx_cons, dx_cons, ih fun m hm ↦ h m (List.mem_cons_of_mem _ hm)]
    congr 1; ext <;> simp; omega

@[simp] theorem antiDx_dx_eq (P : JetPoly) : P.dx.antiDx = P := by
  induction P with | nil => rfl | cons _ _ ih => simp [ih]

theorem MaxOrder.mono {k₁ k₂ : ℕ} {P : JetPoly} (h : MaxOrder k₁ P) (hk : k₁ ≤ k₂) :
    MaxOrder k₂ P := fun mon hmon ↦ (h mon hmon).trans hk
theorem maxOrder_nil (k : ℕ) : MaxOrder k [] := fun _ hm ↦ nomatch hm
theorem maxOrder_single {d α β k : ℕ} (c : ℝ) (h : α + β ≤ k) : MaxOrder k (single d α β c) := by
  intro mon hmon; rw [single_def, List.mem_singleton] at hmon; subst hmon; exact h
theorem MaxOrder.scale {k : ℕ} {P : JetPoly} (c : ℝ) (h : MaxOrder k P) :
    MaxOrder k (P.scale c) := by
  intro _ hmon; rw [scale_def, List.mem_map] at hmon; obtain ⟨m, hm, rfl⟩ := hmon; exact h m hm
theorem MaxOrder.neg {k : ℕ} {P : JetPoly} (h : MaxOrder k P) : MaxOrder k P.neg := h.scale (-1)
theorem MaxOrder.add {k : ℕ} {P Q : JetPoly} (hP : MaxOrder k P) (hQ : MaxOrder k Q) :
    MaxOrder k (P.add Q) := by
  intro mon hm; rw [add_def, List.mem_append] at hm; exact hm.elim (hP mon) (hQ mon)
theorem MaxOrder.sub {k : ℕ} {P Q : JetPoly} (hP : MaxOrder k P) (hQ : MaxOrder k Q) :
    MaxOrder k (P.sub Q) := hP.add hQ.neg
theorem MaxOrder.dx {k : ℕ} {P : JetPoly} (h : MaxOrder k P) : MaxOrder (k + 1) P.dx := by
  intro _ hm; rw [dx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; dsimp; omega
theorem MaxOrder.dt {k : ℕ} {P : JetPoly} (h : MaxOrder k P) : MaxOrder (k + 1) P.dt := by
  intro _ hm; rw [dt_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; dsimp; omega
theorem MaxOrder.tauDt {k : ℕ} {P : JetPoly} (h : MaxOrder k P) : MaxOrder (k + 1) P.tauDt := by
  intro _ hm; rw [tauDt_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; dsimp; omega
theorem MaxOrder.mulTau {k : ℕ} {P : JetPoly} (h : MaxOrder k P) : MaxOrder k P.mulTau := by
  intro _ hm; rw [mulTau_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm
theorem MaxOrder.antiDx {k : ℕ} {P : JetPoly} (h : MaxOrder k P) : MaxOrder k P.antiDx := by
  intro _ hm; rw [antiDx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; dsimp; omega
theorem MaxOrder.antiDx_sub_one {k : ℕ} {P : JetPoly} (h : MaxOrder k P) (hx : MinXOrder 1 P) :
    MaxOrder (k - 1) P.antiDx := by
  intro _ hm; rw [antiDx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; have := hx m hm; dsimp; omega
theorem MaxOrder.tauZeroPart {k : ℕ} {P : JetPoly} (h : MaxOrder k P) :
    MaxOrder k P.tauZeroPart := by
  intro mon hm; rw [tauZeroPart_def, List.mem_filter] at hm; exact h mon hm.1
theorem MaxOrder.tauRemPart {k : ℕ} {P : JetPoly} (h : MaxOrder k P) :
    MaxOrder k P.tauRemPart := by
  intro _ hm; rw [tauRemPart_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  rw [List.mem_filter] at hm; exact h m hm.1

theorem MinXOrder.mono {r₁ r₂ : ℕ} {P : JetPoly} (h : MinXOrder r₂ P) (hr : r₁ ≤ r₂) :
    MinXOrder r₁ P := fun mon hmon ↦ hr.trans (h mon hmon)
theorem minXOrder_nil (r : ℕ) : MinXOrder r [] := fun _ hm ↦ nomatch hm
theorem minXOrder_single {d α β r : ℕ} (c : ℝ) (h : r ≤ β) : MinXOrder r (single d α β c) := by
  intro mon hmon; rw [single_def, List.mem_singleton] at hmon; subst hmon; exact h
theorem minXOrder_one_dx (P : JetPoly) : MinXOrder 1 P.dx := by
  intro _ hm; rw [dx_def, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; dsimp; omega
theorem MinXOrder.scale {r : ℕ} {P : JetPoly} (c : ℝ) (h : MinXOrder r P) :
    MinXOrder r (P.scale c) := by
  intro _ hm; rw [scale_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm
theorem MinXOrder.neg {r : ℕ} {P : JetPoly} (h : MinXOrder r P) : MinXOrder r P.neg := h.scale (-1)
theorem MinXOrder.add {r : ℕ} {P Q : JetPoly} (hP : MinXOrder r P) (hQ : MinXOrder r Q) :
    MinXOrder r (P.add Q) := by
  intro mon hm; rw [add_def, List.mem_append] at hm; exact hm.elim (hP mon) (hQ mon)
theorem MinXOrder.sub {r : ℕ} {P Q : JetPoly} (hP : MinXOrder r P) (hQ : MinXOrder r Q) :
    MinXOrder r (P.sub Q) := hP.add hQ.neg
theorem MinXOrder.dx {r : ℕ} {P : JetPoly} (h : MinXOrder r P) : MinXOrder (r + 1) P.dx := by
  intro _ hm; rw [dx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; dsimp; omega
theorem MinXOrder.dt {r : ℕ} {P : JetPoly} (h : MinXOrder r P) : MinXOrder r P.dt := by
  intro _ hm; rw [dt_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm
theorem MinXOrder.tauDt {r : ℕ} {P : JetPoly} (h : MinXOrder r P) : MinXOrder r P.tauDt := by
  intro _ hm; rw [tauDt_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm
theorem MinXOrder.mulTau {r : ℕ} {P : JetPoly} (h : MinXOrder r P) : MinXOrder r P.mulTau := by
  intro _ hm; rw [mulTau_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm
theorem MinXOrder.antiDx {r : ℕ} {P : JetPoly} (h : MinXOrder (r + 1) P) :
    MinXOrder r P.antiDx := by
  intro _ hm; rw [antiDx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm
  have := h m hm; dsimp; omega

theorem tauZeroPureSpace_nil : TauZeroPureSpace [] := fun _ hm ↦ nomatch hm
theorem tauZeroPureSpace_single {d α β : ℕ} (c : ℝ) (h : d = 0 → α = 0) :
    TauZeroPureSpace (single d α β c) := by
  intro mon hmon hd; rw [single_def, List.mem_singleton] at hmon; subst hmon; exact h hd
theorem tauZeroPureSpace_tauDt (P : JetPoly) : TauZeroPureSpace P.tauDt := by
  intro _ hm hd; rw [tauDt_def, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; dsimp at hd; omega
theorem tauZeroPureSpace_mulTau (P : JetPoly) : TauZeroPureSpace P.mulTau := by
  intro _ hm hd; rw [mulTau_def, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; dsimp at hd; omega
theorem TauZeroPureSpace.scale (c : ℝ) {P : JetPoly} (h : TauZeroPureSpace P) :
    TauZeroPureSpace (P.scale c) := by
  intro _ hm hd; rw [scale_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm hd
theorem TauZeroPureSpace.neg {P : JetPoly} (h : TauZeroPureSpace P) : TauZeroPureSpace P.neg :=
  h.scale (-1)
theorem TauZeroPureSpace.add {P Q : JetPoly} (hP : TauZeroPureSpace P)
    (hQ : TauZeroPureSpace Q) : TauZeroPureSpace (P.add Q) := by
  intro mon hm hd; rw [add_def, List.mem_append] at hm
  exact hm.elim (fun h ↦ hP mon h hd) (fun h ↦ hQ mon h hd)
theorem TauZeroPureSpace.sub {P Q : JetPoly} (hP : TauZeroPureSpace P)
    (hQ : TauZeroPureSpace Q) : TauZeroPureSpace (P.sub Q) := hP.add hQ.neg
theorem TauZeroPureSpace.dx {P : JetPoly} (h : TauZeroPureSpace P) : TauZeroPureSpace P.dx := by
  intro _ hm hd; rw [dx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm hd
theorem TauZeroPureSpace.antiDx {P : JetPoly} (h : TauZeroPureSpace P) :
    TauZeroPureSpace P.antiDx := by
  intro _ hm hd; rw [antiDx_def, List.mem_map] at hm; obtain ⟨m, hm, rfl⟩ := hm; exact h m hm hd

end JetPoly

/-! ### Section 2: Evaluation of symbolic jet polynomials on `(0, T) × AddCircle L` and `t = 0` -/

private def evalJetSum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℕ → ℕ → M) (τ : ℝ) (P : JetPoly) : M :=
  (P.map fun mon ↦ (mon.coeff * τ ^ mon.tauPow) • F mon.tOrd mon.xOrd).sum

private theorem evalJetSum_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℕ → ℕ → M) (τ : ℝ) (P Q : JetPoly) :
    evalJetSum F τ (P.add Q) = evalJetSum F τ P + evalJetSum F τ Q := by
  simp [evalJetSum, JetPoly.add_def, List.map_append, List.sum_append]

private theorem evalJetSum_scale {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℕ → ℕ → M) (τ c : ℝ) (P : JetPoly) :
    evalJetSum F τ (P.scale c) = c • evalJetSum F τ P := by
  induction P with
  | nil => simp [evalJetSum]
  | cons mon Q ih =>
    simp only [JetPoly.scale_cons, evalJetSum, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, mul_assoc, mul_smul]

private theorem evalJetSum_mulTau {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℕ → ℕ → M) (τ : ℝ) (P : JetPoly) :
    evalJetSum F τ P.mulTau = τ • evalJetSum F τ P := by
  induction P with
  | nil => simp [evalJetSum]
  | cons mon Q ih =>
    simp only [JetPoly.mulTau_cons, evalJetSum, List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, show mon.coeff * τ ^ (mon.tauPow + 1) = τ * (mon.coeff * τ ^ mon.tauPow) by
      rw [pow_succ]; ring, mul_smul]

private theorem evalJetSum_decomp_tauZero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℕ → ℕ → M) (τ : ℝ) (P : JetPoly) :
    evalJetSum F τ P = evalJetSum F τ P.tauZeroPart + τ • evalJetSum F τ P.tauRemPart := by
  induction P with
  | nil => simp [evalJetSum, JetPoly.tauZeroPart_def, JetPoly.tauRemPart_def]
  | cons mon Q ih =>
    rcases Nat.eq_zero_or_pos mon.tauPow with hd0 | hdpos
    · simp only [evalJetSum, JetPoly.tauZeroPart_def, JetPoly.tauRemPart_def, List.filter_cons,
        hd0, beq_self_eq_true, bne_self_eq_false, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [add_assoc]; congr 1
    · have hbeq : (mon.tauPow == 0) = false := beq_eq_false_iff_ne.2 hdpos.ne'
      have hbne : (mon.tauPow != 0) = true := bne_iff_ne.2 hdpos.ne'
      simp only [evalJetSum, JetPoly.tauZeroPart_def, JetPoly.tauRemPart_def, List.filter_cons,
        hbeq, hbne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, smul_add]
      have hpow : mon.coeff * τ ^ mon.tauPow = τ * (mon.coeff * τ ^ (mon.tauPow - 1)) := by
        conv_lhs => rw [show mon.tauPow = (mon.tauPow - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow, mul_smul]
      have ih' : (List.map (fun m ↦ (m.coeff * τ ^ m.tauPow) • F m.tOrd m.xOrd) Q).sum =
          (List.map (fun m ↦ (m.coeff * τ ^ m.tauPow) • F m.tOrd m.xOrd)
            (List.filter (fun m ↦ m.tauPow == 0) Q)).sum +
          τ • (List.map (fun m ↦ (m.coeff * τ ^ m.tauPow) • F m.tOrd m.xOrd)
            (List.map (fun m ↦ { m with tauPow := m.tauPow - 1 })
              (List.filter (fun m ↦ m.tauPow != 0) Q))).sum := ih
      rw [ih']; abel

private theorem evalJetSum_tauZeroPart_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F : ℕ → ℕ → M) (τ : ℝ) (P : JetPoly) :
    evalJetSum F τ P.tauZeroPart = evalJetSum F 0 P.tauZeroPart := by
  simp only [evalJetSum, JetPoly.tauZeroPart_def]; congr 1
  refine List.map_congr_left fun mon hmon ↦ ?_
  rw [List.mem_filter, beq_iff_eq] at hmon; simp [hmon.2]

/-- Evaluate a symbolic jet polynomial `P` on `u` at relaxation parameter `τ` on
`(0, T) × AddCircle L`. -/
def evalJetPoly (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P : JetPoly) : ℝ → AddCircle L → ℝ :=
  (P.map fun mon ↦
    (mon.coeff * τ ^ mon.tauPow) • weakPartial L T ⊤ m mon.tOrd mon.xOrd u).sum

theorem evalJetPoly_def (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P : JetPoly) : evalJetPoly L T m u τ P = (P.map fun mon ↦
      (mon.coeff * τ ^ mon.tauPow) • weakPartial L T ⊤ m mon.tOrd mon.xOrd u).sum := by rfl

/-- Evaluate the `t = 0` initial trace of `P` for `(u, u₀)` at relaxation parameter `τ` on
`AddCircle L`. -/
def evalJetInit (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) : AddCircle L → ℝ :=
  (P.map fun mon ↦ (mon.coeff * τ ^ mon.tauPow) •
    (if mon.tOrd = 0 then spaceWeakDeriv mon.xOrd u₀
     else weakPartialTrace L T ⊤ m mon.tOrd mon.xOrd u)).sum

theorem evalJetInit_def (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) : evalJetInit L T m u u₀ τ P =
      (P.map fun mon ↦ (mon.coeff * τ ^ mon.tauPow) •
        (if mon.tOrd = 0 then spaceWeakDeriv mon.xOrd u₀
         else weakPartialTrace L T ⊤ m mon.tOrd mon.xOrd u)).sum := by rfl

@[simp] theorem evalJetPoly_nil (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ) :
    evalJetPoly L T m u τ [] = 0 := by rfl
@[simp] theorem evalJetPoly_cons (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (mon : JetMonom) (P : JetPoly) : evalJetPoly L T m u τ (mon :: P) =
      (mon.coeff * τ ^ mon.tauPow) • weakPartial L T ⊤ m mon.tOrd mon.xOrd u +
        evalJetPoly L T m u τ P := by cases mon; simp [evalJetPoly]
@[simp] theorem evalJetInit_nil (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) : evalJetInit L T m u u₀ τ [] = 0 := by rfl
@[simp] theorem evalJetInit_cons (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (mon : JetMonom) (P : JetPoly) :
    evalJetInit L T m u u₀ τ (mon :: P) = (mon.coeff * τ ^ mon.tauPow) •
      (if mon.tOrd = 0 then spaceWeakDeriv mon.xOrd u₀
       else weakPartialTrace L T ⊤ m mon.tOrd mon.xOrd u) + evalJetInit L T m u u₀ τ P := by
  cases mon; simp [evalJetInit]
@[simp] theorem evalJetPoly_single (L T : ℝ) [Fact (0 < L)] (m d α β : ℕ)
    (u : ℝ → AddCircle L → ℝ) (τ c : ℝ) : evalJetPoly L T m u τ (JetPoly.single d α β c) =
      (c * τ ^ d) • weakPartial L T ⊤ m α β u := by simp [JetPoly.single_def]
theorem evalJetPoly_single_zero_zero_zero (L T : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : ℝ → AddCircle L → ℝ) (τ c : ℝ) :
    evalJetPoly L T m u τ (JetPoly.single 0 0 0 c) = c • u := by simp
@[simp] theorem evalJetInit_single (L T : ℝ) [Fact (0 < L)] (m d α β : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ c : ℝ) : evalJetInit L T m u u₀ τ (JetPoly.single d α β c) =
      (c * τ ^ d) • (if α = 0 then spaceWeakDeriv β u₀ else weakPartialTrace L T ⊤ m α β u) := by
  simp [JetPoly.single_def]

/-- Evaluation of `(0, 0, j, c)` under `evalJetInit` yields `c • spaceWeakDeriv j u₀`. -/
theorem evalJetInit_single_zero_zero (L T : ℝ) [Fact (0 < L)] (m j : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ c : ℝ) :
    evalJetInit L T m u u₀ τ (JetPoly.single 0 0 j c) = c • spaceWeakDeriv j u₀ := by simp

theorem evalJetPoly_add (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P Q : JetPoly) :
    evalJetPoly L T m u τ (P.add Q) = evalJetPoly L T m u τ P + evalJetPoly L T m u τ Q :=
  evalJetSum_add (fun α β ↦ weakPartial L T ⊤ m α β u) τ P Q
theorem evalJetPoly_scale (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ c : ℝ)
    (P : JetPoly) : evalJetPoly L T m u τ (P.scale c) = c • evalJetPoly L T m u τ P :=
  evalJetSum_scale (fun α β ↦ weakPartial L T ⊤ m α β u) τ c P
theorem evalJetPoly_neg (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P : JetPoly) : evalJetPoly L T m u τ P.neg = -evalJetPoly L T m u τ P := by
  rw [JetPoly.neg_def, evalJetPoly_scale, neg_one_smul]
theorem evalJetPoly_sub (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P Q : JetPoly) :
    evalJetPoly L T m u τ (P.sub Q) = evalJetPoly L T m u τ P - evalJetPoly L T m u τ Q := by
  rw [JetPoly.sub_def, ← JetPoly.add_def, evalJetPoly_add, evalJetPoly_neg, sub_eq_add_neg]
theorem evalJetPoly_mulTau (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P : JetPoly) : evalJetPoly L T m u τ P.mulTau = τ • evalJetPoly L T m u τ P :=
  evalJetSum_mulTau (fun α β ↦ weakPartial L T ⊤ m α β u) τ P
theorem evalJetPoly_tauDt (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (P : JetPoly) : evalJetPoly L T m u τ P.tauDt = τ • evalJetPoly L T m u τ P.dt := by
  rw [JetPoly.tauDt_eq_mulTau_dt, evalJetPoly_mulTau]
theorem evalJetPoly_decomp_tauZero (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (τ : ℝ) (P : JetPoly) : evalJetPoly L T m u τ P =
      evalJetPoly L T m u τ P.tauZeroPart + τ • evalJetPoly L T m u τ P.tauRemPart :=
  evalJetSum_decomp_tauZero (fun α β ↦ weakPartial L T ⊤ m α β u) τ P
theorem evalJetPoly_tauZeroPart_eq_zero (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (τ : ℝ) (P : JetPoly) : evalJetPoly L T m u τ P.tauZeroPart =
      evalJetPoly L T m u 0 P.tauZeroPart :=
  evalJetSum_tauZeroPart_eq_zero (fun α β ↦ weakPartial L T ⊤ m α β u) τ P

theorem evalJetInit_add (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P Q : JetPoly) : evalJetInit L T m u u₀ τ (P.add Q) =
      evalJetInit L T m u u₀ τ P + evalJetInit L T m u u₀ τ Q :=
  evalJetSum_add (fun α β ↦ if α = 0 then spaceWeakDeriv β u₀ else weakPartialTrace L T ⊤ m α β u)
    τ P Q
theorem evalJetInit_scale (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ c : ℝ) (P : JetPoly) :
    evalJetInit L T m u u₀ τ (P.scale c) = c • evalJetInit L T m u u₀ τ P :=
  evalJetSum_scale
    (fun α β ↦ if α = 0 then spaceWeakDeriv β u₀ else weakPartialTrace L T ⊤ m α β u) τ c P
theorem evalJetInit_neg (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) :
    evalJetInit L T m u u₀ τ P.neg = -evalJetInit L T m u u₀ τ P := by
  rw [JetPoly.neg_def, evalJetInit_scale, neg_one_smul]
theorem evalJetInit_sub (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P Q : JetPoly) : evalJetInit L T m u u₀ τ (P.sub Q) =
      evalJetInit L T m u u₀ τ P - evalJetInit L T m u u₀ τ Q := by
  rw [JetPoly.sub_def, ← JetPoly.add_def, evalJetInit_add, evalJetInit_neg, sub_eq_add_neg]
theorem evalJetInit_mulTau (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) :
    evalJetInit L T m u u₀ τ P.mulTau = τ • evalJetInit L T m u u₀ τ P :=
  evalJetSum_mulTau
    (fun α β ↦ if α = 0 then spaceWeakDeriv β u₀ else weakPartialTrace L T ⊤ m α β u) τ P
theorem evalJetInit_decomp_tauZero (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) : evalJetInit L T m u u₀ τ P =
      evalJetInit L T m u u₀ τ P.tauZeroPart + τ • evalJetInit L T m u u₀ τ P.tauRemPart :=
  evalJetSum_decomp_tauZero
    (fun α β ↦ if α = 0 then spaceWeakDeriv β u₀ else weakPartialTrace L T ⊤ m α β u) τ P
theorem evalJetInit_tauZeroPart_eq_zero (L T : ℝ) [Fact (0 < L)] (m : ℕ) (u : ℝ → AddCircle L → ℝ)
    (u₀ : AddCircle L → ℝ) (τ : ℝ) (P : JetPoly) : evalJetInit L T m u u₀ τ P.tauZeroPart =
      evalJetInit L T m u u₀ 0 P.tauZeroPart :=
  evalJetSum_tauZeroPart_eq_zero
    (fun α β ↦ if α = 0 then spaceWeakDeriv β u₀ else weakPartialTrace L T ⊤ m α β u) τ P

/-- Under `TauZeroPureSpace P`, `evalJetInit` on `P.tauZeroPart` depends only on `u₀`. -/
theorem evalJetInit_tauZeroPart_of_tauZeroPureSpace (L T : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : ℝ → AddCircle L → ℝ) (u₀ : AddCircle L → ℝ) (τ : ℝ) {P : JetPoly}
    (hP : JetPoly.TauZeroPureSpace P) : evalJetInit L T m u u₀ τ P.tauZeroPart =
      (P.tauZeroPart.map fun mon ↦ mon.coeff • spaceWeakDeriv mon.xOrd u₀).sum := by
  simp only [evalJetInit_def, JetPoly.tauZeroPart_def]; congr 1
  refine List.map_congr_left fun mon hm ↦ ?_
  rw [List.mem_filter, beq_iff_eq] at hm; simp [hm.2, hP mon hm.1 hm.2]

/-! ### Section 3: Regularity, weak derivatives, traces, and `τ`-uniform `O(1)` / `O(τ)` bounds -/

/-- `L^∞((0, T) × AddCircle L)` membership of `evalJetPoly L T m u τ P` when `u ∈ W^{m,∞}` and
`MaxOrder m P`. -/
theorem memLp_top_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (τ : ℝ) {P : JetPoly} (hP : JetPoly.MaxOrder m P) :
    MemLp (Function.uncurry (evalJetPoly L T m u τ P)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  induction P with
  | nil => exact MemLp.zero.ae_eq (.of_forall fun ⟨_, _⟩ ↦ rfl)
  | cons mon Q ih =>
    have hmon := hP mon List.mem_cons_self
    have hw := (hu.memLp_top_weakPartial hmon).const_smul (mon.coeff * τ ^ mon.tauPow)
    exact (hw.add (ih fun m' hm' ↦ hP m' (List.mem_cons_of_mem _ hm'))).ae_eq
      (.of_forall fun ⟨t, x⟩ ↦ by simp)

/-- `L^2((0, T) × AddCircle L)` membership of `evalJetPoly L T m u τ P` when `u ∈ W^{m,∞}` and
`MaxOrder m P`. -/
theorem memLp_two_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (τ : ℝ) {P : JetPoly} (hP : JetPoly.MaxOrder m P) :
    MemLp (Function.uncurry (evalJetPoly L T m u τ P)) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  have := isFiniteMeasure_prod_slab L T
  exact (memLp_top_evalJetPoly hu τ hP).mono_exponent le_top

/-- `MemLinfL2 T` membership of `evalJetPoly L T m u τ P` when `u ∈ W^{m,∞}` and `MaxOrder m P`. -/
theorem memLinfL2_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (τ : ℝ) {P : JetPoly} (hP : JetPoly.MaxOrder m P) :
    MemLinfL2 T (evalJetPoly L T m u τ P) :=
  memLinfL2_of_memLp_top (memLp_top_evalJetPoly hu τ hP)

private theorem exists_ae_uniform_bound_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) {P : JetPoly}
    (hP : JetPoly.MaxOrder m P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
      ∀ τ ∈ Ioc (0 : ℝ) 1, |evalJetPoly L T m u τ P z.1 z.2| ≤ B := by
  let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure (AddCircle L))
  induction P with
  | nil => exact ⟨0, le_rfl, .of_forall fun _ _ _ ↦ by simp⟩
  | cons mon Q ih =>
    have hmon := hP mon List.mem_cons_self
    obtain ⟨BQ, hBQ_nn, hBQ⟩ := ih fun m' hm' ↦ hP m' (List.mem_cons_of_mem _ hm')
    have hw_top := hu.memLp_top_weakPartial hmon
    set Bw : ℝ :=
      (eLpNormEssSup (Function.uncurry (weakPartial L T ⊤ m mon.tOrd mon.xOrd u)) μ).toReal
    have hne :
        eLpNormEssSup (Function.uncurry (weakPartial L T ⊤ m mon.tOrd mon.xOrd u)) μ ≠ ⊤ := by
      have h := hw_top.eLpNorm_ne_top; rwa [eLpNorm_exponent_top hw_top.aestronglyMeasurable] at h
    refine ⟨|mon.coeff| * Bw + BQ, by positivity, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup
      (f := Function.uncurry (weakPartial L T ⊤ m mon.tOrd mon.xOrd u)) (μ := μ), hBQ]
      with ⟨t, x⟩ hwx hQx τ hτ
    have hw_le : |weakPartial L T ⊤ m mon.tOrd mon.xOrd u t x| ≤ Bw := by
      rw [← ENNReal.toReal_ofReal (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
      exact ENNReal.toReal_mono hne hwx
    have hτ_pow : |τ ^ mon.tauPow| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hτ.1.le _)]; exact pow_le_one₀ hτ.1.le hτ.2
    simp only [evalJetPoly_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |(mon.coeff * τ ^ mon.tauPow) * weakPartial L T ⊤ m mon.tOrd mon.xOrd u t x +
            evalJetPoly L T m u τ Q t x|
        ≤ |mon.coeff| * |τ ^ mon.tauPow| * |weakPartial L T ⊤ m mon.tOrd mon.xOrd u t x| +
            |evalJetPoly L T m u τ Q t x| := by
          simpa only [abs_mul] using abs_add_le
            ((mon.coeff * τ ^ mon.tauPow) * weakPartial L T ⊤ m mon.tOrd mon.xOrd u t x)
            (evalJetPoly L T m u τ Q t x)
      _ ≤ (|mon.coeff| * 1) * Bw + BQ := add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hτ_pow (abs_nonneg _)) hw_le
            (abs_nonneg _) (by positivity)) (hQx τ hτ)
      _ = |mon.coeff| * Bw + BQ := by ring

/-- Uniform `L^∞` and `L^2` spacetime bounds on `evalJetPoly L T m u τ P` across `τ ∈ (0, 1]`
whenever `u ∈ W^{m,∞}((0, T) × AddCircle L)` and `MaxOrder m P`. -/
theorem exists_uniform_bound_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ}
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) {P : JetPoly}
    (hP : JetPoly.MaxOrder m P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      (∀ᵐ z : ℝ × AddCircle L ∂((volume.restrict (Ioo 0 T)).prod volume),
        |evalJetPoly L T m u τ P z.1 z.2| ≤ C) ∧
      ∫ z : ℝ × AddCircle L, (evalJetPoly L T m u τ P z.1 z.2) ^ 2
        ∂((volume.restrict (Ioo 0 T)).prod volume) ≤ C ^ 2 := by
  let μ := (volume.restrict (Ioo 0 T)).prod (volume : Measure (AddCircle L))
  have := isFiniteMeasure_prod_slab L T
  obtain ⟨B, hB_nn, hB_ae⟩ := exists_ae_uniform_bound_evalJetPoly hu hP
  set V : ℝ := (μ univ).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set S : ℝ := max 1 (Real.sqrt V)
  have h1_le_S : 1 ≤ S := le_max_left _ _
  refine ⟨S * B, by positivity, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hB_ae] with z hz; exact (hz τ hτ).trans (by nlinarith)
  · have h_sq_ae : ∀ᵐ z : ℝ × AddCircle L ∂μ, (evalJetPoly L T m u τ P z.1 z.2) ^ 2 ≤ B ^ 2 :=
      hB_ae.mono fun z hz ↦ by nlinarith [abs_le.1 (hz τ hτ)]
    calc ∫ z : ℝ × AddCircle L, (evalJetPoly L T m u τ P z.1 z.2) ^ 2 ∂μ
        ≤ ∫ _ : ℝ × AddCircle L, B ^ 2 ∂μ :=
          integral_mono_ae (memLp_two_evalJetPoly hu τ hP).integrable_sq
            (integrable_const (B ^ 2)) h_sq_ae
      _ = (Real.sqrt V) ^ 2 * B ^ 2 := by simp [V, Measure.real, Real.sq_sqrt hV_nn]
      _ ≤ S ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg V) (le_max_right 1 _) 2) (sq_nonneg B)
      _ = (S * B) ^ 2 := by ring

private lemma contDiff_spacetimeCover_zero (L : ℝ) :
    ContDiff ℝ 1 (spacetimeCover (0 : ℝ → AddCircle L → ℝ)) := by
  rw [show spacetimeCover (0 : ℝ → AddCircle L → ℝ) = fun _ ↦ 0 by ext; simp [spacetimeCover_apply]]
  exact contDiff_const

private theorem hasPeriodicWeakTimeDeriv_zero (L T : ℝ) : HasPeriodicWeakTimeDeriv L T 0 0 := by
  have h := hasPeriodicWeakTimeDeriv_of_contDiff 0 (contDiff_spacetimeCover_zero L) (T := T)
  have heq : periodicTimeDeriv (0 : ℝ → AddCircle L → ℝ) = 0 := by
    ext t x; rw [periodicTimeDeriv_apply]; simp
  rwa [heq] at h

private theorem hasPeriodicWeakSpaceDeriv_zero (L T : ℝ) : HasPeriodicWeakSpaceDeriv L T 0 0 := by
  have h := hasPeriodicWeakSpaceDeriv_of_contDiff 0 (contDiff_spacetimeCover_zero L) (T := T)
  have heq : (fun t : ℝ ↦ periodicSpaceDeriv ((0 : ℝ → AddCircle L → ℝ) t)) = 0 := by
    ext t x; induction x using QuotientAddGroup.induction_on with
    | H y => rw [periodicSpaceDeriv_coe, spaceCover_def]; simp
  rwa [heq] at h

/-- Weak time derivative `∂_t (evalJetPoly ... P) = evalJetPoly ... P.dt` when `1 ≤ m` and
`MaxOrder (m - 1) P`. -/
theorem hasPeriodicWeakTimeDeriv_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) (τ : ℝ) {P : JetPoly}
    (hP : JetPoly.MaxOrder (m - 1) P) :
    HasPeriodicWeakTimeDeriv L T (evalJetPoly L T m u τ P) (evalJetPoly L T m u τ P.dt) := by
  induction P with
  | nil => exact hasPeriodicWeakTimeDeriv_zero L T
  | cons mon Q ih =>
    have hmon : mon.tOrd + mon.xOrd + 1 ≤ m := by have := hP mon List.mem_cons_self; omega
    simp only [JetPoly.dt_cons, evalJetPoly_cons]
    exact ((hu.hasPeriodicWeakTimeDeriv_weakPartial hmon).const_smul
      (mon.coeff * τ ^ mon.tauPow)).add (ih fun m' hm' ↦ hP m' (List.mem_cons_of_mem _ hm'))

/-- Weak spatial derivative `∂_x (evalJetPoly ... P) = evalJetPoly ... P.dx` when `1 ≤ m` and
`MaxOrder (m - 1) P`. -/
theorem hasPeriodicWeakSpaceDeriv_evalJetPoly {L T : ℝ} [Fact (0 < L)] {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) (τ : ℝ) {P : JetPoly}
    (hP : JetPoly.MaxOrder (m - 1) P) :
    HasPeriodicWeakSpaceDeriv L T (evalJetPoly L T m u τ P) (evalJetPoly L T m u τ P.dx) := by
  induction P with
  | nil => exact hasPeriodicWeakSpaceDeriv_zero L T
  | cons mon Q ih =>
    have hmon : mon.tOrd + mon.xOrd + 1 ≤ m := by have := hP mon List.mem_cons_self; omega
    simp only [JetPoly.dx_cons, evalJetPoly_cons]
    exact ((hu.hasPeriodicWeakSpaceDeriv_weakPartial hmon).const_smul
      (mon.coeff * τ ^ mon.tauPow)).add (ih fun m' hm' ↦ hP m' (List.mem_cons_of_mem _ hm'))

/-- Initial `L^2(AddCircle L)` trace `HasInitialL2Trace L (evalJetPoly ... P) (evalJetInit ... P)`
when `0 < T`, `1 ≤ m`, and `MaxOrder (m - 1) P`. -/
theorem hasInitialL2Trace_evalJetPoly {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (htr : HasInitialL2Trace L u u₀) (τ : ℝ) {P : JetPoly} (hP : JetPoly.MaxOrder (m - 1) P) :
    HasInitialL2Trace L (evalJetPoly L T m u τ P) (evalJetInit L T m u u₀ τ P) := by
  induction P with
  | nil => exact hasInitialL2Trace_zero L
  | cons mon Q ih =>
    have hmon : mon.tOrd + mon.xOrd + 1 ≤ m := by have := hP mon List.mem_cons_self; omega
    simp only [evalJetPoly_cons, evalJetInit_cons]
    refine (HasInitialL2Trace.const_smul (mon.coeff * τ ^ mon.tauPow) ?_).add
      (ih fun m' hm' ↦ hP m' (List.mem_cons_of_mem _ hm'))
    by_cases ht0 : mon.tOrd = 0
    · simp only [ht0, ↓reduceIte]
      rcases Nat.eq_zero_or_pos mon.xOrd with hx0 | hxpos
      · simpa [hx0] using htr
      · exact hu.hasInitialL2Trace_weakPartial_zero hu₀ htr hT le_top hxpos (by omega)
    · simp only [ht0, ↓reduceIte]
      exact hu.hasInitialL2Trace_weakPartial hT le_top hmon (fun h ↦ ht0 (Prod.mk.inj h).1)

/-- `IsBoundedSmoothApproxTestField` for `evalJetPoly L T m u τ P` whenever `0 < T`, `1 ≤ m`, and
`MaxOrder (m - 1) P`. -/
theorem isBoundedSmoothApproxTestField_evalJetPoly {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    (htr : HasInitialL2Trace L u u₀) (τ : ℝ) {P : JetPoly} (hP : JetPoly.MaxOrder (m - 1) P) :
    IsBoundedSmoothApproxTestField L T
      (evalJetPoly L T m u τ P) (evalJetPoly L T m u τ P.dt)
      (evalJetPoly L T m u τ P.dx) (evalJetInit L T m u u₀ τ P) :=
  isBoundedSmoothApproxTestField_of_weakDeriv hT
    (memLp_top_evalJetPoly hu τ (hP.mono (Nat.sub_le m 1)))
    (memLp_top_evalJetPoly hu τ (by simpa [Nat.sub_add_cancel hm] using hP.dt))
    (memLp_top_evalJetPoly hu τ (by simpa [Nat.sub_add_cancel hm] using hP.dx))
    (hasPeriodicWeakTimeDeriv_evalJetPoly hm hu τ hP)
    (hasPeriodicWeakSpaceDeriv_evalJetPoly hm hu τ hP)
    (hasInitialL2Trace_evalJetPoly hT hm hu hu₀ htr τ hP)

private theorem eLpNorm_two_sq_eq_integral_sq_addCircle {L : ℝ} [Fact (0 < L)]
    {f : AddCircle L → ℝ} (hf : MemLp f 2 volume) :
    ∫ x : AddCircle L, (f x) ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  symm
  rw [(Lp.norm_toLp f hf).symm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp [hx, sq])

private theorem exists_uniform_l2_bound_evalJetInit {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    {Q : JetPoly} (hQ : JetPoly.MaxOrder (m - 1) Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      MemLp (evalJetInit L T m u u₀ τ Q) 2 volume ∧
        eLpNorm (evalJetInit L T m u u₀ τ Q) 2 volume ≤ ENNReal.ofReal B := by
  obtain ⟨hmem_u₀, -⟩ := memPeriodicSpaceWkp_and_weakDeriv_spaceWeakDeriv hu₀
  induction Q with
  | nil => exact ⟨0, le_rfl, fun _ _ ↦ ⟨MemLp.zero, by simp⟩⟩
  | cons mon R ih =>
    have hmon : mon.tOrd + mon.xOrd + 1 ≤ m := by have := hQ mon List.mem_cons_self; omega
    obtain ⟨BR, hBR_nn, hBR⟩ := ih fun m' hm' ↦ hQ m' (List.mem_cons_of_mem _ hm')
    let g : AddCircle L → ℝ :=
      if mon.tOrd = 0 then spaceWeakDeriv mon.xOrd u₀
      else weakPartialTrace L T ⊤ m mon.tOrd mon.xOrd u
    have hg : MemLp g 2 volume := by
      dsimp only [g]; split_ifs with ht0
      · exact (hmem_u₀ mon.xOrd (by omega)).2.mono_exponent le_top
      · exact hu.memLp_weakPartialTrace hT le_top hmon
    set Bg : ℝ := (eLpNorm g 2 volume).toReal
    refine ⟨|mon.coeff| * Bg + BR, by positivity, fun τ hτ ↦ ?_⟩
    obtain ⟨hmR, heR⟩ := hBR τ hτ; simp only [evalJetInit_cons]
    refine ⟨(hg.const_smul (mon.coeff * τ ^ mon.tauPow)).add hmR, ?_⟩
    have hτ_le : |mon.coeff * τ ^ mon.tauPow| ≤ |mon.coeff| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1.le _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)
    calc eLpNorm ((mon.coeff * τ ^ mon.tauPow) • g + evalJetInit L T m u u₀ τ R) 2 volume
        ≤ eLpNorm ((mon.coeff * τ ^ mon.tauPow) • g) 2 volume +
            eLpNorm (evalJetInit L T m u u₀ τ R) 2 volume := eLpNorm_add_le one_le_two
      _ = ENNReal.ofReal |mon.coeff * τ ^ mon.tauPow| * ENNReal.ofReal Bg +
            eLpNorm (evalJetInit L T m u u₀ τ R) 2 volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
      _ ≤ ENNReal.ofReal |mon.coeff| * ENNReal.ofReal Bg + ENNReal.ofReal BR :=
          add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hτ_le) _) heR
      _ = ENNReal.ofReal (|mon.coeff| * Bg + BR) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) hBR_nn]

/-- Uniform `O(τ)` error bound comparing `P` against its `τ = 0` part `P.tauZeroPart` in both
`L^∞(0, T; L^2(AddCircle L))` and initial `L^2(AddCircle L)` norm across `τ ∈ (0, 1]`. -/
theorem exists_tau_error_bound_evalJetPoly {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ m u) (hu₀ : MemPeriodicSpaceWkp L ⊤ m u₀)
    {P : JetPoly} (hP : JetPoly.MaxOrder (m - 1) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      linfL2Norm T (fun t x ↦
        evalJetPoly L T m u τ P t x - evalJetPoly L T m u τ P.tauZeroPart t x) ≤ C * τ ∧
      ∫ x : AddCircle L,
        (evalJetInit L T m u u₀ τ P x - evalJetInit L T m u u₀ τ P.tauZeroPart x) ^ 2 ≤
          (C * τ) ^ 2 := by
  have hRem_m : JetPoly.MaxOrder m P.tauRemPart := hP.tauRemPart.mono (Nat.sub_le m 1)
  obtain ⟨B₁, hB₁_nn, hB₁_ae⟩ := exists_ae_uniform_bound_evalJetPoly hu hRem_m
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_uniform_l2_bound_evalJetInit hT hm hu hu₀ hP.tauRemPart
  set C : ℝ := max (Real.sqrt L * B₁) B₂
  have hC_nn : 0 ≤ C := hB₂_nn.trans (le_max_right _ _)
  refine ⟨C, hC_nn, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · have hsub_eq : (fun t x ↦
        evalJetPoly L T m u τ P t x - evalJetPoly L T m u τ P.tauZeroPart t x) =
        fun t x ↦ τ * evalJetPoly L T m u τ P.tauRemPart t x := by
      ext t x
      have hd := congrFun (congrFun (evalJetPoly_decomp_tauZero L T m u τ P) t) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd; linarith
    have hlinf_le : linfL2Norm T (evalJetPoly L T m u τ P.tauRemPart) ≤ Real.sqrt L * B₁ :=
      (memLinfL2_and_linfL2Norm_le_of_ae_bound
        (memLp_top_evalJetPoly hu τ hRem_m).aestronglyMeasurable hB₁_nn
        (hB₁_ae.mono fun _ hz ↦ hz τ hτ)).2
    rw [hsub_eq, linfL2Norm_const_mul, abs_of_pos hτ.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hlinf_le.trans (le_max_left _ _)) hτ.1.le
  · obtain ⟨hm_rem, he_rem⟩ := hB₂ τ hτ
    have hsub_eq : (fun x : AddCircle L ↦
        (evalJetInit L T m u u₀ τ P x - evalJetInit L T m u u₀ τ P.tauZeroPart x) ^ 2) =
        fun x ↦ τ ^ 2 * (evalJetInit L T m u u₀ τ P.tauRemPart x) ^ 2 := by
      ext x; have hd := congrFun (evalJetInit_decomp_tauZero L T m u u₀ τ P) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd
      rw [show evalJetInit L T m u u₀ τ P x - evalJetInit L T m u u₀ τ P.tauZeroPart x =
        τ * evalJetInit L T m u u₀ τ P.tauRemPart x by linarith]; ring
    have htoReal_le : (eLpNorm (evalJetInit L T m u u₀ τ P.tauRemPart) 2 volume).toReal ≤ C :=
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top he_rem).trans_eq
        (ENNReal.toReal_ofReal hB₂_nn)).trans (le_max_right _ _)
    rw [hsub_eq, integral_const_mul, eLpNorm_two_sq_eq_integral_sq_addCircle hm_rem]
    calc τ ^ 2 * (eLpNorm (evalJetInit L T m u u₀ τ P.tauRemPart) 2 volume).toReal ^ 2
        ≤ τ ^ 2 * C ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal_le 2)
            (sq_nonneg τ)
      _ = (C * τ) ^ 2 := by ring

end Papers.arxiv_2508_04112
end
