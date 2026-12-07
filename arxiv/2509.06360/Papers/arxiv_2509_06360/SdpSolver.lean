module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun
public import Papers.arxiv_2509_06360.SdpConstraints

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime

/-!
# Deterministic Polynomial-Time Solver for the Fidelity Lower-Bound SDP Eq. (11)

This module constructs an explicit deterministic multi-tape Turing-machine polynomial-time solver
`solveSdp` for the semidefinite relaxation Eq. (11) (`eq:sdr`) of `arXiv:2509.06360` by combining
the polynomial-time generalized separation oracle `sdpCutSep` (`SdpConstraints`), the finite-
precision rational ellipsoid method (`PaperLib.Optimization.RationalEllipsoid`), and binary search
on the objective value:

* `SdpSolveInput`, `encSdpSolveInput`: rational instance bundle with unary subspace dimension `d`.
* `solveSdp`: deterministic rational ellipsoid + binary-search solver returning a rational witness
  matrix `z : List ℚ` in `ℝ^{d⁴}`.
* `solveSdp_computableInPolyTime`: unconditional `ComputableInPolyTime` certificate for `solveSdp`.
* `solveSdp_spec`: soundness and `ε`-optimality for every well-posed rational instance.
* `exists_polyTime_sdp_approx_of_lt_one`: for any real/complex Eq. (11) instance with
  `F_α, F_β⁺ < 1` and any `ε > 0`, `solveSdp` computes on a rational approximation an exact
  Eq. (11)-feasible matrix within `ε` of `sdpPrimalOpt`.
-/

public section

namespace Papers.arxiv_2509_06360

open Matrix Finset
open Cslib.LinearAlgebra
open PaperLib.Optimization.RationalEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime

open scoped ComplexOrder

/-! ### 1. Solver input bundle, parameters, and binary search -/

/-- Rational input bundle for solving the Eq. (11) fidelity lower-bound SDP to tolerance `eps`. -/
@[ext]
structure SdpSolveInput where
  /-- Subspace dimension `d ≥ 1` (encoded in unary). -/
  dim : ℕ
  /-- Rational diagonal lower bounds `F_0, ..., F_{d-1}`. -/
  fDiag : List ℚ
  /-- Rational superposition lower bounds `F_1^+, ..., F_{d-1}^+`. -/
  fSup : List ℚ
  /-- Dual coordinate representation of the objective matrix `C` in `ℚ^{d⁴}`. -/
  objVec : List ℚ
  /-- Uniform rational upper bound `M_max ∈ [0, 1)` on all lower bounds. -/
  mMax : ℚ
  /-- Target additive accuracy `ε > 0`. -/
  eps : ℚ
  deriving DecidableEq

/-- Binary Turing-machine encoding of `SdpSolveInput` with unary subspace dimension `dim`. -/
enc_structure encSdpSolveInput : SdpSolveInput where
  dim : encUnary,
  fDiag : (encList encRat),
  fSup : (encList encRat),
  objVec : (encList encRat),
  mMax : encRat,
  eps : encRat

/-- Outer Euclidean ball radius `R_out = d² + 1` in `ℝ^{d⁴}`. -/
@[expose] def sdpSolveRout (d : ℕ) : ℚ := ((d * d + 1 : ℕ) : ℚ)

/-- Objective coefficient bound `‖c‖₂² + 1`. -/
@[expose] def sdpSolveCbd (d : ℕ) (objVec : List ℚ) : ℚ :=
  qDot (sdpRealDim d) objVec objVec + 1

/-- Initial objective magnitude bound `B₀ = (‖c‖₂² + 1)(d² + 1)`. -/
@[expose] def sdpSolveObjBound (d : ℕ) (objVec : List ℚ) : ℚ :=
  sdpSolveCbd d objVec * sdpSolveRout d

/-- Polynomial inner ellipsoid radius `r_t` matching `cutBall_subset` at `δ = eps / 2`. -/
@[expose] def sdpSolveEllRad (d : ℕ) (objVec : List ℚ) (mMax eps : ℚ) : ℚ :=
  let delta := eps / 2
  let m0 := (1 + mMax) / 2
  let eps0 := min (m0 / 2) ((1 - m0) / (2 * (d : ℚ)))
  let r0 := min (eps0 / 2) ((1 - m0) / (16 * (d : ℚ)))
  let rout := sdpSolveRout d
  let cbd := sdpSolveCbd d objVec
  let theta := min (1 / 2 : ℚ) (delta / (4 * rout * cbd))
  min (theta * r0) (delta / (4 * cbd))

/-- Finite-precision rational ellipsoid parameters for `inp`. -/
@[expose] def sdpSolveParams (inp : SdpSolveInput) : Params :=
  mkParams (sdpRealDim inp.dim) (sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps)
    (sdpSolveRout inp.dim) []

/-- Initial rational ellipsoid state `E(R_out² I, 0)` for `inp`. -/
@[expose] def sdpSolveInit (inp : SdpSolveInput) : State :=
  initState (sdpRealDim inp.dim) (sdpSolveRout inp.dim) []

/-- Binary-search step count `K = size(⌊4 B₀ / eps⌋₊ + 2) + 1`. -/
@[expose] def sdpSolveNumSteps (inp : SdpSolveInput) : ℕ :=
  let b0 := sdpSolveObjBound inp.dim inp.objVec
  (Int.toNat (Rat.floor (4 * b0 / inp.eps)) + 2).size + 1

/-- One binary-search step shrinking `[lo, hi]` using the rational ellipsoid feasibility test. -/
@[expose] def sdpBinaryStep (ctx : SdpSolveInput × Params × State) (lh : ℚ × ℚ) : ℚ × ℚ :=
  let mid := (lh.1 + lh.2) / 2
  let cutp : SdpCutParam := ⟨ctx.1.dim, ctx.1.fDiag, ctx.1.fSup, ctx.1.objVec, mid⟩
  if (run ctx.2.1 (sdpCutSep cutp) ctx.2.2).isSome then
    (lh.1, mid)
  else
    (mid, lh.2)

/-- Deterministic polynomial-time SDP solver for Eq. (11) (`eq:sdr`) combining binary search on the
objective value with the finite-precision rational ellipsoid method. -/
@[expose] def solveSdp (inp : SdpSolveInput) : Option (List ℚ) :=
  let b0 := sdpSolveObjBound inp.dim inp.objVec
  let initLH : ℚ × ℚ := (-b0, b0 + inp.eps)
  let ctx : SdpSolveInput × Params × State := (inp, sdpSolveParams inp, sdpSolveInit inp)
  let finalLH := (sdpBinaryStep ctx)^[sdpSolveNumSteps inp] initLH
  let cutp : SdpCutParam := ⟨inp.dim, inp.fDiag, inp.fSup, inp.objVec, finalLH.2⟩
  run ctx.2.1 (sdpCutSep cutp) ctx.2.2

/-! ### 2. Polynomial-time complexity certificate -/

section PolyTimeSolver

private theorem rat_div_num_den_le {q : ℚ} {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hq : q = (a : ℚ) / (b : ℕ)) :
    q.num.natAbs ≤ a.natAbs ∧ q.den ≤ b := by
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq0 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hbd : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    rw [hq0] at hq
    calc (q.num : ℚ) * (b : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (b : ℚ) * (q.den : ℚ) := by
          field_simp [hqd]
      _ = ((a : ℚ) / (b : ℚ)) * (b : ℚ) * (q.den : ℚ) := by rw [hq]
      _ = (a : ℚ) * (q.den : ℚ) := by field_simp [hbd]
  have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : q.num.natAbs * b = a.natAbs * q.den := by
    have h1 := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h1
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd_den : q.den ∣ b := by
    refine hcop.symm.dvd_of_dvd_mul_left ⟨a.natAbs, ?_⟩
    linarith [hmulN]
  have hdvd_num : q.num.natAbs ∣ a.natAbs := by
    refine hcop.dvd_of_dvd_mul_right ⟨b, ?_⟩
    linarith [hmulN]
  refine ⟨?_, Nat.le_of_dvd hb hdvd_den⟩
  by_cases ha : a = 0
  · subst ha
    have hq0 : q = 0 := by simpa using hq
    simp [hq0]
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdvd_num

private theorem nat_size_mul_two_pow_le (A K : ℕ) : (A * 2 ^ K).size ≤ A.size + K := by
  by_cases hA : A = 0
  · subst hA; simp
  · have hlt : A < 2 ^ A.size := Nat.size_le.mp le_rfl
    apply Nat.size_le.mpr
    calc A * 2 ^ K < 2 ^ A.size * 2 ^ K := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ (A.size + K) := by rw [pow_add]

private theorem nat_size_mul_le (A B : ℕ) : (A * B).size ≤ A.size + B.size := by
  by_cases hA : A = 0
  · subst hA; simp
  · by_cases hB : B = 0
    · subst hB; simp
    · apply Nat.size_le.mpr
      have ha : A < 2 ^ A.size := Nat.size_le.mp le_rfl
      have hb : B < 2 ^ B.size := Nat.size_le.mp le_rfl
      calc A * B < 2 ^ A.size * B := Nat.mul_lt_mul_of_pos_right ha (Nat.pos_of_ne_zero hB)
        _ ≤ 2 ^ A.size * 2 ^ B.size := Nat.mul_le_mul_left _ hb.le
        _ = 2 ^ (A.size + B.size) := by rw [pow_add]

private theorem nat_size_max_le (A B : ℕ) : (max A B).size ≤ A.size + B.size := by
  rcases le_total A B with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem sdpSolveObjBound_poly :
    ComputableInPolyTime (fun inp => sdpSolveObjBound inp.dim inp.objVec)
      encSdpSolveInput encRat := by
  have hd : ComputableInPolyTime (fun inp : SdpSolveInput => inp.dim) encSdpSolveInput encUnary :=
    encSdpSolveInput_dim_polyTime id'
  have hobj : ComputableInPolyTime (fun inp : SdpSolveInput => inp.objVec)
      encSdpSolveInput (encList encRat) :=
    encSdpSolveInput_objVec_polyTime id'
  have hN : ComputableInPolyTime (fun inp => inp.dim * inp.dim) encSdpSolveInput encUnary :=
    unary_mul' hd hd
  have hD : ComputableInPolyTime (fun inp => sdpRealDim inp.dim) encSdpSolveInput encUnary :=
    (unary_mul' hN hN).of_enc_eq fun _ => rfl
  have hCbd : ComputableInPolyTime (fun inp => sdpSolveCbd inp.dim inp.objVec)
      encSdpSolveInput encRat :=
    (rat_add' (computableInPolyTime_qDot hD hobj hobj) (const 1)).of_enc_eq fun _ => rfl
  have hRout : ComputableInPolyTime (fun inp => sdpSolveRout inp.dim) encSdpSolveInput encRat :=
    (rat_natCast.comp (unary_to_binary.comp (unary_add' hN (const 1)))).of_enc_eq fun _ => rfl
  exact (rat_mul' hCbd hRout).of_enc_eq fun _ => rfl

private theorem sdpSolveEllRad_poly :
    ComputableInPolyTime (fun inp => sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps)
      encSdpSolveInput encRat := by
  have hd : ComputableInPolyTime (fun inp : SdpSolveInput => inp.dim) encSdpSolveInput encUnary :=
    encSdpSolveInput_dim_polyTime id'
  have hobj : ComputableInPolyTime (fun inp : SdpSolveInput => inp.objVec)
      encSdpSolveInput (encList encRat) :=
    encSdpSolveInput_objVec_polyTime id'
  have hmMax : ComputableInPolyTime (fun inp : SdpSolveInput => inp.mMax)
      encSdpSolveInput encRat :=
    encSdpSolveInput_mMax_polyTime id'
  have heps : ComputableInPolyTime (fun inp : SdpSolveInput => inp.eps)
      encSdpSolveInput encRat :=
    encSdpSolveInput_eps_polyTime id'
  have hdRat : ComputableInPolyTime (fun inp : SdpSolveInput => (inp.dim : ℚ))
      encSdpSolveInput encRat :=
    rat_natCast.comp (unary_to_binary.comp hd)
  have hN : ComputableInPolyTime (fun inp => inp.dim * inp.dim) encSdpSolveInput encUnary :=
    unary_mul' hd hd
  have hD : ComputableInPolyTime (fun inp => sdpRealDim inp.dim) encSdpSolveInput encUnary :=
    (unary_mul' hN hN).of_enc_eq fun _ => rfl
  have hCbd : ComputableInPolyTime (fun inp => sdpSolveCbd inp.dim inp.objVec)
      encSdpSolveInput encRat :=
    (rat_add' (computableInPolyTime_qDot hD hobj hobj) (const 1)).of_enc_eq fun _ => rfl
  have hRout : ComputableInPolyTime (fun inp => sdpSolveRout inp.dim) encSdpSolveInput encRat :=
    (rat_natCast.comp (unary_to_binary.comp (unary_add' hN (const 1)))).of_enc_eq fun _ => rfl
  let ratMin {f g : SdpSolveInput → ℚ}
      (hf : ComputableInPolyTime f encSdpSolveInput encRat)
      (hg : ComputableInPolyTime g encSdpSolveInput encRat) :
      ComputableInPolyTime (fun inp => min (f inp) (g inp)) encSdpSolveInput encRat :=
    ((rat_le' hf hg).ite' hf hg).of_enc_eq fun inp => by
      simp only [min_def, decide_eq_true_eq]
  have hdelta := rat_div' heps (const 2)
  have hm0 := rat_div' (rat_add' (const 1) hmMax) (const 2)
  have heps0 := ratMin (rat_div' hm0 (const 2))
    (rat_div' (rat_sub' (const 1) hm0) (rat_mul' (const 2) hdRat))
  have hr0 := ratMin (rat_div' heps0 (const 2))
    (rat_div' (rat_sub' (const 1) hm0) (rat_mul' (const 16) hdRat))
  have htheta := ratMin (const (1 / 2 : ℚ))
    (rat_div' hdelta (rat_mul' (rat_mul' (const 4) hRout) hCbd))
  exact (ratMin (rat_mul' htheta hr0) (rat_div' hdelta (rat_mul' (const 4) hCbd))).of_enc_eq
    fun _ => rfl

private theorem sdpSolveParams_poly :
    ComputableInPolyTime sdpSolveParams encSdpSolveInput encParams := by
  have hd : ComputableInPolyTime (fun inp : SdpSolveInput => inp.dim) encSdpSolveInput encUnary :=
    encSdpSolveInput_dim_polyTime id'
  have hN : ComputableInPolyTime (fun inp => inp.dim * inp.dim) encSdpSolveInput encUnary :=
    unary_mul' hd hd
  have hD : ComputableInPolyTime (fun inp => sdpRealDim inp.dim) encSdpSolveInput encUnary :=
    (unary_mul' hN hN).of_enc_eq fun _ => rfl
  have hRout : ComputableInPolyTime (fun inp => sdpSolveRout inp.dim) encSdpSolveInput encRat :=
    (rat_natCast.comp (unary_to_binary.comp (unary_add' hN (const 1)))).of_enc_eq fun _ => rfl
  exact computableInPolyTime_mkParams hD sdpSolveEllRad_poly hRout (const [])

private theorem sdpSolveInit_poly :
    ComputableInPolyTime sdpSolveInit encSdpSolveInput encState := by
  have hd : ComputableInPolyTime (fun inp : SdpSolveInput => inp.dim) encSdpSolveInput encUnary :=
    encSdpSolveInput_dim_polyTime id'
  have hN : ComputableInPolyTime (fun inp => inp.dim * inp.dim) encSdpSolveInput encUnary :=
    unary_mul' hd hd
  have hD : ComputableInPolyTime (fun inp => sdpRealDim inp.dim) encSdpSolveInput encUnary :=
    (unary_mul' hN hN).of_enc_eq fun _ => rfl
  have hRout : ComputableInPolyTime (fun inp => sdpSolveRout inp.dim) encSdpSolveInput encRat :=
    (rat_natCast.comp (unary_to_binary.comp (unary_add' hN (const 1)))).of_enc_eq fun _ => rfl
  exact computableInPolyTime_initState hD hRout (const [])

private theorem sdpSolveNumSteps_poly :
    ComputableInPolyTime sdpSolveNumSteps encSdpSolveInput encUnary := by
  have heps : ComputableInPolyTime (fun inp : SdpSolveInput => inp.eps)
      encSdpSolveInput encRat :=
    encSdpSolveInput_eps_polyTime id'
  have hratio := rat_div' (rat_mul' (const 4) sdpSolveObjBound_poly) heps
  exact (unary_add' (binary_size.comp
    (binary_add' (intBin_toNat.comp (rat_floor' hratio)) (const 2))) (const 1)).of_enc_eq
    fun _ => rfl

private theorem sdpBinaryStep_poly :
    ComputableInPolyTime
      (fun q : (SdpSolveInput × Params × State) × (ℚ × ℚ) => sdpBinaryStep q.1 q.2)
      (encPair (encPair encSdpSolveInput (encPair encParams encState)) (encPair encRat encRat))
      (encPair encRat encRat) := by
  let encCtx := encPair encSdpSolveInput (encPair encParams encState)
  let encQ := encPair encCtx (encPair encRat encRat)
  have hctx : ComputableInPolyTime (fun q : (SdpSolveInput × Params × State) × (ℚ × ℚ) => q.1)
      encQ encCtx := fst _ _
  have hlh : ComputableInPolyTime (fun q : (SdpSolveInput × Params × State) × (ℚ × ℚ) => q.2)
      encQ (encPair encRat encRat) := snd _ _
  have hinp : ComputableInPolyTime (fun q => q.1.1) encQ encSdpSolveInput := hctx.fst'
  have hpar : ComputableInPolyTime (fun q => q.1.2.1) encQ encParams := hctx.snd'.fst'
  have hinit : ComputableInPolyTime (fun q => q.1.2.2) encQ encState := hctx.snd'.snd'
  have hlo : ComputableInPolyTime (fun q => q.2.1) encQ encRat := hlh.fst'
  have hhi : ComputableInPolyTime (fun q => q.2.2) encQ encRat := hlh.snd'
  have hmid : ComputableInPolyTime (fun q => (q.2.1 + q.2.2) / 2) encQ encRat :=
    rat_div' (rat_add' hlo hhi) (const 2)
  have hext : ComputableInPolyTime
      (fun q : (SdpSolveInput × Params × State) × (ℚ × ℚ) =>
        (⟨q.1.1.dim, q.1.1.fDiag, q.1.1.fSup, q.1.1.objVec, (q.2.1 + q.2.2) / 2⟩ : SdpCutParam))
      encQ encSdpCutParam :=
    encSdpCutParam_mk_polyTime
      (encSdpSolveInput_dim_polyTime hinp)
      (encSdpSolveInput_fDiag_polyTime hinp)
      (encSdpSolveInput_fSup_polyTime hinp)
      (encSdpSolveInput_objVec_polyTime hinp)
      hmid
  have hrun := computableInPolyTime_run hpar hext hinit sdpCutSep_computableInPolyTime
  exact ((optionIsSome hrun).ite' (hlo.prod hmid) (hmid.prod hhi)).of_enc_eq fun q => by
    dsimp only [sdpBinaryStep]

private theorem sdpBinaryStep_iterate_rep (ctx : SdpSolveInput × Params × State) (lo₀ hi₀ : ℚ)
    (i : ℕ) :
    let D₀ := lo₀.den * hi₀.den
    let M₀ := max (lo₀.num.natAbs * hi₀.den) (hi₀.num.natAbs * lo₀.den)
    let lh := (sdpBinaryStep ctx)^[i] (lo₀, hi₀)
    ∃ a b : ℤ,
      lh.1 = (a : ℚ) / ((D₀ * 2 ^ i : ℕ) : ℚ) ∧
      lh.2 = (b : ℚ) / ((D₀ * 2 ^ i : ℕ) : ℚ) ∧
      a.natAbs ≤ M₀ * 2 ^ i ∧ b.natAbs ≤ M₀ * 2 ^ i := by
  intro D₀ M₀
  induction i with
  | zero =>
      refine ⟨lo₀.num * (hi₀.den : ℤ), hi₀.num * (lo₀.den : ℤ), ?_, ?_, ?_, ?_⟩
      · have h1 := (Rat.num_div_den lo₀).symm
        have hden : (hi₀.den : ℚ) ≠ 0 := by exact_mod_cast hi₀.den_pos.ne'
        push_cast [D₀]
        calc lo₀ = (lo₀.num : ℚ) / (lo₀.den : ℚ) := h1
          _ = ((lo₀.num : ℚ) * (hi₀.den : ℚ)) / ((lo₀.den : ℚ) * (hi₀.den : ℚ) * 1) := by
              field_simp [hden]
      · have h2 := (Rat.num_div_den hi₀).symm
        have hden : (lo₀.den : ℚ) ≠ 0 := by exact_mod_cast lo₀.den_pos.ne'
        push_cast [D₀]
        calc hi₀ = (hi₀.num : ℚ) / (hi₀.den : ℚ) := h2
          _ = ((hi₀.num : ℚ) * (lo₀.den : ℚ)) / ((lo₀.den : ℚ) * (hi₀.den : ℚ) * 1) := by
              field_simp [hden]
      · simp only [pow_zero, mul_one, Int.natAbs_mul, Int.natAbs_natCast]
        exact le_max_left _ _
      · simp only [pow_zero, mul_one, Int.natAbs_mul, Int.natAbs_natCast]
        exact le_max_right _ _
  | succ i ih =>
      obtain ⟨a, b, ha, hb, ha_le, hb_le⟩ := ih
      rw [Function.iterate_succ_apply']
      set lh := (sdpBinaryStep ctx)^[i] (lo₀, hi₀)
      have hD₀ : (0 : ℚ) < ((D₀ * 2 ^ i : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos lo₀.den_pos hi₀.den_pos) (pow_pos (by norm_num) i)
      have hmid_eq : (lh.1 + lh.2) / 2 =
          ((a + b : ℤ) : ℚ) / ((D₀ * 2 ^ (i + 1) : ℕ) : ℚ) := by
        rw [ha, hb]
        push_cast
        rw [pow_succ]
        field_simp [hD₀.ne']
      have h1_eq : lh.1 = ((2 * a : ℤ) : ℚ) / ((D₀ * 2 ^ (i + 1) : ℕ) : ℚ) := by
        rw [ha]
        push_cast
        rw [pow_succ]
        field_simp [hD₀.ne']
      have h2_eq : lh.2 = ((2 * b : ℤ) : ℚ) / ((D₀ * 2 ^ (i + 1) : ℕ) : ℚ) := by
        rw [hb]
        push_cast
        rw [pow_succ]
        field_simp [hD₀.ne']
      have hab_le : (a + b).natAbs ≤ M₀ * 2 ^ (i + 1) := by
        calc (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
          _ ≤ M₀ * 2 ^ i + M₀ * 2 ^ i := Nat.add_le_add ha_le hb_le
          _ = M₀ * 2 ^ (i + 1) := by ring
      have h2a_le : (2 * a).natAbs ≤ M₀ * 2 ^ (i + 1) := by
        calc (2 * a).natAbs = 2 * a.natAbs := by simp [Int.natAbs_mul]
          _ ≤ 2 * (M₀ * 2 ^ i) := Nat.mul_le_mul_left 2 ha_le
          _ = M₀ * 2 ^ (i + 1) := by ring
      have h2b_le : (2 * b).natAbs ≤ M₀ * 2 ^ (i + 1) := by
        calc (2 * b).natAbs = 2 * b.natAbs := by simp [Int.natAbs_mul]
          _ ≤ 2 * (M₀ * 2 ^ i) := Nat.mul_le_mul_left 2 hb_le
          _ = M₀ * 2 ^ (i + 1) := by ring
      dsimp only [sdpBinaryStep]
      split_ifs
      · exact ⟨2 * a, a + b, h1_eq, hmid_eq, h2a_le, hab_le⟩
      · exact ⟨a + b, 2 * b, hmid_eq, h2_eq, hab_le, h2b_le⟩

/-- `solveSdp` is unconditionally computable in polynomial time on deterministic multi-tape
Turing machines under the binary encoding `encSdpSolveInput` (with unary `dim`). -/
@[fun_prop]
theorem solveSdp_computableInPolyTime :
    ComputableInPolyTime solveSdp encSdpSolveInput (encOption (encList encRat)) := by
  let ctxFn : SdpSolveInput → SdpSolveInput × Params × State :=
    fun inp => (inp, sdpSolveParams inp, sdpSolveInit inp)
  let initFn : SdpSolveInput → ℚ × ℚ :=
    fun inp => (-sdpSolveObjBound inp.dim inp.objVec,
      sdpSolveObjBound inp.dim inp.objVec + inp.eps)
  have hctx : ComputableInPolyTime ctxFn encSdpSolveInput
      (encPair encSdpSolveInput (encPair encParams encState)) :=
    id'.prod (sdpSolveParams_poly.prod sdpSolveInit_poly)
  have heps : ComputableInPolyTime (fun inp : SdpSolveInput => inp.eps)
      encSdpSolveInput encRat :=
    encSdpSolveInput_eps_polyTime id'
  have hlo₀ : ComputableInPolyTime (fun inp => -sdpSolveObjBound inp.dim inp.objVec)
      encSdpSolveInput encRat :=
    rat_neg' sdpSolveObjBound_poly
  have hhi₀ : ComputableInPolyTime (fun inp => sdpSolveObjBound inp.dim inp.objVec + inp.eps)
      encSdpSolveInput encRat :=
    rat_add' sdpSolveObjBound_poly heps
  have hinit : ComputableInPolyTime initFn encSdpSolveInput (encPair encRat encRat) :=
    hlo₀.prod hhi₀
  let boundFn : SdpSolveInput → ℕ := fun inp =>
    20 * ((encRat (initFn inp).1).length + (encRat (initFn inp).2).length +
      sdpSolveNumSteps inp) + 25
  have hbound : PolyBounded (fun inp => (encSdpSolveInput inp).length) boundFn :=
    ((PolyBounded.const 20).mul
      ((hlo₀.polyBounded_length.add hhi₀.polyBounded_length).add
        sdpSolveNumSteps_poly.polyBounded)).add (PolyBounded.const 25)
  have hiter : ComputableInPolyTime
      (fun inp => (sdpBinaryStep (ctxFn inp))^[sdpSolveNumSteps inp] (initFn inp))
      encSdpSolveInput (encPair encRat encRat) := by
    refine iterateWith hctx sdpSolveNumSteps_poly hinit sdpBinaryStep_poly hbound fun inp i hi => ?_
    set lo₀ := (initFn inp).1
    set hi₀ := (initFn inp).2
    set D₀ := lo₀.den * hi₀.den
    set M₀ := max (lo₀.num.natAbs * hi₀.den) (hi₀.num.natAbs * lo₀.den)
    set K := sdpSolveNumSteps inp
    set lh := (sdpBinaryStep (ctxFn inp))^[i] (lo₀, hi₀)
    obtain ⟨a, b, ha, hb, ha_le, hb_le⟩ := sdpBinaryStep_iterate_rep (ctxFn inp) lo₀ hi₀ i
    have hpow_le : 2 ^ i ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hi
    have hD_pos : 0 < D₀ * 2 ^ i :=
      Nat.mul_pos (Nat.mul_pos lo₀.den_pos hi₀.den_pos) (pow_pos (by norm_num) i)
    obtain ⟨ha_num, ha_den⟩ := rat_div_num_den_le hD_pos ha
    obtain ⟨hb_num, hb_den⟩ := rat_div_num_den_le hD_pos hb
    have ha_num' : lh.1.num.natAbs ≤ M₀ * 2 ^ K :=
      ha_num.trans (ha_le.trans (Nat.mul_le_mul_left M₀ hpow_le))
    have ha_den' : lh.1.den ≤ D₀ * 2 ^ K :=
      ha_den.trans (Nat.mul_le_mul_left D₀ hpow_le)
    have hb_num' : lh.2.num.natAbs ≤ M₀ * 2 ^ K :=
      hb_num.trans (hb_le.trans (Nat.mul_le_mul_left M₀ hpow_le))
    have hb_den' : lh.2.den ≤ D₀ * 2 ^ K :=
      hb_den.trans (Nat.mul_le_mul_left D₀ hpow_le)
    have hM₀_size : M₀.size ≤ (encRat lo₀).length + (encRat hi₀).length := by
      have hlo_sz : lo₀.num.natAbs.size ≤ (encRat lo₀).length := by
        rw [length_encRat]; omega
      have hlo_d : lo₀.den.size ≤ (encRat lo₀).length := by
        rw [length_encRat]; omega
      have hhi_sz : hi₀.num.natAbs.size ≤ (encRat hi₀).length := by
        rw [length_encRat]; omega
      have hhi_d : hi₀.den.size ≤ (encRat hi₀).length := by
        rw [length_encRat]; omega
      calc M₀.size
          ≤ (lo₀.num.natAbs * hi₀.den).size + (hi₀.num.natAbs * lo₀.den).size :=
              nat_size_max_le _ _
        _ ≤ (lo₀.num.natAbs.size + hi₀.den.size) + (hi₀.num.natAbs.size + lo₀.den.size) :=
              Nat.add_le_add (nat_size_mul_le _ _) (nat_size_mul_le _ _)
        _ ≤ 2 * lo₀.num.natAbs.size + lo₀.den.size +
              (2 * hi₀.num.natAbs.size + hi₀.den.size) := by omega
        _ ≤ (encRat lo₀).length + (encRat hi₀).length := by
              rw [length_encRat, length_encRat]; omega
    have hD₀_size : D₀.size ≤ (encRat lo₀).length + (encRat hi₀).length := by
      have hlo_d : lo₀.den.size ≤ (encRat lo₀).length := by rw [length_encRat]; omega
      have hhi_d : hi₀.den.size ≤ (encRat hi₀).length := by rw [length_encRat]; omega
      exact (nat_size_mul_le lo₀.den hi₀.den).trans (Nat.add_le_add hlo_d hhi_d)
    have hlen1 : (encRat lh.1).length ≤ 2 * (M₀.size + K) + (D₀.size + K) + 3 :=
      (length_encRat_le lh.1 ha_num' ha_den').trans
        (by
          have := nat_size_mul_two_pow_le M₀ K
          have := nat_size_mul_two_pow_le D₀ K
          omega)
    have hlen2 : (encRat lh.2).length ≤ 2 * (M₀.size + K) + (D₀.size + K) + 3 :=
      (length_encRat_le lh.2 hb_num' hb_den').trans
        (by
          have := nat_size_mul_two_pow_le M₀ K
          have := nat_size_mul_two_pow_le D₀ K
          omega)
    rw [length_encPair]
    dsimp only [boundFn]
    have hlen_lo : (encRat (initFn inp).1).length = (encRat lo₀).length := rfl
    have hlen_hi : (encRat (initFn inp).2).length = (encRat hi₀).length := rfl
    rw [hlen_lo, hlen_hi]
    omega
  have hext : ComputableInPolyTime
      (fun inp : SdpSolveInput =>
        (⟨inp.dim, inp.fDiag, inp.fSup, inp.objVec,
          ((sdpBinaryStep (ctxFn inp))^[sdpSolveNumSteps inp] (initFn inp)).2⟩ : SdpCutParam))
      encSdpSolveInput encSdpCutParam :=
    encSdpCutParam_mk_polyTime
      (encSdpSolveInput_dim_polyTime id')
      (encSdpSolveInput_fDiag_polyTime id')
      (encSdpSolveInput_fSup_polyTime id')
      (encSdpSolveInput_objVec_polyTime id')
      hiter.snd'
  exact (computableInPolyTime_run sdpSolveParams_poly hext sdpSolveInit_poly
    sdpCutSep_computableInPolyTime).of_enc_eq fun _ => rfl

end PolyTimeSolver

/-! ### 3. Soundness, optimality, and real-instance approximation theorem -/

private theorem abs_dotProduct_le_cbd_mul {D : ℕ} (c x : Fin D → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hx : x ⬝ᵥ x ≤ r ^ 2) :
    |c ⬝ᵥ x| ≤ (c ⬝ᵥ c + 1) * r := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) c x
  have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcc_sq : c ⬝ᵥ c ≤ (c ⬝ᵥ c + 1) ^ 2 := by nlinarith
  have hsq : (c ⬝ᵥ x) ^ 2 ≤ ((c ⬝ᵥ c + 1) * r) ^ 2 := by
    rw [mul_pow]
    calc (c ⬝ᵥ x) ^ 2 ≤ (c ⬝ᵥ c) * (x ⬝ᵥ x) := by simpa [dotProduct, sq] using hcs
      _ ≤ (c ⬝ᵥ c + 1) ^ 2 * r ^ 2 := mul_le_mul hcc_sq hx hxx (by positivity)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) hr))

private theorem sdpSolveEllRad_spec (inp : SdpSolveInput) (hd : 0 < inp.dim)
    (hM0 : 0 ≤ inp.mMax) (hM1 : inp.mMax < 1) (heps : 0 < inp.eps) :
    0 < sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps ∧
    sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps ≤ sdpSolveRout inp.dim ∧
    (sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps : ℝ) =
      min
        (min (1 / 2 : ℝ)
          (((inp.eps : ℝ) / 2) /
            (4 * ((inp.dim * inp.dim + 1 : ℕ) : ℝ) *
              (toVec (sdpRealDim inp.dim) inp.objVec ⬝ᵥ
                toVec (sdpRealDim inp.dim) inp.objVec + 1))) *
          min
            (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
              ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (inp.dim : ℝ))) / 2)
            ((1 - (1 + (inp.mMax : ℝ)) / 2) / (16 * (inp.dim : ℝ))))
        (((inp.eps : ℝ) / 2) /
          (4 * (toVec (sdpRealDim inp.dim) inp.objVec ⬝ᵥ
            toVec (sdpRealDim inp.dim) inp.objVec + 1))) := by
  have hd_pos : (0 : ℚ) < (inp.dim : ℚ) := by exact_mod_cast hd
  have hm0_gt : 0 < (1 + inp.mMax) / 2 := by linarith
  have hm0_lt : (1 + inp.mMax) / 2 < 1 := by linarith
  have heps0_pos : 0 < min (((1 + inp.mMax) / 2) / 2)
      ((1 - (1 + inp.mMax) / 2) / (2 * (inp.dim : ℚ))) :=
    lt_min (by positivity) (div_pos (sub_pos.mpr hm0_lt) (by positivity))
  have hr0_pos : 0 < min (min (((1 + inp.mMax) / 2) / 2)
      ((1 - (1 + inp.mMax) / 2) / (2 * (inp.dim : ℚ))) / 2)
      ((1 - (1 + inp.mMax) / 2) / (16 * (inp.dim : ℚ))) :=
    lt_min (by positivity) (div_pos (sub_pos.mpr hm0_lt) (by positivity))
  have hcbd_pos : 0 < sdpSolveCbd inp.dim inp.objVec := by
    have hq0 : 0 ≤ qDot (sdpRealDim inp.dim) inp.objVec inp.objVec := by
      have hreal : (0 : ℝ) ≤ (qDot (sdpRealDim inp.dim) inp.objVec inp.objVec : ℝ) := by
        rw [toVec_qDot]
        exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      exact_mod_cast hreal
    dsimp only [sdpSolveCbd]
    linarith
  have hrout_ge1 : 1 ≤ sdpSolveRout inp.dim := by
    dsimp only [sdpSolveRout]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hrad_pos : 0 < sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps := by
    dsimp only [sdpSolveEllRad]
    refine lt_min (mul_pos (lt_min (by norm_num) (by positivity)) hr0_pos) (by positivity)
  have hrad_le : sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps ≤ sdpSolveRout inp.dim := by
    have h1 : sdpSolveEllRad inp.dim inp.objVec inp.mMax inp.eps ≤
        min (1 / 2 : ℚ)
            ((inp.eps / 2) / (4 * sdpSolveRout inp.dim * sdpSolveCbd inp.dim inp.objVec)) *
          min (min (((1 + inp.mMax) / 2) / 2)
            ((1 - (1 + inp.mMax) / 2) / (2 * (inp.dim : ℚ))) / 2)
            ((1 - (1 + inp.mMax) / 2) / (16 * (inp.dim : ℚ))) := min_le_left _ _
    have h2 : min (1 / 2 : ℚ)
        ((inp.eps / 2) / (4 * sdpSolveRout inp.dim * sdpSolveCbd inp.dim inp.objVec)) ≤ 1 / 2 :=
      min_le_left _ _
    have h3 : min (min (((1 + inp.mMax) / 2) / 2)
        ((1 - (1 + inp.mMax) / 2) / (2 * (inp.dim : ℚ))) / 2)
        ((1 - (1 + inp.mMax) / 2) / (16 * (inp.dim : ℚ))) ≤
        (((1 + inp.mMax) / 2) / 2) / 2 := by
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h4 : (((1 + inp.mMax) / 2) / 2) / 2 ≤ 1 / 4 := by linarith
    have h5 : (1 / 2 : ℚ) * (1 / 4 : ℚ) ≤ 1 := by norm_num
    nlinarith [h1, h2, h3, h4, h5, hr0_pos]
  refine ⟨hrad_pos, hrad_le, ?_⟩
  simp only [sdpSolveEllRad, sdpSolveRout, sdpSolveCbd, Rat.cast_min, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat, toVec_qDot]

/-- **Solver correctness (`solveSdp_spec`)**: for every well-posed rational instance `inp` with
`0 < inp.dim`, `0 ≤ inp.mMax < 1`, `0 < inp.eps`, and all lower bounds at most `inp.mMax`,
`solveSdp inp` halts returning a rational witness `z` whose Hermitian matrix `hermOfRatList d z` is
Eq. (11) primal-feasible and within `inp.eps` of the optimal objective. -/
theorem solveSdp_spec (inp : SdpSolveInput) (hd : 0 < inp.dim)
    (hM0 : 0 ≤ inp.mMax) (hM1 : inp.mMax < 1) (heps : 0 < inp.eps)
    (hdiag : ∀ α : Fin inp.dim, inp.fDiag.getD α.val 0 ≤ inp.mMax)
    (hsup : ∀ β : Fin inp.dim, β.val ≠ 0 → inp.fSup.getD β.val 0 ≤ inp.mMax) :
    ∃ z : List ℚ,
      solveSdp inp = some z ∧
      IsSdpFeasible hd (fun α => (inp.fDiag.getD α.val 0 : ℝ))
        (fun β => (inp.fSup.getD β.val 0 : ℝ)) (hermOfRatList inp.dim z) ∧
      ∀ F : Matrix (Fin inp.dim × Fin inp.dim) (Fin inp.dim × Fin inp.dim) ℂ,
        IsSdpFeasible hd (fun α => (inp.fDiag.getD α.val 0 : ℝ))
          (fun β => (inp.fSup.getD β.val 0 : ℝ)) F →
        toVec (sdpRealDim inp.dim) inp.objVec ⬝ᵥ toVec (sdpRealDim inp.dim) z ≤
          toVec (sdpRealDim inp.dim) inp.objVec ⬝ᵥ vecOfHerm inp.dim F + (inp.eps : ℝ) := by
  let d := inp.dim
  let D := sdpRealDim d
  let Fdiag : Fin d → ℝ := fun α => (inp.fDiag.getD α.val 0 : ℝ)
  let Fsup : Fin d → ℝ := fun β => (inp.fSup.getD β.val 0 : ℝ)
  let c : Fin D → ℝ := toVec D inp.objVec
  let b0 : ℚ := sdpSolveObjBound d inp.objVec
  let par := sdpSolveParams inp
  let init := sdpSolveInit inp
  let ctx : SdpSolveInput × Params × State := (inp, par, init)
  have hD_pos : 1 ≤ D := sdpRealDim_pos hd
  have heps_real : (0 : ℝ) < (inp.eps : ℝ) := by exact_mod_cast heps
  have hdiagR : ∀ α : Fin d, Fdiag α ≤ (inp.mMax : ℝ) := fun α =>
    Rat.cast_le.mpr (hdiag α)
  have hsupR : ∀ β : Fin d, β.val ≠ 0 → Fsup β ≤ (inp.mMax : ℝ) := fun β hβ =>
    Rat.cast_le.mpr (hsup β hβ)
  have hM0R : (0 : ℝ) ≤ (inp.mMax : ℝ) := by exact_mod_cast hM0
  have hM1R : (inp.mMax : ℝ) < 1 := by exact_mod_cast hM1
  obtain ⟨hr_pos, hr_le, hr_cast⟩ := sdpSolveEllRad_spec inp hd hM0 hM1 heps
  have hfeas_bd : ∀ x : Fin D → ℝ,
      IsSdpFeasible hd Fdiag Fsup (hermOfVec d x) → |c ⬝ᵥ x| ≤ (b0 : ℝ) := by
    intro x hx
    have hball := sdpFeasibleSet_subset_ball hd hx
    rw [toVec_nil, sub_zero] at hball
    have hle := abs_dotProduct_le_cbd_mul c x (by positivity) hball
    have hcast : (b0 : ℝ) = (c ⬝ᵥ c + 1) * ((d : ℝ) * (d : ℝ) + 1) := by
      simp only [b0, sdpSolveObjBound, sdpSolveCbd, sdpSolveRout, Rat.cast_mul, Rat.cast_add,
        Rat.cast_one, Rat.cast_natCast, toVec_qDot, c]
      push_cast
      ring
    rw [hcast]
    simpa using hle
  have hrun_of_pt : ∀ t : ℚ,
      (∃ x_opt : Fin D → ℝ, IsSdpFeasible hd Fdiag Fsup (hermOfVec d x_opt) ∧
        c ⬝ᵥ x_opt ≤ (t : ℝ) - (inp.eps : ℝ) / 2) →
      (run par (sdpCutSep ⟨d, inp.fDiag, inp.fSup, inp.objVec, t⟩) init).isSome =
        true := by
    intro t ⟨x_opt, hopt_feas, hopt_val⟩
    let cutp : SdpCutParam := ⟨d, inp.fDiag, inp.fSup, inp.objVec, t⟩
    obtain ⟨_, hcut⟩ := cutBall_subset cutp hd hM0R hM1R hdiagR hsupR hopt_feas
      (div_pos heps_real (by norm_num)) hopt_val
    have hcut' : ∀ x : Fin D → ℝ,
        (x - ((1 - min (1 / 2 : ℝ) (((inp.eps : ℝ) / 2) /
            (4 * ((d * d + 1 : ℕ) : ℝ) * (c ⬝ᵥ c + 1)))) • x_opt +
          min (1 / 2 : ℝ) (((inp.eps : ℝ) / 2) /
            (4 * ((d * d + 1 : ℕ) : ℝ) * (c ⬝ᵥ c + 1))) •
            vecOfHerm d (slaterMatrix ((1 + (inp.mMax : ℝ)) / 2)
              (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
                ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (d : ℝ))))))) ⬝ᵥ
          (x - ((1 - min (1 / 2 : ℝ) (((inp.eps : ℝ) / 2) /
            (4 * ((d * d + 1 : ℕ) : ℝ) * (c ⬝ᵥ c + 1)))) • x_opt +
          min (1 / 2 : ℝ) (((inp.eps : ℝ) / 2) /
            (4 * ((d * d + 1 : ℕ) : ℝ) * (c ⬝ᵥ c + 1))) •
            vecOfHerm d (slaterMatrix ((1 + (inp.mMax : ℝ)) / 2)
              (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
                ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (d : ℝ))))))) ≤
          ((sdpSolveEllRad d inp.objVec inp.mMax inp.eps : ℚ) : ℝ) ^ 2 →
        x ∈ sdpSublevelSet cutp hd := by
      rw [hr_cast]
      exact hcut
    obtain ⟨z, hz, _⟩ := finds_point_of_ball_subset hD_pos hr_pos hr_le
      (sdpCutSep_spec cutp hd).1 hcut'
      (fun x hx => sdpFeasibleSet_subset_ball hd (mem_sdpSublevelSet_iff.mp hx).1)
    change (run par (sdpCutSep cutp) init).isSome = true
    dsimp only [par, sdpSolveParams, init, sdpSolveInit]
    rw [hz]
    rfl
  let objSet : Set ℝ := { v : ℝ | ∃ x : Fin D → ℝ,
    IsSdpFeasible hd Fdiag Fsup (hermOfVec d x) ∧ v = c ⬝ᵥ x }
  have hbdd : BddBelow objSet := ⟨-(b0 : ℝ), by
    rintro v ⟨x, hx, rfl⟩
    exact neg_le_of_abs_le (hfeas_bd x hx)⟩
  let pStar := sInf objSet
  have hinv : ∀ i : ℕ,
      let lh := (sdpBinaryStep ctx)^[i] (-b0, b0 + inp.eps)
      (lh.1 : ℝ) - (inp.eps : ℝ) / 2 ≤ pStar ∧
      (run par (sdpCutSep ⟨d, inp.fDiag, inp.fSup, inp.objVec, lh.2⟩)
        init).isSome = true ∧
      ((lh.2 - lh.1 : ℚ) : ℝ) = ((2 * (b0 : ℝ) + (inp.eps : ℝ)) / (2 : ℝ) ^ i) := by
    intro i
    induction i with
    | zero =>
        simp only [Function.iterate_zero_apply]
        refine ⟨?_, ?_, ?_⟩
        · have hle : -(b0 : ℝ) ≤ pStar := le_csInf ?_ (by
            rintro v ⟨x, hx, rfl⟩
            exact neg_le_of_abs_le (hfeas_bd x hx))
          · push_cast
            linarith
          · obtain ⟨_, hSlater⟩ := slaterBall_subset hd hM0R hM1R hdiagR hsupR
            let x₀ := vecOfHerm d (slaterMatrix ((1 + (inp.mMax : ℝ)) / 2)
              (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
                ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (d : ℝ)))))
            exact ⟨c ⬝ᵥ x₀, x₀, hSlater x₀ (by rw [sub_self, zero_dotProduct]; exact sq_nonneg _),
              rfl⟩
        · obtain ⟨_, hSlater⟩ := slaterBall_subset hd hM0R hM1R hdiagR hsupR
          let x₀ := vecOfHerm d (slaterMatrix ((1 + (inp.mMax : ℝ)) / 2)
            (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
              ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (d : ℝ)))))
          have hx₀_feas := hSlater x₀ (by rw [sub_self, zero_dotProduct]; exact sq_nonneg _)
          have hx₀_val : c ⬝ᵥ x₀ ≤ ((b0 + inp.eps : ℚ) : ℝ) - (inp.eps : ℝ) / 2 := by
            have := (abs_le.mp (hfeas_bd x₀ hx₀_feas)).2
            push_cast
            linarith
          exact hrun_of_pt (b0 + inp.eps) ⟨x₀, hx₀_feas, hx₀_val⟩
        · push_cast
          ring
    | succ i ih =>
        obtain ⟨hlo_le, hhi_ok, hgap⟩ := ih
        rw [Function.iterate_succ_apply']
        set lh := (sdpBinaryStep ctx)^[i] (-b0, b0 + inp.eps)
        set mid := (lh.1 + lh.2) / 2
        dsimp only [sdpBinaryStep, ctx, d]
        by_cases hrun :
            (run par (sdpCutSep ⟨inp.dim, inp.fDiag, inp.fSup, inp.objVec, mid⟩)
              init).isSome = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hrun)]
          refine ⟨hlo_le, hrun, ?_⟩
          have hmid_diff : ((mid - lh.1 : ℚ) : ℝ) = ((lh.2 - lh.1 : ℚ) : ℝ) / 2 := by
            dsimp only [mid]; push_cast; ring
          rw [hmid_diff, hgap, pow_succ]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hrun)]
          refine ⟨?_, hhi_ok, ?_⟩
          · refine le_csInf ?_ ?_
            · obtain ⟨_, hSlater⟩ := slaterBall_subset hd hM0R hM1R hdiagR hsupR
              let x₀ := vecOfHerm d (slaterMatrix ((1 + (inp.mMax : ℝ)) / 2)
                (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
                  ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (d : ℝ)))))
              exact ⟨c ⬝ᵥ x₀, x₀,
                hSlater x₀ (by rw [sub_self, zero_dotProduct]; exact sq_nonneg _), rfl⟩
            · rintro v ⟨x, hx, rfl⟩
              by_contra hlt
              rw [not_le] at hlt
              exact hrun (hrun_of_pt mid ⟨x, hx, hlt.le⟩)
          · have hmid_diff : ((lh.2 - mid : ℚ) : ℝ) = ((lh.2 - lh.1 : ℚ) : ℝ) / 2 := by
              dsimp only [mid]; push_cast; ring
            rw [hmid_diff, hgap, pow_succ]
            ring
  set K := sdpSolveNumSteps inp
  obtain ⟨hlo_le, hhi_ok, hgap⟩ := hinv K
  obtain ⟨z, hz_run⟩ := Option.isSome_iff_exists.mp hhi_ok
  have hinit_none : init.found = none := rfl
  have hz_sep := run_eq_some_spec par
    (sdpCutSep ⟨d, inp.fDiag, inp.fSup, inp.objVec,
      ((sdpBinaryStep ctx)^[K] (-b0, b0 + inp.eps)).2⟩)
    init hinit_none hz_run
  have hz_sub := (sdpCutSep_spec
    ⟨d, inp.fDiag, inp.fSup, inp.objVec,
      ((sdpBinaryStep ctx)^[K] (-b0, b0 + inp.eps)).2⟩ hd).2 z hz_sep
  have hz_sub' := mem_sdpSublevelSet_iff.mp hz_sub
  have hgap_le : (((((sdpBinaryStep ctx)^[K] (-b0, b0 + inp.eps)).2 -
      ((sdpBinaryStep ctx)^[K] (-b0, b0 + inp.eps)).1 : ℚ) : ℝ)) ≤ (inp.eps : ℝ) / 2 := by
    rw [hgap]
    have hb0_nn : 0 ≤ (b0 : ℝ) := by
      obtain ⟨_, hSlater⟩ := slaterBall_subset hd hM0R hM1R hdiagR hsupR
      let x₀ := vecOfHerm d (slaterMatrix ((1 + (inp.mMax : ℝ)) / 2)
        (min (((1 + (inp.mMax : ℝ)) / 2) / 2)
          ((1 - (1 + (inp.mMax : ℝ)) / 2) / (2 * (d : ℝ)))))
      exact (abs_nonneg _).trans
        (hfeas_bd x₀ (hSlater x₀ (by rw [sub_self, zero_dotProduct]; exact sq_nonneg _)))
    have hfl : (4 * b0 / inp.eps) <
        ((Int.toNat (Rat.floor (4 * b0 / inp.eps)) + 1 : ℕ) : ℚ) := by
      have h1 : 4 * b0 / inp.eps < (Rat.floor (4 * b0 / inp.eps) : ℚ) + 1 := by
        simpa using Rat.lt_floor_add_one (4 * b0 / inp.eps)
      have h2 : Rat.floor (4 * b0 / inp.eps) ≤ (Int.toNat (Rat.floor (4 * b0 / inp.eps)) : ℤ) :=
        Int.self_le_toNat _
      have h2' : (Rat.floor (4 * b0 / inp.eps) : ℚ) ≤
          (Int.toNat (Rat.floor (4 * b0 / inp.eps)) : ℚ) := by exact_mod_cast h2
      push_cast
      linarith
    set m := Int.toNat (Rat.floor (4 * b0 / inp.eps)) + 2
    have hm_pow : m < 2 ^ m.size := Nat.size_le.mp le_rfl
    have hpowK : (4 * (b0 : ℝ) / (inp.eps : ℝ) + 2 : ℝ) ≤ (2 : ℝ) ^ K := by
      have hflR : 4 * (b0 : ℝ) / (inp.eps : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        have hflR' : ((4 * b0 / inp.eps : ℚ) : ℝ) <
            (((Int.toNat (Rat.floor (4 * b0 / inp.eps)) + 1 : ℕ) : ℚ) : ℝ) := by
          exact_mod_cast hfl
        simpa [m] using hflR'
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hm_sub] at hflR
      have hm_le : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m.size := by exact_mod_cast hm_pow
      have hK_def : K = m.size + 1 := rfl
      have hm_sz : (2 : ℝ) ^ m.size ≤ (2 : ℝ) ^ K := by
        rw [hK_def, pow_succ]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ m.size := by positivity
        linarith
      linarith
    have hmul : 2 * (b0 : ℝ) + (inp.eps : ℝ) ≤ (inp.eps : ℝ) / 2 * (2 : ℝ) ^ K := by
      have h1 := mul_le_mul_of_nonneg_left hpowK (div_pos heps_real (by norm_num : (0 : ℝ) < 2)).le
      have h2 : (inp.eps : ℝ) / 2 * (4 * (b0 : ℝ) / (inp.eps : ℝ) + 2) =
          2 * (b0 : ℝ) + (inp.eps : ℝ) := by
        field_simp [heps_real.ne']
        ring
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).mpr hmul
  refine ⟨z, hz_run, by rw [hermOfRatList_eq]; exact hz_sub'.1, fun F hF => ?_⟩
  have hF_herm := hF.posSemidef.isHermitian
  have hx_feas : IsSdpFeasible hd Fdiag Fsup (hermOfVec d (vecOfHerm d F)) := by
    rwa [hermOfVec_vecOfHerm d hF_herm]
  have hp_le : pStar ≤ c ⬝ᵥ vecOfHerm d F := csInf_le hbdd ⟨vecOfHerm d F, hx_feas, rfl⟩
  have hz_le : c ⬝ᵥ toVec D z ≤
      ((((sdpBinaryStep ctx)^[K] (-b0, b0 + inp.eps)).2 : ℚ) : ℝ) := hz_sub'.2
  push_cast at hgap_le
  linarith

private theorem exists_isSdpFeasible_slater_slack {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ}
    {Mmax : ℝ} (hM0 : 0 ≤ Mmax) (hM1 : Mmax < 1)
    (hdiag : ∀ α : Fin d, Fdiag α ≤ Mmax) (hsup : ∀ β : Fin d, β.val ≠ 0 → Fsup β ≤ Mmax) :
    let M₀ := (1 + Mmax) / 2
    let ε := min (M₀ / 2) ((1 - M₀) / (2 * (d : ℝ)))
    let F₀ := slaterMatrix (d := d) M₀ ε
    IsSdpFeasible hd Fdiag Fsup F₀ ∧
    (∀ α : Fin d, Fdiag α + (1 - Mmax) / 2 ≤ hermInner F₀ (diagConstraintMatrix α)) ∧
    (∀ β : Fin d, β.val ≠ 0 →
      Fsup β + (1 - Mmax) / 2 ≤ hermInner F₀ (superposConstraintMatrix hd β)) := by
  intro M₀ ε F₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM₀_gt : Mmax < M₀ := by dsimp [M₀]; linarith
  have hM₀_lt : M₀ < 1 := by dsimp [M₀]; linarith
  have hM₀_pos : 0 < M₀ := lt_of_le_of_lt hM0 hM₀_gt
  have h1M₀_pos : 0 < 1 - M₀ := sub_pos.mpr hM₀_lt
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_M₀ : ε ≤ M₀ := (min_le_left _ _).trans (by linarith)
  have hd_ε : (d : ℝ) * ε ≤ (1 - M₀) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (M₀ / 2) ((1 - M₀) / (2 * (d : ℝ))))
      hd_pos.le
    calc (d : ℝ) * ε ≤ (d : ℝ) * ((1 - M₀) / (2 * (d : ℝ))) := h1
      _ = (1 - M₀) / 2 := by field_simp [hd_pos.ne']
  have hM_diff : M₀ - Mmax = (1 - Mmax) / 2 := by dsimp [M₀]; ring
  refine ⟨⟨(slaterMatrix_posDef hε_pos hε_le_M₀).posSemidef, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro α
    rw [slaterMatrix_hermInner_diag]
    linarith [hdiag α]
  · intro α
    rw [slaterMatrix_hermInner_diag]
    exact hM₀_lt.le
  · intro β hβ
    rw [slaterMatrix_hermInner_superpos hd M₀ ε hβ]
    linarith [hsup β hβ]
  · intro β hβ
    rw [slaterMatrix_hermInner_superpos hd M₀ ε hβ]
    exact hM₀_lt.le
  · intro γ
    rw [slaterMatrix_hermInner_norm]
    have hge : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  · intro α
    rw [slaterMatrix_hermInner_diag]
    linarith [hdiag α, hM_diff]
  · intro β hβ
    rw [slaterMatrix_hermInner_superpos hd M₀ ε hβ]
    linarith [hsup β hβ, hM_diff]

/-- **Real-instance polynomial-time approximation**: for any subspace dimension `d ≥ 1`, any real
lower bounds `F_α, F_β⁺ < 1`, any Hermitian objective matrix `C`, and any tolerance `ε > 0`,
running the polynomial-time solver `solveSdp` on a rational approximation of dimension `d` returns
an exact Eq. (11)-feasible rational matrix `hermOfRatList d z` with objective value within `ε` of
`sdpPrimalOpt`. -/
theorem exists_polyTime_sdp_approx_of_lt_one {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ}
    (hdiag : ∀ α : Fin d, Fdiag α < 1) (hsup : ∀ β : Fin d, β.val ≠ 0 → Fsup β < 1)
    {C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hC : C.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ inp : SdpSolveInput, ∃ z : List ℚ,
      inp.dim = d ∧
      0 ≤ inp.mMax ∧ inp.mMax < 1 ∧ 0 < inp.eps ∧
      solveSdp inp = some z ∧
      IsSdpFeasible hd Fdiag Fsup (hermOfRatList d z) ∧
      hermInner (hermOfRatList d z) C ≤ sdpPrimalOpt hd Fdiag Fsup C + ε := by
  let D := sdpRealDim d
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let dMax : ℝ := Finset.univ.sup' hne Fdiag
  let sMax : ℝ := Finset.univ.sup' hne
    (fun β : Fin d => if β.val = 0 then 0 else Fsup β)
  let mReal : ℝ := max 0 (max dMax sMax)
  have hmReal_lt1 : mReal < 1 := by
    refine max_lt (by norm_num) (max_lt ?_ ?_)
    · dsimp only [dMax]
      rw [Finset.sup'_lt_iff]
      intro α _
      exact hdiag α
    · dsimp only [sMax]
      rw [Finset.sup'_lt_iff]
      intro β _
      split_ifs with hβ
      · norm_num
      · exact hsup β hβ
  obtain ⟨mMax, hmReal_lt, hmMax_lt1⟩ := exists_rat_btwn hmReal_lt1
  have hmMax_pos : (0 : ℝ) < (mMax : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmReal_lt
  have hM0_rat : 0 ≤ mMax := by exact_mod_cast hmMax_pos.le
  have hM1_rat : mMax < 1 := by exact_mod_cast hmMax_lt1
  have hdiag_lt_M : ∀ α : Fin d, Fdiag α < (mMax : ℝ) := fun α =>
    lt_of_le_of_lt ((Finset.le_sup' Fdiag (Finset.mem_univ α)).trans
      ((le_max_left dMax sMax).trans (le_max_right 0 _))) hmReal_lt
  have hsup_lt_M : ∀ β : Fin d, β.val ≠ 0 → Fsup β < (mMax : ℝ) := fun β hβ => by
    have hle : Fsup β ≤ sMax := by
      have h1 := Finset.le_sup' (fun β : Fin d => if β.val = 0 then 0 else Fsup β)
        (Finset.mem_univ β)
      simpa [hβ] using h1
    exact lt_of_le_of_lt (hle.trans ((le_max_right dMax sMax).trans (le_max_right 0 _))) hmReal_lt
  have hF₀_slater := exists_isSdpFeasible_slater_slack hd hmMax_pos.le hmMax_lt1
    (fun α => (hdiag_lt_M α).le) (fun β hβ => (hsup_lt_M β hβ).le)
  set M₀ := (1 + (mMax : ℝ)) / 2
  set ε₀ := min (M₀ / 2) ((1 - M₀) / (2 * (d : ℝ)))
  set F₀ := slaterMatrix (d := d) M₀ ε₀
  obtain ⟨hF₀_feas, hF₀_diag, hF₀_sup⟩ := hF₀_slater
  let objSet : Set ℝ := { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C }
  have hne_obj : objSet.Nonempty := ⟨hermInner F₀ C, F₀, hF₀_feas, rfl⟩
  have hbdd_obj : BddBelow objSet := by
    let xC := dualVecOfHerm d C
    let bC := (xC ⬝ᵥ xC + 1) * ((d * d + 1 : ℕ) : ℝ)
    refine ⟨-bC, ?_⟩
    rintro v ⟨F, hF, rfl⟩
    have hF_herm := hF.posSemidef.isHermitian
    have hx_feas : IsSdpFeasible hd Fdiag Fsup (hermOfVec d (vecOfHerm d F)) := by
      rwa [hermOfVec_vecOfHerm d hF_herm]
    have hball := sdpFeasibleSet_subset_ball hd hx_feas
    rw [toVec_nil, sub_zero] at hball
    have hbd := abs_dotProduct_le_cbd_mul xC (vecOfHerm d F) (by positivity) hball
    have heq : hermInner F C = vecOfHerm d F ⬝ᵥ xC := by
      conv_lhs => rw [← hermOfVec_vecOfHerm d hF_herm]
      exact hermInner_hermOfVec_eq_dotProduct d (vecOfHerm d F) hC
    rw [heq, dotProduct_comm]
    exact neg_le_of_abs_le hbd
  have hp_lt : sdpPrimalOpt hd Fdiag Fsup C < sdpPrimalOpt hd Fdiag Fsup C + ε / 4 := by linarith
  rw [sdpPrimalOpt_eq_sInf] at hp_lt
  obtain ⟨vStar, ⟨Fstar, hFstar_feas, rfl⟩, hvStar_lt⟩ := exists_lt_of_csInf_lt hne_obj hp_lt
  rw [← sdpPrimalOpt_eq_sInf] at hvStar_lt
  let η : ℝ := min (1 / 2) (ε / (4 * (|hermInner F₀ C - hermInner Fstar C| + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hη_le_eps : η ≤ ε / (4 * (|hermInner F₀ C - hermInner Fstar C| + 1)) := min_le_right _ _
  let x_η : Fin D → ℝ := (1 - η) • vecOfHerm d Fstar + η • vecOfHerm d F₀
  let F_η := hermOfVec d x_η
  have hF_η_eq : F_η = ((1 - η : ℝ) : ℂ) • Fstar + ((η : ℝ) : ℂ) • F₀ := by
    simp only [F_η, x_η, hermOfVec_add, hermOfVec_smul,
      hermOfVec_vecOfHerm d hFstar_feas.posSemidef.isHermitian]
    rw [hermOfVec_vecOfHerm d hF₀_feas.posSemidef.isHermitian]
  have hF_η_feas : IsSdpFeasible hd Fdiag Fsup F_η := by
    refine isSdpFeasible_convex hd ?_ ?_ hη_pos.le hη_le1
    · rwa [hermOfVec_vecOfHerm d hFstar_feas.posSemidef.isHermitian]
    · rwa [hermOfVec_vecOfHerm d hF₀_feas.posSemidef.isHermitian]
  have hF_η_obj : hermInner F_η C ≤ hermInner Fstar C + ε / 4 := by
    rw [hF_η_eq, hermInner_add_left, hermInner_smul_real_left, hermInner_smul_real_left]
    have h1 : η * |hermInner F₀ C - hermInner Fstar C| ≤ ε / 4 := by
      have ha : η * |hermInner F₀ C - hermInner Fstar C| ≤
          (ε / (4 * (|hermInner F₀ C - hermInner Fstar C| + 1))) *
            |hermInner F₀ C - hermInner Fstar C| :=
        mul_le_mul_of_nonneg_right hη_le_eps (abs_nonneg _)
      have hb : (ε / (4 * (|hermInner F₀ C - hermInner Fstar C| + 1))) *
          |hermInner F₀ C - hermInner Fstar C| ≤ ε / 4 := by
        have hden : 0 < |hermInner F₀ C - hermInner Fstar C| + 1 := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (hermInner F₀ C - hermInner Fstar C)]
      exact ha.trans hb
    have h2 : η * (hermInner F₀ C - hermInner Fstar C) ≤ η * |hermInner F₀ C - hermInner Fstar C| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hη_pos.le
    linarith
  let slack : ℝ := η * ((1 - (mMax : ℝ)) / 2)
  have hslack_pos : 0 < slack := mul_pos hη_pos (by linarith)
  have hdiag_choice : ∀ α : Fin d, ∃ q : ℚ,
      Fdiag α < (q : ℝ) ∧ (q : ℝ) < min (Fdiag α + slack) (mMax : ℝ) := fun α =>
    exists_rat_btwn (lt_min (by linarith) (hdiag_lt_M α))
  let fDiag_fn : Fin d → ℚ := fun α => Classical.choose (hdiag_choice α)
  have hfDiag_spec : ∀ α : Fin d,
      Fdiag α < (fDiag_fn α : ℝ) ∧ (fDiag_fn α : ℝ) < min (Fdiag α + slack) (mMax : ℝ) := fun α =>
    Classical.choose_spec (hdiag_choice α)
  let fSup_fn : Fin d → ℚ := fun β =>
    if hβ : β.val = 0 then 0
    else Classical.choose
      (exists_rat_btwn (lt_min (show Fsup β < Fsup β + slack by linarith) (hsup_lt_M β hβ)))
  have hfSup_spec : ∀ β : Fin d, β.val ≠ 0 →
      Fsup β < (fSup_fn β : ℝ) ∧ (fSup_fn β : ℝ) < min (Fsup β + slack) (mMax : ℝ) :=
    fun β hβ => by
      simp only [fSup_fn, hβ, ↓reduceDIte]
      exact Classical.choose_spec
        (exists_rat_btwn (lt_min (show Fsup β < Fsup β + slack by linarith) (hsup_lt_M β hβ)))
  let tolC : ℝ := ε / (8 * (D : ℝ) * ((d * d + 1 : ℕ) : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast sdpRealDim_pos hd
  have htolC_pos : 0 < tolC := by positivity
  have hobj_choice : ∀ k : Fin D, ∃ q : ℚ,
      dualVecOfHerm d C k - tolC < (q : ℝ) ∧ (q : ℝ) < dualVecOfHerm d C k + tolC := fun k =>
    exists_rat_btwn (by linarith)
  let objVec_fn : Fin D → ℚ := fun k => Classical.choose (hobj_choice k)
  have hobj_spec : ∀ k : Fin D, |dualVecOfHerm d C k - (objVec_fn k : ℝ)| ≤ tolC := fun k => by
    have hk := Classical.choose_spec (hobj_choice k)
    exact (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨epsRat, hepsRat_pos, hepsRat_lt⟩ :=
    exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
  have hepsRat_posQ : 0 < epsRat := by exact_mod_cast hepsRat_pos
  let inp : SdpSolveInput :=
    ⟨d, List.ofFn fDiag_fn, List.ofFn fSup_fn, List.ofFn objVec_fn, mMax, epsRat⟩
  have hinp_diag_le : ∀ α : Fin d, inp.fDiag.getD α.val 0 ≤ mMax := fun α => by
    have hget : inp.fDiag.getD α.val 0 = fDiag_fn α := by
      simp [inp, List.getD_eq_getElem?_getD, α.isLt]
    rw [hget]
    exact_mod_cast ((hfDiag_spec α).2.trans_le (min_le_right _ _)).le
  have hinp_sup_le : ∀ β : Fin d, β.val ≠ 0 → inp.fSup.getD β.val 0 ≤ mMax := fun β hβ => by
    have hget : inp.fSup.getD β.val 0 = fSup_fn β := by
      simp [inp, List.getD_eq_getElem?_getD, β.isLt]
    rw [hget]
    exact_mod_cast ((hfSup_spec β hβ).2.trans_le (min_le_right _ _)).le
  obtain ⟨z, hz_run, hz_feas, hz_opt⟩ :=
    solveSdp_spec inp hd hM0_rat hM1_rat hepsRat_posQ hinp_diag_le hinp_sup_le
  have hF_η_rat_feas : IsSdpFeasible hd (fun α => (inp.fDiag.getD α.val 0 : ℝ))
      (fun β => (inp.fSup.getD β.val 0 : ℝ)) F_η := by
    refine ⟨hF_η_feas.posSemidef, ?_, hF_η_feas.diag_upper, ?_, hF_η_feas.sup_upper,
      hF_η_feas.norm_upper⟩
    · intro α
      have hget : (inp.fDiag.getD α.val 0 : ℝ) = (fDiag_fn α : ℝ) := by
        simp [inp, List.getD_eq_getElem?_getD, α.isLt]
      rw [hget]
      have hlin : hermInner F_η (diagConstraintMatrix α) =
          (1 - η) * hermInner Fstar (diagConstraintMatrix α) +
            η * hermInner F₀ (diagConstraintMatrix α) := by
        rw [hF_η_eq, hermInner_add_left, hermInner_smul_real_left, hermInner_smul_real_left]
      have h1 : (1 - η) * Fdiag α ≤ (1 - η) * hermInner Fstar (diagConstraintMatrix α) :=
        mul_le_mul_of_nonneg_left (hFstar_feas.diag_lower α) (sub_nonneg.mpr hη_le1)
      have h2 : η * (Fdiag α + (1 - (mMax : ℝ)) / 2) ≤
          η * hermInner F₀ (diagConstraintMatrix α) :=
        mul_le_mul_of_nonneg_left (hF₀_diag α) hη_pos.le
      have h3 : (fDiag_fn α : ℝ) ≤ Fdiag α + slack :=
        ((hfDiag_spec α).2.trans_le (min_le_left _ _)).le
      have h4 : (1 - η) * Fdiag α + η * (Fdiag α + (1 - (mMax : ℝ)) / 2) = Fdiag α + slack := by
        dsimp only [slack]; ring
      linarith
    · intro β hβ
      have hget : (inp.fSup.getD β.val 0 : ℝ) = (fSup_fn β : ℝ) := by
        simp [inp, List.getD_eq_getElem?_getD, β.isLt]
      rw [hget]
      have hlin : hermInner F_η (superposConstraintMatrix hd β) =
          (1 - η) * hermInner Fstar (superposConstraintMatrix hd β) +
            η * hermInner F₀ (superposConstraintMatrix hd β) := by
        rw [hF_η_eq, hermInner_add_left, hermInner_smul_real_left, hermInner_smul_real_left]
      have h1 : (1 - η) * Fsup β ≤
          (1 - η) * hermInner Fstar (superposConstraintMatrix hd β) :=
        mul_le_mul_of_nonneg_left (hFstar_feas.sup_lower β hβ) (sub_nonneg.mpr hη_le1)
      have h2 : η * (Fsup β + (1 - (mMax : ℝ)) / 2) ≤
          η * hermInner F₀ (superposConstraintMatrix hd β) :=
        mul_le_mul_of_nonneg_left (hF₀_sup β hβ) hη_pos.le
      have h3 : (fSup_fn β : ℝ) ≤ Fsup β + slack :=
        ((hfSup_spec β hβ).2.trans_le (min_le_left _ _)).le
      have h4 : (1 - η) * Fsup β + η * (Fsup β + (1 - (mMax : ℝ)) / 2) = Fsup β + slack := by
        dsimp only [slack]; ring
      linarith
  have hz_real_feas : IsSdpFeasible hd Fdiag Fsup (hermOfRatList d z) := by
    refine ⟨hz_feas.posSemidef, ?_, hz_feas.diag_upper, ?_, hz_feas.sup_upper,
      hz_feas.norm_upper⟩
    · intro α
      have hget : (inp.fDiag.getD α.val 0 : ℝ) = (fDiag_fn α : ℝ) := by
        simp [inp, List.getD_eq_getElem?_getD, α.isLt]
      exact (hfDiag_spec α).1.le.trans (hget ▸ hz_feas.diag_lower α)
    · intro β hβ
      have hget : (inp.fSup.getD β.val 0 : ℝ) = (fSup_fn β : ℝ) := by
        simp [inp, List.getD_eq_getElem?_getD, β.isLt]
      exact (hfSup_spec β hβ).1.le.trans (hget ▸ hz_feas.sup_lower β hβ)
  have hobj_err : ∀ x : Fin D → ℝ,
      IsSdpFeasible hd Fdiag Fsup (hermOfVec d x) →
      |hermInner (hermOfVec d x) C - toVec D inp.objVec ⬝ᵥ x| ≤ ε / 8 := by
    intro x hx
    rw [hermInner_hermOfVec_eq_dotProduct d x hC, dotProduct_comm x (dualVecOfHerm d C),
      ← sub_dotProduct]
    have hball := sdpFeasibleSet_subset_ball hd hx
    rw [toVec_nil, sub_zero] at hball
    have hcoord : ∀ k : Fin D, |x k| ≤ ((d * d + 1 : ℕ) : ℝ) := fun k => by
      have hk_sq : (x k) ^ 2 ≤ ((d * d + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : x k * x k ≤ ∑ i : Fin D, x i * x i :=
          Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ k)
        have h2 : (x k) ^ 2 = x k * x k := sq (x k)
        have hcast : ((((d * d + 1 : ℕ) : ℚ) : ℝ)) = ((d * d + 1 : ℕ) : ℝ) := by norm_cast
        rw [hcast] at hball
        exact h2.symm ▸ h1.trans hball
      exact abs_le.mpr (abs_le_of_sq_le_sq' hk_sq (by positivity))
    have hsum_le : |∑ k : Fin D, (dualVecOfHerm d C k - toVec D inp.objVec k) * x k| ≤
        ∑ k : Fin D, tolC * ((d * d + 1 : ℕ) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      have hget : toVec D inp.objVec k = (objVec_fn k : ℝ) := by
        rw [toVec_apply]
        simp [inp, List.getD_eq_getElem?_getD, k.isLt]
      rw [hget]
      exact mul_le_mul (hobj_spec k) (hcoord k) (abs_nonneg _) htolC_pos.le
    have hRHS : (∑ _k : Fin D, tolC * ((d * d + 1 : ℕ) : ℝ)) = ε / 8 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [tolC]
      have hR_pos : (0 : ℝ) < ((d * d + 1 : ℕ) : ℝ) := by positivity
      field_simp [hD_pos.ne', hR_pos.ne']
    simpa [dotProduct] using hsum_le.trans_eq hRHS
  have hz_vec_feas : IsSdpFeasible hd Fdiag Fsup (hermOfVec d (toVec D z)) := by
    rwa [← hermOfRatList_eq d z]
  have h1 := (abs_le.mp (hobj_err (toVec D z) hz_vec_feas)).1
  have h2 := (abs_le.mp (hobj_err (vecOfHerm d F_η) (by
    rwa [hermOfVec_vecOfHerm d hF_η_feas.posSemidef.isHermitian]))).2
  have h2' : toVec D inp.objVec ⬝ᵥ vecOfHerm d F_η ≤ hermInner F_η C + ε / 8 := by
    simpa [hermOfVec_vecOfHerm d hF_η_feas.posSemidef.isHermitian] using
      show hermInner (hermOfVec d (vecOfHerm d F_η)) C - toVec D inp.objVec ⬝ᵥ vecOfHerm d F_η ≥
        -(ε / 8) from by
        have := (abs_le.mp (hobj_err (vecOfHerm d F_η) (by
          rwa [hermOfVec_vecOfHerm d hF_η_feas.posSemidef.isHermitian]))).1
        linarith
  have h3 := hz_opt F_η hF_η_rat_feas
  have h1' : hermInner (hermOfRatList d z) C ≤ toVec D inp.objVec ⬝ᵥ toVec D z + ε / 8 := by
    rw [hermOfRatList_eq]
    have := (abs_le.mp (hobj_err (toVec D z) hz_vec_feas)).2
    linarith
  refine ⟨inp, z, rfl, hM0_rat, hM1_rat, hepsRat_posQ, hz_run, hz_real_feas, ?_⟩
  linarith

end Papers.arxiv_2509_06360
