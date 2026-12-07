module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.MPCAndClosedLoop
public import Papers.arxiv_2507_00863.TerminalSets

/-!
# End-to-End REAP-T Convergence, Region-of-Attraction Comparison, and Tutorial Benchmarks

This module integrates the DARE terminal design, prediction-based and Lyapunov-based terminal
constraint sets, and closed-loop acceptance/rejection trajectory results from Amiri and
Hosseinzadeh (*REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination Model
Predictive Control*, `arXiv:2507.00863`), and formalizes the benchmark configurations from
Section 4:

1. **End-to-end REAP-T convergence and region-of-attraction comparison** (Section 3.6 Comparison
   and Section 3.8):
   - Monotonicity of `regionOfAttraction` under terminal constraint inclusion
     (`regionOfAttraction_mono`) and conservatism inclusion
     `regionOfAttraction_lyap_subset_pred` showing that the Lyapunov-based terminal constraint set
     yields a subset of the region of attraction obtained with the prediction-based terminal set
     over extended-real boxes.
   - End-to-end closed-loop REAP recursive feasibility and asymptotic convergence theorems under
     `Qx.PosSemidef`, detectable `(sys.A, Qx)`, and `Qu.PosDef`: using general Lyapunov matrices
     $\Psi \succ 0$ in `lyapTerminalSet` (`reap_endToEnd_dare_lyapunov_convergence`) and using
     Algorithm 1 finite termination in `predTerminalSet` (`reap_endToEnd_prediction_convergence`)
     over extended-real boxes.
2. **Parrot Bebop 2 drone position control benchmark** (Section 4.1):
   - Compiled sampling period $\Delta T = 0.2$, state and input box bounds, diagonal cost
     weights $Q_x = \mathrm{diag}(5, 5, 5, 5, 1000, 1000)$ and $Q_u = \mathrm{diag}(35, 20, 1)$,
     initial state $x(0)$, and reference equilibrium $\bar{\mathbf{x}}_r$, together with positive
     definiteness, strict interiority, and initial feasibility verifications.
3. **F-16 aircraft roll and side-slip angles control benchmark** (Section 4.2):
   - Compiled sampling period $\Delta T = 0.1$, extended-real state box bounds with $\pm\infty$
     unconstrained coordinates, finite input box bounds, diagonal cost weights
     $Q_x = \mathrm{diag}(0.1, 0.1, 10, 10)$ and $Q_u = \mathrm{diag}(0.1, 0.1)$, and reference
     output $r = [4.5, 1.5]^\top$, together with positive definiteness, convexity, closedness, and
     strict interiority verifications.

## Main declarations

- `regionOfAttraction_mono`, `regionOfAttraction_lyap_subset_pred`,
  `steadyState_mem_regionOfAttraction_lyap`, `steadyState_mem_regionOfAttraction_pred`,
  `reap_endToEnd_dare_lyapunov_convergence`, `reap_endToEnd_prediction_convergence`.
- `bebopSamplePeriod`, `bebopStateMin`, `bebopStateMax`, `bebopInputMin`, `bebopInputMax`,
  `bebopQx`, `bebopQu`, `bebopInitState`, `bebopRefState`, `bebopSamplePeriod_pos`,
  `bebopQx_posDef`, `bebopQu_posDef`, `bebopRefState_mem_interior`,
  `zero_mem_interior_bebopInputBox`, `bebopInitState_mem_stateBox`, `bebopInitState_ne_refState`.
- `f16SamplePeriod`, `f16StateMin`, `f16StateMax`, `f16InputMin`, `f16InputMax`, `f16Qx`, `f16Qu`,
  `f16RefOutput`, `f16SamplePeriod_pos`, `f16Qx_posDef`, `f16Qu_posDef`, `convex_f16StateBox`,
  `isClosed_f16StateBox`, `f16RefOutput_mem_interior_outputBox`, `zero_mem_interior_f16InputBox`,
  `f16TargetState_mem_interior`, `nonempty_f16StateBox`, `f16StateMin_f16StateMax_bounds`.

## Source correspondence

Corresponds to `mainarXive.tex`:
- Section 3.6 (Terminal Constraint Set, Comparison): `regionOfAttraction_mono`,
  `regionOfAttraction_lyap_subset_pred`.
- Sections 3.4, 3.6, and 3.8: `reap_endToEnd_dare_lyapunov_convergence`,
  `reap_endToEnd_prediction_convergence`.
- Section 4.1 (Position Control of the Parrot Bebop 2 Drone):
  `bebopSamplePeriod` through `bebopInitState_ne_refState`.
- Section 4.2 (Roll and Side-slip Angles Control of F-16 Aircraft):
  `f16SamplePeriod` through `f16StateMin_f16StateMax_bounds`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the detectability and positive-definiteness
requirements on $(Q_x, Q_u)$ as well as the extended-box termination conditions.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

/-! ### 1. End-to-End REAP-T Convergence and Region-of-Attraction Comparison -/

section EndToEndAndComparison

/-- Monotonicity of `IsMPCFeasible` under inclusion of state, input, and terminal constraint
sets. -/
theorem isMPCFeasible_mono {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X₁ X₂ : Set (n → ℝ)} {U₁ U₂ : Set (p → ℝ)}
    {Ω₁ Ω₂ : Set ((n → ℝ) × (m → ℝ))} (hX : X₁ ⊆ X₂) (hU : U₁ ⊆ U₂) (hΩ : Ω₁ ⊆ Ω₂)
    (N : ℕ) (x₀ : n → ℝ) (r : m → ℝ) (u : ℕ → p → ℝ)
    (h : IsMPCFeasible sys X₁ U₁ Ω₁ N x₀ r u) :
    IsMPCFeasible sys X₂ U₂ Ω₂ N x₀ r u := by
  rw [isMPCFeasible_iff] at h ⊢
  exact ⟨fun s hs ↦ ⟨hX (h.1 s hs).1, hU (h.1 s hs).2⟩, hΩ h.2⟩

/-- Monotonicity of `regionOfAttraction` with respect to the terminal constraint set `Ω`. -/
theorem regionOfAttraction_mono {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    {Ω₁ Ω₂ : Set ((n → ℝ) × (m → ℝ))} (hΩ : Ω₁ ⊆ Ω₂) (N : ℕ) (r : m → ℝ) :
    regionOfAttraction sys X U Ω₁ N r ⊆ regionOfAttraction sys X U Ω₂ N r := by
  rintro x₀ hx₀
  obtain ⟨u, hu⟩ := mem_regionOfAttraction_iff.mp hx₀
  exact mem_regionOfAttraction_iff.mpr
    ⟨u, isMPCFeasible_mono sys Set.Subset.rfl Set.Subset.rfl hΩ N x₀ r u hu⟩

/-- Conservatism comparison on regions of attraction: for any prediction horizon `N` and terminal
horizon `ωStar`, the MPC region of attraction with the Lyapunov-based terminal constraint set
`lyapTerminalSet` is contained in the region of attraction with `predTerminalSet` over
extended-real boxes. -/
theorem regionOfAttraction_lyap_subset_pred
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax)
    (N ωStar : ℕ) :
    regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
        (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N r ⊆
      regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
        (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N r :=
  regionOfAttraction_mono sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
    (lyapTerminalSet_subset_predTerminalSet hss hΨ hStein hxr hur ωStar) N r

/-- Any steady-state configuration `(xr, ur)` inside
`extendedStateBox xMin xMax × extendedInputBox uMin uMax` belongs to the MPC region of attraction
for the Lyapunov-based terminal constraint set. -/
theorem steadyState_mem_regionOfAttraction_lyap
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ) {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax)
    (N : ℕ) :
    xr ∈ regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
      (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N r := by
  classical
  have hKΨ : (K * Ψ⁻¹ * Kᵀ).PosSemidef := by
    have h := hΨ.inv.posSemidef.conjTranspose_mul_mul_same Kᵀ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : ∀ j : p, 0 ≤ (K * Ψ⁻¹ * Kᵀ) j j := by
    intro j
    have h := hKΨ.dotProduct_mulVec_nonneg (Pi.single j 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hxr' := mem_extendedStateBox_iff.mp hxr
  have hur' := mem_extendedInputBox_iff.mp hur
  rw [mem_regionOfAttraction_iff]
  refine ⟨fun _ ↦ ur, isMPCFeasible_iff.mpr ⟨fun s _ ↦ ⟨?_, hur⟩, ?_⟩⟩
  · rw [mpcPredState_def, stateTraj_eq_const_of_isSteadyState hss s]
    exact hxr
  · rw [mpcPredState_def, stateTraj_eq_const_of_isSteadyState hss N, mem_lyapTerminalSet_iff]
    refine ⟨rfl, fun idx ↦ ?_⟩
    rw [sub_self, Matrix.mulVec_zero, dotProduct_zero]
    rcases idx with (i | i) | (j | j)
    · cases hxmax : xMax i with
      | top => rw [lyapGamma_inl_inl_top K Ψ xMin xMax uMin uMax xr ur i hxmax]; exact le_top
      | bot => exact absurd (hxmax ▸ (hxr' i).2) (not_le_of_gt (EReal.bot_lt_coe _))
      | coe b =>
        rw [lyapGamma_inl_inl_coe K Ψ xMin xMax uMin uMax xr ur i b hxmax]
        split_ifs <;> simp [div_nonneg (sq_nonneg _) hΨ.inv.diag_pos.le]
    · cases hxmin : xMin i with
      | bot => rw [lyapGamma_inl_inr_bot K Ψ xMin xMax uMin uMax xr ur i hxmin]; exact le_top
      | top => exact absurd (hxmin ▸ (hxr' i).1) (not_le_of_gt (EReal.coe_lt_top _))
      | coe a =>
        rw [lyapGamma_inl_inr_coe K Ψ xMin xMax uMin uMax xr ur i a hxmin]
        split_ifs <;> simp [div_nonneg (sq_nonneg _) hΨ.inv.diag_pos.le]
    · cases humax : uMax j with
      | top => rw [lyapGamma_inr_inl_top K Ψ xMin xMax uMin uMax xr ur j humax]; exact le_top
      | bot => exact absurd (humax ▸ (hur' j).2) (not_le_of_gt (EReal.bot_lt_coe _))
      | coe b =>
        rw [lyapGamma_inr_inl_coe K Ψ xMin xMax uMin uMax xr ur j b humax]
        split_ifs <;> simp [div_nonneg (sq_nonneg _) (hdiag j)]
    · cases humin : uMin j with
      | bot => rw [lyapGamma_inr_inr_bot K Ψ xMin xMax uMin uMax xr ur j humin]; exact le_top
      | top => exact absurd (humin ▸ (hur' j).1) (not_le_of_gt (EReal.coe_lt_top _))
      | coe a =>
        rw [lyapGamma_inr_inr_coe K Ψ xMin xMax uMin uMax xr ur j a humin]
        split_ifs <;> simp [div_nonneg (sq_nonneg _) (hdiag j)]

/-- Any steady-state configuration `(xr, ur)` inside
`extendedStateBox xMin xMax × extendedInputBox uMin uMax` belongs to the MPC region of attraction
for the prediction-based terminal constraint set. -/
theorem steadyState_mem_regionOfAttraction_pred
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax)
    (N ωStar : ℕ) :
    xr ∈ regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
      (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N r := by
  rw [mem_regionOfAttraction_iff]
  refine ⟨fun _ ↦ ur, isMPCFeasible_iff.mpr ⟨fun s _ ↦ ⟨?_, hur⟩, ?_⟩⟩
  · rw [mpcPredState_def, stateTraj_eq_const_of_isSteadyState hss s]
    exact hxr
  · rw [mpcPredState_def, stateTraj_eq_const_of_isSteadyState hss N, mem_predTerminalSet_iff]
    refine ⟨rfl, fun ω _ ↦ ?_⟩
    rw [predTermState_steadyState K hss ω, predTermInput_steadyState K hss ω]
    exact ⟨hxr, hur⟩

/-- End-to-end closed-loop REAP convergence with the DARE terminal weight `QN` and arbitrary
positive-definite Stein Lyapunov terminal constraint sets `lyapTerminalSet K Ψ` over extended-real
boxes: for any controllable system, `Qx.PosSemidef` with detectable `(sys.A, Qx)`, `Qu.PosDef`,
positive horizon `N`, and interior steady-state pair `(xr, ur)`, the unique stabilizing DARE
solution `QN` and terminal gain `K = terminalGain sys Qu QN` admit a strict Stein Lyapunov matrix
and, for every `Ψ.PosDef` solving Stein's inequality, yield a positively invariant terminal
ellipsoid inside `extendedStateBox xMin xMax` such that every trajectory initialized in
`regionOfAttraction` and driven by any early-terminated feasible candidate generator `cand` remains
feasible at every step and converges to `(xr, r)`. -/
theorem reap_endToEnd_dare_lyapunov_convergence
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m)
    {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hctrl : Matrix.IsControllable sys.A sys.B)
    (hQx : Qx.PosSemidef) (hdet : Matrix.IsDetectable sys.A Qx) (hQu : Qu.PosDef)
    (hss : IsSteadyState sys r xr ur)
    (hxr : xr ∈ interior (extendedStateBox xMin xMax))
    (hur : ur ∈ interior (extendedInputBox uMin uMax)) :
    ∃ (QN : Matrix n n ℝ) (K : Matrix p n ℝ),
      K = terminalGain sys Qu QN ∧
      QN.PosSemidef ∧
      IsDARE sys Qx Qu QN ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      (∃ Ψ : Matrix n n ℝ, Ψ.PosDef ∧ (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef) ∧
      ∀ {Ψ : Matrix n n ℝ},
        Ψ.PosDef →
        (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef →
        Dynamics.IsPositiveInvariantSet
          (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x)
          (extendedStateBox xMin xMax)
          {x | (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur} ∧
        (∀ x, (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur →
          terminalControlLaw K xr ur x ∈ extendedInputBox uMin uMax) ∧
        xr ∈ regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
          (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N r ∧
        ∀ {x₀ : n → ℝ},
          x₀ ∈ regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
            (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N r →
          ∀ {u₀ : ℕ → p → ℝ},
            IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
              (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N x₀ r u₀ →
            ∀ (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)),
              (∀ k x uInit,
                IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
                  (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N x r uInit →
                IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
                  (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N x r (cand k x uInit)) →
              (∀ k, IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
                (lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) N
                (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
                (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) ∧
              Tendsto (fun k ↦ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1)
                atTop (𝓝 xr) ∧
              Tendsto (fun k ↦
                sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
                  (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0)
                atTop (𝓝 r) := by
  obtain ⟨QN, ⟨hQN_psd, hQN_dare, hcl_stab⟩, _⟩ :=
    existsUnique_stabilizingDARE_of_isControllable sys hctrl hQx hdet hQu
  let K : Matrix p n ℝ := terminalGain sys Qu QN
  have hLyap := posSemidef_steinLinearMap_sub_of_isDARE sys hQx hQu hQN_psd hQN_dare
  refine ⟨QN, K, rfl, hQN_psd, hQN_dare, hcl_stab,
    exists_lyapMatrix_of_isSchurStable sys K hcl_stab, fun {Ψ} hΨ hStein ↦ ?_⟩
  have hinv :
      Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x)
        (extendedStateBox xMin xMax)
        {x | (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur} := by
    simpa only [terminalControlLaw_apply] using
      isPositiveInvariantSet_lyapTerminalSet hss hΨ hStein
        (interior_subset hxr) (interior_subset hur)
  have htermU :
      ∀ x, (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur →
        terminalControlLaw K xr ur x ∈ extendedInputBox uMin uMax := by
    intro x hx
    rw [terminalControlLaw_apply]
    exact (lyapTerminalSet_mem_extendedStateBox_and_inputBox hΨ
      (interior_subset hxr) (interior_subset hur) hx).2
  have hxr_roa := steadyState_mem_regionOfAttraction_lyap sys K hΨ hss
    (interior_subset hxr) (interior_subset hur) N
  refine ⟨hinv, htermU, hxr_roa, fun {x₀} _ {u₀} hu₀ cand hcand ↦ ?_⟩
  exact tendsto_reapClosedLoopTraj_output sys hQx hdet hQu hQN_psd hN K hss hLyap
    hinv htermU cand hcand hu₀

/-- End-to-end closed-loop REAP convergence with Algorithm 1's finite-horizon prediction terminal
constraint set `predTerminalSet` over extended-real boxes: for any controllable system,
`Qx.PosSemidef` with detectable `(sys.A, Qx)`, `Qu.PosDef`, positive horizon `N`, interior
steady-state pair `(xr, ur)`, and boxes whose coordinates are each either unconstrained or
two-sided finite, the stabilizing DARE solution `QN` and gain `K = terminalGain sys Qu QN` admit a
finite termination index `ωStar` such that `predTerminalSet` coincides with
`maximalOutputAdmissibleSet`, is positively invariant inside `extendedStateBox xMin xMax`, and
ensures recursive feasibility and convergence to `(xr, r)` along every early-terminated
closed-loop REAP trajectory. -/
theorem reap_endToEnd_prediction_convergence
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m)
    {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hctrl : Matrix.IsControllable sys.A sys.B)
    (hQx : Qx.PosSemidef) (hdet : Matrix.IsDetectable sys.A Qx) (hQu : Qu.PosDef)
    (hss : IsSteadyState sys r xr ur)
    (hxr : xr ∈ interior (extendedStateBox xMin xMax))
    (hur : ur ∈ interior (extendedInputBox uMin uMax))
    (hxBounds : ∀ i, (xMin i = ⊥ ∧ xMax i = ⊤) ∨ (xMin i ≠ ⊥ ∧ xMax i ≠ ⊤))
    (huBounds : ∀ j, (uMin j = ⊥ ∧ uMax j = ⊤) ∨ (uMin j ≠ ⊥ ∧ uMax j ≠ ⊤)) :
    ∃ (QN : Matrix n n ℝ) (K : Matrix p n ℝ) (ωStar : ℕ),
      K = terminalGain sys Qu QN ∧
      QN.PosSemidef ∧
      IsDARE sys Qx Qu QN ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar ∧
      predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar =
        maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur ∧
      Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x)
        (extendedStateBox xMin xMax)
        {x | (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar} ∧
      (∀ x, (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar →
        terminalControlLaw K xr ur x ∈ extendedInputBox uMin uMax) ∧
      xr ∈ regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
        (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N r ∧
      ∀ {x₀ : n → ℝ},
        x₀ ∈ regionOfAttraction sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
          (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N r →
        ∀ {u₀ : ℕ → p → ℝ},
          IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
            (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N x₀ r u₀ →
          ∀ (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)),
            (∀ k x uInit,
              IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
                (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N x r uInit →
              IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
                (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N
                x r (cand k x uInit)) →
            (∀ k, IsMPCFeasible sys (extendedStateBox xMin xMax) (extendedInputBox uMin uMax)
              (predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar) N
              (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
              (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) ∧
            Tendsto (fun k ↦ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1)
              atTop (𝓝 xr) ∧
            Tendsto (fun k ↦
              sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
                (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0)
              atTop (𝓝 r) := by
  obtain ⟨QN, ⟨hQN_psd, hQN_dare, hcl_stab⟩, _⟩ :=
    existsUnique_stabilizingDARE_of_isControllable sys hctrl hQx hdet hQu
  let K : Matrix p n ℝ := terminalGain sys Qu QN
  obtain ⟨ωStar, hTerm⟩ :=
    exists_isAlgo1TerminatedAt_of_isSchurStable hss hcl_stab hxr hur hxBounds huBounds
  have hEq := predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt (r := r) hTerm
  obtain ⟨hinv0, htermU0⟩ :=
    isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt (r := r) hTerm
  have hinv :
      Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x)
        (extendedStateBox xMin xMax)
        {x | (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar} := by
    simpa only [terminalControlLaw_apply] using hinv0
  have htermU :
      ∀ x, (x, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar →
        terminalControlLaw K xr ur x ∈ extendedInputBox uMin uMax := by
    intro x hx
    rw [terminalControlLaw_apply]
    exact htermU0 x hx
  have hLyap := posSemidef_steinLinearMap_sub_of_isDARE sys hQx hQu hQN_psd hQN_dare
  have hxr_roa := steadyState_mem_regionOfAttraction_pred sys K hss
    (interior_subset hxr) (interior_subset hur) N ωStar
  refine ⟨QN, K, ωStar, rfl, hQN_psd, hQN_dare, hcl_stab, hTerm, hEq, hinv, htermU, hxr_roa, ?_⟩
  intro x₀ hx₀ u₀ hu₀ cand hcand
  exact tendsto_reapClosedLoopTraj_output sys hQx hdet hQu hQN_psd hN K hss hLyap
    hinv htermU cand hcand hu₀

end EndToEndAndComparison

/-! ### 2. Section 4.1: Position Control of the Parrot Bebop 2 Drone -/

section ParrotBebop2Benchmark

private lemma isHermitian_diagonal_real {k : ℕ} (w : Fin k → ℝ) :
    (Matrix.diagonal w).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma posDef_diagonal_of_pos {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal_real w) fun x hx ↦ ?_
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  have hsum : star x ⬝ᵥ (Matrix.diagonal w *ᵥ x) = ∑ j : Fin k, w j * (x j * x j) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j).le (mul_self_nonneg (x j)))
    ⟨i, Finset.mem_univ i, mul_pos (hw i) (mul_self_pos.mpr hi)⟩

/-- Discretization sampling period $\Delta T = 0.2\text{ s}$ for the Parrot Bebop 2 drone
benchmark. -/
@[expose] def bebopSamplePeriod : ℝ := 0.2

/-- Definitional unfolding of `bebopSamplePeriod`. -/
theorem bebopSamplePeriod_def : bebopSamplePeriod = 0.2 := rfl

/-- State lower bound vector $\underline{x} = [-10, -10, -10, -10, 0, -10]^\top$ for the
Parrot Bebop 2 drone benchmark. -/
@[expose] def bebopStateMin : Fin 6 → ℝ := ![-10, -10, -10, -10, 0, -10]

/-- Definitional unfolding of `bebopStateMin`. -/
theorem bebopStateMin_def : bebopStateMin = ![-10, -10, -10, -10, 0, -10] := rfl

/-- State upper bound vector $\bar{x} = [10, 10, 2.57, 10, 10, 10]^\top$ for the Parrot Bebop 2
drone benchmark. -/
@[expose] def bebopStateMax : Fin 6 → ℝ := ![10, 10, 2.57, 10, 10, 10]

/-- Definitional unfolding of `bebopStateMax`. -/
theorem bebopStateMax_def : bebopStateMax = ![10, 10, 2.57, 10, 10, 10] := rfl

/-- Control input lower bound vector $\underline{u} = [-0.05, -0.05, -0.6]^\top$ for the Parrot
Bebop 2 drone benchmark. -/
@[expose] def bebopInputMin : Fin 3 → ℝ := ![-0.05, -0.05, -0.6]

/-- Definitional unfolding of `bebopInputMin`. -/
theorem bebopInputMin_def : bebopInputMin = ![-0.05, -0.05, -0.6] := rfl

/-- Control input upper bound vector $\bar{u} = [0.05, 0.05, 0.6]^\top$ for the Parrot Bebop 2
drone benchmark. -/
@[expose] def bebopInputMax : Fin 3 → ℝ := ![0.05, 0.05, 0.6]

/-- Definitional unfolding of `bebopInputMax`. -/
theorem bebopInputMax_def : bebopInputMax = ![0.05, 0.05, 0.6] := rfl

/-- State tracking weight matrix $Q_x = \mathrm{diag}(5, 5, 5, 5, 1000, 1000)$ for the Parrot
Bebop 2 drone benchmark. -/
@[expose] def bebopQx : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![5, 5, 5, 5, 1000, 1000]

/-- Definitional unfolding of `bebopQx`. -/
theorem bebopQx_def : bebopQx = Matrix.diagonal ![5, 5, 5, 5, 1000, 1000] := rfl

/-- Control input weight matrix $Q_u = \mathrm{diag}(35, 20, 1)$ for the Parrot Bebop 2 drone
benchmark. -/
@[expose] def bebopQu : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![35, 20, 1]

/-- Definitional unfolding of `bebopQu`. -/
theorem bebopQu_def : bebopQu = Matrix.diagonal ![35, 20, 1] := rfl

/-- Initial state vector $x(0) = [-0.48, 0, 0.46, 0, 1.08, 0]^\top$ for the Parrot Bebop 2 drone
benchmark. -/
@[expose] def bebopInitState : Fin 6 → ℝ := ![-0.48, 0, 0.46, 0, 1.08, 0]

/-- Definitional unfolding of `bebopInitState`. -/
theorem bebopInitState_def : bebopInitState = ![-0.48, 0, 0.46, 0, 1.08, 0] := rfl

/-- Reference equilibrium state $\bar{\mathbf{x}}_r = [0, 0, 0, 0, 1.5, 0]^\top$ for the Parrot
Bebop 2 drone benchmark. -/
@[expose] def bebopRefState : Fin 6 → ℝ := ![0, 0, 0, 0, 1.5, 0]

/-- Definitional unfolding of `bebopRefState`. -/
theorem bebopRefState_def : bebopRefState = ![0, 0, 0, 0, 1.5, 0] := rfl

/-- Strict positivity of the Parrot Bebop 2 sampling period `bebopSamplePeriod`. -/
theorem bebopSamplePeriod_pos : 0 < bebopSamplePeriod := by
  rw [bebopSamplePeriod_def]
  norm_num

/-- Positive definiteness of the Parrot Bebop 2 state weight matrix `bebopQx`. -/
theorem bebopQx_posDef : bebopQx.PosDef := by
  rw [bebopQx_def]
  exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of the Parrot Bebop 2 input weight matrix `bebopQu`. -/
theorem bebopQu_posDef : bebopQu.PosDef := by
  rw [bebopQu_def]
  exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- The Parrot Bebop 2 reference equilibrium `bebopRefState` lies strictly in the topological
interior of `stateBox bebopStateMin bebopStateMax`. -/
theorem bebopRefState_mem_interior :
    bebopRefState ∈ interior (stateBox bebopStateMin bebopStateMax) := by
  rw [mem_interior_stateBox_iff]
  intro i
  fin_cases i <;>
    norm_num [bebopStateMin_def, bebopStateMax_def, bebopRefState_def]

/-- The zero steady-state input lies strictly in the topological interior of
`inputBox bebopInputMin bebopInputMax`. -/
theorem zero_mem_interior_bebopInputBox :
    (0 : Fin 3 → ℝ) ∈ interior (inputBox bebopInputMin bebopInputMax) := by
  rw [mem_interior_inputBox_iff]
  intro i
  fin_cases i <;>
    norm_num [bebopInputMin_def, bebopInputMax_def]

/-- The Parrot Bebop 2 initial state `bebopInitState` satisfies the state box constraints
`stateBox bebopStateMin bebopStateMax`. -/
theorem bebopInitState_mem_stateBox :
    bebopInitState ∈ stateBox bebopStateMin bebopStateMax := by
  rw [mem_stateBox_iff]
  intro i
  fin_cases i <;>
    norm_num [bebopStateMin_def, bebopStateMax_def, bebopInitState_def]

/-- The Parrot Bebop 2 initial state `bebopInitState` is distinct from `bebopRefState`. -/
theorem bebopInitState_ne_refState : bebopInitState ≠ bebopRefState := by
  intro h
  have h0 : bebopInitState 0 = bebopRefState 0 := congrFun h 0
  norm_num [bebopInitState_def, bebopRefState_def] at h0

end ParrotBebop2Benchmark

/-! ### 3. Section 4.2: Roll and Side-slip Angles Control of F-16 Aircraft -/

section F16AircraftBenchmark

/-- Discretization sampling period $\Delta T = 0.1\text{ s}$ for the F-16 lateral dynamics
benchmark. -/
@[expose] def f16SamplePeriod : ℝ := 0.1

/-- Definitional unfolding of `f16SamplePeriod`. -/
theorem f16SamplePeriod_def : f16SamplePeriod = 0.1 := rfl

/-- Extended-real state lower bound vector $\underline{x} = [-\infty, -\infty, -5, -2]^\top$ for
the F-16 lateral dynamics benchmark. -/
@[expose] noncomputable def f16StateMin : Fin 4 → EReal :=
  ![(⊥ : EReal), (⊥ : EReal), (-5 : ℝ), (-2 : ℝ)]

/-- Definitional unfolding of `f16StateMin`. -/
theorem f16StateMin_def : f16StateMin = ![(⊥ : EReal), (⊥ : EReal), (-5 : ℝ), (-2 : ℝ)] := rfl

/-- Extended-real state upper bound vector $\bar{x} = [\infty, \infty, 5, 2]^\top$ for the F-16
lateral dynamics benchmark. -/
@[expose] noncomputable def f16StateMax : Fin 4 → EReal :=
  ![(⊤ : EReal), (⊤ : EReal), (5 : ℝ), (2 : ℝ)]

/-- Definitional unfolding of `f16StateMax`. -/
theorem f16StateMax_def : f16StateMax = ![(⊤ : EReal), (⊤ : EReal), (5 : ℝ), (2 : ℝ)] := rfl

/-- Control input lower bound vector $\underline{u} = [-10, -15]^\top$ for the F-16 lateral
dynamics benchmark. -/
@[expose] def f16InputMin : Fin 2 → ℝ := ![-10, -15]

/-- Definitional unfolding of `f16InputMin`. -/
theorem f16InputMin_def : f16InputMin = ![-10, -15] := rfl

/-- Control input upper bound vector $\bar{u} = [10, 15]^\top$ for the F-16 lateral dynamics
benchmark. -/
@[expose] def f16InputMax : Fin 2 → ℝ := ![10, 15]

/-- Definitional unfolding of `f16InputMax`. -/
theorem f16InputMax_def : f16InputMax = ![10, 15] := rfl

/-- State tracking weight matrix $Q_x = \mathrm{diag}(0.1, 0.1, 10, 10)$ for the F-16 lateral
dynamics benchmark. -/
@[expose] def f16Qx : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0.1, 0.1, 10, 10]

/-- Definitional unfolding of `f16Qx`. -/
theorem f16Qx_def : f16Qx = Matrix.diagonal ![0.1, 0.1, 10, 10] := rfl

/-- Control input weight matrix $Q_u = \mathrm{diag}(0.1, 0.1)$ for the F-16 lateral dynamics
benchmark. -/
@[expose] def f16Qu : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.1, 0.1]

/-- Definitional unfolding of `f16Qu`. -/
theorem f16Qu_def : f16Qu = Matrix.diagonal ![0.1, 0.1] := rfl

/-- Desired output reference $r = [4.5, 1.5]^\top$ for the roll and side-slip angles in the
F-16 lateral dynamics benchmark. -/
@[expose] def f16RefOutput : Fin 2 → ℝ := ![4.5, 1.5]

/-- Definitional unfolding of `f16RefOutput`. -/
theorem f16RefOutput_def : f16RefOutput = ![4.5, 1.5] := rfl

/-- Strict positivity of the F-16 sampling period `f16SamplePeriod`. -/
theorem f16SamplePeriod_pos : 0 < f16SamplePeriod := by
  rw [f16SamplePeriod_def]
  norm_num

/-- Positive definiteness of the F-16 state weight matrix `f16Qx`. -/
theorem f16Qx_posDef : f16Qx.PosDef := by
  rw [f16Qx_def]
  exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Positive definiteness of the F-16 input weight matrix `f16Qu`. -/
theorem f16Qu_posDef : f16Qu.PosDef := by
  rw [f16Qu_def]
  exact posDef_diagonal_of_pos fun i ↦ by fin_cases i <;> norm_num

/-- Convexity of the F-16 extended-real state constraint set
`extendedStateBox f16StateMin f16StateMax`. -/
theorem convex_f16StateBox : Convex ℝ (extendedStateBox f16StateMin f16StateMax) :=
  convex_extendedStateBox f16StateMin f16StateMax

/-- Topological closedness of the F-16 extended-real state constraint set
`extendedStateBox f16StateMin f16StateMax`. -/
theorem isClosed_f16StateBox : IsClosed (extendedStateBox f16StateMin f16StateMax) :=
  isClosed_extendedStateBox f16StateMin f16StateMax

/-- The desired F-16 output reference `f16RefOutput = [4.5, 1.5]^\top` lies strictly in the
topological interior of the constrained output box `[-5, 5] × [-2, 2]`. -/
theorem f16RefOutput_mem_interior_outputBox :
    f16RefOutput ∈ interior (inputBox ![-5, -2] ![5, 2]) := by
  rw [mem_interior_inputBox_iff]
  intro i
  fin_cases i <;>
    norm_num [f16RefOutput_def]

/-- The zero steady-state input lies strictly in the topological interior of
`inputBox f16InputMin f16InputMax`. -/
theorem zero_mem_interior_f16InputBox :
    (0 : Fin 2 → ℝ) ∈ interior (inputBox f16InputMin f16InputMax) := by
  rw [mem_interior_inputBox_iff]
  intro i
  fin_cases i <;>
    norm_num [f16InputMin_def, f16InputMax_def]

/-- The target F-16 state vector `[0, 0, r₁, r₂]^\top` matching the roll and side-slip output
reference `f16RefOutput` lies strictly in the topological interior of
`extendedStateBox f16StateMin f16StateMax`. -/
theorem f16TargetState_mem_interior :
    (![0, 0, f16RefOutput 0, f16RefOutput 1] : Fin 4 → ℝ) ∈
      interior (extendedStateBox f16StateMin f16StateMax) := by
  rw [mem_interior_extendedStateBox_iff]
  intro i
  fin_cases i
  · exact ⟨EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  · exact ⟨EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  · exact ⟨EReal.coe_lt_coe_iff.mpr (by norm_num : (-5 : ℝ) < 4.5),
      EReal.coe_lt_coe_iff.mpr (by norm_num : (4.5 : ℝ) < 5)⟩
  · exact ⟨EReal.coe_lt_coe_iff.mpr (by norm_num : (-2 : ℝ) < 1.5),
      EReal.coe_lt_coe_iff.mpr (by norm_num : (1.5 : ℝ) < 2)⟩

/-- Nonemptiness of the F-16 extended-real state constraint set
`extendedStateBox f16StateMin f16StateMax`. -/
theorem nonempty_f16StateBox : (extendedStateBox f16StateMin f16StateMax).Nonempty :=
  ⟨![0, 0, f16RefOutput 0, f16RefOutput 1], interior_subset f16TargetState_mem_interior⟩

/-- Every coordinate of the F-16 extended-real state box `(f16StateMin, f16StateMax)` is either
completely unconstrained (`⊥` and `⊤`) or two-sided finite (`≠ ⊥` and `≠ ⊤`). -/
theorem f16StateMin_f16StateMax_bounds :
    ∀ i : Fin 4,
      (f16StateMin i = ⊥ ∧ f16StateMax i = ⊤) ∨ (f16StateMin i ≠ ⊥ ∧ f16StateMax i ≠ ⊤) := by
  intro i
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · exact Or.inr ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

end F16AircraftBenchmark

end Papers.arxiv_2507_00863

end
