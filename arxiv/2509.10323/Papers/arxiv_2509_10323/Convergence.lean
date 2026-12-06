module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélène Hivert and Tino Laidin,
   "Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal
   Hamilton-Jacobi limit", arXiv:2509.10323 (v1), https://arxiv.org/abs/2509.10323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_10323.AsymptoticPreserving
public import Papers.arxiv_2509_10323.FullConvergence
public import Papers.arxiv_2509_10323.SemiDiscreteConvergence

/-!
# Fully Discrete Convergence to the Constrained Nonlocal Hamilton–Jacobi Solution

This module combines the semi-discrete error estimate (`SemiDiscreteConvergence`), the spatial
interpolation error propagation (`FullConvergence`), and the uniform asymptotic-preserving limit
(`AsymptoticPreserving`) to prove Theorem 2.2
of `arXiv:2509.10323v1`, together with sequential convergence as
`(\Delta t, \Delta x / \Delta t, \Delta v) \to (0, 0, 0)` along varying velocity-bounded grids
and towards arbitrary target points `(T, x, v)` with `0 < T`, an end-to-end `(\varepsilon, \Delta)`
AP-plus-viscosity error estimate, and a concrete non-equilibrium joint witness.

## Main declarations

- `fullConvConst`, `fullConvConst_pos`: explicit positive constant depending on `(M, L, L_v, T, V)`
  across bounded velocity ranges `|v_j| ≤ V`.
- `abs_limitFullPhi_sub_kineticHopfLax_le`: `O(dt + dx / dt + dv)` error estimate against
  `PDE.kineticHopfLax` under standard Lean axioms.
- `abs_limitFullPhi_sub_viscositySol_le`, `abs_limitFullPhi_sub_viscositySol_terminal_le`:
  Theorem 2.2 for any Cauchy viscosity solution
  `φ` satisfying `IsKineticHJCauchySolution1D φ_in φ`.
- `tendsto_limitFullPhi_sub_viscositySol_zero`, `tendsto_limitFullPhi_at_point`: sequential
  convergence along admissible meshes (`dt ≤ dv ^ 2 / 2`, `dx / dt → 0`) on arbitrary varying
  velocity-bounded index sequences `(i k, j k)` and towards any `(T, x, v)` with `0 < T`.
- `exists_fullAPPhi_sub_viscositySol_lt`, `exists_fullAPPhi_at_point_sub_viscositySol_lt`: combined
  Theorem 2.1 + Theorem 2.2 convergence of `fullAPPhi` to the Cauchy viscosity solution `φ`.
- `periodicCosInitData_ap_and_convVisc_witness`: non-equilibrium joint instantiation of Theorems 2.1
  and 2.2 on `periodicCosInitData 10 10`.

## Source correspondence

- `article_APNLHJ.tex`:
  - Section 2.2 (`\label{thm:ConvVisc}`,
    lines 450–460) and Section 5 (line 1650): `fullConvConst`,
    `abs_limitFullPhi_sub_kineticHopfLax_le`, `abs_limitFullPhi_sub_viscositySol_le`,
    `abs_limitFullPhi_sub_viscositySol_terminal_le`, `tendsto_limitFullPhi_sub_viscositySol_zero`,
    `tendsto_limitFullPhi_at_point`.
  - Combined Theorems 2.1 and 2.2:
    `exists_fullAPPhi_sub_viscositySol_lt`, `exists_fullAPPhi_at_point_sub_viscositySol_lt`,
    `periodicCosInitData_ap_and_convVisc_witness`.

## Formalization Notes

- As proved in `erratum_convVisc_literal_vel_lipschitz` (`FullConvergence.lean`), Theorem 2.2
  requires `L_v`-Lipschitz regularity of `v ↦ φ_in x v - v ^ 2 / 2` (matching Sections 5 and 6)
  rather than `φ_in(x, ·)` itself, which is incompatible with `|φ_in x v - v ^ 2 / 2| ≤ M`.
-/

namespace Papers.arxiv_2509_10323

open Filter NumericalAnalysis PDE Topology

public section
noncomputable section

/-- Explicit positive convergence constant $C(M, L, L_v, T, V)$ for the fully discrete
`O(dt + dx / dt + dv)` error estimate (`thm:ConvVisc`, `eq:errorFull`) on velocity ranges
`|v_j| ≤ V`. -/
def fullConvConst (M : ℝ) (L L_v : NNReal) (T V : ℝ) : ℝ :=
  semiDiscConvConst M L L_v T V + 2 * (L : ℝ) * max T 0

lemma fullConvConst_def :
    fullConvConst = fun (M : ℝ) (L L_v : NNReal) (T V : ℝ) ↦
      semiDiscConvConst M L L_v T V + 2 * (L : ℝ) * max T 0 := by
  rfl

@[simp, grind =] lemma fullConvConst_apply (M : ℝ) (L L_v : NNReal) (T V : ℝ) :
    fullConvConst M L L_v T V = semiDiscConvConst M L L_v T V + 2 * (L : ℝ) * max T 0 := by
  rfl

/-- Strict positivity of `fullConvConst`. -/
theorem fullConvConst_pos (M : ℝ) (L L_v : NNReal) (T V : ℝ) :
    0 < fullConvConst M L L_v T V := by
  rw [fullConvConst_apply]
  have h1 := semiDiscConvConst_pos M L L_v T V
  have h2 : 0 ≤ 2 * (L : ℝ) * max T 0 := by positivity
  linarith

/-- Quantitative `O(dt + dx / dt + dv)` error estimate between the fully discrete limit scheme
`limitFullPhi` and the continuous Hopf–Lax value `PDE.kineticHopfLax`, proved under standard Lean
axioms. -/
theorem abs_limitFullPhi_sub_kineticHopfLax_le {dt dx dv M T V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2)
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    {N_t n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N_t) (hNtT : timeNode dt N_t ≤ T) (i j : ℤ)
    (hV : |velNode dv j| ≤ V) :
    |limitFullPhi dt dx dv φ_in n i j -
        PDE.kineticHopfLax φ_in (timeNode dt n) (posNode dx i) (velNode dv j)| ≤
      fullConvConst M L L_v T V * (dt + dx / dt + dv) := by
  have hT_nn : 0 ≤ T := by
    have h0 : 0 ≤ timeNode dt N_t := by
      rw [timeNode_apply, uniformTimeNode_apply]
      exact mul_nonneg (Nat.cast_nonneg N_t) hdt.le
    exact h0.trans hNtT
  have htn_le : (n : ℝ) * dt ≤ T := by
    calc
      (n : ℝ) * dt ≤ (N_t : ℝ) * dt :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn2) hdt.le
      _ = timeNode dt N_t := by rw [timeNode_apply, uniformTimeNode_apply]
      _ ≤ T := hNtT
  have hsemi := abs_kineticHopfLax_sub_limitSemiTVPhi_le hdt hdv hstab hφ hvlip htn_le j hV
    (posNode dx i)
  have hfull := (limitSemiTV_sub_limitFull_le_convViscDx (dv := dv) hdt hdx hφ N_t hn1 hn2 i j).2
  have hfull' : |limitSemiTVPhi dt dv φ_in n j (posNode dx i) -
      limitFullPhi dt dx dv φ_in n i j| ≤ 2 * (L : ℝ) * T * (dx / dt) :=
    hfull.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNtT (mul_nonneg zero_le_two L.coe_nonneg))
      (div_nonneg hdx.le hdt.le))
  have htri : |limitFullPhi dt dx dv φ_in n i j -
      PDE.kineticHopfLax φ_in (timeNode dt n) (posNode dx i) (velNode dv j)| ≤
      semiDiscConvConst M L L_v T V * (dt + dv) + 2 * (L : ℝ) * T * (dx / dt) := by
    rw [show limitFullPhi dt dx dv φ_in n i j -
          PDE.kineticHopfLax φ_in (timeNode dt n) (posNode dx i) (velNode dv j) =
        -(limitSemiTVPhi dt dv φ_in n j (posNode dx i) - limitFullPhi dt dx dv φ_in n i j) -
          (PDE.kineticHopfLax φ_in (timeNode dt n) (posNode dx i) (velNode dv j) -
            limitSemiTVPhi dt dv φ_in n j (posNode dx i)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  have hsemi_pos := semiDiscConvConst_pos M L L_v T V
  have hL_nn : 0 ≤ 2 * (L : ℝ) * T := by positivity
  have h1 : semiDiscConvConst M L L_v T V * (dt + dv) ≤
      semiDiscConvConst M L L_v T V * (dt + dx / dt + dv) := by
    refine mul_le_mul_of_nonneg_left ?_ hsemi_pos.le
    linarith [div_nonneg hdx.le hdt.le]
  have h2 : 2 * (L : ℝ) * T * (dx / dt) ≤
      (2 * (L : ℝ) * max T 0) * (dt + dx / dt + dv) := by
    rw [max_eq_left hT_nn]
    refine mul_le_mul_of_nonneg_left ?_ hL_nn
    linarith
  rw [fullConvConst_apply, add_mul]
  exact htri.trans (add_le_add h1 h2)

/-- **Theorem 2.2 (Convergence towards the viscosity solution, `thm:ConvVisc`, `eq:errorFull`)**:
for any 1D Cauchy viscosity solution `φ` (`IsKineticHJCauchySolution1D φ_in φ`) with
`IsKineticInitData φ_in M L` and `L_v`-Lipschitz velocity perturbation `φ_in(x, ·) - (·)^2 / 2`,
under `0 < dt`, `0 < dx`, `0 < dv`, and the stability jump condition `dt ≤ dv ^ 2 / 2`, for every
`1 ≤ n ≤ N_t` with `timeNode dt N_t ≤ T`, `(i, j) ∈ ℤ²`, and velocity bound `|velNode dv j| ≤ V`:
`|limitFullPhi dt dx dv φ_in n i j - φ (timeNode dt n) (posNode dx i) (velNode dv j)| ≤
  fullConvConst M L L_v T V * (dt + dx / dt + dv)`. -/
theorem abs_limitFullPhi_sub_viscositySol_le {dt dx dv M T V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2)
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {N_t n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N_t) (hNtT : timeNode dt N_t ≤ T) (i j : ℤ)
    (hV : |velNode dv j| ≤ V) :
    |limitFullPhi dt dx dv φ_in n i j -
        φ (timeNode dt n) (posNode dx i) (velNode dv j)| ≤
      fullConvConst M L L_v T V * (dt + dx / dt + dv) := by
  have hcont := continuous_uncurry_of_isKineticInitData_and_vel_lipschitz hφ hvlip
  have hφ_bdd := ((isKineticInitData_iff φ_in M L).mp hφ).2.1
  have htn_pos : 0 < timeNode dt n := by
    rw [timeNode_apply, uniformTimeNode_apply]
    exact mul_pos (Nat.cast_pos.mpr hn1) hdt
  rw [eq_kineticHopfLax_of_isKineticHJCauchySolution1D hcont ⟨M, hφ_bdd⟩ hvisc htn_pos
    (posNode dx i) (velNode dv j)]
  exact abs_limitFullPhi_sub_kineticHopfLax_le hdt hdx hdv hstab hφ hvlip hn1 hn2 hNtT i j hV

/-- Terminal-time specialization (`n = N_t ≥ 1`, `T = timeNode dt N_t`) of Theorem 2.2
(`thm:ConvVisc`, `eq:errorFull`). -/
theorem abs_limitFullPhi_sub_viscositySol_terminal_le {dt dx dv M V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hdv : 0 < dv) (hstab : dt ≤ dv ^ 2 / 2)
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {N_t : ℕ} (hNt : 1 ≤ N_t) (i j : ℤ) (hV : |velNode dv j| ≤ V) :
    let T := timeNode dt N_t
    |limitFullPhi dt dx dv φ_in N_t i j - φ T (posNode dx i) (velNode dv j)| ≤
      fullConvConst M L L_v T V * (dt + dx / dt + dv) :=
  abs_limitFullPhi_sub_viscositySol_le hdt hdx hdv hstab hφ hvlip hvisc hNt le_rfl le_rfl i j hV

/-- Sequential convergence in Theorem 2.2 (`thm:ConvVisc`): along any sequence of meshes with
`0 < dt k`, `0 < dx k`, `0 < dv k`, `dt k ≤ dv k ^ 2 / 2`, `timeNode (dt k) (N_t k) ≤ T_max`,
varying index sequences `(i k, j k)` with uniform physical velocity bound
`|velNode (dv k) (j k)| ≤ V`, `dt k → 0`, `dv k → 0`, and `dx k / dt k → 0`, `limitFullPhi`
converges to the Cauchy viscosity solution `φ` at `(timeNode (dt k) (N_t k), posNode (dx k) (i k),
velNode (dv k) (j k))`. -/
theorem tendsto_limitFullPhi_sub_viscositySol_zero {M T_max V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {dt dx dv : ℕ → ℝ} {N_t : ℕ → ℕ}
    (hdt : ∀ k, 0 < dt k) (hdx : ∀ k, 0 < dx k) (hdv : ∀ k, 0 < dv k)
    (hstab : ∀ k, dt k ≤ dv k ^ 2 / 2) (hNt : ∀ k, 1 ≤ N_t k)
    (hT : ∀ k, timeNode (dt k) (N_t k) ≤ T_max)
    (i j : ℕ → ℤ) (hV : ∀ k, |velNode (dv k) (j k)| ≤ V)
    (hdt_lim : Tendsto dt atTop (nhds 0)) (hdv_lim : Tendsto dv atTop (nhds 0))
    (hrat_lim : Tendsto (fun k ↦ dx k / dt k) atTop (nhds 0)) :
    Tendsto
      (fun k ↦ |limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
        φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))|)
      atTop (nhds 0) := by
  let C := fullConvConst M L L_v T_max V
  have hlim : Tendsto (fun k ↦ C * (dt k + dx k / dt k + dv k)) atTop (nhds 0) := by
    have hsum := (hdt_lim.add hrat_lim).add hdv_lim
    simpa [C] using hsum.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k ↦ abs_nonneg _) (fun k ↦ ?_)
  exact abs_limitFullPhi_sub_viscositySol_le (hdt k) (hdx k) (hdv k) (hstab k)
    hφ hvlip hvisc (hNt k) le_rfl (hT k) (i k) (j k) (hV k)

private lemma continuousAt_viscositySol1D {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hvisc : IsKineticHJCauchySolution1D φ_in φ) {T : ℝ} (hT : 0 < T) (x v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2) (T, x, v) := by
  have hcontOn := ((PDE.isKineticHJCauchySolution_iff.mp
    ((isKineticHJCauchySolution1D_iff φ_in φ).mp hvisc))).1
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ
      ((Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))) :=
    isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)
  have hmem : (T, PDE.realEquivFin1 x, PDE.realEquivFin1 v) ∈
      Set.Ioi (0 : ℝ) ×ˢ ((Set.univ : Set _) ×ˢ (Set.univ : Set _)) :=
    ⟨hT, Set.mem_univ _, Set.mem_univ _⟩
  have hcontAt := hcontOn.continuousAt (hopen.mem_nhds hmem)
  let emb : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ (p.1, PDE.realEquivFin1 p.2.1, PDE.realEquivFin1 p.2.2)
  have hemb_cont : Continuous emb := by fun_prop
  have hcomp : ContinuousAt ((fun p ↦ liftFin1Sol φ p.1 p.2.1 p.2.2) ∘ emb) (T, x, v) :=
    hcontAt.comp_of_eq hemb_cont.continuousAt rfl
  refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [emb, liftFin1Sol_apply]

/-- General-point convergence in Theorem 2.2 (`thm:ConvVisc`): for any target `(T, x, v)` with
`0 < T` and grid points `(timeNode (dt k) (N_t k), posNode (dx k) (i k), velNode (dv k) (j k))`
converging to `(T, x, v)` under `dt k ≤ dv k ^ 2 / 2` and `(dt k, dx k / dt k, dv k) → (0, 0, 0)`,
`limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) → φ T x v`. -/
theorem tendsto_limitFullPhi_at_point {M : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {dt dx dv : ℕ → ℝ} {N_t : ℕ → ℕ} {i j : ℕ → ℤ}
    (hdt : ∀ k, 0 < dt k) (hdx : ∀ k, 0 < dx k) (hdv : ∀ k, 0 < dv k)
    (hstab : ∀ k, dt k ≤ dv k ^ 2 / 2) (hNt : ∀ k, 1 ≤ N_t k)
    (hdt_lim : Tendsto dt atTop (nhds 0)) (hdv_lim : Tendsto dv atTop (nhds 0))
    (hrat_lim : Tendsto (fun k ↦ dx k / dt k) atTop (nhds 0))
    {T x v : ℝ} (hT : 0 < T)
    (hpt : Tendsto (fun k ↦ (timeNode (dt k) (N_t k), posNode (dx k) (i k), velNode (dv k) (j k)))
      atTop (nhds (T, x, v))) :
    Tendsto (fun k ↦ limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k))
      atTop (nhds (φ T x v)) := by
  have ht_lim : Tendsto (fun k ↦ timeNode (dt k) (N_t k)) atTop (nhds T) :=
    (continuous_fst.tendsto (T, x, v)).comp hpt
  have hv_lim : Tendsto (fun k ↦ velNode (dv k) (j k)) atTop (nhds v) :=
    ((continuous_snd.comp continuous_snd).tendsto (T, x, v)).comp hpt
  have hT_ev : ∀ᶠ k in atTop, timeNode (dt k) (N_t k) ≤ T + 1 :=
    (Metric.tendsto_nhds.mp ht_lim 1 zero_lt_one).mono fun k hk ↦ by
      rw [Real.dist_eq] at hk; linarith [(abs_lt.mp hk).2]
  have hV_ev : ∀ᶠ k in atTop, |velNode (dv k) (j k)| ≤ |v| + 1 :=
    (Metric.tendsto_nhds.mp hv_lim 1 zero_lt_one).mono fun k hk ↦ by
      rw [Real.dist_eq] at hk
      calc
        |velNode (dv k) (j k)|
            = |(velNode (dv k) (j k) - v) + v| := by ring_nf
        _ ≤ |velNode (dv k) (j k) - v| + |v| := abs_add_le _ _
        _ ≤ |v| + 1 := by linarith
  let C := fullConvConst M L L_v (T + 1) (|v| + 1)
  have hC_lim : Tendsto (fun k ↦ C * (dt k + dx k / dt k + dv k)) atTop (nhds 0) := by
    have hsum := (hdt_lim.add hrat_lim).add hdv_lim
    simpa [C] using hsum.const_mul C
  have hdisc_err : Tendsto
      (fun k ↦ |limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
        φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))|)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
      (Filter.Eventually.of_forall fun k ↦ abs_nonneg _) ?_
    filter_upwards [hT_ev, hV_ev] with k hkT hkV
    exact abs_limitFullPhi_sub_viscositySol_le (hdt k) (hdx k) (hdv k) (hstab k)
      hφ hvlip hvisc (hNt k) le_rfl hkT (i k) (j k) hkV
  have hsol_lim : Tendsto
      (fun k ↦ φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k)))
      atTop (nhds (φ T x v)) :=
    (continuousAt_viscositySol1D hvisc hT x v).tendsto.comp hpt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto
      (fun k ↦ |limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
          φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))| +
        ‖φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k)) - φ T x v‖)
      atTop (nhds 0) := by
    simpa using hdisc_err.add (tendsto_iff_norm_sub_tendsto_zero.mp hsol_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    abs_sub_le (limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k))
      (φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))) (φ T x v)

/-- Combined asymptotic-preserving (`thm:AP`) and viscosity-convergence (`thm:ConvVisc`)
approximation along varying velocity-bounded index sequences `(i k, j k)`: for any tolerance
`δ_tol > 0`, for sufficiently refined meshes `k`, and then for all sufficiently small `ε > 0`,
`fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k)` lies within `δ_tol` of the Cauchy
viscosity solution `φ`. -/
theorem exists_fullAPPhi_sub_viscositySol_lt {M T_max V : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {dt dx dv : ℕ → ℝ} {N_t : ℕ → ℕ}
    (hdt : ∀ k, 0 < dt k) (hdx : ∀ k, 0 < dx k) (hdv : ∀ k, 0 < dv k)
    (hstab : ∀ k, dt k ≤ dv k ^ 2 / 2) (hNt : ∀ k, 1 ≤ N_t k)
    (hT : ∀ k, timeNode (dt k) (N_t k) ≤ T_max)
    (i j : ℕ → ℤ) (hV : ∀ k, |velNode (dv k) (j k)| ≤ V)
    (hdt_lim : Tendsto dt atTop (nhds 0)) (hdv_lim : Tendsto dv atTop (nhds 0))
    (hrat_lim : Tendsto (fun k ↦ dx k / dt k) atTop (nhds 0))
    {δ_tol : ℝ} (hδ : 0 < δ_tol) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      |fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
        φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))| < δ_tol := by
  have htend := tendsto_limitFullPhi_sub_viscositySol_zero hφ hvlip hvisc
    hdt hdx hdv hstab hNt hT i j hV hdt_lim hdv_lim hrat_lim
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (δ_tol / 2) (half_pos hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlim_lt : |limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
      φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))| <
      δ_tol / 2 := by
    have hk' := hK k hk
    simpa [Real.dist_eq, abs_abs] using hk'
  have hap := (tendsto_fullAP_limitFull (dx := dx k) (hdt k) (hdv k) hφ (N_t k)).2
  rw [Metric.tendstoUniformly_iff] at hap
  have hmem := hap (δ_tol / 2) (half_pos hδ)
  obtain ⟨ε₀, hε₀, hε_ball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  have hap_lt : |fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
      limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k)| < δ_tol / 2 := by
    have hmem_ball : ε ∈ Metric.ball (0 : ℝ) ε₀ ∩ Set.Ioi 0 :=
      ⟨by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt, hε_pos⟩
    have hd := hε_ball hmem_ball (i k, j k)
    simpa [Real.dist_eq, abs_sub_comm] using hd
  have htri : |fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
      φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))| ≤
      |fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
        limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k)| +
      |limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
        φ (timeNode (dt k) (N_t k)) (posNode (dx k) (i k)) (velNode (dv k) (j k))| :=
    abs_sub_le _ _ _
  linarith

/-- Combined AP and viscosity convergence towards any target `(T, x, v)` with `0 < T`: for any
`δ_tol > 0`, for sufficiently refined meshes `k` and then all sufficiently small `ε > 0`,
`|fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) - φ T x v| < δ_tol`. -/
theorem exists_fullAPPhi_at_point_sub_viscositySol_lt {M : ℝ} {L L_v : NNReal}
    {φ_in : ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : IsKineticInitData φ_in M L)
    (hvlip : ∀ x : ℝ, LipschitzWith L_v (fun v ↦ φ_in x v - v ^ 2 / 2))
    (hvisc : IsKineticHJCauchySolution1D φ_in φ)
    {dt dx dv : ℕ → ℝ} {N_t : ℕ → ℕ} {i j : ℕ → ℤ}
    (hdt : ∀ k, 0 < dt k) (hdx : ∀ k, 0 < dx k) (hdv : ∀ k, 0 < dv k)
    (hstab : ∀ k, dt k ≤ dv k ^ 2 / 2) (hNt : ∀ k, 1 ≤ N_t k)
    (hdt_lim : Tendsto dt atTop (nhds 0)) (hdv_lim : Tendsto dv atTop (nhds 0))
    (hrat_lim : Tendsto (fun k ↦ dx k / dt k) atTop (nhds 0))
    {T x v : ℝ} (hT : 0 < T)
    (hpt : Tendsto (fun k ↦ (timeNode (dt k) (N_t k), posNode (dx k) (i k), velNode (dv k) (j k)))
      atTop (nhds (T, x, v)))
    {δ_tol : ℝ} (hδ : 0 < δ_tol) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      |fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) - φ T x v| < δ_tol := by
  have htend := tendsto_limitFullPhi_at_point hφ hvlip hvisc hdt hdx hdv hstab hNt
    hdt_lim hdv_lim hrat_lim hT hpt
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (δ_tol / 2) (half_pos hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlim_lt : |limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) - φ T x v| <
      δ_tol / 2 := by
    simpa [Real.dist_eq] using hK k hk
  have hap := (tendsto_fullAP_limitFull (dx := dx k) (hdt k) (hdv k) hφ (N_t k)).2
  rw [Metric.tendstoUniformly_iff] at hap
  obtain ⟨ε₀, hε₀, hε_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hap (δ_tol / 2) (half_pos hδ))
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  have hap_lt : |fullAPPhi ε (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k) -
      limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k)| < δ_tol / 2 := by
    have hmem_ball : ε ∈ Metric.ball (0 : ℝ) ε₀ ∩ Set.Ioi 0 :=
      ⟨by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt, hε_pos⟩
    simpa [Real.dist_eq, abs_sub_comm] using hε_ball hmem_ball (i k, j k)
  exact (abs_sub_le _ (limitFullPhi (dt k) (dx k) (dv k) φ_in (N_t k) (i k) (j k)) _).trans_lt
    (by linarith)

/-- End-to-end joint intended-domain instantiation of both Theorem 2.1 (`thm:AP`) and Theorem 2.2
(`thm:ConvVisc`) on the smooth non-equilibrium oscillatory datum `periodicCosInitData 10 10` at
`dt = 1 / 8`, `dx = 1 / 16`, `dv = 1 / 2`. -/
theorem periodicCosInitData_ap_and_convVisc_witness (N_t : ℕ) (hNt : 1 ≤ N_t) (i j : ℤ) :
    let φ_in := periodicCosInitData 10 10
    let dt : ℝ := 1 / 8
    let dx : ℝ := 1 / 16
    let dv : ℝ := 1 / 2
    let L : NNReal :=
      ⟨max (18 * Real.pi / (5 * 10)) (18 * Real.pi / (5 * 10)), by positivity⟩
    let M_disc : ℝ := 1 + max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|
    IsKineticHJCauchySolution1D φ_in (PDE.kineticHopfLax φ_in) ∧
      SatisfiesDiscInitBounds φ_in (fullInitMu dt dx dv φ_in) dv M_disc L ∧
      (TendstoUniformly (fun ε ↦ fullAPMu ε dt dx dv φ_in N_t)
          (limitFullMu dt dx dv φ_in N_t) (nhdsWithin 0 (Set.Ioi 0)) ∧
        TendstoUniformly (fun ε (p : ℤ × ℤ) ↦ fullAPPhi ε dt dx dv φ_in N_t p.1 p.2)
          (fun p : ℤ × ℤ ↦ limitFullPhi dt dx dv φ_in N_t p.1 p.2)
          (nhdsWithin 0 (Set.Ioi 0))) ∧
      |limitFullPhi dt dx dv φ_in N_t i j -
          PDE.kineticHopfLax φ_in (timeNode dt N_t) (posNode dx i) (velNode dv j)| ≤
        fullConvConst 1 L L (timeNode dt N_t) |velNode dv j| * (dt + dx / dt + dv) := by
  intro φ_in dt dx dv L M_disc
  obtain ⟨hkin, _, hdisc, hvlip, _, _⟩ :=
    periodicCosInitData_joint_witness (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1 / 2) dt dx
  have hcont := continuous_uncurry_of_isKineticInitData_and_vel_lipschitz hkin hvlip
  have hφ_bdd := ((isKineticInitData_iff φ_in 1 L).mp hkin).2.1
  refine ⟨isKineticHJCauchySolution1D_kineticHopfLax hcont ⟨1, hφ_bdd⟩, hdisc,
    tendsto_fullAP_limitFull (dx := dx) (by norm_num) (by norm_num) hkin N_t, ?_⟩
  exact abs_limitFullPhi_sub_kineticHopfLax_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 / 2) hkin hvlip hNt le_rfl le_rfl i j le_rfl

end
end

end Papers.arxiv_2509_10323
