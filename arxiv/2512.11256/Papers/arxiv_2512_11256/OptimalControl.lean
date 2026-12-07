module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic
public import PaperLib.Data.EReal.Lattice
public import Papers.arxiv_2512_11256.ControlSystem
public import Papers.arxiv_2512_11256.ERealConvexity
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Nonlinear Optimal Control, HJB Recursion, and Generalized CLFs

Formalization of the dynamic programming recursion, infinite-horizon Bellman equation, generalized
control Lyapunov functions, and ergodic performance bounds from Section 2 of
Villanueva, Oravec, Paulen, and Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control
Lyapunov Functions* (`arXiv:2512.11256v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `bellmanStep`, `bellmanStep_def`, `bellmanValue`, `bellmanValue_zero`, `bellmanValue_succ`,
  `bellmanStep_mono`, `bellmanStep_nonneg`, `bellmanValue_nonneg`,
  `bellmanStep_lowerSemicontinuous`, `bellmanValue_lowerSemicontinuous`, `bellmanValue_ne_bot`,
  `bellmanValue_of_notMem`, `bellmanValue_mono`, `SatisfiesInfHorizonBellman`,
  `satisfiesInfHorizonBellman_iff`: reverse-indexed min–max dynamic programming recursion, lower
  semicontinuity and monotonicity of $J_k$, and infinite-horizon
  Bellman equation.
- `SatisfiesCLFDissipation`, `satisfiesCLFDissipation_def`, `IsGeneralizedCLF`,
  `SatisfiesCLFDissipation.add_const`, `SatisfiesCLFDissipation.classical_of_supply_nonneg`:
  generalized control Lyapunov functions for supply rate $(L - d)$.
- `bellmanValue_le_clf_add_succ_mul`, `ergodic_quotient_succ_le`, `ergodic_quotient_succ_bounded`,
  `limsup_ergodic_succ_le`, `tendsto_ergodic_succ_zero_of_le_zero`: finite-horizon Bellman upper
  bound $J_k(x) \le M(x) + (k + 1) \cdot d$, $(k+1)$-normalized quotient
  bound, boundedness of $k \mapsto J_k(x)/(k+1)$, ergodic performance
  bound $d_\infty(x) = \limsup_{k \to \infty} J_k(x)/(k+1) \le d$, and convergence to $0$ when
  $d \le 0$.
- `bellmanValue_le_clf_add_mul`, `bellmanValue_ne_top_of_clf_ne_top`, `ergodic_quotient_le`,
  `limsup_ergodic_le`, `tendsto_ergodic_zero_of_le_zero`: finiteness of $J_k(x)$ for
  $M(x) < \infty$ and $k$-normalized forms of the finite-horizon bound, ergodic upper limit, and
  convergence to $0$ when $d \le 0$.

## Formalization notes

- Section 2 (`CLF.tex`) is decomposed across
  four modules: `ERealConvexity.lean` (extended-real indicators, convexity, radial unboundedness,
  and minimizer existence), `SimplexCalculus.lean` (unit simplex geometry, Taylor-remainder bounds,
  and Euclidean pair calculus), `ControlSystem.lean` (`DisturbedControlSystem`
  and Assumptions 1–2), and `OptimalControl.lean` (HJB
  recursion, generalized CLFs, and ergodic performance bounds).
- In `arXiv:2512.11256v2` (`CLF.tex` Lemma 1), the ergodic performance
  index is defined as $d_\infty(x) = \limsup_{k \to \infty} \frac{J_k(x)}{k+1}$, the proof
  establishes $M(x) \ge J_k(x) - (k+1) \cdot d$ and $J_k(x)/(k+1) \le d + M(x)/(k+1)$, shows
  that the sequence $J_k(x)/(k+1)$ is bounded, and concludes $d_\infty(x) \le d$.
- `ErgodicCounterexample.lean` shows sharpness of the `limsup` formulation in `v2`: under all
  standing assumptions of Lemma 1 with $d > 0$, the ordinary limit of $J_k(x)/k$ (and hence of
  $J_k(x)/(k+1)$) need not exist.
-/

public section

namespace Papers.arxiv_2512_11256

open Filter Topology

/-! ### Reverse-Indexed HJB Recursion and Infinite-Horizon Bellman Equation -/

/-- Single-step min–max Bellman operator
$T(J)(x) = \inf_{u \in \mathbb{U}} \sup_{w \in \mathbb{W}}
  (L(x,u) + I_{\mathbb{X}}(x) + J(f(x,u) + w))$. -/
noncomputable def bellmanStep {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (J : (Fin n_x → ℝ) → EReal) (x : Fin n_x → ℝ) : EReal :=
  ⨅ u ∈ 𝕌, ⨆ w ∈ 𝕎, ((L x u : EReal) + indicatorEReal 𝕏 x + J (f x u + w))

/-- Definitional unfolding of `bellmanStep`. -/
theorem bellmanStep_def {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (J : (Fin n_x → ℝ) → EReal) (x : Fin n_x → ℝ) :
    bellmanStep f L 𝕏 𝕌 𝕎 J x =
      ⨅ u ∈ 𝕌, ⨆ w ∈ 𝕎, ((L x u : EReal) + indicatorEReal 𝕏 x + J (f x u + w)) := by
  unfold bellmanStep
  rfl

/-- Reverse-indexed dynamic programming sequence $(J_k)_{k \in \mathbb{N}}$:
$J_0(x) = I_{\mathbb{X}}(x)$ and $J_{k+1}(x) = T(J_k)(x)$. -/
@[expose] noncomputable def bellmanValue {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ)) :
    ℕ → (Fin n_x → ℝ) → EReal
  | 0 => indicatorEReal 𝕏
  | k + 1 => bellmanStep f L 𝕏 𝕌 𝕎 (bellmanValue f L 𝕏 𝕌 𝕎 k)

@[simp]
theorem bellmanValue_zero {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (x : Fin n_x → ℝ) :
    bellmanValue f L 𝕏 𝕌 𝕎 0 x = indicatorEReal 𝕏 x := rfl

@[simp]
theorem bellmanValue_succ {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (k : ℕ) (x : Fin n_x → ℝ) :
    bellmanValue f L 𝕏 𝕌 𝕎 (k + 1) x =
      bellmanStep f L 𝕏 𝕌 𝕎 (bellmanValue f L 𝕏 𝕌 𝕎 k) x := rfl

theorem bellmanStep_mono {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    {J₁ J₂ : (Fin n_x → ℝ) → EReal} (hJ : ∀ x, J₁ x ≤ J₂ x) (x : Fin n_x → ℝ) :
    bellmanStep f L 𝕏 𝕌 𝕎 J₁ x ≤ bellmanStep f L 𝕏 𝕌 𝕎 J₂ x :=
  iInf₂_mono fun u _ ↦ iSup₂_mono fun w _ ↦ add_le_add_right (hJ (f x u + w)) _

theorem bellmanStep_nonneg {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {J : (Fin n_x → ℝ) → EReal} (hJ : ∀ y, 0 ≤ J y) (x : Fin n_x → ℝ) :
    0 ≤ bellmanStep f L 𝕏 𝕌 𝕎 J x := by
  refine le_iInf₂ fun u hu ↦ ?_
  obtain ⟨w₀, hw₀⟩ := h𝕎
  refine le_iSup₂_of_le w₀ hw₀ ?_
  by_cases hx : x ∈ 𝕏
  · simpa [hx] using add_le_add (EReal.coe_nonneg.mpr (hL x hx u hu)) (hJ (f x u + w₀))
  · have hJ_bot : J (f x u + w₀) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by simp) (hJ _))
    simp [hx, EReal.top_add_of_ne_bot hJ_bot]

/-- Non-negativity of every iterate $J_k(x) \ge 0$. -/
theorem bellmanValue_nonneg {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    (k : ℕ) (x : Fin n_x → ℝ) :
    0 ≤ bellmanValue f L 𝕏 𝕌 𝕎 k x := by
  induction k generalizing x with
  | zero => exact indicatorEReal_nonneg 𝕏 x
  | succ k ih => exact bellmanStep_nonneg hL h𝕎 ih x

private theorem lowerSemicontinuous_biInf_of_isCompact {X U : Type*}
    [TopologicalSpace X] [TopologicalSpace U]
    {g : X × U → EReal} (hg : LowerSemicontinuous g) {K : Set U} (hK : IsCompact K) :
    LowerSemicontinuous (fun x ↦ ⨅ u ∈ K, g (x, u)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_preimage, Set.mem_Ioi] at hx
  rcases Set.eq_empty_or_nonempty K with rfl | _
  · simp only [Set.mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top] at hx ⊢
    exact Filter.Eventually.of_forall fun _ ↦ hx
  · obtain ⟨y', hy_lt, hy'_lt⟩ := exists_between hx
    have hopen : ∀ u : U, u ∈ K →
        ∃ V W : Set _, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ u ∈ W ∧
          ∀ x' ∈ V, ∀ u' ∈ W, y' < g (x', u') := by
      intro u hu
      obtain ⟨V, W, hVo, hWo, hxV, huW, hVW⟩ := isOpen_prod_iff.mp (hg.isOpen_preimage y')
        x u (lt_of_lt_of_le hy'_lt (iInf₂_le u hu))
      exact ⟨V, W, hVo, hWo, hxV, huW, fun x' hx' u' hu' ↦ hVW ⟨hx', hu'⟩⟩
    choose V W hVo hWo hxV huW hVW using hopen
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun u : K ↦ W u.1 u.2)
      (fun u ↦ hWo u.1 u.2) (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, huW u hu⟩)
    have hV_open : IsOpen (⋂ u ∈ t, V u.1 u.2) :=
      isOpen_biInter_finset fun (u : K) _ ↦ hVo u.1 u.2
    have hx_in_V : x ∈ ⋂ u ∈ t, V u.1 u.2 :=
      Set.mem_iInter₂.mpr fun (u : K) _ ↦ hxV u.1 u.2
    refine Filter.mem_of_superset (hV_open.mem_nhds hx_in_V)
      fun x' hx' ↦ lt_of_lt_of_le hy_lt (le_iInf₂ fun u hu ↦ ?_)
    obtain ⟨u_cov, hu_t, hu_W⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact le_of_lt (hVW u_cov.1 u_cov.2 x' (Set.mem_iInter₂.mp hx' u_cov hu_t) u hu_W)

private theorem lowerSemicontinuous_coe_real {α : Type*} [TopologicalSpace α]
    {h : α → ℝ} (hh : LowerSemicontinuous h) :
    LowerSemicontinuous (fun a ↦ (h a : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  induction y using EReal.rec with
  | bot => simp [Set.preimage]
  | top => simp [Set.preimage]
  | coe r => simpa [Set.preimage, EReal.coe_lt_coe_iff] using hh.isOpen_preimage r

/-- Lower semicontinuity of the single-step min–max Bellman operator `bellmanStep`
(`CLF.tex` line 196). -/
theorem bellmanStep_lowerSemicontinuous {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    (hf : Continuous (Function.uncurry f))
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_lsc : LowerSemicontinuous (Function.uncurry L))
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : IsClosed 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : IsCompact 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)}
    {J : (Fin n_x → ℝ) → EReal} (hJ_lsc : LowerSemicontinuous J) (hJ_nonneg : ∀ y, 0 ≤ J y) :
    LowerSemicontinuous (bellmanStep f L 𝕏 𝕌 𝕎 J) := by
  have hL_er :
      LowerSemicontinuous (fun p : (Fin n_x → ℝ) × (Fin n_u → ℝ) ↦ (L p.1 p.2 : EReal)) :=
    lowerSemicontinuous_coe_real hL_lsc
  have hLI_lsc :
      LowerSemicontinuous
        (fun p : (Fin n_x → ℝ) × (Fin n_u → ℝ) ↦ (L p.1 p.2 : EReal) + indicatorEReal 𝕏 p.1) :=
    hL_er.add' ((indicatorEReal_lowerSemicontinuous h𝕏).comp continuous_fst) fun _ ↦
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  let g : (Fin n_x → ℝ) × (Fin n_u → ℝ) → EReal :=
    fun p ↦ ⨆ w ∈ 𝕎, ((L p.1 p.2 : EReal) + indicatorEReal 𝕏 p.1 + J (f p.1 p.2 + w))
  have hg_lsc : LowerSemicontinuous g := by
    refine lowerSemicontinuous_biSup fun w _ ↦ ?_
    refine hLI_lsc.add' (hJ_lsc.comp (hf.add continuous_const)) fun p ↦ ?_
    have h1_nb : (L p.1 p.2 : EReal) + indicatorEReal 𝕏 p.1 ≠ ⊥ := by
      by_cases hx : p.1 ∈ 𝕏 <;> simp [hx]
    have h2_nb : J (f p.1 p.2 + w) ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by simp) (hJ_nonneg _))
    exact EReal.continuousAt_add (Or.inr h2_nb) (Or.inl h1_nb)
  have h_eq : bellmanStep f L 𝕏 𝕌 𝕎 J = fun x ↦ ⨅ u ∈ 𝕌, g (x, u) := by
    ext x
    exact bellmanStep_def f L 𝕏 𝕌 𝕎 J x
  rw [h_eq]
  exact lowerSemicontinuous_biInf_of_isCompact hg_lsc h𝕌

/-- Lower semicontinuity of every finite-horizon Bellman value function $J_k$
(`CLF.tex` line 196). -/
theorem bellmanValue_lowerSemicontinuous {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    (hf : Continuous (Function.uncurry f))
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_lsc : LowerSemicontinuous (Function.uncurry L))
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : IsClosed 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : IsCompact 𝕌)
    (hL_nonneg : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    (k : ℕ) :
    LowerSemicontinuous (bellmanValue f L 𝕏 𝕌 𝕎 k) := by
  induction k with
  | zero => exact indicatorEReal_lowerSemicontinuous h𝕏
  | succ k ih =>
    exact bellmanStep_lowerSemicontinuous hf hL_lsc h𝕏 h𝕌 ih
      (bellmanValue_nonneg hL_nonneg h𝕎 k)

theorem bellmanValue_ne_bot {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    (k : ℕ) (x : Fin n_x → ℝ) :
    bellmanValue f L 𝕏 𝕌 𝕎 k x ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (by simp) (bellmanValue_nonneg hL h𝕎 k x))

/-- Outside the state constraint set $\mathbb{X}$, $J_k(x) = \infty$. -/
theorem bellmanValue_of_notMem {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    (k : ℕ) {x : Fin n_x → ℝ} (hx : x ∉ 𝕏) :
    bellmanValue f L 𝕏 𝕌 𝕎 k x = ⊤ := by
  cases k with
  | zero => simp [hx]
  | succ k =>
    obtain ⟨w₀, hw₀⟩ := h𝕎
    refine eq_top_iff.mpr (le_iInf₂ fun u _ ↦ le_iSup₂_of_le w₀ hw₀ ?_)
    have hnb : bellmanValue f L 𝕏 𝕌 𝕎 k (f x u + w₀) ≠ ⊥ :=
      bellmanValue_ne_bot hL ⟨w₀, hw₀⟩ k (f x u + w₀)
    simp [hx, EReal.top_add_of_ne_bot hnb]

/-- Monotonicity $J_k(x) \le J_{k+1}(x)$ for non-negative stage costs $L \ge 0$. -/
theorem bellmanValue_mono {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    (x : Fin n_x → ℝ) :
    Monotone (fun k ↦ bellmanValue f L 𝕏 𝕌 𝕎 k x) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k generalizing x with
  | zero =>
    by_cases hx : x ∈ 𝕏
    · simpa [hx] using bellmanValue_nonneg hL h𝕎 1 x
    · rw [bellmanValue_zero, indicatorEReal_of_notMem hx, bellmanValue_of_notMem hL h𝕎 1 hx]
  | succ k ih =>
    exact bellmanStep_mono f L 𝕏 𝕌 𝕎 ih x

/-- Infinite-horizon Bellman equation:
$J_\infty(x, d) + d = \inf_{u \in \mathbb{U}} \sup_{w \in \mathbb{W}}
  (L(x, u) + I_{\mathbb{X}}(x) + J_\infty(f(x, u) + w, d))$. -/
def SatisfiesInfHorizonBellman {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (J_inf : (Fin n_x → ℝ) → EReal) (d : ℝ) : Prop :=
  ∀ x, J_inf x + (d : EReal) = bellmanStep f L 𝕏 𝕌 𝕎 J_inf x

/-- Any fixed point $T(J_\infty) = J_\infty + d$ satisfies `SatisfiesInfHorizonBellman`. -/
theorem satisfiesInfHorizonBellman_iff {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (J_inf : (Fin n_x → ℝ) → EReal) (d : ℝ) :
    SatisfiesInfHorizonBellman f L 𝕏 𝕌 𝕎 J_inf d ↔
      ∀ x, bellmanStep f L 𝕏 𝕌 𝕎 J_inf x - (d : EReal) = J_inf x := by
  constructor <;> intro h x
  · rw [← h x, sub_eq_add_neg, EReal.add_neg_coe_cancel_right]
  · rw [← h x, sub_eq_add_neg, EReal.neg_coe_add_cancel_right]

/-! ### Generalized Control Lyapunov Functions (Definition 1) -/

/-- Dissipation inequality for supply rate $(L - d)$:
$M(x) + d \ge \inf_{u \in \mathbb{U}} \sup_{w \in \mathbb{W}}
  (L(x, u) + I_{\mathbb{X}}(x) + M(f(x, u) + w))$. -/
def SatisfiesCLFDissipation {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (M : (Fin n_x → ℝ) → EReal) (d : ℝ) : Prop :=
  ∀ x, bellmanStep f L 𝕏 𝕌 𝕎 M x ≤ M x + (d : EReal)

/-- Definitional unfolding of `SatisfiesCLFDissipation`. -/
theorem satisfiesCLFDissipation_def {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (M : (Fin n_x → ℝ) → EReal) (d : ℝ) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d =
      (∀ x, bellmanStep f L 𝕏 𝕌 𝕎 M x ≤ M x + (d : EReal)) := by
  unfold SatisfiesCLFDissipation
  rfl

/-- Generalized Control Lyapunov Function: a non-negative, convex, radially
unbounded function $M : \mathbb{R}^{n_{\mathrm{x}}} \to \mathbb{R}_+ \cup \{\infty\}$
satisfying the dissipation inequality for drift parameter $d \in \mathbb{R}$. -/
structure IsGeneralizedCLF {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (M : (Fin n_x → ℝ) → EReal) (d : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ M x
  convex : IsConvexEReal M
  radiallyUnbounded : IsRadiallyUnboundedEReal M
  dissipation : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d

private theorem bellmanStep_add_coe {n_x n_u : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ))
    (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (𝕎 : Set (Fin n_x → ℝ))
    (M : (Fin n_x → ℝ) → EReal) (c : ℝ) (x : Fin n_x → ℝ) :
    bellmanStep f L 𝕏 𝕌 𝕎 (fun y ↦ M y + (c : EReal)) x =
      bellmanStep f L 𝕏 𝕌 𝕎 M x + (c : EReal) := by
  unfold bellmanStep
  have h1 : ∀ u,
      (⨆ w ∈ 𝕎, ((L x u : EReal) + indicatorEReal 𝕏 x + (M (f x u + w) + (c : EReal)))) =
        (⨆ w ∈ 𝕎, ((L x u : EReal) + indicatorEReal 𝕏 x + M (f x u + w))) + (c : EReal) :=
    fun u ↦ by simp_rw [← add_assoc, EReal.iSup_add_coe]
  simp_rw [h1, EReal.iInf_add_coe]

/-- Invariance of the CLF dissipation inequality under vertical shifts
$M \mapsto M + c$ ($c \in \mathbb{R}$). -/
theorem SatisfiesCLFDissipation.add_const {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    {M : (Fin n_x → ℝ) → EReal} {d : ℝ}
    (hM : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d) (c : ℝ) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (fun x ↦ M x + (c : EReal)) d := by
  intro x
  rw [bellmanStep_add_coe]
  calc
    bellmanStep f L 𝕏 𝕌 𝕎 M x + (c : EReal)
      ≤ (M x + (d : EReal)) + (c : EReal) := add_le_add_left (hM x) _
    _ = (M x + (c : EReal)) + (d : EReal) := by ac_rfl

/-- When the supply rate $L(x, u) - d$ is shifted into the stage cost,
Definition 1 reduces to the standard robust CLF condition (`d = 0`). -/
theorem SatisfiesCLFDissipation.classical_of_supply_nonneg {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    {M : (Fin n_x → ℝ) → EReal} {d : ℝ}
    (hM : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d) :
    SatisfiesCLFDissipation f (fun x u ↦ L x u - d) 𝕏 𝕌 𝕎 M 0 := by
  intro x
  have hstep :
      bellmanStep f (fun x u ↦ L x u - d) 𝕏 𝕌 𝕎 M x =
        bellmanStep f L 𝕏 𝕌 𝕎 (fun y ↦ M y + (-d : ℝ)) x := by
    unfold bellmanStep
    congr 1; ext u; congr 1; ext _; congr 1; ext w; congr 1; ext _
    dsimp only
    rw [sub_eq_add_neg, EReal.coe_add]
    ac_rfl
  rw [hstep, bellmanStep_add_coe, EReal.coe_zero, add_zero, ← EReal.add_le_add_iff_coe_right d]
  exact (EReal.neg_coe_add_cancel_right d _).symm ▸ hM x

/-! ### Ergodic Performance Bound (Lemma 1) -/

/-- Inductive finite-horizon bound:
$J_k(x) \le M(x) + k \cdot d$ for all $k \in \mathbb{N}$ and $x \in \mathbb{R}^{n_{\mathrm{x}}}$. -/
theorem bellmanValue_le_clf_add_mul {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    (k : ℕ) (x : Fin n_x → ℝ) :
    bellmanValue f L 𝕏 𝕌 𝕎 k x ≤ M x + (((k : ℝ) * d : ℝ) : EReal) := by
  induction k generalizing x with
  | zero =>
    simp only [bellmanValue_zero, Nat.cast_zero, zero_mul, EReal.coe_zero, add_zero]
    by_cases hx : x ∈ 𝕏
    · rw [indicatorEReal_of_mem hx]
      exact hM_nonneg x
    · rw [indicatorEReal_of_notMem hx]
      obtain ⟨w₀, hw₀⟩ := h𝕎
      have htop : (⊤ : EReal) ≤ M x + (d : EReal) := by
        calc
          (⊤ : EReal) = bellmanStep f L 𝕏 𝕌 𝕎 M x := by
            symm
            apply eq_top_iff.mpr
            refine le_iInf₂ fun u _ ↦ le_iSup₂_of_le w₀ hw₀ ?_
            have hnb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hM_nonneg (f x u + w₀)))
            rw [indicatorEReal_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
              EReal.top_add_of_ne_bot hnb]
          _ ≤ M x + (d : EReal) := hM_diss x
      have hMx_top : M x = ⊤ := by
        by_contra hne
        have hsum_ne : M x + (d : EReal) ≠ ⊤ := by
          rw [ne_eq, EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot d) (EReal.coe_ne_top d)]
          exact hne
        exact hsum_ne (eq_top_iff.mpr htop)
      rw [hMx_top]
  | succ k ih =>
    rw [bellmanValue_succ]
    refine (bellmanStep_mono f L 𝕏 𝕌 𝕎 ih x).trans ?_
    rw [bellmanStep_add_coe]
    refine (add_le_add_left (hM_diss x) _).trans_eq ?_
    have hcast : ((k + 1 : ℕ) : ℝ) * d = d + (k : ℝ) * d := by push_cast; ring
    rw [hcast, EReal.coe_add]
    ac_rfl

/-- Whenever $M(x) < \infty$, every finite-horizon Bellman value $J_k(x)$ is finite. -/
theorem bellmanValue_ne_top_of_clf_ne_top {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) (k : ℕ) :
    bellmanValue f L 𝕏 𝕌 𝕎 k x ≠ ⊤ := by
  have hle := bellmanValue_le_clf_add_mul h𝕎 hM_nonneg hM_diss k x
  have hsum_ne : M x + (((k : ℝ) * d : ℝ) : EReal) ≠ ⊤ := by
    rw [ne_eq, EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
    exact hMx
  exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum_ne))

/-- Finite-horizon average cost upper bound:
for $x \in \mathbb{X}$ with $M(x) < \infty$ and $k \ge 1$,
$J_k(x)/k \le d + M(x)/k$. -/
theorem ergodic_quotient_le {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ) ≤ d + (M x).toReal / (k : ℝ) := by
  have hle := bellmanValue_le_clf_add_mul h𝕎 hM_nonneg hM_diss k x
  have hJ_nb : bellmanValue f L 𝕏 𝕌 𝕎 k x ≠ ⊥ := bellmanValue_ne_bot (f := f) hL h𝕎 k x
  have hM_nb : M x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by simp) (hM_nonneg x))
  have hsum_nt : M x + (((k : ℝ) * d : ℝ) : EReal) ≠ ⊤ := by
    rw [ne_eq, EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
    exact hMx
  have hreal : (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal ≤ (M x).toReal + (k : ℝ) * d := by
    have htr := EReal.toReal_le_toReal hle hJ_nb hsum_nt
    rwa [EReal.toReal_add hMx hM_nb (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe] at htr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  rw [div_le_iff₀ hk_pos]
  exact hreal.trans_eq (by field_simp [ne_of_gt hk_pos]; ring)

/-- General ergodic performance bound:
$\limsup_{k \to \infty} J_k(x)/k \le d$ for every $x$ with $M(x) < \infty$. -/
theorem limsup_ergodic_le {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop ≤ d := by
  have hub_tendsto :
      Tendsto (fun k : ℕ ↦ d + (M x).toReal / (k : ℝ)) atTop (nhds d) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ ↦ (M x).toReal / (k : ℝ)) atTop (nhds 0))
  have h_ev_le :
      ∀ᶠ k : ℕ in atTop,
        (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ) ≤ d + (M x).toReal / (k : ℝ) :=
    (eventually_ge_atTop 1).mono fun k hk ↦ ergodic_quotient_le hL h𝕎 hM_nonneg hM_diss hMx hk
  have h_bdd_below :
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨k, _, hka⟩ := ((eventually_ge_atTop 1).and ha).exists
    exact (div_nonneg (EReal.toReal_nonneg (bellmanValue_nonneg hL h𝕎 k x))
      (Nat.cast_nonneg k)).trans hka
  exact (limsup_le_limsup h_ev_le h_bdd_below hub_tendsto.isBoundedUnder_le).trans_eq
    hub_tendsto.limsup_eq

/-- For $d \le 0$ and $M(x) < \infty$, the ergodic limit
$d_\infty(x) = \lim_{k \to \infty} J_k(x)/k$ exists, equals `0`, and satisfies
$d_\infty(x) \le d$. -/
theorem tendsto_ergodic_zero_of_le_zero {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hd : d ≤ 0) (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop (nhds 0) ∧
      (0 : ℝ) ≤ d := by
  have hub_tendsto :
      Tendsto (fun k : ℕ ↦ d + (M x).toReal / (k : ℝ)) atTop (nhds d) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ ↦ (M x).toReal / (k : ℝ)) atTop (nhds 0))
  have hnonneg : ∀ᶠ k : ℕ in atTop,
      0 ≤ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ) :=
    (eventually_ge_atTop 1).mono fun k _ ↦
      div_nonneg (EReal.toReal_nonneg (bellmanValue_nonneg hL h𝕎 k x)) (Nat.cast_nonneg k)
  have hev_le : ∀ᶠ k : ℕ in atTop,
      (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ) ≤ d + (M x).toReal / (k : ℝ) :=
    (eventually_ge_atTop 1).mono fun k hk ↦ ergodic_quotient_le hL h𝕎 hM_nonneg hM_diss hMx hk
  have h0_le_d : 0 ≤ d :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hub_tendsto
      (hnonneg.mp (hev_le.mono fun k h1 h2 ↦ h2.trans h1))
  have hd_eq : d = 0 := le_antisymm hd h0_le_d
  rw [hd_eq] at hub_tendsto hev_le
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto hnonneg hev_le,
    h0_le_d⟩

/-- Inductive finite-horizon bound (`v2` Eq. (6)):
$J_k(x) \le M(x) + (k + 1) \cdot d$ for all $k \in \mathbb{N}$ and
$x \in \mathbb{R}^{n_{\mathrm{x}}}$. -/
theorem bellmanValue_le_clf_add_succ_mul {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    (k : ℕ) (x : Fin n_x → ℝ) :
    bellmanValue f L 𝕏 𝕌 𝕎 k x ≤ M x + (((((k + 1 : ℕ) : ℝ) * d) : ℝ) : EReal) := by
  induction k generalizing x with
  | zero =>
    have hstep_le : bellmanStep f L 𝕏 𝕌 𝕎 M x ≤ M x + (d : EReal) := hM_diss x
    have hcast : (((((0 + 1 : ℕ) : ℝ) * d) : ℝ) : EReal) = (d : EReal) := by simp
    rw [hcast, bellmanValue_zero]
    by_cases hx : x ∈ 𝕏
    · rw [indicatorEReal_of_mem hx]
      exact (bellmanStep_nonneg hL h𝕎 hM_nonneg x).trans hstep_le
    · rw [indicatorEReal_of_notMem hx]
      obtain ⟨w₀, hw₀⟩ := h𝕎
      have htop_le : (⊤ : EReal) ≤ bellmanStep f L 𝕏 𝕌 𝕎 M x := by
        refine le_iInf₂ fun u _ ↦ le_iSup₂_of_le w₀ hw₀ ?_
        have hnb := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hM_nonneg (f x u + w₀)))
        rw [indicatorEReal_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot hnb]
      exact htop_le.trans hstep_le
  | succ k ih =>
    rw [bellmanValue_succ]
    refine (bellmanStep_mono f L 𝕏 𝕌 𝕎 ih x).trans ?_
    rw [bellmanStep_add_coe]
    refine (add_le_add_left (hM_diss x) _).trans_eq ?_
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) * d = d + ((k + 1 : ℕ) : ℝ) * d := by push_cast; ring
    rw [hcast, EReal.coe_add]
    ac_rfl

/-- Finite-horizon $(k+1)$-normalized average cost upper bound (`v2` Eq. (7)):
for $x$ with $M(x) < \infty$ and all $k \in \mathbb{N}$,
$J_k(x)/(k+1) \le d + M(x)/(k+1)$. -/
theorem ergodic_quotient_succ_le {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) (k : ℕ) :
    (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ≤
      d + (M x).toReal / ((k : ℝ) + 1) := by
  have hle := bellmanValue_le_clf_add_succ_mul hL h𝕎 hM_nonneg hM_diss k x
  have hJ_nb : bellmanValue f L 𝕏 𝕌 𝕎 k x ≠ ⊥ := bellmanValue_ne_bot (f := f) hL h𝕎 k x
  have hM_nb : M x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (by simp) (hM_nonneg x))
  have hsum_nt : M x + (((((k + 1 : ℕ) : ℝ) * d) : ℝ) : EReal) ≠ ⊤ := by
    rw [ne_eq, EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
    exact hMx
  have hreal : (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal ≤ (M x).toReal + ((k : ℝ) + 1) * d := by
    have htr := EReal.toReal_le_toReal hle hJ_nb hsum_nt
    rw [EReal.toReal_add hMx hM_nb (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe] at htr
    simpa [Nat.cast_add, Nat.cast_one] using htr
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hk_pos]
  exact hreal.trans_eq (by field_simp [ne_of_gt hk_pos]; ring)

/-- Boundedness of the $(k+1)$-normalized ergodic sequence $k \mapsto J_k(x)/(k+1)$
for $M(x) < \infty$ (`v2` Lemma 1). -/
theorem ergodic_quotient_succ_bounded {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) :
    (∀ k : ℕ, 0 ≤ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ∧
        (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ≤ d + (M x).toReal) ∧
      BddBelow
        (Set.range fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1)) ∧
      BddAbove
        (Set.range fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1)) := by
  have h_bounds : ∀ k : ℕ,
      0 ≤ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ∧
        (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ≤ d + (M x).toReal := by
    intro k
    refine ⟨div_nonneg (EReal.toReal_nonneg (bellmanValue_nonneg hL h𝕎 k x)) (by positivity), ?_⟩
    have hq := ergodic_quotient_succ_le hL h𝕎 hM_nonneg hM_diss hMx k
    have hM_div : (M x).toReal / ((k : ℝ) + 1) ≤ (M x).toReal :=
      div_le_self (EReal.toReal_nonneg (hM_nonneg x)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hq.trans (add_le_add_right hM_div d)
  refine ⟨h_bounds, ⟨0, ?_⟩, ⟨d + (M x).toReal, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    exact (h_bounds k).1
  · rintro _ ⟨k, rfl⟩
    exact (h_bounds k).2

/-- General $(k+1)$-normalized ergodic performance bound (`v2` Lemma 1):
$d_\infty(x) = \limsup_{k \to \infty} J_k(x)/(k+1) \le d$ for every $x$
with $M(x) < \infty$. -/
theorem limsup_ergodic_succ_le {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1)) atTop ≤
      d := by
  have h_succ_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hub_tendsto :
      Tendsto (fun k : ℕ ↦ d + (M x).toReal / ((k : ℝ) + 1)) atTop (nhds d) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop h_succ_atTop :
        Tendsto (fun k : ℕ ↦ (M x).toReal / ((k : ℝ) + 1)) atTop (nhds 0))
  have h_ev_le :
      ∀ᶠ k : ℕ in atTop,
        (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ≤
          d + (M x).toReal / ((k : ℝ) + 1) :=
    Eventually.of_forall fun k ↦ ergodic_quotient_succ_le hL h𝕎 hM_nonneg hM_diss hMx k
  have h_bdd_below :
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1)) := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨k, _, hka⟩ := ((eventually_ge_atTop 0).and ha).exists
    exact (div_nonneg (EReal.toReal_nonneg (bellmanValue_nonneg hL h𝕎 k x))
      (by positivity)).trans hka
  exact (limsup_le_limsup h_ev_le h_bdd_below hub_tendsto.isBoundedUnder_le).trans_eq
    hub_tendsto.limsup_eq

/-- For $d \le 0$ and $M(x) < \infty$, the $(k+1)$-normalized ergodic sequence converges to `0`
and satisfies $0 \le d$ (`v2` Lemma 1). -/
theorem tendsto_ergodic_succ_zero_of_le_zero {n_x n_u : ℕ}
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    {M : (Fin n_x → ℝ) → EReal} (hM_nonneg : ∀ x, 0 ≤ M x)
    {d : ℝ} (hd : d ≤ 0) (hM_diss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M d)
    {x : Fin n_x → ℝ} (hMx : M x ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1)) atTop (nhds 0) ∧
      (0 : ℝ) ≤ d := by
  have h_succ_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hub_tendsto :
      Tendsto (fun k : ℕ ↦ d + (M x).toReal / ((k : ℝ) + 1)) atTop (nhds d) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop h_succ_atTop :
        Tendsto (fun k : ℕ ↦ (M x).toReal / ((k : ℝ) + 1)) atTop (nhds 0))
  have hnonneg : ∀ᶠ k : ℕ in atTop,
      0 ≤ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) :=
    Eventually.of_forall fun k ↦
      div_nonneg (EReal.toReal_nonneg (bellmanValue_nonneg hL h𝕎 k x)) (by positivity)
  have hev_le : ∀ᶠ k : ℕ in atTop,
      (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1) ≤
        d + (M x).toReal / ((k : ℝ) + 1) :=
    Eventually.of_forall fun k ↦ ergodic_quotient_succ_le hL h𝕎 hM_nonneg hM_diss hMx k
  have h0_le_d : 0 ≤ d :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hub_tendsto
      (hnonneg.mp (hev_le.mono fun k h1 h2 ↦ h2.trans h1))
  have hd_eq : d = 0 := le_antisymm hd h0_le_d
  rw [hd_eq] at hub_tendsto hev_le
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto hnonneg hev_le,
    h0_le_d⟩

end Papers.arxiv_2512_11256
