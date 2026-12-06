module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.DuhamelTrees
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duhamel Mild Solutions, Weighted $\ell^1$ Bounds, and Conjugation Symmetry

This module defines the Fourier-space convolution nonlinearity, mild Duhamel solution predicate,
dispersive conjugation symmetry, and submultiplicative weighted $\ell^1(\mathbb{Z}^d)$ hypotheses
for `arXiv:2511.07838` (Section 2, `\eqref{dis}` and `\eqref{genscheme}`), and establishes the
order-by-order planar tree decomposition, conjugation symmetry, and quantitative weighted $\ell^1$
summability and order bounds needed for Proposition `tree_series`.

## Main declarations

- `multiConv`, `convProd`, `DispersiveSymmetry`, `IsDuhamelSolution`, `WeightedL1Bound`:
  Fourier-space convolution product, symmetry predicate, mild Duhamel solution predicate, and
  submultiplicative weighted $\ell^1(\mathbb{Z}^d)$ hypotheses.
- `planarTermOrd`, `treeSeries_eq_sum_planarTermOrd`, `planarTermOrd_zero`: decomposition of
  `treeSeries` by planar shape order and order-0 evaluation.
- `treeOsc_decorate_node`, `treeOsc_decorate_flip`, `PlanarShape.leafProd_flip`,
  `planarTerm_flip`, `planarTermOrd_flip`: recursive Duhamel integral representation and
  conjugation symmetry under parity reversal `a ↦ a.flip`.
- `weight_sum_le_prod`, `weight_rootFreq_le_prod_leaves`, `treeDAlpha_decorate_le`,
  `weight_pow_mul_treeDAlpha_decorate_le`, `leafProd_norm_eq`, `summable_pi_prod_of_nonneg`,
  `planarTerm_weighted_bound`, `planarTerm_mode_summable`, `planarTermOrd_weighted_bound`:
  weighted leaf-product bounds and $\ell^1(\mathbb{Z}^d)$ summability estimates.

## Source correspondence

- Dispersive PDE mild formulation `\eqref{dis}` and B-series `\eqref{genscheme}`
  (`arXiv:2511.07838`, Section 2): `convProd`, `DispersiveSymmetry`, `IsDuhamelSolution`,
  `WeightedL1Bound`, `planarTermOrd`, `treeSeries_eq_sum_planarTermOrd`.
- Analytic estimates and parity-conjugation symmetry supporting Proposition `tree_series`
  (`arXiv:2511.07838`, Section 2): `treeOsc_decorate_node`, `treeOsc_decorate_flip`,
  `planarTerm_flip`, `planarTermOrd_flip`, `planarTermOrd_weighted_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Finite-product Fourier convolution and Duhamel mild solutions -/

/-- Convolution product over a finite index type `Fin n` summing $\prod_i v(f\,i)$ over tuples
`f : Fin n → Fin d → ℤ` whose frequency sum equals `k`. -/
noncomputable def multiConv {d n : ℕ} (v : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∑' f : Fin n → (Fin d → ℤ), if (∑ i, f i) = k then ∏ i, v (f i) else 0

theorem multiConv_def {d n : ℕ} (v : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    multiConv (n := n) v k =
      ∑' f : Fin n → (Fin d → ℤ), if (∑ i, f i) = k then ∏ i, v (f i) else 0 := by rfl

/-- Fourier convolution of the monomial nonlinearity $v^{n_+} \bar{v}^{n_-}$ at mode `k`:
$$\sum_{\sum_i f_i - \sum_j g_j = k} \prod_i v(f_i) \prod_j \overline{v(g_j)}.$$ -/
noncomputable def convProd {d : ℕ} (nPos nNeg : ℕ) (v : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∑' p : (Fin nPos → (Fin d → ℤ)) × (Fin nNeg → (Fin d → ℤ)),
    if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
      (∏ i, v (p.1 i)) * (∏ j, star (v (p.2 j)))
    else 0

theorem convProd_def {d : ℕ} (nPos nNeg : ℕ) (v : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    convProd nPos nNeg v k =
      ∑' p : (Fin nPos → (Fin d → ℤ)) × (Fin nNeg → (Fin d → ℤ)),
        if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
          (∏ i, v (p.1 i)) * (∏ j, star (v (p.2 j)))
        else 0 := by rfl

/-- Symmetry predicate on edge phases `ω` and Fourier multipliers `μ` ensuring compatibility
with complex conjugation under parity reversal `a ↦ a.flip`. -/
structure DispersiveSymmetry {d : ℕ} (ω : EdgeLabel → (Fin d → ℤ) → ℝ)
    (μ : EdgeParity → (Fin d → ℤ) → ℂ) : Prop where
  /-- Linear-flow phase satisfies $\omega(\mathfrak{t}_1, 1)(k) = -\omega(\mathfrak{t}_1, 0)(k)$. -/
  phase_t1_conj : ∀ k, ω (.t1, .conj) k = -ω (.t1, .pos) k
  /-- Duhamel phase satisfies $\omega(\mathfrak{t}_2, 1)(k) = -\omega(\mathfrak{t}_2, 0)(k)$. -/
  phase_t2_conj : ∀ k, ω (.t2, .conj) k = -ω (.t2, .pos) k
  /-- Conjugation symmetry of the operator symbol: $\mu(1, k) = -\overline{\mu(0, k)}$. -/
  mult_conj : ∀ k, μ .conj k = -star (μ .pos k)

/-- Mild Duhamel solution predicate in Fourier space for the dispersive equation `\eqref{dis}`
on `Set.uIcc 0 T` with monomial nonlinearity $v^{n_+} \bar{v}^{n_-}$. -/
structure IsDuhamelSolution {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (u₀ : (Fin d → ℤ) → ℂ) (u : ℝ → (Fin d → ℤ) → ℂ) (T : ℝ) : Prop where
  /-- Each Fourier mode $t \mapsto u_k(t)$ is continuous on $[0, T]$ (or $[T, 0]$). -/
  continuousOn_mode : ∀ k, ContinuousOn (fun t ↦ u t k) (Set.uIcc 0 T)
  /-- Mild Duhamel integral identity for every $t \in [0, T]$ and mode $k \in \mathbb{Z}^d$. -/
  duhamel_eq : ∀ t ∈ Set.uIcc 0 T, ∀ k : Fin d → ℤ,
    u t k =
      Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ)) * u₀ k -
        Complex.I * μ .pos k *
          Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ)) *
          ∫ s in (0 : ℝ)..t,
            Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
              convProd nPos nNeg (u s) k

/-- Submultiplicative Fourier weight hypothesis controlling the multiplier `μ` and the solution
`u` in weighted $\ell^1(\mathbb{Z}^d)$ up to derivative weight exponent `r + 1`. -/
structure WeightedL1Bound {d : ℕ} (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (u : ℝ → (Fin d → ℤ) → ℂ) (T : ℝ) (r : ℕ)
    (W : (Fin d → ℤ) → ℝ) (CW Cμ M : ℝ) : Prop where
  /-- Weight is bounded below by `1` on all frequencies. -/
  weight_ge_one : ∀ k, 1 ≤ W k
  /-- Symmetry of the weight under negation `k ↦ -k`. -/
  weight_neg : ∀ k, W (-k) = W k
  /-- Submultiplicativity constant `CW ≥ 1`. -/
  cw_ge_one : 1 ≤ CW
  /-- Weight bound at zero frequency `W 0 ≤ CW` (used for the empty sum `nPos = nNeg = 0`). -/
  weight_zero_le : W 0 ≤ CW
  /-- Submultiplicative weight bound $W(k_1 + k_2) \le C_W W(k_1) W(k_2)$. -/
  weight_add_le : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂
  /-- Nonnegativity of multiplier growth constant `Cμ`. -/
  cμ_nonneg : 0 ≤ Cμ
  /-- Growth bound $\|\mu(a, k)\| \le C_\mu W(k)$. -/
  mult_le : ∀ a k, ‖μ a k‖ ≤ Cμ * W k
  /-- Nonnegativity of the $\ell^1$ bound `M`. -/
  m_nonneg : 0 ≤ M
  /-- Summability of weighted $\ell^1$ modes at exponent `r + 1` along `[0, T]`. -/
  summable_weight : ∀ s ∈ Set.uIcc 0 T, Summable fun k ↦ W k ^ (r + 1) * ‖u s k‖
  /-- Uniform weighted $\ell^1$ norm bound $\sum_k W(k)^{r+1} \|u_k(s)\| \le M$. -/
  tsum_weight_le : ∀ s ∈ Set.uIcc 0 T, (∑' k, W k ^ (r + 1) * ‖u s k‖) ≤ M

/-! ### 2. Planar Duhamel tree recurrence, conjugation symmetry, and weighted $\ell^1$ bounds -/

/-- Sum over all planar Duhamel trees of exact order `m` and parity `a` at mode `k` and time `t`. -/
noncomputable def planarTermOrd {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (m : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ π ∈ planarShapesOfOrd nPos nNeg m, planarTerm nPos nNeg ω μ a π k t u₀

theorem planarTermOrd_def {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (m : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    planarTermOrd nPos nNeg ω μ a m k t u₀ =
      ∑ π ∈ planarShapesOfOrd nPos nNeg m, planarTerm nPos nNeg ω μ a π k t u₀ := by rfl

theorem treeSeries_eq_sum_planarTermOrd {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    treeSeries nPos nNeg ω μ r k t u₀ =
      ∑ m ∈ Finset.range (r + 1), planarTermOrd nPos nNeg ω μ .pos m k t u₀ :=
  treeSeries_eq_sum_planarTerm nPos nNeg ω μ r k t u₀

/-- Order-0 enumeration consists solely of the single-leaf planar shape. -/
theorem planarShapesOfOrd_zero (nPos nNeg : ℕ) :
    planarShapesOfOrd nPos nNeg 0 = {.single} := by
  ext π
  simp only [mem_planarShapesOfOrd, Finset.mem_singleton]
  cases π with
  | single => simp
  | node _ _ => simp

/-- Splitting a product over leaves of a compound planar shape into positive and negative
child subtrees. -/
theorem PlanarShape.prod_leaf_node {nPos nNeg : ℕ} {M : Type*} [CommMonoid M]
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (f : (PlanarShape.node posCh negCh).Leaf → M) :
    (∏ ℓ : (PlanarShape.node posCh negCh).Leaf, f ℓ) =
      (∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, f (Sum.inl ⟨i, ℓ⟩)) *
        (∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, f (Sum.inr ⟨j, ℓ⟩)) := by
  let e : (PlanarShape.node posCh negCh).Leaf ≃
      (Σ i : Fin nPos, (posCh i).Leaf) ⊕ (Σ j : Fin nNeg, (negCh j).Leaf) :=
    ⟨fun x ↦ x, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : (Σ i : Fin nPos, (posCh i).Leaf) ⊕ (Σ j : Fin nNeg, (negCh j).Leaf) → M :=
    Sum.elim (fun p ↦ f (Sum.inl p)) (fun q ↦ f (Sum.inr q))
  have h1 : (∏ ℓ : (PlanarShape.node posCh negCh).Leaf, f ℓ) = ∏ ℓ, g ℓ :=
    Fintype.prod_equiv e f g fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  rw [h1, Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
  rfl

/-- Exact pointwise formula for `treeOsc` on a decorated planar shape `π.decorate a κ`. -/
theorem treeOsc_decorate_node {d nPos nNeg : ℕ}
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (posCh : Fin nPos → PlanarShape nPos nNeg)
    (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (κ : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) (t : ℝ) :
    let k := (PlanarShape.node posCh negCh).rootFreq κ
    treeOsc (liftPhase ω) (liftMult μ) ((PlanarShape.node posCh negCh).decorate a κ) t =
      -Complex.I * μ a k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, a) k : ℂ)) *
        ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
            ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
              (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s)) := by
  intro k
  rw [PlanarShape.decorate_node, treeOsc_plantT1, forestOsc_singleton, treeOsc_plantT2]
  simp only [liftPhase_apply, liftMult_apply, symToFreq_freqToSym]
  have hint :
      (∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
          forestOsc (liftPhase ω) (liftMult μ)
            ((Finset.univ.val.map fun i ↦ (posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) +
              (Finset.univ.val.map fun j ↦
                (negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))) s) =
      ∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
          ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
              ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
            (∏ j, treeOsc (liftPhase ω) (liftMult μ)
              ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [forestOsc_add, forestOsc_def, forestOsc_def, forestOscExp_def, forestOscExp_def,
      map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map,
      Multiset.map_map, Multiset.map_map, Finset.prod_eq_multiset_prod,
      Finset.prod_eq_multiset_prod]
    simp only [Function.comp_def, treeOsc_def]
  rw [hint]
  ring

/-- Conjugation symmetry of `treeOsc` on `π.decorate a κ` under parity reversal `a ↦ a.flip`. -/
theorem treeOsc_decorate_flip {d nPos nNeg : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    (hsym : DispersiveSymmetry ω μ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (κ : π.Leaf → Fin d → ℤ) (t : ℝ) :
    treeOsc (liftPhase ω) (liftMult μ) (π.decorate a.flip κ) t =
      star (treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t) := by
  have hω1 : ∀ b k, ω (.t1, b.flip) k = -ω (.t1, b) k := fun b k ↦ by
    cases b <;> simp [hsym.phase_t1_conj k]
  have hω2 : ∀ b k, ω (.t2, b.flip) k = -ω (.t2, b) k := fun b k ↦ by
    cases b <;> simp [hsym.phase_t2_conj k]
  have hμ : ∀ b k, μ b.flip k = -star (μ b k) := fun b k ↦ by
    cases b <;> simp [hsym.mult_conj k]
  have hexp_star : ∀ (s r : ℝ),
      Complex.exp (Complex.I * (s : ℂ) * ((-r : ℝ) : ℂ)) =
        star (Complex.exp (Complex.I * (s : ℂ) * (r : ℂ))) := fun s r ↦ by
    change _ = (starRingEnd ℂ) (Complex.exp _)
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  induction π generalizing a t with
  | single =>
    rw [PlanarShape.decorate_single, PlanarShape.decorate_single, leaf_def, leaf_def,
      ← plantT1_def, ← plantT1_def, treeOsc_plantT1, treeOsc_plantT1]
    simp only [forestOsc_zero, mul_one, liftPhase_apply, symToFreq_freqToSym, hω1]
    exact hexp_star t _
  | node posCh negCh ihpos ihneg =>
    rw [treeOsc_decorate_node, treeOsc_decorate_node]
    have hint :
        (∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) *
              (ω (.t2, a.flip) ((PlanarShape.node posCh negCh).rootFreq κ) : ℂ)) *
            ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                ((posCh i).decorate a.flip fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
              (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                ((negCh j).decorate a.flip.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s))) =
        star (∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) *
              (ω (.t2, a) ((PlanarShape.node posCh negCh).rootFreq κ) : ℂ)) *
            ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
              (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s))) := by
      have hcongr :
          (fun s : ℝ ↦
            Complex.exp (Complex.I * (s : ℂ) *
                (ω (.t2, a.flip) ((PlanarShape.node posCh negCh).rootFreq κ) : ℂ)) *
              ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                  ((posCh i).decorate a.flip fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
                (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                  ((negCh j).decorate a.flip.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s))) =
          (fun s : ℝ ↦
            star (Complex.exp (Complex.I * (s : ℂ) *
                (ω (.t2, a) ((PlanarShape.node posCh negCh).rootFreq κ) : ℂ)) *
              ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                  ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
                (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                  ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s)))) := by
        ext s
        rw [hω2, hexp_star, star_mul, mul_comm (star _), star_mul, mul_comm (star (∏ j, _)),
          star_prod, star_prod]
        congr 1; congr 1
        · exact Finset.prod_congr rfl fun i _ ↦ ihpos i a _ s
        · exact Finset.prod_congr rfl fun j _ ↦ by
            rw [EdgeParity.flip_flip, ← star_star (treeOsc _ _ ((negCh j).decorate a _) s),
              ihneg j a _ s]
      rw [hcongr]
      change ∫ x in (0 : ℝ)..t, (starRingEnd ℂ) _ = (starRingEnd ℂ) (∫ x in (0 : ℝ)..t, _)
      exact intervalIntegral.intervalIntegral_conj
    rw [hint, hω1, hμ, hexp_star]
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I]
    ring

/-- Conjugation symmetry of `PlanarShape.leafProd` under parity reversal `a ↦ a.flip`. -/
theorem PlanarShape.leafProd_flip {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ) :
    π.leafProd a.flip κ v = star (π.leafProd a κ v) := by
  induction π generalizing a with
  | single => cases a <;> simp [PlanarShape.leafProd_single_pos, PlanarShape.leafProd_single_conj]
  | node posCh negCh ihpos ihneg =>
    simp only [PlanarShape.leafProd_node, star_mul, star_prod]
    rw [mul_comm (∏ j, star _)]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ ihpos i a _
    · exact Finset.prod_congr rfl fun j _ ↦ by
        rw [EdgeParity.flip_flip, ← star_star ((negCh j).leafProd a _ v), ihneg j a _]

/-- Submultiplicativity bound for finite sums of Fourier wavevectors. -/
theorem weight_sum_le_prod {d : ℕ}
    {W : (Fin d → ℤ) → ℝ} {CW : ℝ} (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k)
    (hW0 : W 0 ≤ CW) (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    {α : Type*} [Fintype α] (f : α → Fin d → ℤ) :
    W (∑ x, f x) ≤ CW ^ (Fintype.card α + 1) * ∏ x, W (f x) := by
  classical
  have hgen : ∀ s : Finset α, W (∑ x ∈ s, f x) ≤ CW ^ (s.card + 1) * ∏ x ∈ s, W (f x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.card_empty, zero_add, pow_one, Finset.prod_empty, mul_one]
      exact hW0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Finset.prod_insert ha, pow_succ]
      calc
        W (f a + ∑ x ∈ s, f x)
          ≤ CW * W (f a) * W (∑ x ∈ s, f x) := hWadd (f a) (∑ x ∈ s, f x)
        _ ≤ CW * W (f a) * (CW ^ (s.card + 1) * ∏ x ∈ s, W (f x)) :=
            mul_le_mul_of_nonneg_left ih
              (mul_nonneg (le_trans zero_le_one hCW) (le_trans zero_le_one (hW1 _)))
        _ = (CW ^ (s.card + 1) * CW) * (W (f a) * ∏ x ∈ s, W (f x)) := by ring
  simpa using hgen Finset.univ

/-- Pointwise bound on `W (π.rootFreq κ)` by the product of leaf weights. -/
theorem weight_rootFreq_le_prod_leaves {d nPos nNeg : ℕ}
    {W : (Fin d → ℤ) → ℝ} {CW : ℝ} (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k)
    (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    W (π.rootFreq κ) ≤
      CW ^ ((nPos + nNeg + 3) * π.ord) * ∏ ℓ : π.Leaf, W (κ ℓ) := by
  have hCW0 : 0 ≤ CW := le_trans zero_le_one hCW
  induction π with
  | single =>
    simp only [PlanarShape.rootFreq_single, PlanarShape.ord_single, mul_zero, pow_zero, one_mul]
    have h1 : (∏ ℓ : PlanarShape.single.Leaf, W (κ ℓ)) = W (κ PUnit.unit) :=
      Fintype.prod_unique (ι := PUnit) (fun ℓ ↦ W (κ ℓ))
    rw [h1]
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.rootFreq_node, sub_eq_add_neg]
    let s1 : Fin d → ℤ := ∑ i, (posCh i).rootFreq fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)
    let s2 : Fin d → ℤ := ∑ j, (negCh j).rootFreq fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)
    have hs1 : W s1 ≤
        CW ^ (nPos + 1) * ∏ i : Fin nPos, W ((posCh i).rootFreq fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) := by
      simpa [s1] using weight_sum_le_prod hCW hW1 hW0 hWadd
        (fun i : Fin nPos ↦ (posCh i).rootFreq fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩))
    have hs2 : W s2 ≤
        CW ^ (nNeg + 1) * ∏ j : Fin nNeg, W ((negCh j).rootFreq fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) := by
      simpa [s2] using weight_sum_le_prod hCW hW1 hW0 hWadd
        (fun j : Fin nNeg ↦ (negCh j).rootFreq fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))
    have hi1 : (∏ i : Fin nPos, W ((posCh i).rootFreq fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩))) ≤
        ∏ i : Fin nPos, (CW ^ ((nPos + nNeg + 3) * (posCh i).ord) *
          ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ le_trans zero_le_one (hW1 _)) fun i _ ↦ ihpos i _
    have hi2 : (∏ j : Fin nNeg, W ((negCh j).rootFreq fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))) ≤
        ∏ j : Fin nNeg, (CW ^ ((nPos + nNeg + 3) * (negCh j).ord) *
          ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩))) :=
      Finset.prod_le_prod₀ (fun j _ ↦ le_trans zero_le_one (hW1 _)) fun j _ ↦ ihneg j _
    have hp1 : (∏ i : Fin nPos, CW ^ ((nPos + nNeg + 3) * (posCh i).ord)) =
        CW ^ ((nPos + nNeg + 3) * ∑ i, (posCh i).ord) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    have hp2 : (∏ j : Fin nNeg, CW ^ ((nPos + nNeg + 3) * (negCh j).ord)) =
        CW ^ ((nPos + nNeg + 3) * ∑ j, (negCh j).ord) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    have hW_add_neg : W (s1 + -s2) ≤ CW * W s1 * W s2 := by
      rw [← hWneg s2]
      exact hWadd s1 (-s2)
    have hord : 1 + (nPos + 1) + (nNeg + 1) +
        ((nPos + nNeg + 3) * ∑ i, (posCh i).ord + (nPos + nNeg + 3) * ∑ j, (negCh j).ord) =
        (nPos + nNeg + 3) * (PlanarShape.node posCh negCh).ord := by
      simp only [PlanarShape.ord_node]; ring
    rw [Finset.prod_mul_distrib, hp1] at hi1
    rw [Finset.prod_mul_distrib, hp2] at hi2
    have hm1 : W s1 ≤ CW ^ (nPos + 1) * (CW ^ ((nPos + nNeg + 3) * ∑ i, (posCh i).ord) *
        ∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩))) :=
      hs1.trans (mul_le_mul_of_nonneg_left hi1 (pow_nonneg hCW0 _))
    have hm2 : W s2 ≤ CW ^ (nNeg + 1) * (CW ^ ((nPos + nNeg + 3) * ∑ j, (negCh j).ord) *
        ∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩))) :=
      hs2.trans (mul_le_mul_of_nonneg_left hi2 (pow_nonneg hCW0 _))
    calc
      W (s1 + -s2) ≤ CW * W s1 * W s2 := hW_add_neg
      _ ≤ CW * (CW ^ (nPos + 1) * (CW ^ ((nPos + nNeg + 3) * ∑ i, (posCh i).ord) *
            ∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩)))) *
          (CW ^ (nNeg + 1) * (CW ^ ((nPos + nNeg + 3) * ∑ j, (negCh j).ord) *
            ∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hm1 hCW0) hm2
            (le_trans zero_le_one (hW1 _)) ?_
          exact mul_nonneg hCW0 (mul_nonneg (pow_nonneg hCW0 _) (mul_nonneg (pow_nonneg hCW0 _)
            (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun ℓ _ ↦
              le_trans zero_le_one (hW1 _))))
      _ = CW ^ (1 + (nPos + 1) + (nNeg + 1) +
            ((nPos + nNeg + 3) * ∑ i, (posCh i).ord + (nPos + nNeg + 3) * ∑ j, (negCh j).ord)) *
          ((∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩))) *
            (∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩)))) := by
          rw [pow_add, pow_add, pow_add, pow_add, pow_one]; ring
      _ = CW ^ ((nPos + nNeg + 3) * (PlanarShape.node posCh negCh).ord) *
          ∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ) := by
          rw [hord, PlanarShape.prod_leaf_node]

/-- Leaf-weight bound for `treeDAlpha (liftMult μ) (π.decorate a κ)`. -/
theorem treeDAlpha_decorate_le {d nPos nNeg : ℕ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ} {W : (Fin d → ℤ) → ℝ} {CW Cμ : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    treeDAlpha (liftMult μ) (π.decorate a κ) ≤
      Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * π.ord) *
        ∏ ℓ : π.Leaf, W (κ ℓ) ^ π.ord := by
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have hW0' : ∀ k, 0 ≤ W k := fun k ↦ zero_le_one.trans (hW1 k)
  induction π generalizing a with
  | single =>
    simp [PlanarShape.decorate_single, leaf_def, treeDAlpha_plant, forestDAlpha_zero]
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.decorate_node, plantT1_def, treeDAlpha_plant, forestDAlpha_singleton,
      plantT2_def, treeDAlpha_plant, forestDAlpha_add, forestDAlpha_def, forestDAlpha_def,
      Multiset.map_map, Multiset.map_map]
    simp only [reduceCtorEq, ↓reduceIte, one_mul, liftMult_apply, symToFreq_freqToSym]
    let ordN := (PlanarShape.node posCh negCh).ord
    have hord_pos : 1 ≤ ordN := by dsimp only [ordN]; rw [PlanarShape.ord_node]; omega
    have hμ0 : ‖μ a ((PlanarShape.node posCh negCh).rootFreq κ)‖ ≤
        Cμ * (CW ^ ((nPos + nNeg + 3) * ordN) *
          ∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ)) :=
      (hμ a _).trans (mul_le_mul_of_nonneg_left
        (weight_rootFreq_le_prod_leaves hCW hW1 hW0 hWneg hWadd (.node posCh negCh) κ) hCμ)
    have hch : ∀ {n : ℕ} (ch : Fin n → PlanarShape nPos nNeg) (b : EdgeParity)
        (κch : ∀ i : Fin n, (ch i).Leaf → Fin d → ℤ)
        (ih : ∀ i, treeDAlpha (liftMult μ) ((ch i).decorate b (κch i)) ≤
          Cμ ^ (ch i).ord * CW ^ ((nPos + nNeg + 3) * (ch i).ord * (ch i).ord) *
            ∏ ℓ : (ch i).Leaf, W (κch i ℓ) ^ (ch i).ord)
        (hsum : (∑ i, (ch i).ord) ≤ ordN - 1),
        (Finset.univ.val.map (treeDAlpha (liftMult μ) ∘ fun i ↦
          (ch i).decorate b (κch i))).prod ≤
        Cμ ^ (∑ i, (ch i).ord) * CW ^ ((nPos + nNeg + 3) * ordN * (∑ i, (ch i).ord)) *
          ∏ i : Fin n, ∏ ℓ : (ch i).Leaf, W (κch i ℓ) ^ (ordN - 1) := by
      intro n ch b κch ih hsum
      have hle_i : ∀ i : Fin n, (ch i).ord ≤ ordN - 1 := fun i ↦
        (Finset.single_le_sum (f := fun r ↦ (ch r).ord) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hsum
      have h1 : (Finset.univ.val.map (treeDAlpha (liftMult μ) ∘ fun i ↦
            (ch i).decorate b (κch i))).prod ≤
          ∏ i : Fin n, (Cμ ^ (ch i).ord * CW ^ ((nPos + nNeg + 3) * ordN * (ch i).ord) *
            ∏ ℓ : (ch i).Leaf, W (κch i ℓ) ^ (ordN - 1)) := by
        change (∏ i : Fin n, treeDAlpha (liftMult μ) ((ch i).decorate b (κch i))) ≤ _
        refine Finset.prod_le_prod₀ (fun _ _ ↦ treeDAlpha_nonneg _ _) fun i _ ↦ ?_
        refine (ih i).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hCW (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            ((hle_i i).trans (Nat.sub_le _ _))))) (pow_nonneg hCμ _))
          (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hW0' _) _) fun _ _ ↦
            pow_le_pow_right₀ (hW1 _) (hle_i i))
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hW0' _) _)
          (mul_nonneg (pow_nonneg hCμ _) (pow_nonneg hCW0 _)))
      refine h1.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    have hp_fin := hch posCh a (fun i ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) (fun i ↦ ihpos i a _)
      (by dsimp only [ordN]; rw [PlanarShape.ord_node]; omega)
    have hn_fin := hch negCh a.flip (fun j ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) (fun j ↦ ihneg j a.flip _)
      (by dsimp only [ordN]; rw [PlanarShape.ord_node]; omega)
    have hpow_leaf : (∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ)) *
        ((∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩)) ^ (ordN - 1)) *
          (∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩)) ^ (ordN - 1))) =
        ∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ) ^ ordN := by
      rw [← PlanarShape.prod_leaf_node posCh negCh (fun ℓ ↦ W (κ ℓ) ^ (ordN - 1)),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      rw [← pow_succ', Nat.sub_add_cancel hord_pos]
    have hord_eq : 1 + (∑ i, (posCh i).ord) + (∑ j, (negCh j).ord) = ordN := by
      dsimp only [ordN]; rw [PlanarShape.ord_node]
    have hp_nn : 0 ≤ (Finset.univ.val.map (treeDAlpha (liftMult μ) ∘ fun i ↦
        (posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩))).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩; exact treeDAlpha_nonneg _ _
    have hn_nn : 0 ≤ (Finset.univ.val.map (treeDAlpha (liftMult μ) ∘ fun j ↦
        (negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩; exact treeDAlpha_nonneg _ _
    have hcw_exp : (nPos + nNeg + 3) * ordN + (nPos + nNeg + 3) * ordN * (∑ i, (posCh i).ord) +
        (nPos + nNeg + 3) * ordN * (∑ j, (negCh j).ord) = (nPos + nNeg + 3) * ordN * ordN := by
      calc _ = (nPos + nNeg + 3) * ordN * (1 + (∑ i, (posCh i).ord) + (∑ j, (negCh j).ord)) := by
            ring
        _ = _ := by rw [hord_eq]
    calc
      ‖μ a ((PlanarShape.node posCh negCh).rootFreq κ)‖ *
          ((Finset.univ.val.map _).prod * (Finset.univ.val.map _).prod)
        ≤ (Cμ * (CW ^ ((nPos + nNeg + 3) * ordN) *
            ∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ))) *
          ((Cμ ^ (∑ i, (posCh i).ord) * CW ^ ((nPos + nNeg + 3) * ordN * (∑ i, (posCh i).ord)) *
              ∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩)) ^ (ordN - 1)) *
            (Cμ ^ (∑ j, (negCh j).ord) * CW ^ ((nPos + nNeg + 3) * ordN * (∑ j, (negCh j).ord)) *
              ∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩)) ^ (ordN - 1))) :=
          mul_le_mul hμ0 (mul_le_mul hp_fin hn_fin hn_nn (mul_nonneg
            (mul_nonneg (pow_nonneg hCμ _) (pow_nonneg hCW0 _))
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hW0' _) _)))
            (mul_nonneg hp_nn hn_nn) (mul_nonneg hCμ (mul_nonneg (pow_nonneg hCW0 _)
              (Finset.prod_nonneg fun _ _ ↦ hW0' _)))
      _ = (Cμ * Cμ ^ (∑ i, (posCh i).ord) * Cμ ^ (∑ j, (negCh j).ord)) *
            (CW ^ ((nPos + nNeg + 3) * ordN) *
              CW ^ ((nPos + nNeg + 3) * ordN * (∑ i, (posCh i).ord)) *
              CW ^ ((nPos + nNeg + 3) * ordN * (∑ j, (negCh j).ord))) *
            ((∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ)) *
              ((∏ i : Fin nPos, ∏ ℓ : (posCh i).Leaf, W (κ (Sum.inl ⟨i, ℓ⟩)) ^ (ordN - 1)) *
                (∏ j : Fin nNeg, ∏ ℓ : (negCh j).Leaf, W (κ (Sum.inr ⟨j, ℓ⟩)) ^ (ordN - 1)))) := by
          ring
      _ = Cμ ^ ordN * CW ^ ((nPos + nNeg + 3) * ordN * ordN) *
            ∏ ℓ : (PlanarShape.node posCh negCh).Leaf, W (κ ℓ) ^ ordN := by
          rw [hpow_leaf, ← hcw_exp, pow_add, pow_add]
          congr 2
          rw [← hord_eq, pow_add, pow_add, pow_one]

/-- Weighted leaf bound combining `W (π.rootFreq κ) ^ e` and `treeDAlpha`. -/
theorem weight_pow_mul_treeDAlpha_decorate_le {d nPos nNeg : ℕ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ} {W : (Fin d → ℤ) → ℝ} {CW Cμ : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    (e : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    W (π.rootFreq κ) ^ e * treeDAlpha (liftMult μ) (π.decorate a κ) ≤
      Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
        ∏ ℓ : π.Leaf, W (κ ℓ) ^ (e + π.ord) := by
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have h1 := pow_le_pow_left₀ (zero_le_one.trans (hW1 _))
    (weight_rootFreq_le_prod_leaves hCW hW1 hW0 hWneg hWadd π κ) e
  have h2 := treeDAlpha_decorate_le hCW hW1 hW0 hWneg hWadd hCμ hμ a π κ
  rw [mul_pow, ← pow_mul, ← Finset.prod_pow] at h1
  calc
    W (π.rootFreq κ) ^ e * treeDAlpha (liftMult μ) (π.decorate a κ)
      ≤ (CW ^ ((nPos + nNeg + 3) * π.ord * e) * ∏ ℓ : π.Leaf, W (κ ℓ) ^ e) *
          (Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * π.ord) *
            ∏ ℓ : π.Leaf, W (κ ℓ) ^ π.ord) :=
        mul_le_mul h1 h2 (treeDAlpha_nonneg _ _)
          (mul_nonneg (pow_nonneg hCW0 _)
            (Finset.prod_nonneg fun ℓ _ ↦ pow_nonneg (zero_le_one.trans (hW1 _)) _))
    _ = Cμ ^ π.ord *
          (CW ^ ((nPos + nNeg + 3) * π.ord * e) * CW ^ ((nPos + nNeg + 3) * π.ord * π.ord)) *
          ((∏ ℓ : π.Leaf, W (κ ℓ) ^ e) * (∏ ℓ : π.Leaf, W (κ ℓ) ^ π.ord)) := by ring
    _ = Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
          ∏ ℓ : π.Leaf, W (κ ℓ) ^ (e + π.ord) := by
        rw [← pow_add, ← Finset.prod_mul_distrib]
        congr 2
        · ring
        · exact funext fun ℓ ↦ (pow_add (W (κ ℓ)) e π.ord).symm

/-- Norm of `π.leafProd a κ v` as the product of leaf mode norms. -/
theorem leafProd_norm_eq {d nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ) :
    ‖π.leafProd a κ v‖ = ∏ ℓ : π.Leaf, ‖v (κ ℓ)‖ := by
  induction π generalizing a with
  | single =>
    have h1 : (∏ ℓ : PlanarShape.single.Leaf, ‖v (κ ℓ)‖) = ‖v (κ PUnit.unit)‖ :=
      Fintype.prod_unique (ι := PUnit) (fun ℓ ↦ ‖v (κ ℓ)‖)
    cases a <;> simp [PlanarShape.leafProd_single_pos, PlanarShape.leafProd_single_conj, h1]
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.leafProd_node, norm_mul, norm_prod, norm_prod,
      PlanarShape.prod_leaf_node posCh negCh (fun ℓ ↦ ‖v (κ ℓ)‖)]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ ihpos i a _
    · exact Finset.prod_congr rfl fun j _ ↦ ihneg j a.flip _

private lemma summable_pi_prod_fin_of_nonneg {β : Type*} {g : β → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgs : Summable g) :
    ∀ n : ℕ, Summable (fun κ : Fin n → β ↦ ∏ i : Fin n, g (κ i)) ∧
      (∑' κ : Fin n → β, ∏ i : Fin n, g (κ i)) = (∑' x, g x) ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [pow_zero, tsum_fintype, Fintype.sum_unique, Fintype.prod_empty]
  | succ n ih =>
    let e : (Fin (n + 1) → β) ≃ β × (Fin n → β) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hfun : ∀ f : Fin (n + 1) → β,
        (∏ i, g (f i)) = g (e f).1 * ∏ i, g ((e f).2 i) := fun f ↦ by
      simp [e, Fin.prod_univ_succ]
    have hmul := hgs.mul_of_nonneg ih.1 hg0 fun κ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _
    refine ⟨?_, ?_⟩
    · have hcomp : (fun f : Fin (n + 1) → β ↦ ∏ i, g (f i)) =
          (fun p : β × (Fin n → β) ↦ g p.1 * ∏ i, g (p.2 i)) ∘ e := funext hfun
      rw [hcomp, e.summable_iff]
      exact hmul
    · simp_rw [hfun]
      rw [e.tsum_eq (fun p : β × (Fin n → β) ↦ g p.1 * ∏ i, g (p.2 i)),
        Summable.tsum_prod hmul]
      simp_rw [tsum_mul_left, ih.2, pow_succ']
      rw [← tsum_mul_right]

/-- Summability and closed-form sum of `∏ i : α, g (κ i)` over `κ : α → β`. -/
theorem summable_pi_prod_of_nonneg {α : Type*} [Fintype α] {β : Type*}
    {g : β → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgs : Summable g) :
    Summable (fun κ : α → β ↦ ∏ i : α, g (κ i)) ∧
      (∑' κ : α → β, ∏ i : α, g (κ i)) = (∑' x, g x) ^ Fintype.card α := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let E : (α → β) ≃ (Fin (Fintype.card α) → β) := Equiv.arrowCongr e (Equiv.refl β)
  have hfin := summable_pi_prod_fin_of_nonneg hg0 hgs (Fintype.card α)
  have hfun : ∀ κ : α → β,
      (∏ i : α, g (κ i)) = ∏ j : Fin (Fintype.card α), g (E κ j) := fun κ ↦
    (Equiv.prod_comp e.symm fun i ↦ g (κ i)).symm
  refine ⟨?_, ?_⟩
  · have hcomp : (fun κ : α → β ↦ ∏ i : α, g (κ i)) =
        (fun κ' : Fin (Fintype.card α) → β ↦ ∏ j, g (κ' j)) ∘ E := funext hfun
    rw [hcomp, E.summable_iff]
    exact hfin.1
  · simp_rw [hfun]
    rw [E.tsum_eq (fun κ' : Fin (Fintype.card α) → β ↦ ∏ j, g (κ' j))]
    exact hfin.2

/-- Weighted leaf summability and bound for `π` of order `≤ r`. -/
theorem planarTerm_weighted_bound {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (e : ℕ) (he : e + π.ord ≤ r + 1) (t : ℝ) :
    (Summable fun κ : π.Leaf → Fin d → ℤ ↦
        W (π.rootFreq κ) ^ e * ‖π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ)
          (π.decorate a κ) t‖) ∧
      (∑' κ : π.Leaf → Fin d → ℤ,
        W (π.rootFreq κ) ^ e * ‖π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ)
          (π.decorate a κ) t‖) ≤
        |t| ^ π.ord * (Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
          M ^ Fintype.card π.Leaf) := by
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  let C : ℝ := |t| ^ π.ord * Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord))
  let g : (Fin d → ℤ) → ℝ := fun k ↦ W k ^ (r + 1) * ‖u₀ k‖
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hCμ _)) (pow_nonneg hCW0 _)
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 k)) _)
    (norm_nonneg _)
  have hpi := summable_pi_prod_of_nonneg (α := π.Leaf) hg0 hu₀_sum
  have hdom : ∀ κ : π.Leaf → Fin d → ℤ,
      W (π.rootFreq κ) ^ e *
        ‖π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t‖ ≤
        C * ∏ ℓ : π.Leaf, g (κ ℓ) := fun κ ↦ by
    have hosc := (norm_treeOsc_le (liftPhase ω) (liftMult μ) (π.decorate a κ) t).trans_eq
      (by rw [PlanarShape.treeOrd_decorate])
    have hw := weight_pow_mul_treeDAlpha_decorate_le hCW hW1 hW0 hWneg hWadd hCμ hμ e a π κ
    have hprod_le : (∏ ℓ : π.Leaf, W (κ ℓ) ^ (e + π.ord)) * ‖π.leafProd a κ u₀‖ ≤
        ∏ ℓ : π.Leaf, g (κ ℓ) := by
      rw [leafProd_norm_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun ℓ _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 _)) _)
        (norm_nonneg _)) fun ℓ _ ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hW1 _) he) (norm_nonneg _)
    calc
      W (π.rootFreq κ) ^ e *
          ‖π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t‖
        = W (π.rootFreq κ) ^ e *
            (‖π.leafProd a κ u₀‖ * ‖treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t‖) := by
          rw [norm_mul]
      _ ≤ W (π.rootFreq κ) ^ e *
            (‖π.leafProd a κ u₀‖ * (|t| ^ π.ord * treeDAlpha (liftMult μ) (π.decorate a κ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hosc (norm_nonneg _))
            (pow_nonneg (zero_le_one.trans (hW1 _)) _)
      _ = |t| ^ π.ord * (W (π.rootFreq κ) ^ e * treeDAlpha (liftMult μ) (π.decorate a κ)) *
            ‖π.leafProd a κ u₀‖ := by ring
      _ ≤ |t| ^ π.ord * (Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
            ∏ ℓ : π.Leaf, W (κ ℓ) ^ (e + π.ord)) * ‖π.leafProd a κ u₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (norm_nonneg _)
      _ = C * ((∏ ℓ : π.Leaf, W (κ ℓ) ^ (e + π.ord)) * ‖π.leafProd a κ u₀‖) := by
          dsimp only [C]; ring
      _ ≤ C * ∏ ℓ : π.Leaf, g (κ ℓ) := mul_le_mul_of_nonneg_left hprod_le hC0
  have hsum : Summable fun κ : π.Leaf → Fin d → ℤ ↦
      W (π.rootFreq κ) ^ e * ‖π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ)
        (π.decorate a κ) t‖ :=
    Summable.of_nonneg_of_le (fun κ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 _)) _)
      (norm_nonneg _)) hdom (hpi.1.mul_left C)
  refine ⟨hsum, ?_⟩
  have htsum := hsum.tsum_le_tsum hdom (hpi.1.mul_left C)
  rw [tsum_mul_left, hpi.2] at htsum
  calc
    _ ≤ C * (∑' k, g k) ^ Fintype.card π.Leaf := htsum
    _ ≤ C * M ^ Fintype.card π.Leaf :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg hg0) hu₀_le _) hC0
    _ = |t| ^ π.ord * (Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
          M ^ Fintype.card π.Leaf) := by dsimp only [C]; ring

/-- Summability over modes `k` and leaf frequencies `κ` of the weighted planar term. -/
theorem planarTerm_mode_summable {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (e : ℕ) (he : e + π.ord ≤ r + 1) (t : ℝ) :
    (∀ k, Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
        else 0) ∧
      (Summable fun k : Fin d → ℤ ↦ W k ^ e * ‖planarTerm nPos nNeg ω μ a π k t u₀‖) ∧
      (∑' k : Fin d → ℤ, W k ^ e * ‖planarTerm nPos nNeg ω μ a π k t u₀‖) ≤
        |t| ^ π.ord * (Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
          M ^ Fintype.card π.Leaf) := by
  classical
  have hwt := planarTerm_weighted_bound (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ
    hu₀_sum hu₀_le a π e he t
  let b : (π.Leaf → Fin d → ℤ) → ℝ := fun κ ↦
    W (π.rootFreq κ) ^ e *
      ‖π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t‖
  have hb0 : ∀ κ, 0 ≤ b κ := fun κ ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 _)) _) (norm_nonneg _)
  have hnorm_sum : ∀ k, Summable fun κ : π.Leaf → Fin d → ℤ ↦
      ‖if π.rootFreq κ = k then
          π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
        else 0‖ := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun κ ↦ by
      split_ifs
      · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hW1 _))
      · rw [norm_zero]; exact hb0 κ) hwt.1
  have hk_sum : ∀ k, Summable fun κ : π.Leaf → Fin d → ℤ ↦
      if π.rootFreq κ = k then
        π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
      else 0 := fun k ↦ (hnorm_sum k).of_norm
  let eFib : (Σ k : Fin d → ℤ, { κ : π.Leaf → Fin d → ℤ // π.rootFreq κ = k }) ≃
      (π.Leaf → Fin d → ℤ) := Equiv.sigmaFiberEquiv π.rootFreq
  have hFb : Summable fun q ↦ b (eFib q) := eFib.summable_iff.mpr hwt.1
  have hF_sig := (summable_sigma_of_nonneg fun q ↦ hb0 (eFib q)).mp hFb
  have hnorm_le : ∀ k, W k ^ e * ‖planarTerm nPos nNeg ω μ a π k t u₀‖ ≤
      ∑' κ : { κ : π.Leaf → Fin d → ℤ // π.rootFreq κ = k }, b κ.1 := fun k ↦ by
    calc
      W k ^ e * ‖planarTerm nPos nNeg ω μ a π k t u₀‖
        ≤ W k ^ e * ∑' κ, ‖if π.rootFreq κ = k then
            π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t else 0‖ := by
          rw [planarTerm_def]
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hnorm_sum k))
            (pow_nonneg (zero_le_one.trans (hW1 _)) _)
      _ = ∑' κ, W k ^ e * ‖if π.rootFreq κ = k then
            π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t else 0‖ :=
          tsum_mul_left.symm
      _ = ∑' κ, Set.indicator { κ : π.Leaf → Fin d → ℤ | π.rootFreq κ = k } b κ := by
          refine tsum_congr fun κ ↦ ?_
          by_cases hk : π.rootFreq κ = k <;> simp [hk, b]
      _ = ∑' κ : { κ : π.Leaf → Fin d → ℤ // π.rootFreq κ = k }, b κ.1 := by
          exact (tsum_subtype { κ : π.Leaf → Fin d → ℤ | π.rootFreq κ = k } b).symm
  have houter_sum : Summable fun k ↦ W k ^ e * ‖planarTerm nPos nNeg ω μ a π k t u₀‖ :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 _)) _) (norm_nonneg _))
      hnorm_le hF_sig.2
  refine ⟨hk_sum, houter_sum, ?_⟩
  calc
    ∑' k, W k ^ e * ‖planarTerm nPos nNeg ω μ a π k t u₀‖
      ≤ ∑' k, ∑' κ : { κ : π.Leaf → Fin d → ℤ // π.rootFreq κ = k }, b κ.1 :=
        houter_sum.tsum_le_tsum hnorm_le hF_sig.2
    _ = ∑' q, b (eFib q) := (hFb.tsum_sigma' hF_sig.1).symm
    _ = ∑' κ, b κ := eFib.tsum_eq b
    _ ≤ |t| ^ π.ord * (Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * (e + π.ord)) *
          M ^ Fintype.card π.Leaf) := hwt.2

/-- Weighted $\ell^1$ summability and order bound for `planarTermOrd`. -/
theorem planarTermOrd_weighted_bound {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (a : EdgeParity) (m : ℕ) (e : ℕ) (he : e + m ≤ r + 1) (t : ℝ) :
    (Summable fun k : Fin d → ℤ ↦ W k ^ e * ‖planarTermOrd nPos nNeg ω μ a m k t u₀‖) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ s : ℝ, (∑' k : Fin d → ℤ, W k ^ e * ‖planarTermOrd nPos nNeg ω μ a m k s u₀‖) ≤
          C * |s| ^ m := by
  classical
  have hM : 0 ≤ M := (tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 k)) _) (norm_nonneg _)).trans hu₀_le
  have hpi : ∀ s π, π ∈ planarShapesOfOrd nPos nNeg m →
      Summable fun k ↦ W k ^ e * ‖planarTerm nPos nNeg ω μ a π k s u₀‖ := fun s π hπ ↦
    (planarTerm_mode_summable (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ
      hu₀_sum hu₀_le a π e ((mem_planarShapesOfOrd.mp hπ).symm ▸ he) s).2.1
  have hdom : ∀ s k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ a m k s u₀‖ ≤
      ∑ π ∈ planarShapesOfOrd nPos nNeg m, W k ^ e * ‖planarTerm nPos nNeg ω μ a π k s u₀‖ :=
    fun s k ↦ by
      rw [planarTermOrd_def, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (pow_nonneg (zero_le_one.trans (hW1 _)) _)
  have hsum : ∀ s, Summable fun k ↦ W k ^ e * ‖planarTermOrd nPos nNeg ω μ a m k s u₀‖ :=
    fun s ↦ Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 _)) _) (norm_nonneg _))
      (hdom s) (summable_sum (hpi s))
  refine ⟨hsum t,
    ∑ π ∈ planarShapesOfOrd nPos nNeg m,
      Cμ ^ m * CW ^ ((nPos + nNeg + 3) * m * (e + m)) * M ^ Fintype.card π.Leaf,
    Finset.sum_nonneg fun π _ ↦
      mul_nonneg (mul_nonneg (pow_nonneg hCμ _) (pow_nonneg (zero_le_one.trans hCW) _))
        (pow_nonneg hM _), fun s ↦ ?_⟩
  calc
    ∑' k, W k ^ e * ‖planarTermOrd nPos nNeg ω μ a m k s u₀‖
      ≤ ∑' k, ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          W k ^ e * ‖planarTerm nPos nNeg ω μ a π k s u₀‖ :=
        (hsum s).tsum_le_tsum (hdom s) (summable_sum (hpi s))
    _ = ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          ∑' k, W k ^ e * ‖planarTerm nPos nNeg ω μ a π k s u₀‖ := Summable.tsum_finsetSum (hpi s)
    _ ≤ ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          (Cμ ^ m * CW ^ ((nPos + nNeg + 3) * m * (e + m)) * M ^ Fintype.card π.Leaf) *
            |s| ^ m := Finset.sum_le_sum fun π hπ ↦ by
        have hord : π.ord = m := mem_planarShapesOfOrd.mp hπ
        simpa [hord, mul_comm (|s| ^ m)] using
          (planarTerm_mode_summable (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ
            hu₀_sum hu₀_le a π e (hord ▸ he) s).2.2
    _ = (∑ π ∈ planarShapesOfOrd nPos nNeg m,
          Cμ ^ m * CW ^ ((nPos + nNeg + 3) * m * (e + m)) * M ^ Fintype.card π.Leaf) *
          |s| ^ m := (Finset.sum_mul _ _ _).symm

/-- Conjugation symmetry of `planarTerm` under parity reversal `a ↦ a.flip`. -/
theorem planarTerm_flip {d : ℕ} (nPos nNeg : ℕ)
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    (hsym : DispersiveSymmetry ω μ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    planarTerm nPos nNeg ω μ a.flip π k t u₀ =
      star (planarTerm nPos nNeg ω μ a π k t u₀) := by
  rw [planarTerm_def, planarTerm_def, tsum_star]
  refine tsum_congr fun κ ↦ ?_
  split_ifs
  · rw [star_mul, mul_comm, PlanarShape.leafProd_flip, treeOsc_decorate_flip hsym]
  · simp

/-- Conjugation symmetry of `planarTermOrd` under parity reversal `a ↦ a.flip`. -/
theorem planarTermOrd_flip {d : ℕ} (nPos nNeg : ℕ)
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    (hsym : DispersiveSymmetry ω μ) (a : EdgeParity) (m : ℕ)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    planarTermOrd nPos nNeg ω μ a.flip m k t u₀ =
      star (planarTermOrd nPos nNeg ω μ a m k t u₀) := by
  simp only [planarTermOrd_def]
  rw [star_sum]
  exact Finset.sum_congr rfl fun π _ ↦ planarTerm_flip nPos nNeg hsym a π k t u₀

/-- Order-0 evaluation:
`planarTermOrd nPos nNeg ω μ .pos 0 k t u₀ = exp (I * t * ω (.t1, .pos) k) * u₀ k`. -/
theorem planarTermOrd_zero {d : ℕ} (nPos nNeg : ℕ)
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    planarTermOrd nPos nNeg ω μ .pos 0 k t u₀ =
      Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ)) * u₀ k := by
  classical
  rw [planarTermOrd_def, planarShapesOfOrd_zero, Finset.sum_singleton, planarTerm_def]
  have hfun : (fun κ : PlanarShape.single.Leaf → Fin d → ℤ ↦
      if (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).rootFreq κ = k then
        PlanarShape.single.leafProd .pos κ u₀ *
          treeOsc (liftPhase ω) (liftMult μ) (PlanarShape.single.decorate .pos κ) t
      else 0) =
      fun κ ↦ if κ = fun _ ↦ k then
        u₀ k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ))
      else 0 := by
    ext κ
    have hkeq : (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).rootFreq κ = k ↔
        κ = fun _ ↦ k := by
      simp only [PlanarShape.rootFreq_single, funext_iff]
      exact ⟨fun h _ ↦ h, fun h ↦ h PUnit.unit⟩
    by_cases h : κ = fun _ ↦ k
    · subst h
      simp only [hkeq.mpr rfl, ↓reduceIte, PlanarShape.leafProd_single_pos,
        PlanarShape.decorate_single, leaf_def, ← plantT1_def, treeOsc_plantT1, forestOsc_zero,
        liftPhase_apply, symToFreq_freqToSym, mul_one]
    · simp only [mt hkeq.mp h, h, ↓reduceIte]
  rw [hfun, tsum_ite_eq]
  ring

end Papers.arxiv_2511_07838
