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

public import Papers.arxiv_2511_07838.DuhamelBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Duhamel Iteration and Fiberwise Integral Recurrence

This module establishes the time continuity, multilinear Fourier convolution estimates, and
fiberwise Duhamel integral recurrence for planar Duhamel trees supporting Proposition `tree_series`
(`arXiv:2511.07838`, Section 2, `\eqref{genscheme}`). The final $\ell^1(\mathbb{Z}^d)$ and
pointwise error bounds `tsum_norm_sub_treeSeries_le` and `norm_sub_treeSeries_le`, together with
the spatially constant cubic NLS wave non-vacuity witness, live in
`Papers.arxiv_2511_07838.DuhamelError`.

## Main declarations

- `continuous_planarTerm`, `continuous_planarTermOrd`: time continuity of planar Duhamel terms.
- `planarTerm_node_eq_integral`, `orderSplits`, `planarTermOrd_succ_eq_integral`: fiberwise
  Duhamel integral representation for compound planar shapes and order-`m + 1` sums.
- `convTerm`, `convTerm_weighted_l1_le`, `convProd_sub_weighted_l1_le`,
  `weighted_tsum_norm_integral_le`, `intervalIntegrable_exp_mul_convTerm`: multilinear Fourier
  convolution bounds, Lipschitz estimates, and weighted integral bounds.

## Source correspondence

- Proposition `tree_series` and B-series `\eqref{genscheme}` (`arXiv:2511.07838`, Section 2):
  `planarTerm_node_eq_integral`, `planarTermOrd_succ_eq_integral`, `convProd_sub_weighted_l1_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Time continuity and fiberwise Duhamel integral representation -/

private lemma abs_le_of_mem_uIcc_zero {t s : ℝ} (hs : s ∈ Set.uIcc 0 t) : |s| ≤ |t| := by
  rcases Set.mem_uIcc.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
  · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]; linarith

private lemma continuous_treeOsc {ι : Type*} (ω : EdgeLabel → SymFreq ι → ℝ)
    (μ : EdgeParity → SymFreq ι → ℂ) (T : DecTree ι) :
    Continuous (fun t : ℝ ↦ treeOsc ω μ T t) :=
  (funext fun t ↦ treeOsc_def ω μ T t : (fun t ↦ treeOsc ω μ T t) = _) ▸
    continuous_evalExpPoly (treeOscExp ω μ T)

/-- Continuity of `t ↦ planarTerm nPos nNeg ω μ a π k t u₀` on `ℝ` for every planar shape `π`
of order `≤ r`. -/
theorem continuous_planarTerm {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ} (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (hπ : π.ord ≤ r) (k : Fin d → ℤ) :
    Continuous (fun t : ℝ ↦ planarTerm nPos nNeg ω μ a π k t u₀) := by
  rw [(funext fun t ↦ planarTerm_def nPos nNeg ω μ a π k t u₀ :
    (fun t ↦ planarTerm nPos nNeg ω μ a π k t u₀) = _), continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  let g : (Fin d → ℤ) → ℝ := fun q ↦ W q ^ (r + 1) * ‖u₀ q‖
  have hW0' : ∀ q, 0 ≤ W q := fun q ↦ zero_le_one.trans (hW1 q)
  have hg0 : ∀ q, 0 ≤ g q := fun q ↦ mul_nonneg (pow_nonneg (hW0' q) _) (norm_nonneg _)
  have hpi := summable_pi_prod_of_nonneg (α := π.Leaf) hg0 hu₀_sum
  let C : ℝ := R ^ π.ord * Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * π.ord)
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hCμ _))
    (pow_nonneg (zero_le_one.trans hCW) _)
  have hcontOn : ContinuousOn
      (fun t : ℝ ↦ ∑' κ : π.Leaf → Fin d → ℤ,
        if π.rootFreq κ = k then
          π.leafProd a κ u₀ * treeOsc (liftPhase ω) (liftMult μ) (π.decorate a κ) t
        else 0)
      (Set.Icc (t₀ - 1) (t₀ + 1)) := by
    refine continuousOn_tsum (fun κ ↦ by
      split_ifs
      · exact (continuous_const.mul (continuous_treeOsc _ _ _)).continuousOn
      · exact continuousOn_const) (hpi.1.mul_left C) fun κ t ht ↦ ?_
    have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1, neg_abs_le t₀],
      by linarith [ht.2, le_abs_self t₀]⟩
    split_ifs
    · have hosc := ((norm_treeOsc_le (liftPhase ω) (liftMult μ) (π.decorate a κ) t).trans_eq
        (by rw [PlanarShape.treeOrd_decorate])).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg t) htR _) (treeDAlpha_nonneg _ _))
      have hw := weight_pow_mul_treeDAlpha_decorate_le hCW hW1 hW0 hWneg hWadd hCμ hμ 0 a π κ
      simp only [pow_zero, one_mul, zero_add] at hw
      have hprod_le : (∏ ℓ : π.Leaf, W (κ ℓ) ^ π.ord) * ‖π.leafProd a κ u₀‖ ≤
          ∏ ℓ : π.Leaf, g (κ ℓ) := by
        rw [leafProd_norm_eq, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (pow_nonneg (hW0' _) _) (norm_nonneg _))
          fun _ _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hW1 _) (by omega))
            (norm_nonneg _)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hosc.trans (mul_le_mul_of_nonneg_left hw
        (pow_nonneg (by positivity) _))) (norm_nonneg _)).trans ?_
      have hrw : ‖π.leafProd a κ u₀‖ * (R ^ π.ord * (Cμ ^ π.ord *
          CW ^ ((nPos + nNeg + 3) * π.ord * π.ord) * ∏ ℓ : π.Leaf, W (κ ℓ) ^ π.ord)) =
          C * ((∏ ℓ : π.Leaf, W (κ ℓ) ^ π.ord) * ‖π.leafProd a κ u₀‖) := by
        dsimp only [C]; ring
      rw [hrw]; exact mul_le_mul_of_nonneg_left hprod_le hC0
    · rw [norm_zero]; exact mul_nonneg hC0 (Finset.prod_nonneg fun _ _ ↦ hg0 _)
  exact (hcontOn.continuousWithinAt (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Continuity of `t ↦ planarTermOrd nPos nNeg ω μ a m k t u₀` on `ℝ` for every `m ≤ r`. -/
theorem continuous_planarTermOrd {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ} (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (a : EdgeParity) (m : ℕ) (hm : m ≤ r) (k : Fin d → ℤ) :
    Continuous (fun t : ℝ ↦ planarTermOrd nPos nNeg ω μ a m k t u₀) := by
  rw [(funext fun t ↦ planarTermOrd_def nPos nNeg ω μ a m k t u₀ :
    (fun t ↦ planarTermOrd nPos nNeg ω μ a m k t u₀) = _)]
  exact continuous_finsetSum _ fun π hπ ↦ continuous_planarTerm hCW hW1 hW0 hWneg hWadd hCμ hμ
    hu₀_sum a π ((mem_planarShapesOfOrd.mp hπ).symm ▸ hm) k

private lemma prod_tsum_dep_of_summable_norm {n : ℕ} {β : Fin n → Type*}
    (f : ∀ i : Fin n, β i → ℂ) (hf : ∀ i, Summable fun x ↦ ‖f i x‖) :
    (Summable fun g : ∀ i, β i ↦ ‖∏ i, f i (g i)‖) ∧
      (∏ i, ∑' x, f i x) = ∑' g : ∀ i, β i, ∏ i, f i (g i) := by
  classical
  induction n with
  | zero =>
    exact ⟨Summable.of_finite, by
      rw [tsum_fintype, Fintype.sum_unique, Fintype.prod_empty, Fintype.prod_empty]⟩
  | succ n ih =>
    let e : (∀ i : Fin (n + 1), β i) ≃ β 0 × (∀ i : Fin n, β i.succ) :=
      ⟨fun g ↦ (g 0, fun i ↦ g i.succ), fun p i ↦ Fin.cases p.1 p.2 i,
        fun g ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ rfl⟩
    have hih := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcomp : (fun g : ∀ i : Fin (n + 1), β i ↦ ∏ i, f i (g i)) =
        (fun p : β 0 × (∀ i : Fin n, β i.succ) ↦ f 0 p.1 * ∏ i, f i.succ (p.2 i)) ∘ e :=
      funext fun g ↦ by simp [e, Fin.prod_univ_succ]
    have hcomp_n : (fun g : ∀ i : Fin (n + 1), β i ↦ ‖∏ i, f i (g i)‖) =
        (fun p : β 0 × (∀ i : Fin n, β i.succ) ↦ ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖) ∘ e :=
      funext fun g ↦ congrArg norm (congrFun hcomp g)
    rw [hcomp_n, e.summable_iff]
    refine ⟨(hf 0).mul_norm hih.1, ?_⟩
    rw [Fin.prod_univ_succ, hih.2, tsum_mul_tsum_of_summable_norm (hf 0) hih.1, ← e.tsum_eq, hcomp]
    rfl

private lemma tsum_fiber_partition {α β : Type*} [DecidableEq β] (Φ : α → β) (g : α → ℂ)
    (hg : Summable fun x ↦ ‖g x‖) :
    (∑' x, g x) = ∑' y, ∑' x, if Φ x = y then g x else 0 := by
  let e := Equiv.sigmaFiberEquiv Φ
  rw [← e.tsum_eq g, ((e.summable_iff.mpr hg).of_norm).tsum_sigma'
    fun y ↦ (hg.comp_injective Subtype.val_injective).of_norm]
  exact tsum_congr fun y ↦ (tsum_subtype { x | Φ x = y } g).trans
    (tsum_congr fun x ↦ by by_cases h : Φ x = y <;> simp [h])

private lemma tsum_prod_ite_eq {nPos nNeg : ℕ}
    {α : Fin nPos → Type*} {β : Fin nNeg → Type*} {γ : Type*} [DecidableEq γ]
    (r₁ : ∀ i, α i → γ) (r₂ : ∀ j, β j → γ) (f₁ : ∀ i, α i → ℂ) (f₂ : ∀ j, β j → ℂ)
    (p₁ : Fin nPos → γ) (p₂ : Fin nNeg → γ)
    (hf₁ : ∀ i, Summable fun x ↦ ‖if r₁ i x = p₁ i then f₁ i x else 0‖)
    (hf₂ : ∀ j, Summable fun y ↦ ‖if r₂ j y = p₂ j then f₂ j y else 0‖) :
    (∑' fg : (∀ i, α i) × (∀ j, β j),
      if (fun i ↦ r₁ i (fg.1 i), fun j ↦ r₂ j (fg.2 j)) = (p₁, p₂) then
        (∏ i, f₁ i (fg.1 i)) * (∏ j, f₂ j (fg.2 j)) else 0) =
      (∏ i, ∑' x, if r₁ i x = p₁ i then f₁ i x else 0) *
        (∏ j, ∑' y, if r₂ j y = p₂ j then f₂ j y else 0) := by
  classical
  have h1 := prod_tsum_dep_of_summable_norm (fun i x ↦ if r₁ i x = p₁ i then f₁ i x else 0) hf₁
  have h2 := prod_tsum_dep_of_summable_norm (fun j y ↦ if r₂ j y = p₂ j then f₂ j y else 0) hf₂
  rw [h1.2, h2.2, tsum_mul_tsum_of_summable_norm h1.1 h2.1]
  refine tsum_congr fun fg ↦ ?_
  by_cases hfg : (fun i ↦ r₁ i (fg.1 i), fun j ↦ r₂ j (fg.2 j)) = (p₁, p₂)
  · have h1' : ∀ i, r₁ i (fg.1 i) = p₁ i := fun i ↦ congrFun (congrArg Prod.fst hfg) i
    have h2' : ∀ j, r₂ j (fg.2 j) = p₂ j := fun j ↦ congrFun (congrArg Prod.snd hfg) j
    simp only [h1', h2', ↓reduceIte]
  · simp only [hfg, ↓reduceIte]
    have hne : (∃ i, r₁ i (fg.1 i) ≠ p₁ i) ∨ (∃ j, r₂ j (fg.2 j) ≠ p₂ j) := by
      by_contra h; push Not at h; exact hfg (Prod.ext (funext h.1) (funext h.2))
    rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

private noncomputable def nodeIntegrand {d nPos nNeg : ℕ}
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (posCh : Fin nPos → PlanarShape nPos nNeg)
    (negCh : Fin nNeg → PlanarShape nPos nNeg) (u₀ : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (κ : (PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) (s : ℝ) : ℂ :=
  if (PlanarShape.node posCh negCh).rootFreq κ = k then
    (PlanarShape.node posCh negCh).leafProd a κ u₀ *
      (Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
        ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
            ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
          (∏ j, treeOsc (liftPhase ω) (liftMult μ)
            ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s)))
  else 0

private lemma planarTerm_node_inner_tsum {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ} (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (a : EdgeParity) (posCh : Fin nPos → PlanarShape nPos nNeg)
    (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (hord : (PlanarShape.node posCh negCh).ord ≤ r) (k : Fin d → ℤ) (s : ℝ)
    (hF_norm : Summable fun κ ↦ ‖nodeIntegrand ω μ a posCh negCh u₀ k κ s‖) :
    (∑' κ, nodeIntegrand ω μ a posCh negCh u₀ k κ s) =
      Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
        ∑' p : (Fin nPos → (Fin d → ℤ)) × (Fin nNeg → (Fin d → ℤ)),
          if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
            (∏ i, planarTerm nPos nNeg ω μ a (posCh i) (p.1 i) s u₀) *
              (∏ j, planarTerm nPos nNeg ω μ a.flip (negCh j) (p.2 j) s u₀)
          else 0 := by
  classical
  have hW0' : ∀ q, 0 ≤ W q := fun q ↦ zero_le_one.trans (hW1 q)
  have hsum_ord : (∑ i, (posCh i).ord) + (∑ j, (negCh j).ord) ≤ r := by
    rw [PlanarShape.ord_node] at hord; omega
  have hch_sum : ∀ {n : ℕ} (ch : Fin n → PlanarShape nPos nNeg) (b : EdgeParity)
      (_ : (∑ i, (ch i).ord) ≤ r) (p : Fin n → Fin d → ℤ) (i : Fin n),
      Summable fun κi : (ch i).Leaf → Fin d → ℤ ↦
        ‖if (ch i).rootFreq κi = p i then (ch i).leafProd b κi u₀ *
          treeOsc (liftPhase ω) (liftMult μ) ((ch i).decorate b κi) s else 0‖ :=
      fun ch b hle p i ↦ by
    have hi := Finset.single_le_sum (f := fun j ↦ (ch j).ord) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by
      split_ifs
      · simp
      · rw [norm_zero]; exact mul_nonneg (pow_nonneg (hW0' _) _) (norm_nonneg _))
      (planarTerm_weighted_bound (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum
        (le_refl _) b (ch i) 0 (by omega) s).1
  let eArrow : ((PlanarShape.node posCh negCh).Leaf → Fin d → ℤ) ≃
      (∀ i : Fin nPos, (posCh i).Leaf → Fin d → ℤ) ×
        (∀ j : Fin nNeg, (negCh j).Leaf → Fin d → ℤ) :=
    ⟨fun κ ↦ (fun i ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩), fun j ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)),
      fun fg ↦ Sum.elim (fun p ↦ fg.1 p.1 p.2) (fun q ↦ fg.2 q.1 q.2),
      fun κ ↦ funext fun ℓ ↦ by rcases ℓ with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let Φ : (∀ i : Fin nPos, (posCh i).Leaf → Fin d → ℤ) ×
        (∀ j : Fin nNeg, (negCh j).Leaf → Fin d → ℤ) →
      (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) :=
    fun fg ↦ (fun i ↦ (posCh i).rootFreq (fg.1 i), fun j ↦ (negCh j).rootFreq (fg.2 j))
  let G : (∀ i : Fin nPos, (posCh i).Leaf → Fin d → ℤ) ×
        (∀ j : Fin nNeg, (negCh j).Leaf → Fin d → ℤ) → ℂ := fun fg ↦
    if (∑ i, (posCh i).rootFreq (fg.1 i)) - (∑ j, (negCh j).rootFreq (fg.2 j)) = k then
      ((∏ i, (posCh i).leafProd a (fg.1 i) u₀ *
          treeOsc (liftPhase ω) (liftMult μ) ((posCh i).decorate a (fg.1 i)) s) *
        (∏ j, (negCh j).leafProd a.flip (fg.2 j) u₀ *
          treeOsc (liftPhase ω) (liftMult μ) ((negCh j).decorate a.flip (fg.2 j)) s)) else 0
  have hF_eq_G : ∀ κ, nodeIntegrand ω μ a posCh negCh u₀ k κ s =
      Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) * G (eArrow κ) := fun κ ↦ by
    have hrf := PlanarShape.rootFreq_node posCh negCh κ
    dsimp only [nodeIntegrand]
    by_cases hk : (PlanarShape.node posCh negCh).rootFreq κ = k
    · have hk' : (∑ i, (posCh i).rootFreq ((eArrow κ).1 i)) -
          (∑ j, (negCh j).rootFreq ((eArrow κ).2 j)) = k := hrf.symm.trans hk
      simp only [hk, ↓reduceIte, G, hk']
      change (PlanarShape.node posCh negCh).leafProd a κ u₀ * _ = Complex.exp _ *
        ((∏ i, (posCh i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) u₀ *
            treeOsc (liftPhase ω) (liftMult μ)
              ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
          (∏ j, (negCh j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) u₀ *
            treeOsc (liftPhase ω) (liftMult μ)
              ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s))
      rw [PlanarShape.leafProd_node, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    · have hk' : (∑ i, (posCh i).rootFreq ((eArrow κ).1 i)) -
          (∑ j, (negCh j).rootFreq ((eArrow κ).2 j)) ≠ k := fun h ↦ hk (hrf.trans h)
      simp only [hk, ↓reduceIte, G, hk', mul_zero]
  have hG_eq : (fun fg ↦ ‖G fg‖) ∘ eArrow = fun κ ↦ ‖nodeIntegrand ω μ a posCh negCh u₀ k κ s‖ :=
    funext fun κ ↦ by rw [Function.comp_apply, hF_eq_G κ, norm_mul, norm_exp_I_mul_real, one_mul]
  have hG_norm : Summable fun fg ↦ ‖G fg‖ := eArrow.summable_iff.mp (hG_eq.symm ▸ hF_norm)
  rw [tsum_congr hF_eq_G, tsum_mul_left, eArrow.tsum_eq G, tsum_fiber_partition Φ G hG_norm]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases hpk : (∑ i, p.1 i) - (∑ j, p.2 j) = k
  · simp only [hpk, ↓reduceIte]
    have hinner : (∑' fg, if Φ fg = p then G fg else 0) =
        ∑' fg : (∀ i : Fin nPos, (posCh i).Leaf → Fin d → ℤ) ×
            (∀ j : Fin nNeg, (negCh j).Leaf → Fin d → ℤ),
          if (fun i ↦ (posCh i).rootFreq (fg.1 i), fun j ↦ (negCh j).rootFreq (fg.2 j)) =
              (p.1, p.2) then
            (∏ i, (posCh i).leafProd a (fg.1 i) u₀ *
                treeOsc (liftPhase ω) (liftMult μ) ((posCh i).decorate a (fg.1 i)) s) *
              (∏ j, (negCh j).leafProd a.flip (fg.2 j) u₀ *
                treeOsc (liftPhase ω) (liftMult μ) ((negCh j).decorate a.flip (fg.2 j)) s)
          else 0 :=
      tsum_congr fun fg ↦ by
        by_cases hfg : Φ fg = p
        · have h1 : ∀ i, (posCh i).rootFreq (fg.1 i) = p.1 i :=
            fun i ↦ congrFun (congrArg Prod.fst hfg) i
          have h2 : ∀ j, (negCh j).rootFreq (fg.2 j) = p.2 j :=
            fun j ↦ congrFun (congrArg Prod.snd hfg) j
          have hsum_eq : (∑ i, (posCh i).rootFreq (fg.1 i)) -
              (∑ j, (negCh j).rootFreq (fg.2 j)) = k := by simp only [h1, h2, hpk]
          have hfg' : (fun i ↦ (posCh i).rootFreq (fg.1 i),
              fun j ↦ (negCh j).rootFreq (fg.2 j)) = (p.1, p.2) := hfg
          simp only [hfg, hfg', ↓reduceIte, G, hsum_eq]
        · have hfg' : (fun i ↦ (posCh i).rootFreq (fg.1 i),
              fun j ↦ (negCh j).rootFreq (fg.2 j)) ≠ (p.1, p.2) := hfg
          simp only [hfg, hfg', ↓reduceIte]
    rw [hinner]
    simp_rw [planarTerm_def]
    exact tsum_prod_ite_eq (fun i ↦ (posCh i).rootFreq) (fun j ↦ (negCh j).rootFreq)
      (fun i κi ↦ (posCh i).leafProd a κi u₀ *
        treeOsc (liftPhase ω) (liftMult μ) ((posCh i).decorate a κi) s)
      (fun j κj ↦ (negCh j).leafProd a.flip κj u₀ *
        treeOsc (liftPhase ω) (liftMult μ) ((negCh j).decorate a.flip κj) s) p.1 p.2
      (hch_sum posCh a (by omega) p.1) (hch_sum negCh a.flip (by omega) p.2)
  · simp only [hpk, ↓reduceIte]
    have hzero : ∀ fg, (if Φ fg = p then G fg else 0) = 0 := fun fg ↦ by
      by_cases hfg : Φ fg = p
      · have h1 : ∀ i, (posCh i).rootFreq (fg.1 i) = p.1 i :=
          fun i ↦ congrFun (congrArg Prod.fst hfg) i
        have h2 : ∀ j, (negCh j).rootFreq (fg.2 j) = p.2 j :=
          fun j ↦ congrFun (congrArg Prod.snd hfg) j
        have hne : (∑ i, (posCh i).rootFreq (fg.1 i)) -
            (∑ j, (negCh j).rootFreq (fg.2 j)) ≠ k := by simp only [h1, h2]; exact hpk
        simp only [hfg, ↓reduceIte, G, hne]
      · simp [hfg]
    simp [hzero]

/-- Fiberwise expansion of a single planar shape `PlanarShape.node posCh negCh` as a Duhamel
integral of child `planarTerm`s. -/
theorem planarTerm_node_eq_integral {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ} (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (a : EdgeParity) (posCh : Fin nPos → PlanarShape nPos nNeg)
    (negCh : Fin nNeg → PlanarShape nPos nNeg)
    (hord : (PlanarShape.node posCh negCh).ord ≤ r) (k : Fin d → ℤ) (t : ℝ) :
    planarTerm nPos nNeg ω μ a (PlanarShape.node posCh negCh) k t u₀ =
      -Complex.I * μ a k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, a) k : ℂ)) *
        ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
            ∑' p : (Fin nPos → (Fin d → ℤ)) × (Fin nNeg → (Fin d → ℤ)),
              if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
                (∏ i, planarTerm nPos nNeg ω μ a (posCh i) (p.1 i) s u₀) *
                  (∏ j, planarTerm nPos nNeg ω μ a.flip (negCh j) (p.2 j) s u₀)
              else 0 := by
  classical
  let π := PlanarShape.node posCh negCh
  have hord' : π.ord ≤ r := hord
  have hsum_ord : (∑ i, (posCh i).ord) + (∑ j, (negCh j).ord) = π.ord - 1 := by
    dsimp only [π]; rw [PlanarShape.ord_node]; omega
  let R : ℝ := |t|
  let g : (Fin d → ℤ) → ℝ := fun q ↦ W q ^ (r + 1) * ‖u₀ q‖
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have hW0' : ∀ q, 0 ≤ W q := fun q ↦ zero_le_one.trans (hW1 q)
  have hg0 : ∀ q, 0 ≤ g q := fun q ↦ mul_nonneg (pow_nonneg (hW0' q) _) (norm_nonneg _)
  have hpi := summable_pi_prod_of_nonneg (α := π.Leaf) hg0 hu₀_sum
  let C : ℝ := R ^ (π.ord - 1) * Cμ ^ (π.ord - 1) *
    CW ^ ((nPos + nNeg + 3) * π.ord * (π.ord - 1))
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) _) (pow_nonneg hCμ _))
    (pow_nonneg hCW0 _)
  let F := nodeIntegrand ω μ a posCh negCh u₀ k
  let bound : (π.Leaf → Fin d → ℤ) → ℝ → ℝ := fun κ _ ↦ C * ∏ ℓ : π.Leaf, g (κ ℓ)
  have hch_osc : ∀ {n : ℕ} (ch : Fin n → PlanarShape nPos nNeg) (b : EdgeParity)
      (κch : ∀ i : Fin n, (ch i).Leaf → Fin d → ℤ) (s : ℝ),
      |s| ≤ R → (∑ i, (ch i).ord) ≤ π.ord - 1 →
      (∏ i : Fin n, ‖treeOsc (liftPhase ω) (liftMult μ) ((ch i).decorate b (κch i)) s‖) ≤
        R ^ (∑ i, (ch i).ord) * Cμ ^ (∑ i, (ch i).ord) *
          CW ^ ((nPos + nNeg + 3) * π.ord * (∑ i, (ch i).ord)) *
          ∏ i : Fin n, ∏ ℓ : (ch i).Leaf, W (κch i ℓ) ^ (π.ord - 1) := by
    intro n ch b κch s hsR hsum
    have hle_i : ∀ i : Fin n, (ch i).ord ≤ π.ord - 1 := fun i ↦
      (Finset.single_le_sum (f := fun j ↦ (ch j).ord) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hsum
    have hprod_bound : (∏ i : Fin n,
          ‖treeOsc (liftPhase ω) (liftMult μ) ((ch i).decorate b (κch i)) s‖) ≤
        ∏ i : Fin n, (R ^ (ch i).ord * (Cμ ^ (ch i).ord *
          CW ^ ((nPos + nNeg + 3) * π.ord * (ch i).ord) *
            ∏ ℓ : (ch i).Leaf, W (κch i ℓ) ^ (π.ord - 1))) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have hosc := ((norm_treeOsc_le (liftPhase ω) (liftMult μ)
          ((ch i).decorate b (κch i)) s).trans_eq
        (by rw [PlanarShape.treeOrd_decorate])).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg s) hsR _) (treeDAlpha_nonneg _ _))
      have hda := (treeDAlpha_decorate_le hCW hW1 hW0 hWneg hWadd hCμ hμ b (ch i) (κch i)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hCW (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ ((hle_i i).trans (Nat.sub_le _ _))))) (pow_nonneg hCμ _))
          (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (hW0' _) _) fun _ _ ↦
            pow_le_pow_right₀ (hW1 _) (hle_i i))
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hW0' _) _)
          (mul_nonneg (pow_nonneg hCμ _) (pow_nonneg hCW0 _)))
      exact hosc.trans (mul_le_mul_of_nonneg_left hda (pow_nonneg (abs_nonneg t) _))
    refine hprod_bound.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum]; ring
  have hbound_pt : ∀ κ s, |s| ≤ R → ‖F κ s‖ ≤ bound κ s := fun κ s hsR ↦ by
    dsimp only [F, nodeIntegrand, bound]; split_ifs
    · have hp := hch_osc posCh a (fun i ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s hsR (by omega)
      have hn := hch_osc negCh a.flip (fun j ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s hsR (by omega)
      have hprod_le : (∏ ℓ : π.Leaf, W (κ ℓ) ^ (π.ord - 1)) * ‖π.leafProd a κ u₀‖ ≤
          ∏ ℓ : π.Leaf, g (κ ℓ) := by
        rw [leafProd_norm_eq, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (pow_nonneg (hW0' _) _) (norm_nonneg _))
          fun _ _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hW1 _) (by omega))
            (norm_nonneg _)
      have hmul := mul_le_mul hp hn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) _) (pow_nonneg hCμ _))
          (pow_nonneg hCW0 _))
          (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hW0' _) _))
      have hleaf := (PlanarShape.prod_leaf_node posCh negCh (fun ℓ ↦ W (κ ℓ) ^ (π.ord - 1))).symm
      rw [norm_mul, norm_mul, norm_exp_I_mul_real, one_mul, norm_mul, norm_prod, norm_prod]
      refine (mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans ?_
      have hrw : ‖π.leafProd a κ u₀‖ *
          ((R ^ (∑ i, (posCh i).ord) * Cμ ^ (∑ i, (posCh i).ord) *
              CW ^ ((nPos + nNeg + 3) * π.ord * (∑ i, (posCh i).ord)) *
              ∏ i, ∏ ℓ, W (κ (Sum.inl ⟨i, ℓ⟩)) ^ (π.ord - 1)) *
            (R ^ (∑ j, (negCh j).ord) * Cμ ^ (∑ j, (negCh j).ord) *
              CW ^ ((nPos + nNeg + 3) * π.ord * (∑ j, (negCh j).ord)) *
              ∏ j, ∏ ℓ, W (κ (Sum.inr ⟨j, ℓ⟩)) ^ (π.ord - 1))) =
          C * ((∏ ℓ : π.Leaf, W (κ ℓ) ^ (π.ord - 1)) * ‖π.leafProd a κ u₀‖) := by
        have h1 : R ^ (∑ i, (posCh i).ord) * R ^ (∑ j, (negCh j).ord) = R ^ (π.ord - 1) := by
          rw [← pow_add, hsum_ord]
        have h2 : Cμ ^ (∑ i, (posCh i).ord) * Cμ ^ (∑ j, (negCh j).ord) = Cμ ^ (π.ord - 1) := by
          rw [← pow_add, hsum_ord]
        have h3 : CW ^ ((nPos + nNeg + 3) * π.ord * (∑ i, (posCh i).ord)) *
            CW ^ ((nPos + nNeg + 3) * π.ord * (∑ j, (negCh j).ord)) =
            CW ^ ((nPos + nNeg + 3) * π.ord * (π.ord - 1)) := by
          rw [← pow_add, ← mul_add, hsum_ord]
        dsimp only [C]; rw [← h1, ← h2, ← h3, ← hleaf]; ring
      rw [hrw]; exact mul_le_mul_of_nonneg_left hprod_le hC0
    · rw [norm_zero]; exact mul_nonneg hC0 (Finset.prod_nonneg fun _ _ ↦ hg0 _)
  have hsum_F_norm : ∀ s, |s| ≤ R → Summable fun κ ↦ ‖F κ s‖ := fun s hsR ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun κ ↦ hbound_pt κ s hsR) (hpi.1.mul_left C)
  have hswap : (∑' κ, ∫ s in (0 : ℝ)..t, F κ s) = ∫ s in (0 : ℝ)..t, ∑' κ, F κ s :=
    (intervalIntegral.hasSum_integral_of_dominated_convergence bound
      (fun κ ↦ by
        by_cases hk : (PlanarShape.node posCh negCh).rootFreq κ = k
        · have hfeq : F κ = fun s : ℝ ↦ (PlanarShape.node posCh negCh).leafProd a κ u₀ *
              (Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
                ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                    ((posCh i).decorate a fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
                  (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                    ((negCh j).decorate a.flip fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) s))) :=
            funext fun s ↦ by simp only [F, nodeIntegrand, hk, ↓reduceIte]
          rw [hfeq]
          exact (continuous_const.mul ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
            ((continuous_finsetProd _ fun _ _ ↦ continuous_treeOsc _ _ _).mul
              (continuous_finsetProd _ fun _ _ ↦ continuous_treeOsc _ _ _)))).aestronglyMeasurable
        · have hfeq : F κ = fun _ : ℝ ↦ 0 :=
            funext fun s ↦ by simp only [F, nodeIntegrand, hk, ↓reduceIte]
          rw [hfeq]; exact continuous_const.aestronglyMeasurable)
      (fun κ ↦ Filter.Eventually.of_forall fun s hs ↦
        hbound_pt κ s (abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc hs)))
      (Filter.Eventually.of_forall fun s _ ↦ hpi.1.mul_left C)
      (show IntervalIntegrable (fun _ : ℝ ↦ ∑' κ : π.Leaf → Fin d → ℤ, C * ∏ ℓ : π.Leaf, g (κ ℓ))
        MeasureTheory.volume 0 t from intervalIntegrable_const)
      (Filter.Eventually.of_forall fun s hs ↦
        (hsum_F_norm s (abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc hs))).of_norm.hasSum)).tsum_eq
  have hterm_eq : planarTerm nPos nNeg ω μ a (PlanarShape.node posCh negCh) k t u₀ =
      (-Complex.I * μ a k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, a) k : ℂ))) *
        ∑' κ, ∫ s in (0 : ℝ)..t, F κ s := by
    rw [planarTerm_def, ← tsum_mul_left]; refine tsum_congr fun κ ↦ ?_
    by_cases hk : (PlanarShape.node posCh negCh).rootFreq κ = k
    · simp only [hk, ↓reduceIte, F, nodeIntegrand]
      rw [treeOsc_decorate_node, hk, ← mul_assoc, mul_comm ((PlanarShape.node posCh negCh).leafProd
        a κ u₀), mul_assoc, ← intervalIntegral.integral_const_mul]
    · simp only [hk, ↓reduceIte, F, nodeIntegrand, intervalIntegral.integral_zero, mul_zero]
  rw [hterm_eq, hswap]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦
    planarTerm_node_inner_tsum hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum a posCh negCh hord k s
      (hsum_F_norm s (abs_le_of_mem_uIcc_zero hs))

/-! ### 2. Multilinear Fourier convolution bounds and weighted integral estimates -/

/-- Multilinear Fourier convolution with independent positive/negative factor families. -/
noncomputable def convTerm {d : ℕ} (nPos nNeg : ℕ)
    (v : Fin nPos → (Fin d → ℤ) → ℂ) (w : Fin nNeg → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) : ℂ :=
  ∑' p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ),
    if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
      (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j)))
    else 0

theorem convTerm_def {d : ℕ} (nPos nNeg : ℕ)
    (v : Fin nPos → (Fin d → ℤ) → ℂ) (w : Fin nNeg → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    convTerm nPos nNeg v w k =
      ∑' p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ),
        if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
          (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j)))
        else 0 := by rfl

/-- `convProd` is the diagonal specialization of `convTerm`. -/
theorem convProd_eq_convTerm {d : ℕ} (nPos nNeg : ℕ)
    (v : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    convProd nPos nNeg v k = convTerm nPos nNeg (fun _ ↦ v) (fun _ ↦ v) k := by
  rw [convProd_def, convTerm_def]

private lemma intervalIntegrable_tsum_of_continuousOn_of_bound {α : Type*} [Countable α]
    {a b : ℝ} {f : α → ℝ → ℂ} {B : ℝ}
    (hcont : ∀ i, ContinuousOn (f i) (Set.uIcc a b))
    (hsum : ∀ s ∈ Set.uIcc a b, Summable fun i ↦ ‖f i s‖)
    (hbound : ∀ s ∈ Set.uIcc a b, (∑' i, ‖f i s‖) ≤ B) :
    IntervalIntegrable (fun s ↦ ∑' i, f i s) MeasureTheory.volume a b := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  let g : ℕ → ℝ → ℂ := fun n s ↦ Function.extend e (fun i ↦ f i s) 0 n
  have hg_cont : ∀ n, ContinuousOn (g n) (Set.uIcc a b) := fun n ↦ by
    by_cases h : ∃ i : α, e i = n
    · rcases h with ⟨i, rfl⟩
      exact (funext fun s ↦ he.extend_apply _ _ i : g (e i) = f i) ▸ hcont i
    · exact (funext fun s ↦ Function.extend_apply' _ _ _ h : g n = fun _ ↦ 0) ▸ continuousOn_const
  have hS_cont : ∀ N : ℕ, ContinuousOn (fun s ↦ ∑ n ∈ Finset.range N, g n s) (Set.uIcc a b) := by
    intro N; induction N with
    | zero => simpa using continuousOn_const
    | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hg_cont N)
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun s ↦ ∑' i, f i s)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ ((hS_cont N).aestronglyMeasurable measurableSet_uIcc).mono_set
        Set.uIoc_subset_uIcc)
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun s hs ↦ by
          have hs' := Set.uIoc_subset_uIcc hs
          have hgn_eq : (fun n ↦ ‖g n s‖) = Function.extend e (fun i ↦ ‖f i s‖) 0 := by
            ext n; by_cases h : ∃ i : α, e i = n
            · rcases h with ⟨i, rfl⟩; simp only [g, he.extend_apply]
            · simp [g, Function.extend_apply' _ _ _ h]
          exact (hasSum_iff_tendsto_nat_of_summable_norm
            (hgn_eq.symm ▸ (summable_extend_zero he).mpr (hsum s hs'))).mp
            ((hasSum_extend_zero he).mpr (hsum s hs').of_norm.hasSum)))
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := B))).mono' hmeas
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun s hs ↦
        (norm_tsum_le_tsum_norm (hsum s (Set.uIoc_subset_uIcc hs))).trans
          (hbound s (Set.uIoc_subset_uIcc hs))))

/-- Weighted $\ell^1(\mathbb{Z}^d)$ bound for a modewise interval integral over `[0, t]`. -/
theorem weighted_tsum_norm_integral_le {d : ℕ}
    {W : (Fin d → ℤ) → ℝ} (hW0 : ∀ k, 0 ≤ W k) (e' : ℕ) (t B : ℝ)
    (E : (Fin d → ℤ) → ℝ → ℂ)
    (hint : ∀ k, IntervalIntegrable (E k) MeasureTheory.volume 0 t)
    (hsum : ∀ s ∈ Set.uIcc 0 t, Summable fun k ↦ W k ^ e' * ‖E k s‖)
    (hle : ∀ s ∈ Set.uIcc 0 t, (∑' k, W k ^ e' * ‖E k s‖) ≤ B) :
    (Summable fun k ↦ W k ^ e' * ‖∫ s in (0 : ℝ)..t, E k s‖) ∧
      (∑' k, W k ^ e' * ‖∫ s in (0 : ℝ)..t, E k s‖) ≤ B * |t| := by
  have hnn : ∀ k, 0 ≤ W k ^ e' * ‖∫ s in (0 : ℝ)..t, E k s‖ := fun k ↦
    mul_nonneg (pow_nonneg (hW0 k) _) (norm_nonneg _)
  have hfin : ∀ F : Finset (Fin d → ℤ),
      (∑ k ∈ F, W k ^ e' * ‖∫ s in (0 : ℝ)..t, E k s‖) ≤ B * |t| := fun F ↦ by
    have hpt : ∀ s ∈ Set.uIcc 0 t, ‖∑ k ∈ F, W k ^ e' * ‖E k s‖‖ ≤ B := fun s hs ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (pow_nonneg (hW0 k) _) (norm_nonneg _))]
      exact ((hsum s hs).sum_le_tsum F fun k _ ↦
        mul_nonneg (pow_nonneg (hW0 k) _) (norm_nonneg _)).trans (hle s hs)
    refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      intervalIntegral.norm_integral_le_abs_integral_norm (pow_nonneg (hW0 k) _)).trans ?_
    rcases le_total 0 t with ht | ht
    · have hsum_eq : (∑ k ∈ F, W k ^ e' * |∫ s in (0 : ℝ)..t, ‖E k s‖|) =
          ∑ k ∈ F, ∫ s in (0 : ℝ)..t, W k ^ e' * ‖E k s‖ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _),
            ← intervalIntegral.integral_const_mul]
      rw [hsum_eq,
        ← intervalIntegral.integral_finsetSum fun k _ ↦ (hint k).norm.const_mul (W k ^ e')]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, sub_zero] using
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun s hs ↦ hpt s (Set.uIoc_subset_uIcc hs))
    · have hsum_eq : (∑ k ∈ F, W k ^ e' * |∫ s in (0 : ℝ)..t, ‖E k s‖|) =
          ∑ k ∈ F, ∫ s in t..(0 : ℝ), W k ^ e' * ‖E k s‖ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [intervalIntegral.integral_symm, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _),
            ← intervalIntegral.integral_const_mul]
      rw [hsum_eq,
        ← intervalIntegral.integral_finsetSum fun k _ ↦ (hint k).symm.norm.const_mul (W k ^ e')]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, zero_sub, abs_neg] using
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun s hs ↦ hpt s (Set.uIcc_comm 0 t ▸ Set.uIoc_subset_uIcc hs))
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

private lemma summable_pi_prod_dep_nonneg {n : ℕ} {β : Type*}
    (g : Fin n → β → ℝ) (hg0 : ∀ i x, 0 ≤ g i x) (hgs : ∀ i, Summable (g i)) :
    Summable (fun f : Fin n → β ↦ ∏ i, g i (f i)) ∧
      (∑' f : Fin n → β, ∏ i, g i (f i)) = ∏ i, ∑' x, g i x := by
  induction n with
  | zero =>
    exact ⟨Summable.of_finite, by
      rw [tsum_fintype, Fintype.sum_unique, Fintype.prod_empty, Fintype.prod_empty]⟩
  | succ n ih =>
    let e : (Fin (n + 1) → β) ≃ β × (Fin n → β) :=
      ⟨fun f ↦ (f 0, fun i ↦ f i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ rfl⟩
    let Fp : β × (Fin n → β) → ℝ := fun p ↦ g 0 p.1 * ∏ i, g i.succ (p.2 i)
    have hih := ih (fun i ↦ g i.succ) (fun i ↦ hg0 i.succ) (fun i ↦ hgs i.succ)
    have hfun : ∀ f : Fin (n + 1) → β, (∏ i, g i (f i)) = Fp (e f) :=
      fun f ↦ by simp [Fp, e, Fin.prod_univ_succ]
    have hmul := (hgs 0).mul_of_nonneg hih.1 (hg0 0) fun f ↦
      Finset.prod_nonneg fun i _ ↦ hg0 i.succ (f i)
    refine ⟨(funext hfun : (fun f ↦ ∏ i, g i (f i)) = Fp ∘ e).symm ▸ e.summable_iff.mpr hmul, ?_⟩
    simp_rw [hfun]; rw [e.tsum_eq Fp, Summable.tsum_prod hmul]
    simp_rw [tsum_mul_left, hih.2]; rw [tsum_mul_right, Fin.prod_univ_succ]

private lemma weight_sub_sum_le_prod {d nPos nNeg : ℕ}
    {W : (Fin d → ℤ) → ℝ} {CW : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (e : ℕ) (p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ)) :
    W ((∑ i, p.1 i) - (∑ j, p.2 j)) ^ e ≤
      CW ^ ((nPos + nNeg + 3) * e) * (∏ i, W (p.1 i) ^ e) * (∏ j, W (p.2 j) ^ e) := by
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have hW0' : ∀ k, 0 ≤ W k := fun k ↦ zero_le_one.trans (hW1 k)
  have h1 := weight_sum_le_prod hCW hW1 hW0 hWadd p.1
  have h2 := weight_sum_le_prod hCW hW1 hW0 hWadd p.2
  simp only [Fintype.card_fin] at h1 h2
  have hsub : W ((∑ i, p.1 i) - (∑ j, p.2 j)) ≤
      CW ^ (nPos + nNeg + 3) * (∏ i, W (p.1 i)) * (∏ j, W (p.2 j)) := by
    rw [sub_eq_add_neg]
    have hneg := hWadd (∑ i, p.1 i) (-(∑ j, p.2 j)); rw [hWneg] at hneg
    refine hneg.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hCW0) h2 (hW0' _)
      (mul_nonneg hCW0 (mul_nonneg (pow_nonneg hCW0 _)
        (Finset.prod_nonneg fun _ _ ↦ hW0' _)))).trans_eq ?_)
    have hexp : 1 + (nPos + 1) + (nNeg + 1) = nPos + nNeg + 3 := by omega
    rw [← hexp, pow_add, pow_add, pow_one]; ring
  have hpow := pow_le_pow_left₀ (hW0' _) hsub e
  rw [mul_pow, mul_pow, ← pow_mul, ← Finset.prod_pow, ← Finset.prod_pow] at hpow
  exact hpow

private lemma tsum_fiber_le_real {α β : Type*} [DecidableEq β]
    (Φ : α → β) (b : α → ℝ) (hb0 : ∀ x, 0 ≤ b x) (hb_sum : Summable b)
    (g : β → ℝ) (hg0 : ∀ y, 0 ≤ g y)
    (hle : ∀ y, g y ≤ ∑' x, if Φ x = y then b x else 0) :
    Summable g ∧ (∑' y, g y) ≤ ∑' x, b x := by
  let eFib := Equiv.sigmaFiberEquiv Φ
  have hFb : Summable fun q ↦ b (eFib q) := eFib.summable_iff.mpr hb_sum
  have hF_sig := (summable_sigma_of_nonneg fun q ↦ hb0 (eFib q)).mp hFb
  have hle' : ∀ y, g y ≤ ∑' x : { x // Φ x = y }, b x.1 := fun y ↦
    (hle y).trans_eq ((tsum_subtype { x | Φ x = y } b).trans
      (tsum_congr fun x ↦ by by_cases h : Φ x = y <;> simp [h])).symm
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg0 hle' hF_sig.2
  exact ⟨hg_sum, (hg_sum.tsum_le_tsum hle' hF_sig.2).trans_eq
    ((hFb.tsum_sigma' hF_sig.1).symm.trans (eFib.tsum_eq b))⟩

/-- Weighted $\ell^1(\mathbb{Z}^d)$ algebra estimate for `convTerm`. -/
theorem convTerm_weighted_l1_le {d nPos nNeg : ℕ}
    {W : (Fin d → ℤ) → ℝ} {CW : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (e : ℕ) (v : Fin nPos → (Fin d → ℤ) → ℂ) (w : Fin nNeg → (Fin d → ℤ) → ℂ)
    (A : Fin nPos → ℝ) (B : Fin nNeg → ℝ)
    (hv_sum : ∀ i, Summable fun k ↦ W k ^ e * ‖v i k‖)
    (hv_le : ∀ i, (∑' k, W k ^ e * ‖v i k‖) ≤ A i)
    (hw_sum : ∀ j, Summable fun k ↦ W k ^ e * ‖w j k‖)
    (hw_le : ∀ j, (∑' k, W k ^ e * ‖w j k‖) ≤ B j) :
    (∀ k, (Summable fun p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) ↦
        ‖if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
          (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j))) else 0‖) ∧
      (∑' p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ),
        ‖if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
          (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j))) else 0‖) ≤
        (∏ i, A i) * (∏ j, B j)) ∧
    (Summable fun k ↦ W k ^ e * ‖convTerm nPos nNeg v w k‖) ∧
    (∑' k, W k ^ e * ‖convTerm nPos nNeg v w k‖) ≤
      CW ^ ((nPos + nNeg + 3) * e) * (∏ i, A i) * (∏ j, B j) := by
  classical
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have hW0' : ∀ k, 0 ≤ W k := fun k ↦ zero_le_one.trans (hW1 k)
  let gv : Fin nPos → (Fin d → ℤ) → ℝ := fun i k ↦ W k ^ e * ‖v i k‖
  let gw : Fin nNeg → (Fin d → ℤ) → ℝ := fun j k ↦ W k ^ e * ‖w j k‖
  have hgv0 : ∀ i k, 0 ≤ gv i k := fun i k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _)
  have hgw0 : ∀ j k, 0 ≤ gw j k := fun j k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _)
  have hpi_v := summable_pi_prod_dep_nonneg gv hgv0 hv_sum
  have hpi_w := summable_pi_prod_dep_nonneg gw hgw0 hw_sum
  have hprod_sum : Summable fun p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) ↦
      (∏ i, gv i (p.1 i)) * (∏ j, gw j (p.2 j)) :=
    hpi_v.1.mul_of_nonneg hpi_w.1 (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hgv0 i _)
      (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hgw0 j _)
  have hprod_tsum : (∑' p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ),
      (∏ i, gv i (p.1 i)) * (∏ j, gw j (p.2 j))) ≤ (∏ i, A i) * (∏ j, B j) := by
    rw [Summable.tsum_prod hprod_sum]; simp_rw [tsum_mul_left, hpi_w.2]
    rw [tsum_mul_right, hpi_v.2]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg (hgv0 i)) fun i _ ↦ hv_le i)
      (Finset.prod_le_prod₀ (fun j _ ↦ tsum_nonneg (hgw0 j)) fun j _ ↦ hw_le j)
      (Finset.prod_nonneg fun j _ ↦ tsum_nonneg (hgw0 j))
      (Finset.prod_nonneg fun i _ ↦ (tsum_nonneg (hgv0 i)).trans (hv_le i))
  let Φ : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) → Fin d → ℤ :=
    fun p ↦ (∑ i, p.1 i) - (∑ j, p.2 j)
  let b : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) → ℝ := fun p ↦
    W (Φ p) ^ e * ‖(∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j)))‖
  have hb_le : ∀ p, b p ≤
      CW ^ ((nPos + nNeg + 3) * e) * ((∏ i, gv i (p.1 i)) * (∏ j, gw j (p.2 j))) := fun p ↦ by
    dsimp only [b, gv, gw]; rw [norm_mul, norm_prod, norm_prod]; simp_rw [norm_star]
    refine (mul_le_mul_of_nonneg_right (weight_sub_sum_le_prod hCW hW1 hW0 hWneg hWadd e p)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  have hb_sum : Summable b := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (pow_nonneg (hW0' _) _) (norm_nonneg _)) hb_le (hprod_sum.mul_left _)
  have hinner : ∀ k, (Summable fun p ↦
        ‖if Φ p = k then (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j))) else 0‖) ∧
      (∑' p, ‖if Φ p = k then (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j))) else 0‖) ≤
        (∏ i, A i) * (∏ j, B j) := fun k ↦ by
    have hdom : ∀ p, ‖if Φ p = k then (∏ i, v i (p.1 i)) * (∏ j, star (w j (p.2 j))) else 0‖ ≤
        (∏ i, gv i (p.1 i)) * (∏ j, gw j (p.2 j)) := fun p ↦ by
      split_ifs
      · dsimp only [gv, gw]; rw [norm_mul, norm_prod, norm_prod]; simp_rw [norm_star]
        exact mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
            le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hW1 _)))
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
            le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hW1 _)))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ hgv0 i _)
      · rw [norm_zero]
        exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hgv0 i _)
          (Finset.prod_nonneg fun j _ ↦ hgw0 j _)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hprod_sum
    exact ⟨hs, (hs.tsum_le_tsum hdom hprod_sum).trans hprod_tsum⟩
  have hfib := tsum_fiber_le_real Φ b (fun _ ↦ mul_nonneg (pow_nonneg (hW0' _) _) (norm_nonneg _))
    hb_sum (fun k ↦ W k ^ e * ‖convTerm nPos nNeg v w k‖)
    (fun k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _)) fun k ↦
      ((mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hinner k).1)
        (pow_nonneg (hW0' _) _)).trans_eq tsum_mul_left.symm).trans_eq
        (tsum_congr fun p ↦ by by_cases h : Φ p = k <;> simp [h, b])
  refine ⟨hinner, hfib.1, hfib.2.trans ((hb_sum.tsum_le_tsum hb_le (hprod_sum.mul_left _)).trans
    ((tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hprod_tsum (pow_nonneg hCW0 _))).trans_eq
      (by ring)))⟩

private lemma prod_sub_prod_eq_sum {n : ℕ} (a b : Fin n → ℂ) :
    (∏ i, a i) - (∏ i, b i) =
      ∑ l : Fin n, ∏ i : Fin n, if i < l then b i else if i = l then a i - b i else a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h0 : (∏ i : Fin (n + 1),
        if i < (0 : Fin (n + 1)) then b i else if i = 0 then a i - b i else a i) =
        (a 0 - b 0) * ∏ i : Fin n, a i.succ := by
      rw [Fin.prod_univ_succ]; simp [Fin.succ_ne_zero]
    have htail : (∑ l : Fin n, ∏ i : Fin (n + 1),
        if i < l.succ then b i else if i = l.succ then a i - b i else a i) =
        b 0 * ∑ l : Fin n, ∏ i : Fin n,
          if i < l then b i.succ else if i = l then a i.succ - b i.succ else a i.succ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Fin.prod_univ_succ]; simp only [Fin.succ_pos, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [h0, htail, ← ih (fun i ↦ a i.succ) (fun i ↦ b i.succ)]; ring

/-- Weighted $\ell^1(\mathbb{Z}^d)$ Lipschitz estimate for `convProd`. -/
theorem convProd_sub_weighted_l1_le {d nPos nNeg : ℕ}
    {W : (Fin d → ℤ) → ℝ} {CW : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (e : ℕ) {u v : (Fin d → ℤ) → ℂ} {M D : ℝ}
    (hu_sum : Summable fun k ↦ W k ^ e * ‖u k‖) (hu_le : (∑' k, W k ^ e * ‖u k‖) ≤ M)
    (hv_sum : Summable fun k ↦ W k ^ e * ‖v k‖) (hv_le : (∑' k, W k ^ e * ‖v k‖) ≤ M)
    (huv_sum : Summable fun k ↦ W k ^ e * ‖u k - v k‖)
    (huv_le : (∑' k, W k ^ e * ‖u k - v k‖) ≤ D) :
    (Summable fun k ↦ W k ^ e * ‖convProd nPos nNeg u k - convProd nPos nNeg v k‖) ∧
      (∑' k, W k ^ e * ‖convProd nPos nNeg u k - convProd nPos nNeg v k‖) ≤
        ((nPos + nNeg : ℝ) * CW ^ ((nPos + nNeg + 3) * e) * M ^ (nPos + nNeg - 1)) * D := by
  classical
  have hW0' : ∀ k, 0 ≤ W k := fun k ↦ zero_le_one.trans (hW1 k)
  let slot : ∀ {m : ℕ}, Fin m → Fin m → (Fin d → ℤ) → ℂ := fun l i ↦
    if i < l then v else if i = l then (fun k ↦ u k - v k) else u
  have hslot_sum : ∀ {m : ℕ} (l i : Fin m), Summable fun k ↦ W k ^ e * ‖slot l i k‖ :=
    fun l i ↦ by dsimp only [slot]; split_ifs <;> assumption
  have hslot_le : ∀ {m : ℕ} (l i : Fin m),
      (∑' k, W k ^ e * ‖slot l i k‖) ≤ if i = l then D else M := fun l i ↦ by
    dsimp only [slot]; split_ifs with h1 h2
    · exact absurd h2 (ne_of_lt h1)
    · exact hv_le
    · exact huv_le
    · exact hu_le
  have hpos_s := fun l : Fin nPos ↦
    convTerm_weighted_l1_le (nPos := nPos) (nNeg := nNeg) hCW hW1 hW0 hWneg hWadd e
      (slot l) (fun _ ↦ u) (fun i ↦ if i = l then D else M) (fun _ ↦ M)
      (hslot_sum l) (hslot_le l) (fun _ ↦ hu_sum) (fun _ ↦ hu_le)
  have hneg_s := fun l : Fin nNeg ↦
    convTerm_weighted_l1_le (nPos := nPos) (nNeg := nNeg) hCW hW1 hW0 hWneg hWadd e
      (fun _ ↦ v) (slot l) (fun _ ↦ M) (fun j ↦ if j = l then D else M)
      (fun _ ↦ hv_sum) (fun _ ↦ hv_le) (hslot_sum l) (hslot_le l)
  have hu_c := convTerm_weighted_l1_le (nPos := nPos) (nNeg := nNeg) hCW hW1 hW0 hWneg hWadd e
    (fun _ ↦ u) (fun _ ↦ u) (fun _ ↦ M) (fun _ ↦ M)
    (fun _ ↦ hu_sum) (fun _ ↦ hu_le) (fun _ ↦ hu_sum) (fun _ ↦ hu_le)
  have hv_c := convTerm_weighted_l1_le (nPos := nPos) (nNeg := nNeg) hCW hW1 hW0 hWneg hWadd e
    (fun _ ↦ v) (fun _ ↦ v) (fun _ ↦ M) (fun _ ↦ M)
    (fun _ ↦ hv_sum) (fun _ ↦ hv_le) (fun _ ↦ hv_sum) (fun _ ↦ hv_le)
  have hdecomp : ∀ k, convProd nPos nNeg u k - convProd nPos nNeg v k =
      (∑ l : Fin nPos, convTerm nPos nNeg (slot l) (fun _ ↦ u) k) +
      (∑ l : Fin nNeg, convTerm nPos nNeg (fun _ ↦ v) (slot l) k) := fun k ↦ by
    rw [convProd_def, convProd_def, ← (hu_c.1 k).1.of_norm.tsum_sub (hv_c.1 k).1.of_norm]
    simp only [convTerm]
    rw [← Summable.tsum_finsetSum fun l _ ↦ ((hpos_s l).1 k).1.of_norm,
      ← Summable.tsum_finsetSum fun l _ ↦ ((hneg_s l).1 k).1.of_norm,
      ← Summable.tsum_add (summable_sum fun l _ ↦ ((hpos_s l).1 k).1.of_norm)
        (summable_sum fun l _ ↦ ((hneg_s l).1 k).1.of_norm)]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : (∑ i, p.1 i) - (∑ j, p.2 j) = k
    · simp only [hp, ↓reduceIte]
      have hpos_eq : (∑ l : Fin nPos, (∏ i, slot l i (p.1 i)) * ∏ j, star (u (p.2 j))) =
          ((∏ i, u (p.1 i)) - (∏ i, v (p.1 i))) * ∏ j, star (u (p.2 j)) := by
        rw [← Finset.sum_mul, prod_sub_prod_eq_sum]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [slot]; split_ifs <;> rfl
      have hneg_eq : (∑ l : Fin nNeg, (∏ i, v (p.1 i)) * ∏ j, star (slot l j (p.2 j))) =
          (∏ i, v (p.1 i)) * ((∏ j, star (u (p.2 j))) - (∏ j, star (v (p.2 j)))) := by
        rw [← Finset.mul_sum, prod_sub_prod_eq_sum]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [slot]; split_ifs <;> simp
      rw [hpos_eq, hneg_eq]; ring
    · simp [hp]
  have hdom : ∀ k, W k ^ e * ‖convProd nPos nNeg u k - convProd nPos nNeg v k‖ ≤
      (∑ l : Fin nPos, W k ^ e * ‖convTerm nPos nNeg (slot l) (fun _ ↦ u) k‖) +
      (∑ l : Fin nNeg, W k ^ e * ‖convTerm nPos nNeg (fun _ ↦ v) (slot l) k‖) := fun k ↦ by
    rw [hdecomp k, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)))
      (pow_nonneg (hW0' k) _)
  have hsum_pos : Summable fun k ↦ ∑ l : Fin nPos,
      W k ^ e * ‖convTerm nPos nNeg (slot l) (fun _ ↦ u) k‖ :=
    summable_sum fun l _ ↦ (hpos_s l).2.1
  have hsum_neg : Summable fun k ↦ ∑ l : Fin nNeg,
      W k ^ e * ‖convTerm nPos nNeg (fun _ ↦ v) (slot l) k‖ :=
    summable_sum fun l _ ↦ (hneg_s l).2.1
  have hsum_rhs := hsum_pos.add hsum_neg
  have hsum_lhs := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (hW0' k) _) (norm_nonneg _)) hdom hsum_rhs
  have hprod_fin : ∀ {m : ℕ} (l : Fin m),
      (∏ i : Fin m, if i = l then D else M) = D * M ^ (m - 1) := fun {m} l ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_erase.mp hi).1, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine ⟨hsum_lhs, ((hsum_lhs.tsum_le_tsum hdom hsum_rhs).trans_eq (by
    rw [Summable.tsum_add hsum_pos hsum_neg,
      Summable.tsum_finsetSum fun l _ ↦ (hpos_s l).2.1,
      Summable.tsum_finsetSum fun l _ ↦ (hneg_s l).2.1])).trans ?_⟩
  refine (add_le_add
    (Finset.sum_le_sum fun l _ ↦ by
      simpa only [hprod_fin l, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (hpos_s l).2.2)
    (Finset.sum_le_sum fun l _ ↦ by
      simpa only [hprod_fin l, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (hneg_s l).2.2)).trans_eq ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hp : (nPos : ℝ) * (CW ^ ((nPos + nNeg + 3) * e) * (D * M ^ (nPos - 1)) * M ^ nNeg) =
      (nPos : ℝ) * CW ^ ((nPos + nNeg + 3) * e) * M ^ (nPos + nNeg - 1) * D := by
    cases nPos with
    | zero => simp
    | succ k =>
      have : k + nNeg = k + 1 + nNeg - 1 := by omega
      simp only [Nat.add_sub_cancel, ← this, pow_add]; ring
  have hn : (nNeg : ℝ) * (CW ^ ((nPos + nNeg + 3) * e) * M ^ nPos * (D * M ^ (nNeg - 1))) =
      (nNeg : ℝ) * CW ^ ((nPos + nNeg + 3) * e) * M ^ (nPos + nNeg - 1) * D := by
    cases nNeg with
    | zero => simp
    | succ k =>
      have : nPos + k = nPos + (k + 1) - 1 := by omega
      simp only [Nat.add_sub_cancel, ← this, pow_add]; ring
  rw [hp, hn]; ring

/-! ### 3. Duhamel Picard recurrence -/

/-- All tuples of child orders `(p, q)` summing to `m`. -/
def orderSplits (nPos nNeg m : ℕ) : Finset ((Fin nPos → ℕ) × (Fin nNeg → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin nPos ↦ Finset.range (m + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin nNeg ↦ Finset.range (m + 1))).filter
    fun pq ↦ (∑ i, pq.1 i) + (∑ j, pq.2 j) = m

@[simp]
theorem mem_orderSplits {nPos nNeg m : ℕ} {pq : (Fin nPos → ℕ) × (Fin nNeg → ℕ)} :
    pq ∈ orderSplits nPos nNeg m ↔ (∑ i, pq.1 i) + (∑ j, pq.2 j) = m := by
  simp only [orderSplits, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro h
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have := Finset.single_le_sum (f := pq.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  · have := Finset.single_le_sum (f := pq.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega

private lemma sum_planarShapesOfOrd_succ {nPos nNeg : ℕ} {β : Type*} [AddCommMonoid β]
    (m : ℕ) (f : PlanarShape nPos nNeg → β) :
    (∑ π ∈ planarShapesOfOrd nPos nNeg (m + 1), f π) =
      ∑ pq ∈ orderSplits nPos nNeg m,
        ∑ ch ∈ (Fintype.piFinset fun i ↦ planarShapesOfOrd nPos nNeg (pq.1 i)) ×ˢ
            (Fintype.piFinset fun j ↦ planarShapesOfOrd nPos nNeg (pq.2 j)),
          f (PlanarShape.node ch.1 ch.2) := by
  symm
  rw [Finset.sum_sigma' (orderSplits nPos nNeg m)
    (fun pq ↦ (Fintype.piFinset fun i ↦ planarShapesOfOrd nPos nNeg (pq.1 i)) ×ˢ
      (Fintype.piFinset fun j ↦ planarShapesOfOrd nPos nNeg (pq.2 j)))
    (fun _ ch ↦ f (PlanarShape.node ch.1 ch.2))]
  refine Finset.sum_nbij (fun x ↦ PlanarShape.node x.2.1 x.2.2) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun π hπ ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, mem_orderSplits, Finset.mem_product, Fintype.mem_piFinset,
      mem_planarShapesOfOrd] at hx ⊢
    rw [PlanarShape.ord_node, Finset.sum_congr rfl fun i _ ↦ hx.2.1 i,
      Finset.sum_congr rfl fun j _ ↦ hx.2.2 j, add_assoc, hx.1]; omega
  · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Fintype.mem_piFinset,
      mem_planarShapesOfOrd] at hx₁ hx₂
    have hch : x₁.2.1 = x₂.2.1 ∧ x₁.2.2 = x₂.2.2 := PlanarShape.node.injEq _ _ _ _ ▸ heq
    have hpq : x₁.1 = x₂.1 := Prod.ext
      (funext fun i ↦ by rw [← hx₁.2.1 i, hch.1, hx₂.2.1 i])
      (funext fun j ↦ by rw [← hx₁.2.2 j, hch.2, hx₂.2.2 j])
    exact Sigma.ext hpq (heq_of_eq (Prod.ext hch.1 hch.2))
  · rw [Finset.mem_coe, mem_planarShapesOfOrd] at hπ
    cases π with
    | single => simp [PlanarShape.ord_single] at hπ
    | node posCh negCh =>
      refine ⟨⟨(fun i ↦ (posCh i).ord, fun j ↦ (negCh j).ord), (posCh, negCh)⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, mem_orderSplits, Finset.mem_product,
        Fintype.mem_piFinset, mem_planarShapesOfOrd, implies_true, and_self, and_true]
      rw [PlanarShape.ord_node] at hπ; omega

/-- Interval integrability of `s ↦ exp (I * s * ω (.t2, a) k) * convTerm ...`. -/
theorem intervalIntegrable_exp_mul_convTerm {d nPos nNeg : ℕ}
    {W : (Fin d → ℤ) → ℝ} {CW : ℝ}
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (e : ℕ) (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (a : EdgeParity) (k : Fin d → ℤ) (t : ℝ)
    (v : Fin nPos → ℝ → (Fin d → ℤ) → ℂ) (w : Fin nNeg → ℝ → (Fin d → ℤ) → ℂ)
    (A : Fin nPos → ℝ) (B : Fin nNeg → ℝ)
    (hv_cont : ∀ i q, ContinuousOn (fun s ↦ v i s q) (Set.uIcc 0 t))
    (hw_cont : ∀ j q, ContinuousOn (fun s ↦ w j s q) (Set.uIcc 0 t))
    (hv_sum : ∀ i, ∀ s ∈ Set.uIcc 0 t, Summable fun q ↦ W q ^ e * ‖v i s q‖)
    (hv_le : ∀ i, ∀ s ∈ Set.uIcc 0 t, (∑' q, W q ^ e * ‖v i s q‖) ≤ A i)
    (hw_sum : ∀ j, ∀ s ∈ Set.uIcc 0 t, Summable fun q ↦ W q ^ e * ‖w j s q‖)
    (hw_le : ∀ j, ∀ s ∈ Set.uIcc 0 t, (∑' q, W q ^ e * ‖w j s q‖) ≤ B j) :
    IntervalIntegrable (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
      convTerm nPos nNeg (fun i ↦ v i s) (fun j ↦ w j s) k) MeasureTheory.volume 0 t := by
  have heq : (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
      convTerm nPos nNeg (fun i ↦ v i s) (fun j ↦ w j s) k) =
      fun s : ℝ ↦ ∑' p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ),
        Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, a) k : ℂ)) *
          if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
            (∏ i, v i s (p.1 i)) * (∏ j, star (w j s (p.2 j))) else 0 :=
    funext fun _ ↦ tsum_mul_left.symm
  rw [heq]
  have hconv := fun s hs ↦ (convTerm_weighted_l1_le hCW hW1 hW0 hWneg hWadd e
    (fun i ↦ v i s) (fun j ↦ w j s) A B (fun i ↦ hv_sum i s hs) (fun i ↦ hv_le i s hs)
    (fun j ↦ hw_sum j s hs) (fun j ↦ hw_le j s hs)).1 k
  refine intervalIntegrable_tsum_of_continuousOn_of_bound (B := (∏ i, A i) * (∏ j, B j))
    (fun p ↦ by
      split_ifs
      · exact ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul
            continuous_const)).continuousOn).mul
          ((continuousOn_finsetProd _ fun i _ ↦ hv_cont i _).mul
            (continuousOn_finsetProd _ fun j _ ↦ Complex.continuous_conj.comp_continuousOn
              (hw_cont j _)))
      · simpa using continuousOn_const)
    (fun s hs ↦ by
      simpa only [norm_mul, norm_exp_I_mul_real, one_mul] using (hconv s hs).1)
    (fun s hs ↦ by
      simpa only [norm_mul, norm_exp_I_mul_real, one_mul] using (hconv s hs).2)

/-- Duhamel integral recurrence for the order-`m + 1` planar tree sum `planarTermOrd`. -/
theorem planarTermOrd_succ_eq_integral {d nPos nNeg r : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : DispersiveSymmetry ω μ)
    (hCW : 1 ≤ CW) (hW1 : ∀ k, 1 ≤ W k) (hW0 : W 0 ≤ CW) (hWneg : ∀ k, W (-k) = W k)
    (hWadd : ∀ k₁ k₂, W (k₁ + k₂) ≤ CW * W k₁ * W k₂)
    (hCμ : 0 ≤ Cμ) (hμ : ∀ a k, ‖μ a k‖ ≤ Cμ * W k)
    {u₀ : (Fin d → ℤ) → ℂ}
    (hu₀_sum : Summable fun k ↦ W k ^ (r + 1) * ‖u₀ k‖)
    (hu₀_le : (∑' k, W k ^ (r + 1) * ‖u₀ k‖) ≤ M)
    (m : ℕ) (hm : m + 1 ≤ r) (k : Fin d → ℤ) (t : ℝ) :
    planarTermOrd nPos nNeg ω μ .pos (m + 1) k t u₀ =
      -Complex.I * μ .pos k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ)) *
        ∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            ∑ pq ∈ orderSplits nPos nNeg m,
              convTerm nPos nNeg
                (fun i k' ↦ planarTermOrd nPos nNeg ω μ .pos (pq.1 i) k' s u₀)
                (fun j k' ↦ planarTermOrd nPos nNeg ω μ .pos (pq.2 j) k' s u₀) k := by
  classical
  have hM : 0 ≤ M := (tsum_nonneg fun q ↦
    mul_nonneg (pow_nonneg (zero_le_one.trans (hW1 q)) _) (norm_nonneg _)).trans hu₀_le
  have hpi_b : ∀ (π : PlanarShape nPos nNeg), π.ord ≤ r → ∀ s ∈ Set.uIcc 0 t,
      (Summable fun q ↦ W q ^ 0 * ‖planarTerm nPos nNeg ω μ .pos π q s u₀‖) ∧
        (∑' q, W q ^ 0 * ‖planarTerm nPos nNeg ω μ .pos π q s u₀‖) ≤
          |t| ^ π.ord * Cμ ^ π.ord * CW ^ ((nPos + nNeg + 3) * π.ord * π.ord) *
            M ^ Fintype.card π.Leaf := fun π hπ s hs ↦ by
    have hb := planarTerm_mode_summable (ω := ω) (μ := μ) hCW hW1 hW0 hWneg hWadd hCμ hμ
      hu₀_sum hu₀_le .pos π 0 (by omega) s
    refine ⟨hb.2.1, hb.2.2.trans ?_⟩
    simp only [zero_add]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg s) (abs_le_of_mem_uIcc_zero hs) _)
      (mul_nonneg (mul_nonneg (pow_nonneg hCμ _) (pow_nonneg (zero_le_one.trans hCW) _))
        (pow_nonneg hM _))).trans_eq (by ring)
  rw [planarTermOrd_def, sum_planarShapesOfOrd_succ]
  have hstep : ∀ pq ∈ orderSplits nPos nNeg m,
      ∀ ch ∈ (Fintype.piFinset fun i ↦ planarShapesOfOrd nPos nNeg (pq.1 i)) ×ˢ
          (Fintype.piFinset fun j ↦ planarShapesOfOrd nPos nNeg (pq.2 j)),
        planarTerm nPos nNeg ω μ .pos (PlanarShape.node ch.1 ch.2) k t u₀ =
          -Complex.I * μ .pos k * Complex.exp (Complex.I * (t : ℂ) * (ω (.t1, .pos) k : ℂ)) *
            ∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
              convTerm nPos nNeg (fun i q ↦ planarTerm nPos nNeg ω μ .pos (ch.1 i) q s u₀)
                (fun j q ↦ planarTerm nPos nNeg ω μ .pos (ch.2 j) q s u₀) k :=
      fun pq hpq ch hch ↦ by
    simp only [mem_orderSplits, Finset.mem_product, Fintype.mem_piFinset,
      mem_planarShapesOfOrd] at hpq hch
    have hord : (PlanarShape.node ch.1 ch.2).ord ≤ r := by
      rw [PlanarShape.ord_node, Finset.sum_congr rfl fun i _ ↦ hch.1 i,
        Finset.sum_congr rfl fun j _ ↦ hch.2 j, add_assoc, hpq]; omega
    rw [planarTerm_node_eq_integral hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum .pos ch.1 ch.2 hord k t]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
      congr 1; exact tsum_congr fun p ↦ by
        split_ifs
        · congr 1; exact Finset.prod_congr rfl fun j _ ↦ planarTerm_flip nPos nNeg hsym .pos _ _ _ _
        · rfl
  rw [Finset.sum_congr rfl fun pq hpq ↦ Finset.sum_congr rfl fun ch hch ↦ hstep pq hpq ch hch]
  simp_rw [← Finset.mul_sum]; congr 1
  have hint_ch : ∀ pq ∈ orderSplits nPos nNeg m,
      ∀ ch ∈ (Fintype.piFinset fun i ↦ planarShapesOfOrd nPos nNeg (pq.1 i)) ×ˢ
          (Fintype.piFinset fun j ↦ planarShapesOfOrd nPos nNeg (pq.2 j)),
        IntervalIntegrable (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
          convTerm nPos nNeg (fun i q ↦ planarTerm nPos nNeg ω μ .pos (ch.1 i) q s u₀)
            (fun j q ↦ planarTerm nPos nNeg ω μ .pos (ch.2 j) q s u₀) k)
          MeasureTheory.volume 0 t := fun pq hpq ch hch ↦ by
    simp only [mem_orderSplits, Finset.mem_product, Fintype.mem_piFinset,
      mem_planarShapesOfOrd] at hpq hch
    have hi : ∀ i, (ch.1 i).ord ≤ r := fun i ↦ by
      have := Finset.single_le_sum (f := pq.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hch.1 i]; omega
    have hj : ∀ j, (ch.2 j).ord ≤ r := fun j ↦ by
      have := Finset.single_le_sum (f := pq.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rw [hch.2 j]; omega
    exact intervalIntegrable_exp_mul_convTerm hCW hW1 hW0 hWneg hWadd 0 ω .pos k t
      (fun i s q ↦ planarTerm nPos nNeg ω μ .pos (ch.1 i) q s u₀)
      (fun j s q ↦ planarTerm nPos nNeg ω μ .pos (ch.2 j) q s u₀)
      (fun i ↦ |t| ^ (ch.1 i).ord * Cμ ^ (ch.1 i).ord *
        CW ^ ((nPos + nNeg + 3) * (ch.1 i).ord * (ch.1 i).ord) * M ^ Fintype.card (ch.1 i).Leaf)
      (fun j ↦ |t| ^ (ch.2 j).ord * Cμ ^ (ch.2 j).ord *
        CW ^ ((nPos + nNeg + 3) * (ch.2 j).ord * (ch.2 j).ord) * M ^ Fintype.card (ch.2 j).Leaf)
      (fun i q ↦ (continuous_planarTerm hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum .pos (ch.1 i)
        (hi i) q).continuousOn)
      (fun j q ↦ (continuous_planarTerm hCW hW1 hW0 hWneg hWadd hCμ hμ hu₀_sum .pos (ch.2 j)
        (hj j) q).continuousOn)
      (fun i s hs ↦ (hpi_b (ch.1 i) (hi i) s hs).1) (fun i s hs ↦ (hpi_b (ch.1 i) (hi i) s hs).2)
      (fun j s hs ↦ (hpi_b (ch.2 j) (hj j) s hs).1) (fun j s hs ↦ (hpi_b (ch.2 j) (hj j) s hs).2)
  rw [Finset.sum_congr rfl fun pq hpq ↦ (intervalIntegral.integral_finsetSum (hint_ch pq hpq)).symm]
  rw [← intervalIntegral.integral_finsetSum fun pq hpq ↦ by
    have h := IntervalIntegrable.sum _ (hint_ch pq hpq)
    simpa only [Finset.sum_fn] using h]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  simp only [mem_orderSplits] at hpq
  have hi_le : ∀ i, pq.1 i ≤ r := fun i ↦ by
    have := Finset.single_le_sum (f := pq.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  have hj_le : ∀ j, pq.2 j ≤ r := fun j ↦ by
    have := Finset.single_le_sum (f := pq.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
  have hch_sum : ∀ ch ∈ (Fintype.piFinset fun i ↦ planarShapesOfOrd nPos nNeg (pq.1 i)) ×ˢ
      (Fintype.piFinset fun j ↦ planarShapesOfOrd nPos nNeg (pq.2 j)),
      Summable fun p : (Fin nPos → Fin d → ℤ) × (Fin nNeg → Fin d → ℤ) ↦
        if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
          (∏ i, planarTerm nPos nNeg ω μ .pos (ch.1 i) (p.1 i) s u₀) *
            (∏ j, star (planarTerm nPos nNeg ω μ .pos (ch.2 j) (p.2 j) s u₀))
        else 0 := fun ch hch ↦ by
    simp only [Finset.mem_product, Fintype.mem_piFinset, mem_planarShapesOfOrd] at hch
    exact ((convTerm_weighted_l1_le hCW hW1 hW0 hWneg hWadd 0
      (fun i q ↦ planarTerm nPos nNeg ω μ .pos (ch.1 i) q s u₀)
      (fun j q ↦ planarTerm nPos nNeg ω μ .pos (ch.2 j) q s u₀)
      (fun i ↦ |t| ^ (ch.1 i).ord * Cμ ^ (ch.1 i).ord *
        CW ^ ((nPos + nNeg + 3) * (ch.1 i).ord * (ch.1 i).ord) * M ^ Fintype.card (ch.1 i).Leaf)
      (fun j ↦ |t| ^ (ch.2 j).ord * Cμ ^ (ch.2 j).ord *
        CW ^ ((nPos + nNeg + 3) * (ch.2 j).ord * (ch.2 j).ord) * M ^ Fintype.card (ch.2 j).Leaf)
      (fun i ↦ (hpi_b (ch.1 i) (hch.1 i ▸ hi_le i) s hs).1)
      (fun i ↦ (hpi_b (ch.1 i) (hch.1 i ▸ hi_le i) s hs).2)
      (fun j ↦ (hpi_b (ch.2 j) (hch.2 j ▸ hj_le j) s hs).1)
      (fun j ↦ (hpi_b (ch.2 j) (hch.2 j ▸ hj_le j) s hs).2)).1 k).1.of_norm
  simp only [convTerm]; rw [← Summable.tsum_finsetSum hch_sum]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : (∑ i, p.1 i) - (∑ j, p.2 j) = k
  · simp only [hp, ↓reduceIte, planarTermOrd_def, Complex.star_def, map_sum,
      Finset.prod_univ_sum, Finset.sum_mul_sum, Finset.sum_product]
  · simp [hp]

end Papers.arxiv_2511_07838
