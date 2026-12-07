module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.YukawaTheory

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`arXiv:2504.05850v2`)

Constructs compiling genuine-carrier counterexamples under the standing hypotheses of
`gft2.tex` (`arXiv:2504.05850v2`) and records the sharp repairs
established in `GramDeterminants`, `TwoPointSphereDuality`, and `YukawaTheory`:

1. **Closing edge weight `nu01` (`gft2.tex:592`)**: the printed weight `-N_G + λ/(λ+1)` yields
   non-zero closed scaling weight `-(2λ + 1)/(λ(λ + 1))` (for example `-3/2` in $D = 4$ on
   `yukawaG2Decompleted`), whereas `nu01 D N_G = -N_G + (λ+1)/λ` gives $N(G_0) = 0$.
2. **Spin-2 sphere moment (`\label{ex2pt}`, `gft2.tex:600`)**: the printed RHS `1 / D` omits the
   metric factor $g^{\alpha_1, \alpha_2}$; for `D = 4` and `(0, 1)`, the sphere integral is `0 ≠
   1/4`.
3. **Spin-4 sphere period coefficient (`\label{ex2pt}`, `gft2.tex:610`)**: the printed formula for
   $P_{G_0, \{12, 34\}}$ omits $+ P_{G, (\{34\}, 12)} / D$; on the genuine two-edge spin-4 graph
   `spin4CounterGraph` in $D = 4$, `onePointCoeff` equals `-1/6`, whereas the 3-term formula gives
   `1/3`.
4. **Rook-Brauer polynomial degree bound (`\label{lemnondeg2}`, `gft2.tex:632`)**: the proof states
   strict `< min(|\pi_1^0|, |\pi_2^0|)` for distinct partitions with nonempty pair sets, whereas on
   `Fin 4` equality `1 = min 1 2` holds (`pairBilinPoly1_natDegree_eq_min_fin4`).
5. **Yukawa-$\phi^4$ factor identity (`fig:Y4factor`, `gft2.tex:2115`)**: the displayed formula
   prints $P_{\overline G} = P_{\overline{G_1}} P_{\overline{G_1}}$ instead of
   $P_{\overline{G_1}} P_{\overline{G_2}}$; on `factorDecompletedGraph yukawaG2Decompleted
   chain32Graph` in $D = 4$, the integral equals `1 * 4 = 4 ≠ 1 * 1`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), lines 592, 600,
610, 632, and 2115. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Erratum 1: Closing edge weight `\label{nu01}` (`gft2.tex:592`) -/

/-- The closing edge weight printed at `gft2.tex:592`: `-N_G + λ / (λ + 1)`. -/
def printedNu01 (D : ℕ) (N_G : ℝ) : ℝ :=
  -N_G + lambdaDim D / (lambdaDim D + 1)

/-- Close a two-point graph `G` by appending a scalar edge `01` of weight `w`. -/
def closeTwoPointGraphWith {Vint E I C : Type*} (w : ℝ)
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) :
    PeriodSpinGraph (Fin 2 ⊕ Vint) (Option E) I C where
  edge := Option.elim' ⟨Sum.inl 0, Sum.inl 1, w, .numerator, 0⟩ G.edge
  wiring :=
    { toFun := fun ⟨e, j⟩ ↦ match e with
        | none => Fin.elim0 j
        | some e' => G.wiring ⟨e', j⟩
      invFun := fun s ↦ ⟨some (G.wiring.symm s).1, (G.wiring.symm s).2⟩
      left_inv := fun ⟨e, j⟩ ↦ match e with
        | none => Fin.elim0 j
        | some e' =>
          congrArg (fun p : Σ e : E, Fin (G.edge e).spin ↦
            (⟨some p.1, p.2⟩ : Σ e : Option E, Fin ((Option.elim'
              ⟨Sum.inl 0, Sum.inl 1, w, .numerator, 0⟩ G.edge) e).spin))
            (G.wiring.symm_apply_apply ⟨e', j⟩)
      right_inv := fun s ↦ by simp }

/-- General failure of $N(G_0) = 0$ for the printed weight `printedNu01 D (scalingWeight D G)`
for every $D > 2$ (`gft2.tex:592`): $N(G_0) = -(2\lambda + 1) / (\lambda(\lambda + 1)) \neq 0$. -/
theorem erratum_nu01_general {Vint E I C : Type*} {D : ℕ} (hD : 2 < D)
    [Fintype Vint] [DecidableEq Vint] [Fintype E]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) :
    let G0 := closeTwoPointGraphWith (printedNu01 D (scalingWeight D G)) G
    scalingWeight D (onePointGraph G0 (Sum.inl 0)) =
      -(2 * lambdaDim D + 1) / (lambdaDim D * (lambdaDim D + 1)) ∧
    scalingWeight D (onePointGraph G0 (Sum.inl 0)) ≠ 0 := by
  intro G0
  have hlam : 0 < lambdaDim D := lambdaDim_pos hD
  have hcard : Fintype.card {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0} = Fintype.card Vint + 1 := by
    let e : {v : Fin 2 ⊕ Vint // v ≠ Sum.inl 0} ≃ Option Vint :=
      { toFun := fun ⟨v, hv⟩ ↦ match v with
          | Sum.inl 0 => False.elim (hv rfl)
          | Sum.inl 1 => none
          | Sum.inr w => some w
        invFun := fun o ↦ match o with
          | none => ⟨Sum.inl 1, by simp⟩
          | some w => ⟨Sum.inr w, by simp⟩
        left_inv := by
          rintro ⟨v, hv⟩
          match v with
          | Sum.inl 0 => exact False.elim (hv rfl)
          | Sum.inl 1 => rfl
          | Sum.inr w => rfl
        right_inv := by
          rintro (_ | w) <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_option]
  have hsum :
      (∑ e : Option E, ((onePointGraph G0 (Sum.inl 0)).edge e).weight) =
      printedNu01 D (scalingWeight D G) + ∑ e : E, (G.edge e).weight := by
    rw [Fintype.sum_option, onePointGraph_def]
    rfl
  have hsw : scalingWeight D (onePointGraph G0 (Sum.inl 0)) =
      -(2 * lambdaDim D + 1) / (lambdaDim D * (lambdaDim D + 1)) := by
    rw [scalingWeight_def, hsum, hcard, scalingWeight_def, printedNu01]
    push_cast
    field_simp [hlam.ne', (add_pos hlam zero_lt_one).ne']
    ring
  refine ⟨hsw, ?_⟩
  rw [hsw]
  have hnum : 2 * lambdaDim D + 1 ≠ 0 := by linarith
  have hden : lambdaDim D * (lambdaDim D + 1) ≠ 0 := by positivity
  exact div_ne_zero (neg_ne_zero.mpr hnum) hden

/-- Concrete $D = 4$ counterexample to `gft2.tex:592` on `yukawaG2Decompleted`: the printed weight
`printedNu01` produces $N(G_0) = -3/2 \neq 0$, whereas `closeTwoPointGraph 4 yukawaG2Decompleted`
using the sharp weight `nu01` achieves $N(G_0) = 0$. -/
theorem erratum_nu01_counterexample :
    let G0_bad := closeTwoPointGraphWith
      (printedNu01 4 (scalingWeight 4 yukawaG2Decompleted)) yukawaG2Decompleted
    scalingWeight 4 (onePointGraph G0_bad (Sum.inl 0)) = -3 / 2 ∧
    scalingWeight 4 (onePointGraph G0_bad (Sum.inl 0)) ≠ 0 ∧
    scalingWeight 4 (onePointGraph (closeTwoPointGraph 4 yukawaG2Decompleted) (Sum.inl 0)) = 0 := by
  have hgen := erratum_nu01_general (by omega : 2 < 4) yukawaG2Decompleted
  have hlam4 : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have heq : scalingWeight 4 (onePointGraph (closeTwoPointGraphWith
      (printedNu01 4 (scalingWeight 4 yukawaG2Decompleted)) yukawaG2Decompleted) (Sum.inl 0)) =
      -3 / 2 := by
    rw [hgen.1, hlam4]; norm_num
  exact ⟨heq, hgen.2,
    scalingWeight_onePointGraph_closeTwoPointGraph 4 yukawaG2Decompleted⟩

/-! ### 2. Erratum 2: Spin-2 sphere moment (`\label{ex2pt}`, `gft2.tex:600`) -/

/-- Counterexample to the spin-2 sphere moment formula printed at `gft2.tex:600`: in $D = 4$
with distinct indices `0 ≠ 1 : Fin 4`, the sphere moment is `0`, not `1 / D = 1 / 4` (the metric
factor $g^{\alpha_1,\alpha_2}$ is missing on the printed RHS). -/
theorem erratum_ex2pt_spin2_moment_counterexample :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (u : EuclideanSpace ℝ (Fin 4)) (0 : Fin 4) * (u : EuclideanSpace ℝ (Fin 4)) (1 : Fin 4)
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)))) = 0 ∧
    (0 : ℝ) ≠ 1 / (4 : ℝ) := by
  rw [integral_uniformSphereMeasure_mul_two (by omega : 1 ≤ 4) 0 1]
  norm_num

/-! ### 3. Erratum 3: Spin-4 sphere period coefficient (`\label{ex2pt}`, `gft2.tex:610`) -/

/-- Genuine two-point spin-4 graph in $D = 4$ witnessing the missing $+ P_{G, (\{34\}, 12)} / D$
term in Equation `(\ref{ex2pt})` (`gft2.tex:610`): edge `0` is a spin-2 numerator propagator
$Q^{\alpha_0, \alpha_1}_1(0, z_1)$ and edge `1` is a spin-2 differential propagator
$Q_{2; \alpha_2, \alpha_3}(0, z_1)$. -/
def spin4CounterGraph : SpinFeynmanGraph (Fin 2) Empty (Fin 2) (Fin 4) Empty where
  edge e :=
    ⟨Sum.inl 0, Sum.inl 1,
     if e = 0 then 1 else 2,
     if e = 0 then .numerator else .differential,
     2⟩
  wiring :=
    { toFun := fun ⟨e, j⟩ ↦
        if e = 0 then Sum.inl ⟨j.1, by have hj : j.1 < 2 := j.2; omega⟩
        else Sum.inl ⟨j.1 + 2, by have hj : j.1 < 2 := j.2; omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl i =>
          if h : i.1 < 2 then ⟨0, ⟨i.1, show i.1 < 2 from h⟩⟩
          else ⟨1, ⟨i.1 - 2, show i.1 - 2 < 2 by omega⟩⟩
        | Sum.inr (c, _) => c.elim
      left_inv := fun ⟨e, j⟩ ↦ by fin_cases e <;> fin_cases j <;> rfl
      right_inv := fun s ↦ match s with
        | Sum.inl i => by fin_cases i <;> rfl
        | Sum.inr (c, _) => c.elim }

private lemma spin4CounterGraph_empty_univ :
    (volume (Set.univ : Set (Empty → EuclideanSpace ℝ (Fin 4)))) = 1 := by
  change Measure.pi (fun _ ↦ volume) Set.univ = 1
  rw [Measure.pi_univ]; simp

private lemma spin4CounterGraph_twoPointIntegral (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1)
    (α : Fin 4 → Fin 4) :
    twoPointIntegral 4 spin4CounterGraph 0 u α =
      8 * (u (α 0) * u (α 1) * u (α 2) * u (α 3)) -
        2 * ((if α 2 = α 3 then (1 : ℝ) else 0) * (u (α 0) * u (α 1))) := by
  have hlam4 : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hval : ∀ (γ : Empty → Fin 4) (v : Empty → EuclideanSpace ℝ (Fin 4)),
      edgePropagator (spin4CounterGraph.edge 0).kind 4 (spin4CounterGraph.edge 0).weight
          (edgeSpinIndices spin4CounterGraph α γ 0)
          (Sum.elim ![0, u] v (spin4CounterGraph.edge 0).src)
          (Sum.elim ![0, u] v (spin4CounterGraph.edge 0).dst) *
        edgePropagator (spin4CounterGraph.edge 1).kind 4 (spin4CounterGraph.edge 1).weight
          (edgeSpinIndices spin4CounterGraph α γ 1)
          (Sum.elim ![0, u] v (spin4CounterGraph.edge 1).src)
          (Sum.elim ![0, u] v (spin4CounterGraph.edge 1).dst) =
        8 * (u (α 0) * u (α 1) * u (α 2) * u (α 3)) -
          2 * ((if α 2 = α 3 then (1 : ℝ) else 0) * (u (α 0) * u (α 1))) := fun γ v ↦ by
    have hidx0 : (edgeSpinIndices spin4CounterGraph α γ 0 : Fin 2 → Fin 4) = ![α 0, α 1] := by
      ext j; rw [edgeSpinIndices_def]; fin_cases j <;> rfl
    have hidx1 : (edgeSpinIndices spin4CounterGraph α γ 1 : Fin 2 → Fin 4) = ![α 2, α 3] := by
      ext j; rw [edgeSpinIndices_def]; fin_cases j <;> rfl
    change edgePropagator (k := 2) .numerator 4 1
        (edgeSpinIndices spin4CounterGraph α γ 0) 0 u *
      edgePropagator (k := 2) .differential 4 2
        (edgeSpinIndices spin4CounterGraph α γ 1) 0 u = _
    rw [hidx0, hidx1, edgePropagator_numerator, edgePropagator_differential,
      numPropagator_zero_unit 4 1 ![α 0, α 1] hu,
      diffPropagator_two_zero_unit 4 2 ![α 2, α 3] hu,
      Fin.prod_univ_two, hlam4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [twoPointIntegral_def, feynmanIntegral_def, Fintype.card_empty, Nat.cast_zero, mul_zero,
    Real.rpow_zero, one_mul]
  have hfn : feynmanIntegrand 4 spin4CounterGraph ![0, u] α =
      fun _ ↦ 8 * (u (α 0) * u (α 1) * u (α 2) * u (α 3)) -
        2 * ((if α 2 = α 3 then (1 : ℝ) else 0) * (u (α 0) * u (α 1))) := by
    ext v
    rw [feynmanIntegrand_def, Fintype.sum_unique, Fin.prod_univ_two]
    exact hval _ v
  rw [hfn, integral_const, Measure.real_def, spin4CounterGraph_empty_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul]

private lemma spin4CounterGraph_integrable (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (β : Fin 4 → Fin 4) :
    Integrable (feynmanIntegrand 4 spin4CounterGraph
      ![0, (u : EuclideanSpace ℝ (Fin 4))] β) := by
  have hconst : feynmanIntegrand 4 spin4CounterGraph ![0, (u : EuclideanSpace ℝ (Fin 4))] β =
      fun _ ↦ feynmanIntegrand 4 spin4CounterGraph ![0, (u : EuclideanSpace ℝ (Fin 4))] β
        Empty.elim := by
    ext v
    rw [feynmanIntegrand_def, feynmanIntegrand_def]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
    fin_cases e <;> rfl
  rw [hconst]
  exact integrable_const_iff.mpr (Or.inr ⟨by
    rw [spin4CounterGraph_empty_univ]; exact ENNReal.one_lt_top⟩)

/-- Counterexample to Equation `(\ref{ex2pt})` at spin $|\alpha| = 4$ (`gft2.tex:610`): for
`spin4CounterGraph` in $D = 4$, `twoPointCoeff 4 spin4CounterGraph u₀ p23_s01 = -2 ≠ 0`, so the
true one-point period coefficient `onePointCoeff 4 (closeTwoPointGraph 4 spin4CounterGraph) ...`
equals `-1 / 6`, whereas the printed 3-term formula yields `1 / 3`. -/
theorem erratum_ex2pt_spin4_counterexample :
    let u₀ : EuclideanSpace ℝ (Fin 4) := frameZ1 4 (by omega)
    let G0 := closeTwoPointGraph 4 spin4CounterGraph
    twoPointCoeff 4 spin4CounterGraph u₀ p23_s01 = -2 ∧
    onePointCoeff 4 G0 (Sum.inl 0) (Sum.inl 1) 1 π12_34 = -1 / 6 ∧
    twoPointCoeff 4 spin4CounterGraph u₀ p01_23 +
      twoPointCoeff 4 spin4CounterGraph u₀ p01_s23 / 4 +
      twoPointCoeff 4 spin4CounterGraph u₀ pSing4 / (4 * (4 + 2)) = 1 / 3 ∧
    (-1 / 6 : ℝ) ≠ 1 / 3 := by
  intro u₀ G0
  have hu₀ : ‖u₀‖ = 1 := norm_frameZ1 4 (by omega)
  have hD4 : 2 + Fintype.card (Fin 4) / 2 ≤ 4 := by simp
  let c : PairPartition1 (Fin 4) → ℝ := fun π ↦
    if π = pSing4 then 8 else if π = p23_s01 then -2 else 0
  have hpp_ne : ∀ {a b : PairPartition1 (Fin 4)} {i : Fin 4}, a.pair i ≠ b.pair i → a ≠ b :=
    fun hi h ↦ hi (congrArg (fun p : PairPartition1 (Fin 4) ↦ p.pair _) h)
  have hexp : ∀ α : Fin 4 → Fin 4, twoPointIntegral 4 spin4CounterGraph 0 u₀ α =
      ∑ π : PairPartition1 (Fin 4), c π * pairTensor1 ℝ u₀ π α := fun α ↦ by
    rw [spin4CounterGraph_twoPointIntegral u₀ hu₀ α, sum_pairPartition1_fin4]
    have h01_s : p01_23 ≠ pSing4 :=
      hpp_ne (i := 0) (by rw [p01_23_pair, pSing4_pair]; decide)
    have h01_p : p01_23 ≠ p23_s01 :=
      hpp_ne (i := 0) (by rw [p01_23_pair, p23_s01_pair]; decide)
    have h02_s : p02_13 ≠ pSing4 :=
      hpp_ne (i := 0) (by rw [p02_13_pair, pSing4_pair]; decide)
    have h02_p : p02_13 ≠ p23_s01 :=
      hpp_ne (i := 0) (by rw [p02_13_pair, p23_s01_pair]; decide)
    have h03_s : p03_12 ≠ pSing4 :=
      hpp_ne (i := 0) (by rw [p03_12_pair, pSing4_pair]; decide)
    have h03_p : p03_12 ≠ p23_s01 :=
      hpp_ne (i := 0) (by rw [p03_12_pair, p23_s01_pair]; decide)
    have h01s_s : p01_s23 ≠ pSing4 :=
      hpp_ne (i := 0) (by rw [p01_s23_pair, pSing4_pair]; decide)
    have h01s_p : p01_s23 ≠ p23_s01 :=
      hpp_ne (i := 0) (by rw [p01_s23_pair, p23_s01_pair]; decide)
    have h02s_s : p02_s13 ≠ pSing4 :=
      hpp_ne (i := 0) (by rw [p02_s13_pair, pSing4_pair]; decide)
    have h02s_p : p02_s13 ≠ p23_s01 :=
      hpp_ne (i := 0) (by rw [p02_s13_pair, p23_s01_pair]; decide)
    have h03s_s : p03_s12 ≠ pSing4 :=
      hpp_ne (i := 0) (by rw [p03_s12_pair, pSing4_pair]; decide)
    have h03s_p : p03_s12 ≠ p23_s01 :=
      hpp_ne (i := 0) (by rw [p03_s12_pair, p23_s01_pair]; decide)
    have h12s_s : p12_s03 ≠ pSing4 :=
      hpp_ne (i := 1) (by rw [p12_s03_pair, pSing4_pair]; decide)
    have h12s_p : p12_s03 ≠ p23_s01 :=
      hpp_ne (i := 1) (by rw [p12_s03_pair, p23_s01_pair]; decide)
    have h13s_s : p13_s02 ≠ pSing4 :=
      hpp_ne (i := 1) (by rw [p13_s02_pair, pSing4_pair]; decide)
    have h13s_p : p13_s02 ≠ p23_s01 :=
      hpp_ne (i := 1) (by rw [p13_s02_pair, p23_s01_pair]; decide)
    have h23s_s : p23_s01 ≠ pSing4 :=
      hpp_ne (i := 2) (by rw [p23_s01_pair, pSing4_pair]; decide)
    simp only [c, ↓reduceIte, h01_s, h01_p, h02_s, h02_p, h03_s, h03_p, h01s_s, h01s_p,
      h02s_s, h02s_p, h03s_s, h03s_p, h12s_s, h12s_p, h13s_s, h13s_p, h23s_s, zero_mul, add_zero,
      zero_add]
    have hpt_sing : pairTensor1 ℝ u₀ pSing4 α = u₀ (α 0) * u₀ (α 1) * u₀ (α 2) * u₀ (α 3) := by
      rw [pairTensor1_def, pairTensor_eq_ite]
      have hall : ∀ x : Fin 4, α (pSing4.pair x) = α x := fun x ↦ by rw [pSing4_pair]
      have hfix : Finset.univ.filter (fun x : Fin 4 ↦ pSing4.pair x = x) = Finset.univ := by
        ext x; simp [pSing4_pair]
      rw [ite_eq_left hall, one_mul, hfix, Fin.prod_univ_four]
    have hpt_23 : pairTensor1 ℝ u₀ p23_s01 α =
        (if α 2 = α 3 then (1 : ℝ) else 0) * (u₀ (α 0) * u₀ (α 1)) := by
      rw [pairTensor1_def, pairTensor_eq_ite]
      have hfix : Finset.univ.filter (fun x : Fin 4 ↦ p23_s01.pair x = x) = {0, 1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, p23_s01_pair]
        fin_cases x <;> decide
      have hcond : (∀ x : Fin 4, α (p23_s01.pair x) = α x) ↔ α 2 = α 3 := by
        have v0 : p23_s01.pair 0 = 0 := by rw [p23_s01_pair]; decide
        have v1 : p23_s01.pair 1 = 1 := by rw [p23_s01_pair]; decide
        have v2 : p23_s01.pair 2 = 3 := by rw [p23_s01_pair]; decide
        have v3 : p23_s01.pair 3 = 2 := by rw [p23_s01_pair]; decide
        have hfa : (∀ x : Fin 4, α (p23_s01.pair x) = α x) ↔
            α (p23_s01.pair 0) = α 0 ∧ α (p23_s01.pair 1) = α 1 ∧
              α (p23_s01.pair 2) = α 2 ∧ α (p23_s01.pair 3) = α 3 :=
          ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩,
            fun ⟨h0, h1, h2, h3⟩ x ↦ by fin_cases x <;> assumption⟩
        rw [hfa, v0, v1, v2, v3]
        exact ⟨fun ⟨_, _, h2, _⟩ ↦ h2.symm, fun h ↦ ⟨rfl, rfl, h.symm, h⟩⟩
      rw [hfix, Finset.prod_pair (by decide)]
      simp only [hcond]
    rw [hpt_sing, hpt_23]
    ring
  have hc01 : twoPointCoeff 4 spin4CounterGraph u₀ p01_23 = 0 := by
    rw [twoPointCoeff_unique hD4 spin4CounterGraph hu₀ c hexp p01_23]
    simp [c, hpp_ne (a := p01_23) (b := pSing4) (i := 0) (by rw [p01_23_pair, pSing4_pair]; decide),
      hpp_ne (a := p01_23) (b := p23_s01) (i := 0) (by rw [p01_23_pair, p23_s01_pair]; decide)]
  have hc01s : twoPointCoeff 4 spin4CounterGraph u₀ p01_s23 = 0 := by
    rw [twoPointCoeff_unique hD4 spin4CounterGraph hu₀ c hexp p01_s23]
    simp [c,
      hpp_ne (a := p01_s23) (b := pSing4) (i := 0) (by rw [p01_s23_pair, pSing4_pair]; decide),
      hpp_ne (a := p01_s23) (b := p23_s01) (i := 0) (by rw [p01_s23_pair, p23_s01_pair]; decide)]
  have hc23s : twoPointCoeff 4 spin4CounterGraph u₀ p23_s01 = -2 := by
    rw [twoPointCoeff_unique hD4 spin4CounterGraph hu₀ c hexp p23_s01]
    simp [c,
      hpp_ne (a := p23_s01) (b := pSing4) (i := 2) (by rw [p23_s01_pair, pSing4_pair]; decide)]
  have hcsing : twoPointCoeff 4 spin4CounterGraph u₀ pSing4 = 8 := by
    rw [twoPointCoeff_unique hD4 spin4CounterGraph hu₀ c hexp pSing4]
    simp [c]
  have hrep := twoPointSpherePeriodCoeff_fin4 (by omega : 4 ≤ 4) spin4CounterGraph hu₀
    spin4CounterGraph_integrable (by norm_num : (0 : ℝ) < 1)
  rw [hc01, hc01s, hc23s, hcsing] at hrep
  refine ⟨hc23s, ?_, ?_, by norm_num⟩
  · simpa [G0] using by linarith
  · rw [hc01, hc01s, hcsing]; norm_num

/-! ### 4. Erratum 4: Rook-Brauer degree bound in `\label{lemnondeg2}` (`gft2.tex:632`) -/

/-- Counterexample to the strict off-diagonal degree bound
$\deg_D \langle \pi_1, \pi_2 \rangle_1 < \min(|\pi_1^0|, |\pi_2^0|)$ stated in the proof of Lemma
`\label{lemnondeg2}` (`gft2.tex:632`): on `Fin 4`, `π₁ = ({01}, {2, 3})` and `π₂ = ({01, 23}, ∅)`
achieve equality `1 = min 1 2` (repaired in `GramDeterminants` via
`pairBilinPoly1_natDegree_lt_max_of_ne` and `two_mul_pairBilinPoly1_natDegree_lt_add_of_ne`). -/
theorem erratum_lemnondeg2_counterexample :
    ∃ π₁ π₂ : PairPartition1 (Fin 4),
      π₁ ≠ π₂ ∧ 0 < π₁.pairCount ∧ 0 < π₂.pairCount ∧
        (pairBilinPoly1 π₁ π₂).natDegree = min π₁.pairCount π₂.pairCount :=
  pairBilinPoly1_natDegree_eq_min_fin4

/-! ### 5. Erratum 5: Factorization formula `\label{fig:Y4factor}` (`gft2.tex:2115`) -/

private def chain32Edge : Fin 2 → SpinEdge (Fin 2 ⊕ Unit)
  | 0 => ⟨Sum.inl 0, Sum.inr (), 3 / 2, .numerator, 0⟩
  | 1 => ⟨Sum.inr (), Sum.inl 1, 3 / 2, .numerator, 0⟩

/-- Genuine 1-loop convergent two-point graph with one internal vertex and two scalar edges of
weight `3 / 2` in $D = 4$, giving period `4 ≠ 1`. -/
def chain32Graph : SpinFeynmanGraph (Fin 2) Unit (Fin 2) Empty Empty where
  edge := chain32Edge
  wiring :=
    { toFun := fun ⟨e, j⟩ ↦ match e with
        | 0 => Fin.elim0 j
        | 1 => Fin.elim0 j
      invFun := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim
      left_inv := fun ⟨e, j⟩ ↦ match e with
        | 0 => Fin.elim0 j
        | 1 => Fin.elim0 j
      right_inv := fun s ↦ match s with | Sum.inl i => i.elim | Sum.inr (c, _) => c.elim }

private lemma twoPointIntegral_chain32Graph {u₀ : EuclideanSpace ℝ (Fin 4)} (hu₀ : ‖u₀‖ = 1) :
    twoPointIntegral 4 chain32Graph 0 u₀ Empty.elim = 4 := by
  have hne : (0 : EuclideanSpace ℝ (Fin 4)) ≠ u₀ := fun h ↦ by
    rw [← h, norm_zero] at hu₀; exact zero_ne_one hu₀
  have hlam4 : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hconv := integral_scalar_chain_convolution (by omega : 3 ≤ 4) (ν := 3 / 2) (μ := 3 / 2)
    (by norm_num) (by norm_num) (by rw [hlam4]; norm_num) (by rw [hlam4]; norm_num)
    (by rw [hlam4]; norm_num) hne
  have hcoeff : chainConvolutionCoeff (lambdaDim 4) (3 / 2) (3 / 2) 0 0 = 4 := by
    rw [chainConvolutionCoeff_def, hlam4]
    have h12 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    norm_num
    rw [h12, Real.Gamma_add_one (by norm_num)]
    field_simp [hG]; norm_num
  have hnu : (3 / 2 : ℝ) + 3 / 2 - 1 - 1 / lambdaDim 4 = 1 := by rw [hlam4]; norm_num
  rw [hnu, numPropagator_zero_unit 4 1 Fin.elim0 hu₀, Fin.prod_univ_zero, hcoeff, mul_one] at hconv
  let eU := MeasurableEquiv.funUnique Unit (EuclideanSpace ℝ (Fin 4))
  have hmp : MeasurePreserving eU volume volume :=
    MeasureTheory.volume_preserving_funUnique Unit (EuclideanSpace ℝ (Fin 4))
  have hint_eq : (∫ v : Unit → EuclideanSpace ℝ (Fin 4),
        feynmanIntegrand 4 chain32Graph ![0, u₀] Empty.elim v) =
      ∫ y : EuclideanSpace ℝ (Fin 4),
        numPropagator 4 (3 / 2) Fin.elim0 0 y * numPropagator 4 (3 / 2) Fin.elim0 y u₀ := by
    rw [← hmp.symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [feynmanIntegrand_def, Fintype.sum_unique, Fin.prod_univ_two]
    have hsp0 : (chain32Graph.edge 0).spin = 0 := rfl
    have hsp1 : (chain32Graph.edge 1).spin = 0 := rfl
    have hk0 : (chain32Graph.edge 0).kind = .numerator := rfl
    have hw0 : (chain32Graph.edge 0).weight = 3 / 2 := rfl
    have hsrc0 : Sum.elim ![0, u₀] (eU.symm y) (chain32Graph.edge 0).src = 0 := rfl
    have hdst0 : Sum.elim ![0, u₀] (eU.symm y) (chain32Graph.edge 0).dst = y := rfl
    have hk1 : (chain32Graph.edge 1).kind = .numerator := rfl
    have hw1 : (chain32Graph.edge 1).weight = 3 / 2 := rfl
    have hsrc1 : Sum.elim ![0, u₀] (eU.symm y) (chain32Graph.edge 1).src = y := rfl
    have hdst1 : Sum.elim ![0, u₀] (eU.symm y) (chain32Graph.edge 1).dst = u₀ := rfl
    change edgePropagator _ 4 _ (edgeSpinIndices chain32Graph Empty.elim _ 0) _ _ *
        edgePropagator _ 4 _ (edgeSpinIndices chain32Graph Empty.elim _ 1) _ _ = _
    rw [hk0, hw0, hsrc0, hdst0, hk1, hw1, hsrc1, hdst1,
      edgePropagator_numerator, edgePropagator_numerator]
    by_cases h0y : (0 : EuclideanSpace ℝ (Fin 4)) = y
    · subst h0y
      rw [numPropagator_self, zero_mul]
      rw [numPropagator_def]; simp
    · by_cases hyu : y = u₀
      · subst hyu
        rw [numPropagator_self, mul_zero]
        rw [numPropagator_def, numPropagator_def]; simp
      · rw [numPropagator_of_ne 4 (3 / 2) _ h0y, numPropagator_of_ne 4 (3 / 2) _ hyu,
          numPropagator_of_ne 4 (3 / 2) Fin.elim0 h0y,
          numPropagator_of_ne 4 (3 / 2) Fin.elim0 hyu,
          Finset.prod_eq_one (fun j _ ↦ False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp0))),
          Finset.prod_eq_one (fun j _ ↦ False.elim (Nat.not_lt_zero j.1 (lt_of_lt_of_eq j.2 hsp1))),
          Fin.prod_univ_zero, hsp0, hsp1]
        simp
  rw [twoPointIntegral_def, feynmanIntegral_def, Fintype.card_unique, Nat.cast_one, mul_one,
    hint_eq]
  simpa using hconv

/-- Counterexample to the printed factor identity $P_{\overline G} = P_{\overline{G_1}}
P_{\overline{G_1}}$ (`gft2.tex:2115`): taking `H₁ = yukawaG2Decompleted` (`= 1`) and
`H₂ = chain32Graph` (`= 4`) in $D = 4$ gives `4 ≠ 1 * 1` (repaired in
`twoPointDecompletion_factor_split`). -/
theorem erratum_Y4factor_counterexample :
    let u₀ : EuclideanSpace ℝ (Fin 4) := frameZ1 4 (by omega)
    twoPointIntegral 4 (factorDecompletedGraph yukawaG2Decompleted chain32Graph) 0 u₀
        (Sum.elim Empty.elim Empty.elim) = 4 ∧
    twoPointIntegral 4 yukawaG2Decompleted 0 u₀ Empty.elim *
        twoPointIntegral 4 yukawaG2Decompleted 0 u₀ Empty.elim = 1 ∧
    (4 : ℝ) ≠ 1 := by
  intro u₀
  have hu₀ : ‖u₀‖ = 1 := norm_frameZ1 4 (by omega)
  have hsplit := twoPointDecompletion_factor_split yukawaG2Decompleted chain32Graph u₀
    Empty.elim Empty.elim
  have h1 := yukawaG2_decompleted_period_eq_one hu₀
  have h2 := twoPointIntegral_chain32Graph hu₀
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hsplit, h1, h2, one_mul]
  · rw [h1, one_mul]

end Papers.arxiv_2504_05850
end
