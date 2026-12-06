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

public import Papers.arxiv_2511_07838.AdaptiveLowRegularityScheme
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonzero-Frequency Checks, Plane-Wave, and Odd-Order KdV Witnesses for `adaptLowRegScheme`

This module provides concrete nonzero-frequency verifications and genuine-carrier joint
non-vacuity witnesses for the symbolic-leaf regularity-adaptive scheme `adaptLowRegScheme`
formalized in `AdaptiveLowRegularityScheme.lean` (`arXiv:2511.07838`, Section 5, Corollary
`main_low_schemes` and Remark `local_error_physical`), covering both even-order cubic NLS
($\sigma = 2$, $n_- = 1$) and odd-order KdV-type ($\sigma = 3$, $n_- = 0$) dispersions without
`DispersiveSymmetry`, all proved under standard Lean axioms.

## Main declarations

- `nlsCorollaShape`, `nlsCorollaSymInner`, `nlsCorollaShape_decorateSym_eq`,
  `nlsCorollaLeafEquiv`, `adaptiveSplit_nlsCorollaSymInner`: exact symbolic-leaf adaptive
  splitting $\Phi_{\mathrm{dom}} = 2|k_1|^2$ and
  $\Phi_{\mathrm{low}} = -2 k_1 \cdot (k_2 + k_3) + 2 k_2 \cdot k_3$ on the order-1 cubic NLS
  corolla for every spatial dimension $d > 0$ and arbitrary leaf frequencies $\kappa$.
- `nlsCorollaSymInner_adaptSplit_1D_sample`, `nlsCorollaSymInner_adaptSplit_1D_123_sample`,
  `nlsCorollaSymInner_adaptSplit_2D_sample`: concrete nonzero-frequency sanity checks at
  1D $(1, 0, -1)$, 1D $(1, 2, 3)$, and 2D $((1, 2), (0, 0), (0, 0))$.
- `planeNlsInit`, `planeNlsWave`, `planeNlsWave_isDuhamelSolution`,
  `planeNlsWave_weightedL1Bound`, `fourierEval_planeNlsWave`,
  `planeNlsWave_fourierEval_ne_zero`, `planeNlsWave_main_low_schemes_adaptive`,
  `planeNlsWave_local_error_physical_adaptive`: exact dispersive plane-wave solutions of 1D cubic
  NLS at arbitrary (including nonzero) Fourier modes $k_0 \in \mathbb{Z}$, jointly instantiating
  `main_low_schemes_adaptive` and `local_error_physical_adaptive`.
- `constNlsWave_main_low_schemes_adaptive`, `constNlsWave_local_error_physical_adaptive`:
  corresponding joint witnesses on the spatially constant wave `constNlsWave`.
- `kdvDispSymbol`, `kdvDispSymbol_not_dispersiveSymmetry`, `kdvMult`, `kdvWeight`,
  `kdvConstWave`, `kdvConstWave_isDuhamelSolution`, `kdvConstWave_weightedL1Bound`,
  `fourierEval_kdvConstWave`, `kdvConstWave_fourierEval_ne_zero`,
  `kdvConstWave_main_low_schemes_adaptive`, `kdvConstWave_local_error_physical_adaptive`,
  `kdvLinearMult`, `planeKdvLinearWave`, `planeKdvLinearWave_isDuhamelSolution`,
  `planeKdvLinearWave_weightedL1Bound`, `fourierEval_planeKdvLinearWave`,
  `planeKdvLinearWave_fourierEval_ne_zero`, `planeKdvLinearWave_main_low_schemes_adaptive`,
  `planeKdvLinearWave_local_error_physical_adaptive`: odd-order ($\sigma = 3$, $n_- = 0$) cubic
  KdV dispersion symbol violating `DispersiveSymmetry` together with joint non-vacuity witnesses
  for `nPos = 2, nNeg = 0` (quadratic derivative nonlinearity) and `nPos = 1, nNeg = 0` (arbitrary
  nonzero-mode cubic dispersive wave).

## Source correspondence

- Corollary `main_low_schemes` and Remark `local_error_physical` (`arXiv:2511.07838`, Section 5,
  cubic NLS dispersion `nlsDispersion d` and odd-order KdV dispersion `kdvDispSymbol` with
  $n_- = 0$): `adaptiveSplit_nlsCorollaSymInner`, `planeNlsWave_main_low_schemes_adaptive`,
  `planeNlsWave_local_error_physical_adaptive`, `constNlsWave_main_low_schemes_adaptive`,
  `constNlsWave_local_error_physical_adaptive`, `kdvConstWave_main_low_schemes_adaptive`,
  `kdvConstWave_local_error_physical_adaptive`, `planeKdvLinearWave_main_low_schemes_adaptive`,
  `planeKdvLinearWave_local_error_physical_adaptive`.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Nonzero-frequency sanity checks for symbolic-leaf adaptive splitting -/

/-- Order-1 cubic NLS corolla planar shape ($n_+ = 2, n_- = 1$). -/
abbrev nlsCorollaShape : PlanarShape 2 1 :=
  .node (fun _ ↦ .single) (fun _ ↦ .single)

/-- Inner $\mathfrak{t}_2$-corolla of `nlsCorollaShape.decorateSym .pos` in
`DecTree nlsCorollaShape.Leaf`. -/
noncomputable def nlsCorollaSymInner : DecTree nlsCorollaShape.Leaf :=
  plantT2 .pos nlsCorollaShape.rootFreqSym
    ((Finset.univ.val.map fun i : Fin 2 ↦
        decTreeMapFreq
          (Finsupp.mapDomain (PlanarShape.leafInl (posCh := fun _ : Fin 2 ↦ .single)
            (negCh := fun _ : Fin 1 ↦ .single) i))
          ((PlanarShape.single (nPos := 2) (nNeg := 1)).decorateSym .pos)) +
      (Finset.univ.val.map fun j : Fin 1 ↦
        decTreeMapFreq
          (Finsupp.mapDomain (PlanarShape.leafInr (posCh := fun _ : Fin 2 ↦ .single)
            (negCh := fun _ : Fin 1 ↦ .single) j))
          ((PlanarShape.single (nPos := 2) (nNeg := 1)).decorateSym .conj)))

/-- `nlsCorollaShape.decorateSym .pos` is `plantT1` over `{nlsCorollaSymInner}`. -/
theorem nlsCorollaShape_decorateSym_eq :
    nlsCorollaShape.decorateSym .pos =
      plantT1 .pos nlsCorollaShape.rootFreqSym {nlsCorollaSymInner} := by
  rw [PlanarShape.decorateSym_node, EdgeParity.flip_pos]
  rfl

/-- Bijection identifying the three symbolic leaves of `nlsCorollaShape` with `Fin 3`:
`Sum.inr ⟨0, ()⟩ ↦ 0` ($k_1$), `Sum.inl ⟨0, ()⟩ ↦ 1` ($k_2$), `Sum.inl ⟨1, ()⟩ ↦ 2` ($k_3$). -/
def nlsCorollaLeafEquiv : nlsCorollaShape.Leaf ≃ Fin 3 where
  toFun
    | Sum.inr ⟨0, _⟩ => 0
    | Sum.inl ⟨0, _⟩ => 1
    | Sum.inl ⟨1, _⟩ => 2
  invFun
    | ⟨0, _⟩ => Sum.inr ⟨0, PUnit.unit⟩
    | ⟨1, _⟩ => Sum.inl ⟨0, PUnit.unit⟩
    | ⟨2, _⟩ => Sum.inl ⟨1, PUnit.unit⟩
  left_inv x := by
    rcases x with ⟨i, u⟩ | ⟨j, u⟩
    · fin_cases i
      · cases u; rfl
      · cases u; rfl
    · fin_cases j
      cases u; rfl
  right_inv i := by fin_cases i <;> rfl

private lemma fin2_univ_val :
    (Finset.univ : Finset (Fin 2)).val = ({(0 : Fin 2), 1} : Multiset (Fin 2)) := by decide

private lemma fin1_univ_val :
    (Finset.univ : Finset (Fin 1)).val = ({(0 : Fin 1)} : Multiset (Fin 1)) := by decide

private lemma treePhase_nlsCorollaSymInner_rename (d : ℕ) :
    treePhase (dispBasePoly (nlsDispersion d))
        (decTreeRename nlsCorollaLeafEquiv nlsCorollaSymInner) =
      nlsCorollaPhase d := by
  have he0 : nlsCorollaLeafEquiv
      (PlanarShape.leafInr (posCh := fun _ : Fin 2 ↦ .single)
        (negCh := fun _ : Fin 1 ↦ .single) 0 PlanarShape.leafSingle) = 0 := by
    rw [PlanarShape.leafInr_def, PlanarShape.leafSingle_def]; rfl
  have he1 : nlsCorollaLeafEquiv
      (PlanarShape.leafInl (posCh := fun _ : Fin 2 ↦ .single)
        (negCh := fun _ : Fin 1 ↦ .single) 0 PlanarShape.leafSingle) = 1 := by
    rw [PlanarShape.leafInl_def, PlanarShape.leafSingle_def]; rfl
  have he2 : nlsCorollaLeafEquiv
      (PlanarShape.leafInl (posCh := fun _ : Fin 2 ↦ .single)
        (negCh := fun _ : Fin 1 ↦ .single) 1 PlanarShape.leafSingle) = 2 := by
    rw [PlanarShape.leafInl_def, PlanarShape.leafSingle_def]; rfl
  have hroot : Finsupp.mapDomain nlsCorollaLeafEquiv nlsCorollaShape.rootFreqSym =
      -symVar (0 : Fin 3) + symVar 1 + symVar 2 := by
    rw [PlanarShape.rootFreqSym_node, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [PlanarShape.rootFreqSym_single, symVar_def, Finsupp.mapDomain_single]
    rw [show Finsupp.mapDomain nlsCorollaLeafEquiv (_ - _) =
        Finsupp.mapDomain nlsCorollaLeafEquiv _ - Finsupp.mapDomain nlsCorollaLeafEquiv _ from
      map_sub (Finsupp.mapDomain.addMonoidHom (M := ℤ) nlsCorollaLeafEquiv) _ _,
      show Finsupp.mapDomain nlsCorollaLeafEquiv (_ + _) =
        Finsupp.mapDomain nlsCorollaLeafEquiv _ + Finsupp.mapDomain nlsCorollaLeafEquiv _ from
      map_add (Finsupp.mapDomain.addMonoidHom (M := ℤ) nlsCorollaLeafEquiv) _ _]
    simp only [Finsupp.mapDomain_single, he0, he1, he2]
    abel
  have hch : forestRename nlsCorollaLeafEquiv
      ((Finset.univ.val.map fun i : Fin 2 ↦
          decTreeMapFreq
            (Finsupp.mapDomain (PlanarShape.leafInl (posCh := fun _ : Fin 2 ↦ .single)
              (negCh := fun _ : Fin 1 ↦ .single) i))
            ((PlanarShape.single (nPos := 2) (nNeg := 1)).decorateSym .pos)) +
        (Finset.univ.val.map fun j : Fin 1 ↦
          decTreeMapFreq
            (Finsupp.mapDomain (PlanarShape.leafInr (posCh := fun _ : Fin 2 ↦ .single)
              (negCh := fun _ : Fin 1 ↦ .single) j))
            ((PlanarShape.single (nPos := 2) (nNeg := 1)).decorateSym .conj))) =
      ({leaf .pos (symVar (1 : Fin 3)), leaf .pos (symVar 2), leaf .conj (symVar 0)} :
        Forest (Fin 3)) := by
    rw [forestRename_def, fin2_univ_val, fin1_univ_val]
    simp only [PlanarShape.decorateSym_single, decTreeRename_def, decTreeMapFreq_leaf, symVar_def,
      Finsupp.mapDomain_single, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.cons_add, Multiset.singleton_add, he0, he1, he2]
  have hT : decTreeRename nlsCorollaLeafEquiv nlsCorollaSymInner =
      plantT2 .pos (-symVar (0 : Fin 3) + symVar 1 + symVar 2)
        {leaf .pos (symVar 1), leaf .pos (symVar 2), leaf .conj (symVar 0)} := by
    rw [nlsCorollaSymInner, decTreeRename_plantT2, hroot, hch]
  rw [hT, plantT2_def, treePhase_plant]
  have hf : forestPhase (dispBasePoly (nlsDispersion d))
      ({leaf .pos (symVar (1 : Fin 3)), leaf .pos (symVar 2), leaf .conj (symVar 0)} :
        Forest (Fin 3)) =
      -symFreqPow d 2 (symVar 1) - symFreqPow d 2 (symVar 2) + symFreqPow d 2 (symVar 0) := by
    have hsp : ({leaf .pos (symVar (1 : Fin 3)), leaf .pos (symVar 2),
        leaf .conj (symVar 0)} : Forest (Fin 3)) =
        {leaf .pos (symVar 1)} + ({leaf .pos (symVar 2)} + {leaf .conj (symVar 0)}) := rfl
    rw [hsp, forestPhase_add, forestPhase_add, forestPhase_singleton, forestPhase_singleton,
      forestPhase_singleton]
    simp only [leaf_def, treePhase_plant, forestPhase_zero, add_zero, edgePoly_def,
      EdgeParity.sign_pos, EdgeParity.sign_conj, dispBasePoly_t1, nlsDispersion_evalSym,
      one_zsmul, neg_smul, symFreqPow_neg_two]
    norm_num
    ring
  rw [hf, edgePoly_def]
  simp only [EdgeParity.sign_pos, dispBasePoly_t2, nlsDispersion_evalSym, one_zsmul,
    nlsCorollaPhase_def]
  norm_num
  ring

/-- Symbolic-leaf adaptive splitting on `nlsCorollaSymInner` for arbitrary spatial dimension `d > 0`
and arbitrary concrete leaf frequencies `κ`: `adaptiveDomEval = 2 |k₁|²` and
`adaptiveLowEval = -2 k₁·(k₂ + k₃) + 2 k₂·k₃`. -/
theorem adaptiveSplit_nlsCorollaSymInner {d : ℕ} (hd : 0 < d)
    (κ : nlsCorollaShape.Leaf → Fin d → ℤ) :
    adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsCorollaSymInner] [0] =
      2 * freqVecPow 2 (κ (Sum.inr ⟨0, PUnit.unit⟩)) ∧
    adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsCorollaSymInner] [0] =
      -2 * freqVecDot (κ (Sum.inr ⟨0, PUnit.unit⟩))
          (κ (Sum.inl ⟨0, PUnit.unit⟩) + κ (Sum.inl ⟨1, PUnit.unit⟩)) +
        2 * freqVecDot (κ (Sum.inl ⟨0, PUnit.unit⟩)) (κ (Sum.inl ⟨1, PUnit.unit⟩)) := by
  let κ' : Fin 3 → Fin d → ℤ := κ ∘ nlsCorollaLeafEquiv.symm
  have hκ : κ = κ' ∘ nlsCorollaLeafEquiv := by
    funext x; simp [κ']
  have hdom_eq :
      adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsCorollaSymInner] [0] =
        evalFreqPoly κ' (adaptWordDom 2 1 0 id [nlsCorollaPhase d] [0]) := by
    rw [hκ, ← adaptiveDomEval_wordRename nlsCorollaLeafEquiv, adaptiveDomEval_def,
      wordRename_cons, wordRename_nil]
    have hstep :
        adaptWordDom 2 1 0 (treePhase (dispBasePoly (nlsDispersion d)))
            [decTreeRename nlsCorollaLeafEquiv nlsCorollaSymInner] [0] =
          adaptWordDom 2 1 0 id [nlsCorollaPhase d] [0] := by
      classical
      rw [adaptWordDom_cons, adaptWordDom_cons, adaptSplitCond_singleton_iff,
        adaptSplitCond_singleton_iff, id_eq, treePhase_nlsCorollaSymInner_rename]
      simp
    rw [hstep]
  have hlow_eq :
      adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsCorollaSymInner] [0] =
        evalFreqPoly κ' (adaptWordLow 2 1 0 id [nlsCorollaPhase d] [0]) := by
    rw [hκ, ← adaptiveLowEval_wordRename nlsCorollaLeafEquiv, adaptiveLowEval_def,
      wordRename_cons, wordRename_nil]
    have hstep :
        adaptWordLow 2 1 0 (treePhase (dispBasePoly (nlsDispersion d)))
            [decTreeRename nlsCorollaLeafEquiv nlsCorollaSymInner] [0] =
          adaptWordLow 2 1 0 id [nlsCorollaPhase d] [0] := by
      classical
      rw [adaptWordLow_cons, adaptWordLow_cons, adaptSplitCond_singleton_iff,
        adaptSplitCond_singleton_iff, id_eq, treePhase_nlsCorollaSymInner_rename]
      simp
    rw [hstep]
  have hk0 : κ' 0 = κ (Sum.inr ⟨0, PUnit.unit⟩) := rfl
  have hk1 : κ' 1 = κ (Sum.inl ⟨0, PUnit.unit⟩) := rfl
  have hk2 : κ' 2 = κ (Sum.inl ⟨1, PUnit.unit⟩) := rfl
  constructor
  · rw [hdom_eq, adaptWordDom_nlsCorollaPhase_two hd]
    simp [hk0]
  · rw [hlow_eq, adaptWordLow_nlsCorollaPhase_two hd]
    simp [hk0, hk1, hk2]

/-- Nonzero-frequency 1D cubic NLS sanity check at $(k_1, k_2, k_3) = (1, 0, -1)$:
`adaptiveDomEval = 2` and `adaptiveLowEval = 2` (preserving the genuine splitting
$\Phi_{\mathrm{dom}} = 2 k_1^2 = 2$, $\Phi_{\mathrm{low}} = -2 k_1 (k_2 + k_3) + 2 k_2 k_3 = 2$). -/
theorem nlsCorollaSymInner_adaptSplit_1D_sample :
    let κ : nlsCorollaShape.Leaf → Fin 1 → ℤ :=
      fun ℓ _ ↦
        match nlsCorollaLeafEquiv ℓ with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => -1
    adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion 1)) κ [nlsCorollaSymInner] [0] = 2 ∧
    adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion 1)) κ [nlsCorollaSymInner] [0] = 2 := by
  intro κ
  obtain ⟨hd, hl⟩ := adaptiveSplit_nlsCorollaSymInner (d := 1) (by omega) κ
  rw [hd, hl]
  have h1 : κ (Sum.inr ⟨0, PUnit.unit⟩) 0 = 1 := rfl
  have h2 : κ (Sum.inl ⟨0, PUnit.unit⟩) 0 = 0 := rfl
  have h3 : κ (Sum.inl ⟨1, PUnit.unit⟩) 0 = -1 := rfl
  simp [freqVecPow_def, freqVecDot_def, h1, h2, h3]

/-- Nonzero-frequency 1D cubic NLS sanity check at $(k_1, k_2, k_3) = (1, 2, 3)$:
`adaptiveDomEval = 2` ($2 k_1^2 = 2$) and `adaptiveLowEval = 2`
($-2 k_1 (k_2 + k_3) + 2 k_2 k_3 = -10 + 12 = 2$), with total phase $\Phi = 4$. -/
theorem nlsCorollaSymInner_adaptSplit_1D_123_sample :
    let κ : nlsCorollaShape.Leaf → Fin 1 → ℤ :=
      fun ℓ _ ↦
        match nlsCorollaLeafEquiv ℓ with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 2
        | ⟨2, _⟩ => 3
    adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion 1)) κ [nlsCorollaSymInner] [0] = 2 ∧
    adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion 1)) κ [nlsCorollaSymInner] [0] = 2 := by
  intro κ
  obtain ⟨hd, hl⟩ := adaptiveSplit_nlsCorollaSymInner (d := 1) (by omega) κ
  rw [hd, hl]
  have h1 : κ (Sum.inr ⟨0, PUnit.unit⟩) 0 = 1 := rfl
  have h2 : κ (Sum.inl ⟨0, PUnit.unit⟩) 0 = 2 := rfl
  have h3 : κ (Sum.inl ⟨1, PUnit.unit⟩) 0 = 3 := rfl
  simp [freqVecPow_def, freqVecDot_def, h1, h2, h3]
  norm_num

/-- Nonzero-frequency 2D cubic NLS sanity check at $(k_1, k_2, k_3) = ((1, 2), (0, 0), (0, 0))$:
`adaptiveDomEval = 10` ($2 |k_1|^2 = 2(1^2 + 2^2) = 10$) and `adaptiveLowEval = 0`. -/
theorem nlsCorollaSymInner_adaptSplit_2D_sample :
    let κ : nlsCorollaShape.Leaf → Fin 2 → ℤ :=
      fun ℓ j ↦
        match nlsCorollaLeafEquiv ℓ, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1
        | ⟨0, _⟩, ⟨1, _⟩ => 2
        | _, _ => 0
    adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion 2)) κ [nlsCorollaSymInner] [0] = 10 ∧
    adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion 2)) κ [nlsCorollaSymInner] [0] = 0 := by
  intro κ
  obtain ⟨hd, hl⟩ := adaptiveSplit_nlsCorollaSymInner (d := 2) (by omega) κ
  rw [hd, hl]
  simp only [freqVecPow_def, freqVecDot_def, Fin.sum_univ_two, Pi.add_apply]
  have h10 : κ (Sum.inr ⟨0, PUnit.unit⟩) 0 = 1 := rfl
  have h11 : κ (Sum.inr ⟨0, PUnit.unit⟩) 1 = 2 := rfl
  have h20 : κ (Sum.inl ⟨0, PUnit.unit⟩) 0 = 0 := rfl
  have h21 : κ (Sum.inl ⟨0, PUnit.unit⟩) 1 = 0 := rfl
  have h30 : κ (Sum.inl ⟨1, PUnit.unit⟩) 0 = 0 := rfl
  have h31 : κ (Sum.inl ⟨1, PUnit.unit⟩) 1 = 0 := rfl
  rw [h10, h11, h20, h21, h30, h31]
  norm_num

/-! ### 2. Joint non-vacuity witnesses: nonzero-mode dispersive plane wave & constant wave -/

/-- Single-mode initial Fourier data supported at an arbitrary mode $k_0 \in \mathbb{Z}$:
$(u_0)_k = c$ if $k = k_0$ and $0$ otherwise. -/
def planeNlsInit (k₀ : Fin 1 → ℤ) (c : ℂ) : (Fin 1 → ℤ) → ℂ :=
  fun k ↦ if k = k₀ then c else 0

/-- Exact dispersive plane-wave solution of 1D cubic NLS
$i \partial_t u + \partial_x^2 u = |u|^2 u$ at an arbitrary Fourier mode $k_0 \in \mathbb{Z}$:
$u_k(t) = \delta_{k, k_0}\, c \exp(-i t (k_0^2 + |c|^2))$. -/
noncomputable def planeNlsWave (k₀ : Fin 1 → ℤ) (c : ℂ) (t : ℝ) : (Fin 1 → ℤ) → ℂ :=
  fun k ↦
    if k = k₀ then
      c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))
    else 0

@[simp]
theorem planeNlsInit_apply (k₀ : Fin 1 → ℤ) (c : ℂ) (k : Fin 1 → ℤ) :
    planeNlsInit k₀ c k = if k = k₀ then c else 0 := by rfl

@[simp]
theorem planeNlsWave_apply (k₀ : Fin 1 → ℤ) (c : ℂ) (t : ℝ) (k : Fin 1 → ℤ) :
    planeNlsWave k₀ c t k =
      if k = k₀ then
        c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))
      else 0 := by rfl

private lemma convProd_planeNlsWave (k₀ : Fin 1 → ℤ) (c : ℂ) (s : ℝ) (k : Fin 1 → ℤ) :
    convProd 2 1 (planeNlsWave k₀ c s) k =
      if k = k₀ then
        c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))
      else 0 := by
  classical
  rw [convProd_def]
  let ω₀ : ℝ := (k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2
  let z : ℂ := c * Complex.exp (-Complex.I * (s : ℂ) * (ω₀ : ℂ))
  let p₀ : (Fin 2 → Fin 1 → ℤ) × (Fin 1 → Fin 1 → ℤ) := (fun _ ↦ k₀, fun _ ↦ k₀)
  have hterm : ∀ p : (Fin 2 → Fin 1 → ℤ) × (Fin 1 → Fin 1 → ℤ),
      (if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
        (∏ i, planeNlsWave k₀ c s (p.1 i)) * (∏ j, star (planeNlsWave k₀ c s (p.2 j))) else 0) =
      if p = p₀ then if k = k₀ then z * z * star z else 0 else 0 := fun p ↦ by
    by_cases hp : p = p₀
    · subst hp
      have hsum : (∑ _i : Fin 2, k₀) - (∑ _j : Fin 1, k₀) = k₀ := by
        rw [Fin.sum_univ_two, Fin.sum_univ_one]; abel
      by_cases hk : k = k₀
      · subst hk
        simp only [p₀, hsum, ↓reduceIte, planeNlsWave, Fin.prod_univ_two, Fin.prod_univ_one, z, ω₀]
      · have hne : k₀ ≠ k := Ne.symm hk
        simp only [p₀, hsum, hk, hne, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      have hne : (∃ i : Fin 2, p.1 i ≠ k₀) ∨ (∃ j : Fin 1, p.2 j ≠ k₀) := by
        by_contra h
        push Not at h
        exact hp (Prod.ext (funext h.1) (funext h.2))
      split_ifs
      · rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
        · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [planeNlsWave, hi]), zero_mul]
        · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [planeNlsWave, hj]), mul_zero]
      · rfl
  rw [tsum_congr hterm, tsum_ite_eq]
  split_ifs
  · dsimp only [z, ω₀]
    have hexp_star : star (Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) :
        ℂ))) =
        Complex.exp (Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) := by
      change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hmul_exp :
        Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ) +
          Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [star_mul, hexp_star]
    calc
      c * Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) *
          (c * Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) * star c)
        = c * (c * star c) *
            Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))) := by
          ring
      _ = c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (s : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) := by
          rw [hcs, hmul_exp, mul_one]
  · rfl

/-- For every Fourier mode $k_0 \in \mathbb{Z}$ (including $k_0 \ne 0$), `planeNlsWave k₀ c` is an
exact mild Duhamel solution of 1D cubic NLS on every interval `Set.uIcc 0 T`. -/
theorem planeNlsWave_isDuhamelSolution (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) :
    IsDuhamelSolution 2 1 duhamelNlsPhase duhamelNlsMult (planeNlsInit k₀ c)
      (planeNlsWave k₀ c) T where
  continuousOn_mode k := by
    by_cases hk : k = k₀
    · subst hk
      have hfun : (fun t : ℝ ↦ planeNlsWave k c t k) =
          fun t : ℝ ↦
            c * Complex.exp (-Complex.I * (t : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) :=
        funext fun _ ↦ by simp [planeNlsWave]
      rw [hfun]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousOn
    · have hfun : (fun t : ℝ ↦ planeNlsWave k₀ c t k) = fun _ : ℝ ↦ 0 :=
        funext fun _ ↦ by simp [planeNlsWave, hk]
      rw [hfun]; exact continuousOn_const
  duhamel_eq t _ k := by
    by_cases hk : k = k₀
    · subst hk
      simp only [planeNlsWave, planeNlsInit, ↓reduceIte, duhamelNlsMult_pos, duhamelNlsPhase_t1_pos,
        duhamelNlsPhase_t2_pos, mul_one, convProd_planeNlsWave]
      have hint_simp :
          (fun s : ℝ ↦
            Complex.exp (Complex.I * (s : ℂ) * (((k 0 : ℝ) ^ 2 : ℝ) : ℂ)) *
              (c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)))) =
          fun s : ℝ ↦
            c * ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
        ext s
        have hmul :
            Complex.exp (Complex.I * (s : ℂ) * (((k 0 : ℝ) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          Complex.exp (Complex.I * (s : ℂ) * (((k 0 : ℝ) ^ 2 : ℝ) : ℂ)) *
              (c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)))
            = c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (s : ℂ) * (((k 0 : ℝ) ^ 2 : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))) := by
              ring
          _ = c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by rw [hmul]
      rw [hint_simp]
      let F : ℝ → ℂ := fun s ↦ c * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
      let f : ℝ → ℂ := fun s ↦
        -Complex.I * (c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)))
      have hderiv : ∀ s : ℝ, HasDerivAt F (f s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ))
            (-Complex.I * ((‖c‖ ^ 2 : ℝ) : ℂ)) s := by
          have h1 := (((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I)).mul_const
            ((‖c‖ ^ 2 : ℝ) : ℂ)
          simpa using h1
        exact ((Complex.hasDerivAt_exp _).comp s hlin).const_mul c |>.congr_deriv
          (by dsimp only [f]; ring)
      have hf_cont : Continuous f :=
        continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      have hftc : (∫ s in (0 : ℝ)..t, f s) = F t - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hf_cont.intervalIntegrable 0 t)
      have hF0 : F 0 = c := by simp [F]
      have hint_eq : (-Complex.I) * ∫ s in (0 : ℝ)..t,
          c * ((‖c‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) =
          F t - c := by
        rw [← intervalIntegral.integral_const_mul]
        change (∫ s in (0 : ℝ)..t, f s) = F t - c
        rw [hftc, hF0]
      have hexp_prod :
          Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 2) : ℝ) : ℂ)) * F t =
            c * Complex.exp (-Complex.I * (t : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) := by
        dsimp only [F]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      calc
        c * Complex.exp (-Complex.I * (t : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))
          = Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 2) : ℝ) : ℂ)) * (c + (F t - c)) := by
            rw [add_sub_cancel, hexp_prod]
        _ = Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 2) : ℝ) : ℂ)) * c -
              Complex.I * Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 2) : ℝ) : ℂ)) *
                ∫ s in (0 : ℝ)..t,
                  c * ((‖c‖ ^ 2 : ℝ) : ℂ) *
                    Complex.exp (-Complex.I * (s : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ)) := by
            rw [← hint_eq]; ring
    · simp only [planeNlsWave, planeNlsInit, hk, ↓reduceIte, convProd_planeNlsWave, mul_zero,
        intervalIntegral.integral_zero, sub_zero]

private lemma planeNlsWave_weighted_eq (k₀ : Fin 1 → ℤ) (c : ℂ) (r : ℕ) (s : ℝ) :
    (fun k : Fin 1 → ℤ ↦ duhamelNlsWeight k ^ (r + 1) * ‖planeNlsWave k₀ c s k‖) =
      fun k ↦ if k = k₀ then ‖c‖ else 0 := by
  ext k; by_cases hk : k = k₀
  · subst hk
    have hexp :
        ‖Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ))‖ = 1 := by
      have h : -Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ) =
          ((-(s * ((k 0 : ℝ) ^ 2 + ‖c‖ ^ 2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    simp only [duhamelNlsWeight_apply, planeNlsWave_apply, ↓reduceIte, one_pow, one_mul, norm_mul,
      hexp, mul_one]
  · simp [duhamelNlsWeight_apply, planeNlsWave_apply, hk]

/-- `planeNlsWave k₀ c` satisfies `WeightedL1Bound` with weight `1`, `CW = 1`, `Cμ = 1`, and
`M = ‖c‖`. -/
theorem planeNlsWave_weightedL1Bound (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) :
    WeightedL1Bound duhamelNlsMult (planeNlsWave k₀ c) T r duhamelNlsWeight 1 1 ‖c‖ where
  weight_ge_one _ := by simp [duhamelNlsWeight_apply]
  weight_neg _ := by simp [duhamelNlsWeight_apply]
  cw_ge_one := le_refl 1
  weight_zero_le := by simp [duhamelNlsWeight_apply]
  weight_add_le _ _ := by norm_num [duhamelNlsWeight_apply]
  cμ_nonneg := zero_le_one
  mult_le a _ := by cases a <;> simp [duhamelNlsMult_pos, duhamelNlsMult_conj]
  m_nonneg := norm_nonneg c
  summable_weight s _ := by
    rw [planeNlsWave_weighted_eq]
    exact summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by simp_all
  tsum_weight_le s _ := by
    rw [planeNlsWave_weighted_eq, tsum_ite_eq]

/-- Exact physical-space evaluation of `planeNlsWave k₀ c t`:
$u(t, x) = c \exp(-i t (k_0^2 + |c|^2)) \exp(i k_0 x)$. -/
theorem fourierEval_planeNlsWave (k₀ : Fin 1 → ℤ) (c : ℂ) (t : ℝ) (x : Fin 1 → ℝ) :
    fourierEval (planeNlsWave k₀ c t) x =
      c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k₀ 0 : ℂ) * (x 0 : ℂ)) := by
  rw [fourierEval_def]
  have hfun : (fun k : Fin 1 → ℤ ↦
      planeNlsWave k₀ c t k * Complex.exp (Complex.I * ∑ j : Fin 1, (k j : ℂ) * (x j : ℂ))) =
      fun k : Fin 1 → ℤ ↦
        if k = k₀ then
          c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 2 + ‖c‖ ^ 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (k₀ 0 : ℂ) * (x 0 : ℂ))
        else 0 := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp [mul_assoc]
    · simp [hk]
  rw [hfun, tsum_ite_eq]

/-- Non-degeneracy of the nonzero-mode plane wave: `fourierEval (planeNlsWave k₀ c t) x ≠ 0`
whenever `c ≠ 0`. -/
theorem planeNlsWave_fourierEval_ne_zero (k₀ : Fin 1 → ℤ) {c : ℂ} (hc : c ≠ 0) (t : ℝ)
    (x : Fin 1 → ℝ) :
    fourierEval (planeNlsWave k₀ c t) x ≠ 0 := by
  rw [fourierEval_planeNlsWave]
  exact mul_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

private lemma leafProd_planeNlsInit_eq_zero_of_ne_const {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k₀ : Fin 1 → ℤ) {κ : π.Leaf → Fin 1 → ℤ}
    (hκ : κ ≠ fun _ ↦ k₀) (c : ℂ) :
    π.leafProd a κ (planeNlsInit k₀ c) = 0 := by
  have hex : ∃ ℓ : π.Leaf, κ ℓ ≠ k₀ := by
    by_contra h
    push Not at h
    exact hκ (funext h)
  rcases hex with ⟨ℓ, hℓ⟩
  rw [← norm_eq_zero, leafProd_norm_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])

private lemma rootFreq_const_cubic (π : PlanarShape 2 1) (k₀ : Fin 1 → ℤ) :
    π.rootFreq (fun _ ↦ k₀) = k₀ := by
  induction π with
  | single => rw [PlanarShape.rootFreq_single]
  | node posCh negCh ihpos ihneg =>
    simp only [PlanarShape.rootFreq_node, ihpos, ihneg, Fin.sum_univ_two, Fin.sum_univ_one]
    abel

private lemma planeNlsInit_adaptErrLeaf_summable (n : ℕ) (αOrd : ℝ)
    (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) (k : Fin 1 → ℤ) (π : PlanarShape 2 1) :
    Summable fun κ : π.Leaf → Fin 1 → ℤ ↦
      if π.rootFreq κ = k then
        ‖π.leafProd .pos κ (planeNlsInit k₀ c)‖ *
          adaptLocalErrConst n αOrd (dispBasePoly (nlsDispersion 1)) κ
            (fun p ℓ ↦ duhamelNlsMult p (evalSymFreq κ ℓ)) |T| r (π.decorateSym .pos)
      else 0 := by
  classical
  refine summable_of_ne_finset_zero (s := {(fun _ : π.Leaf ↦ k₀)}) fun κ hκ ↦ ?_
  have hne : κ ≠ fun _ ↦ k₀ := by simpa using hκ
  rw [leafProd_planeNlsInit_eq_zero_of_ne_const .pos π k₀ hne c, norm_zero, zero_mul, ite_self]

private lemma planeNlsInit_adaptErrSum_eq_zero_of_ne (n : ℕ) (αOrd : ℝ)
    (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) {k : Fin 1 → ℤ} (hk : k ≠ k₀) :
    adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
      (planeNlsInit k₀ c) = 0 := by
  rw [adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  rw [adaptLocalErrPlanarTerm_def]
  refine (tsum_congr fun κ ↦ ?_).trans tsum_zero
  by_cases hκ : κ = fun _ ↦ k₀
  · subst hκ
    rw [rootFreq_const_cubic, ite_eq_right hk.symm]
  · rw [leafProd_planeNlsInit_eq_zero_of_ne_const .pos π k₀ hκ c, norm_zero, zero_mul, ite_self]

private lemma planeNlsInit_adaptErrMode_summable (n : ℕ) (αOrd : ℝ)
    (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) :
    Summable fun k : Fin 1 → ℤ ↦
      adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
        (planeNlsInit k₀ c) := by
  classical
  refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
  exact planeNlsInit_adaptErrSum_eq_zero_of_ne n αOrd k₀ c T r (by simpa using hk)

/-- Joint non-vacuity witness for `main_low_schemes_adaptive` on the exact dispersive plane-wave
solution `planeNlsWave k₀ c` of 1D cubic NLS at any Fourier mode `k₀` (including `k₀ ≠ 0`). -/
theorem planeNlsWave_main_low_schemes_adaptive (n : ℕ) (αOrd : ℝ) (k₀ : Fin 1 → ℤ) (c : ℂ)
    (T : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin 1 → ℤ) :
    ‖planeNlsWave k₀ c t k -
        adaptLowRegScheme 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult r k t
          (planeNlsInit k₀ c)‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T +
          adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
            (planeNlsInit k₀ c)) :=
  main_low_schemes_adaptive
    (fun _ ↦ dispEdgePhase_nlsDispersion ▸ duhamelNls_dispersiveSymmetry)
    (dispEdgePhase_nlsDispersion ▸ planeNlsWave_isDuhamelSolution k₀ c T)
    (planeNlsWave_weightedL1Bound k₀ c T r) ht k
    (fun _ _ π _ ↦ planeNlsInit_adaptErrLeaf_summable n αOrd k₀ c T r k π)

/-- Joint non-vacuity witness for `local_error_physical_adaptive` on the exact dispersive
plane-wave solution `planeNlsWave k₀ c` of 1D cubic NLS at any mode `k₀` (including `k₀ ≠ 0`). -/
theorem planeNlsWave_local_error_physical_adaptive (n : ℕ) (αOrd : ℝ) (k₀ : Fin 1 → ℤ) (c : ℂ)
    (T : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (x : Fin 1 → ℝ) :
    ‖fourierEval (planeNlsWave k₀ c t) x -
        fourierEval (fun k ↦ adaptLowRegScheme 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult
          r k t (planeNlsInit k₀ c)) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T +
          ∑' k : Fin 1 → ℤ,
            adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
              (planeNlsInit k₀ c)) :=
  local_error_physical_adaptive
    (fun _ ↦ dispEdgePhase_nlsDispersion ▸ duhamelNls_dispersiveSymmetry)
    (dispEdgePhase_nlsDispersion ▸ planeNlsWave_isDuhamelSolution k₀ c T)
    (planeNlsWave_weightedL1Bound k₀ c T r) ht
    (fun k _ _ π _ ↦ planeNlsInit_adaptErrLeaf_summable n αOrd k₀ c T r k π)
    (planeNlsInit_adaptErrMode_summable n αOrd k₀ c T r) x

private lemma constNlsInit_adaptErrLeaf_summable (n : ℕ) (αOrd : ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) (k : Fin 1 → ℤ) (π : PlanarShape 2 1) :
    Summable fun κ : π.Leaf → Fin 1 → ℤ ↦
      if π.rootFreq κ = k then
        ‖π.leafProd .pos κ (constNlsInit c)‖ *
          adaptLocalErrConst n αOrd (dispBasePoly (nlsDispersion 1)) κ
            (fun p ℓ ↦ duhamelNlsMult p (evalSymFreq κ ℓ)) |T| r (π.decorateSym .pos)
      else 0 := by
  classical
  refine summable_of_ne_finset_zero (s := {(0 : π.Leaf → Fin 1 → ℤ)}) fun κ hκ ↦ ?_
  have hne : κ ≠ 0 := by simpa using hκ
  rw [leafProd_constNlsInit_eq_zero_of_ne_zero .pos π hne c, norm_zero, zero_mul, ite_self]

private lemma constNlsInit_adaptErrSum_eq_zero_of_ne_zero (n : ℕ) (αOrd : ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
      (constNlsInit c) = 0 := by
  rw [adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  rw [adaptLocalErrPlanarTerm_def]
  refine (tsum_congr fun κ ↦ ?_).trans tsum_zero
  by_cases hκ : κ = 0
  · subst hκ
    rw [rootFreq_zero, ite_eq_right hk.symm]
  · rw [leafProd_constNlsInit_eq_zero_of_ne_zero .pos π hκ c, norm_zero, zero_mul, ite_self]

private lemma constNlsInit_adaptErrMode_summable (n : ℕ) (αOrd : ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) :
    Summable fun k : Fin 1 → ℤ ↦
      adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
        (constNlsInit c) := by
  classical
  refine summable_of_ne_finset_zero (s := {(0 : Fin 1 → ℤ)}) fun k hk ↦ ?_
  exact constNlsInit_adaptErrSum_eq_zero_of_ne_zero n αOrd c T r (by simpa using hk)

/-- Joint non-vacuity witness for `main_low_schemes_adaptive` on the spatially constant wave
`constNlsWave c`. -/
theorem constNlsWave_main_low_schemes_adaptive (n : ℕ) (αOrd : ℝ) (c : ℂ) (T : ℝ) (r : ℕ)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin 1 → ℤ) :
    ‖constNlsWave c t k -
        adaptLowRegScheme 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult r k t
          (constNlsInit c)‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T +
          adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
            (constNlsInit c)) :=
  main_low_schemes_adaptive
    (fun _ ↦ dispEdgePhase_nlsDispersion ▸ duhamelNls_dispersiveSymmetry)
    (dispEdgePhase_nlsDispersion ▸ constNlsWave_isDuhamelSolution c T)
    (constNlsWave_weightedL1Bound c T r) ht k
    (fun _ _ π _ ↦ constNlsInit_adaptErrLeaf_summable n αOrd c T r k π)

/-- Joint non-vacuity witness for `local_error_physical_adaptive` on the spatially constant wave
`constNlsWave c`. -/
theorem constNlsWave_local_error_physical_adaptive (n : ℕ) (αOrd : ℝ) (c : ℂ) (T : ℝ) (r : ℕ)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (x : Fin 1 → ℝ) :
    ‖fourierEval (constNlsWave c t) x -
        fourierEval (fun k ↦ adaptLowRegScheme 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult
          r k t (constNlsInit c)) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 1 r 1 1 ‖c‖ T +
          ∑' k : Fin 1 → ℤ,
            adaptLowRegSchemeErrSum 2 1 n αOrd (nlsDispersion 1) duhamelNlsMult |T| r k
              (constNlsInit c)) :=
  local_error_physical_adaptive
    (fun _ ↦ dispEdgePhase_nlsDispersion ▸ duhamelNls_dispersiveSymmetry)
    (dispEdgePhase_nlsDispersion ▸ constNlsWave_isDuhamelSolution c T)
    (constNlsWave_weightedL1Bound c T r) ht
    (fun k _ _ π _ ↦ constNlsInit_adaptErrLeaf_summable n αOrd c T r k π)
    (constNlsInit_adaptErrMode_summable n αOrd c T r) x

/-! ### 3. Odd-order ($\sigma = 3$, $n_- = 0$) non-vacuity witnesses without `DispersiveSymmetry` -/

/-- 1D KdV cubic dispersion symbol $\mathcal{L}(\nabla)(k) = k^3$ ($\sigma = 3$). -/
noncomputable def kdvDispSymbol : DispersionSymbol 1 3 := ⟨0, by simp⟩

@[simp]
theorem kdvDispSymbol_lowerPart : kdvDispSymbol.lowerPart = 0 := by rfl

@[simp]
theorem kdvDispSymbol_evalVec (k : Fin 1 → ℤ) :
    kdvDispSymbol.evalVec k = freqVecPow 3 k := by
  rw [DispersionSymbol.evalVec_eq, kdvDispSymbol_lowerPart, map_zero, add_zero]

@[simp]
theorem kdvDispSymbol_evalSym {ι : Type*} (ℓ : SymFreq ι) :
    kdvDispSymbol.evalSym ℓ = symFreqPow 1 3 ℓ := by
  rw [DispersionSymbol.evalSym_eq, kdvDispSymbol_lowerPart, map_zero, add_zero]

@[simp]
theorem dispEdgePhase_kdvDispSymbol_t1 (p : EdgeParity) (k : Fin 1 → ℤ) :
    dispEdgePhase kdvDispSymbol (.t1, p) k = -((k 0 : ℝ) ^ 3) := by
  cases p <;> simp [dispEdgePhase_t1, freqVecPow_def]; ring

@[simp]
theorem dispEdgePhase_kdvDispSymbol_t2 (p : EdgeParity) (k : Fin 1 → ℤ) :
    dispEdgePhase kdvDispSymbol (.t2, p) k = (k 0 : ℝ) ^ 3 := by
  cases p <;> simp [dispEdgePhase_t2, freqVecPow_def]; ring

/-- The odd-order cubic dispersion symbol `kdvDispSymbol` violates `DispersiveSymmetry` for
every Fourier multiplier `μ`: at `k = fun _ ↦ 1`,
`dispEdgePhase kdvDispSymbol (.t1, .conj) k = -1 ≠ 1 =
  -dispEdgePhase kdvDispSymbol (.t1, .pos) k`. -/
theorem kdvDispSymbol_not_dispersiveSymmetry :
    ∀ μ, ¬ DispersiveSymmetry (dispEdgePhase kdvDispSymbol) μ := by
  intro μ hsym
  have h := hsym.phase_t1_conj (fun _ ↦ 1)
  simp only [dispEdgePhase_kdvDispSymbol_t1, Int.cast_one, one_pow] at h
  norm_num at h

/-- KdV derivative Fourier multiplier $\mu(a, k) = i k$ ($n_+ = 2, n_- = 0$). -/
def kdvMult : EdgeParity → (Fin 1 → ℤ) → ℂ
  | _, k => Complex.I * (k 0 : ℂ)

@[simp]
theorem kdvMult_apply (a : EdgeParity) (k : Fin 1 → ℤ) :
    kdvMult a k = Complex.I * (k 0 : ℂ) := by rfl

/-- First-order Sobolev Fourier weight $W(k) = 1 + |k|$ controlling `kdvMult`. -/
def kdvWeight (k : Fin 1 → ℤ) : ℝ := 1 + |(k 0 : ℝ)|

@[simp]
theorem kdvWeight_apply (k : Fin 1 → ℤ) :
    kdvWeight k = 1 + |(k 0 : ℝ)| := by rfl

/-- Exact spatially constant steady-state solution of the 1D cubic-dispersion KdV-type equation
with `nPos = 2, nNeg = 0` and derivative multiplier `kdvMult`: $u_k(t) = \delta_{k, 0}\, c$. -/
def kdvConstWave (c : ℂ) (_ : ℝ) : (Fin 1 → ℤ) → ℂ :=
  fun k ↦ if k = 0 then c else 0

@[simp]
theorem kdvConstWave_apply (c : ℂ) (t : ℝ) (k : Fin 1 → ℤ) :
    kdvConstWave c t k = if k = 0 then c else 0 := by rfl

private lemma convProd_kdvConstWave (c : ℂ) (s : ℝ) (k : Fin 1 → ℤ) :
    convProd 2 0 (kdvConstWave c s) k = if k = 0 then c ^ 2 else 0 := by
  classical
  rw [convProd_def]
  have hterm : ∀ p : (Fin 2 → Fin 1 → ℤ) × (Fin 0 → Fin 1 → ℤ),
      (if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
        (∏ i, kdvConstWave c s (p.1 i)) * (∏ j, star (kdvConstWave c s (p.2 j))) else 0) =
      if p = (0, 0) then if k = 0 then c ^ 2 else 0 else 0 := fun p ↦ by
    by_cases hp : p = (0, 0)
    · subst hp
      by_cases hk : k = 0
      · subst hk
        simp [kdvConstWave, sq]
      · have hne : (0 : Fin 1 → ℤ) ≠ k := Ne.symm hk
        simp [hk, hne]
    · simp only [hp, ↓reduceIte]
      have hne : ∃ i : Fin 2, p.1 i ≠ 0 := by
        by_contra h
        push Not at h
        exact hp (Prod.ext (funext h) (Subsingleton.elim _ _))
      split_ifs
      · rcases hne with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kdvConstWave, hi]), zero_mul]
      · rfl
  rw [tsum_congr hterm, tsum_ite_eq]

/-- `kdvConstWave c` is an exact mild Duhamel solution for `kdvDispSymbol` and `kdvMult` with
`nPos = 2, nNeg = 0` on every interval `Set.uIcc 0 T`. -/
theorem kdvConstWave_isDuhamelSolution (c : ℂ) (T : ℝ) :
    IsDuhamelSolution 2 0 (dispEdgePhase kdvDispSymbol) kdvMult (constNlsInit c)
      (kdvConstWave c) T where
  continuousOn_mode _ := continuousOn_const
  duhamel_eq t _ k := by
    by_cases hk : k = 0
    · subst hk
      have hph1 : dispEdgePhase kdvDispSymbol (.t1, .pos) 0 = 0 := by simp
      simp [kdvConstWave, hph1]
    · simp [kdvConstWave, hk, convProd_kdvConstWave]

private lemma kdvConstWave_weighted_eq (c : ℂ) (r : ℕ) (s : ℝ) :
    (fun k : Fin 1 → ℤ ↦ kdvWeight k ^ (r + 1) * ‖kdvConstWave c s k‖) =
      fun k ↦ if k = 0 then ‖c‖ else 0 := by
  ext k; by_cases hk : k = 0
  · subst hk; simp [kdvWeight, kdvConstWave]
  · simp [kdvConstWave, hk]

/-- `kdvConstWave c` satisfies `WeightedL1Bound` with Sobolev weight `kdvWeight`, `CW = 1`,
`Cμ = 1`, and `M = ‖c‖`. -/
theorem kdvConstWave_weightedL1Bound (c : ℂ) (T : ℝ) (r : ℕ) :
    WeightedL1Bound kdvMult (kdvConstWave c) T r kdvWeight 1 1 ‖c‖ where
  weight_ge_one k := le_add_of_nonneg_right (abs_nonneg _)
  weight_neg k := by simp [kdvWeight]
  cw_ge_one := le_refl 1
  weight_zero_le := by simp [kdvWeight]
  weight_add_le k₁ k₂ := by
    simp only [kdvWeight_apply, Pi.add_apply, Int.cast_add, one_mul]
    have htri : |(k₁ 0 : ℝ) + (k₂ 0 : ℝ)| ≤ |(k₁ 0 : ℝ)| + |(k₂ 0 : ℝ)| := abs_add_le _ _
    nlinarith [abs_nonneg (k₁ 0 : ℝ), abs_nonneg (k₂ 0 : ℝ)]
  cμ_nonneg := zero_le_one
  mult_le a k := by
    simp only [kdvMult_apply, kdvWeight_apply, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast]
    linarith
  m_nonneg := norm_nonneg c
  summable_weight s _ := by
    rw [kdvConstWave_weighted_eq]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all
  tsum_weight_le s _ := by
    rw [kdvConstWave_weighted_eq, tsum_ite_eq]

/-- Exact physical-space evaluation of `kdvConstWave c t`: $u(t, x) = c$. -/
theorem fourierEval_kdvConstWave (c : ℂ) (t : ℝ) (x : Fin 1 → ℝ) :
    fourierEval (kdvConstWave c t) x = c := by
  rw [fourierEval_def]
  have hfun : (fun k : Fin 1 → ℤ ↦
      kdvConstWave c t k * Complex.exp (Complex.I * ∑ j : Fin 1, (k j : ℂ) * (x j : ℂ))) =
      fun k : Fin 1 → ℤ ↦ if k = 0 then c else 0 := by
    ext k; by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  rw [hfun, tsum_ite_eq]

/-- Non-degeneracy of the KdV steady-state wave: `fourierEval (kdvConstWave c t) x ≠ 0`
whenever `c ≠ 0`. -/
theorem kdvConstWave_fourierEval_ne_zero {c : ℂ} (hc : c ≠ 0) (t : ℝ) (x : Fin 1 → ℝ) :
    fourierEval (kdvConstWave c t) x ≠ 0 := by
  rw [fourierEval_kdvConstWave]
  exact hc

private lemma kdvConstInit_adaptErrLeaf_summable (n : ℕ) (αOrd : ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) (k : Fin 1 → ℤ) (π : PlanarShape 2 0) :
    Summable fun κ : π.Leaf → Fin 1 → ℤ ↦
      if π.rootFreq κ = k then
        ‖π.leafProd .pos κ (constNlsInit c)‖ *
          adaptLocalErrConst n αOrd (dispBasePoly kdvDispSymbol) κ
            (fun p ℓ ↦ kdvMult p (evalSymFreq κ ℓ)) |T| r (π.decorateSym .pos)
      else 0 := by
  classical
  refine summable_of_ne_finset_zero (s := {(0 : π.Leaf → Fin 1 → ℤ)}) fun κ hκ ↦ ?_
  have hne : κ ≠ 0 := by simpa using hκ
  rw [leafProd_constNlsInit_eq_zero_of_ne_zero .pos π hne c, norm_zero, zero_mul, ite_self]

private lemma kdvConstInit_adaptErrSum_eq_zero_of_ne_zero (n : ℕ) (αOrd : ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    adaptLowRegSchemeErrSum 2 0 n αOrd kdvDispSymbol kdvMult |T| r k (constNlsInit c) = 0 := by
  rw [adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  rw [adaptLocalErrPlanarTerm_def]
  refine (tsum_congr fun κ ↦ ?_).trans tsum_zero
  by_cases hκ : κ = 0
  · subst hκ
    rw [rootFreq_zero, ite_eq_right hk.symm]
  · rw [leafProd_constNlsInit_eq_zero_of_ne_zero .pos π hκ c, norm_zero, zero_mul, ite_self]

private lemma kdvConstInit_adaptErrMode_summable (n : ℕ) (αOrd : ℝ)
    (c : ℂ) (T : ℝ) (r : ℕ) :
    Summable fun k : Fin 1 → ℤ ↦
      adaptLowRegSchemeErrSum 2 0 n αOrd kdvDispSymbol kdvMult |T| r k (constNlsInit c) := by
  classical
  refine summable_of_ne_finset_zero (s := {(0 : Fin 1 → ℤ)}) fun k hk ↦ ?_
  exact kdvConstInit_adaptErrSum_eq_zero_of_ne_zero n αOrd c T r (by simpa using hk)

/-- Joint non-vacuity witness for `main_low_schemes_adaptive` on the odd-order ($\sigma = 3$,
`nPos = 2, nNeg = 0`) KdV wave `kdvConstWave c`, where `DispersiveSymmetry` is false. -/
theorem kdvConstWave_main_low_schemes_adaptive (n : ℕ) (αOrd : ℝ) (c : ℂ) (T : ℝ) (r : ℕ)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin 1 → ℤ) :
    ‖kdvConstWave c t k -
        adaptLowRegScheme 2 0 n αOrd kdvDispSymbol kdvMult r k t (constNlsInit c)‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 0 r 1 1 ‖c‖ T +
          adaptLowRegSchemeErrSum 2 0 n αOrd kdvDispSymbol kdvMult |T| r k
            (constNlsInit c)) :=
  main_low_schemes_adaptive
    (fun h ↦ absurd h (Nat.not_lt_zero _))
    (kdvConstWave_isDuhamelSolution c T)
    (kdvConstWave_weightedL1Bound c T r) ht k
    (fun _ _ π _ ↦ kdvConstInit_adaptErrLeaf_summable n αOrd c T r k π)

/-- Joint non-vacuity witness for `local_error_physical_adaptive` on the odd-order ($\sigma = 3$,
`nPos = 2, nNeg = 0`) KdV wave `kdvConstWave c`, where `DispersiveSymmetry` is false. -/
theorem kdvConstWave_local_error_physical_adaptive (n : ℕ) (αOrd : ℝ) (c : ℂ) (T : ℝ) (r : ℕ)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (x : Fin 1 → ℝ) :
    ‖fourierEval (kdvConstWave c t) x -
        fourierEval (fun k ↦ adaptLowRegScheme 2 0 n αOrd kdvDispSymbol kdvMult
          r k t (constNlsInit c)) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 2 0 r 1 1 ‖c‖ T +
          ∑' k : Fin 1 → ℤ,
            adaptLowRegSchemeErrSum 2 0 n αOrd kdvDispSymbol kdvMult |T| r k
              (constNlsInit c)) :=
  local_error_physical_adaptive
    (fun h ↦ absurd h (Nat.not_lt_zero _))
    (kdvConstWave_isDuhamelSolution c T)
    (kdvConstWave_weightedL1Bound c T r) ht
    (fun k _ _ π _ ↦ kdvConstInit_adaptErrLeaf_summable n αOrd c T r k π)
    (kdvConstInit_adaptErrMode_summable n αOrd c T r) x

/-- Constant unit Fourier multiplier $\mu(a, k) = 1$ for the `nPos = 1, nNeg = 0` odd-order
cubic dispersive wave witness. -/
def kdvLinearMult : EdgeParity → (Fin 1 → ℤ) → ℂ
  | _, _ => 1

@[simp]
theorem kdvLinearMult_apply (a : EdgeParity) (k : Fin 1 → ℤ) :
    kdvLinearMult a k = 1 := by rfl

/-- Exact dispersive plane-wave solution of the `nPos = 1, nNeg = 0` odd-order ($\sigma = 3$)
equation $i \partial_t u - i \partial_x^3 u = u$ at an arbitrary Fourier mode $k_0 \in \mathbb{Z}$:
$u_k(t) = \delta_{k, k_0}\, c \exp(-i t (k_0^3 + 1))$. -/
noncomputable def planeKdvLinearWave (k₀ : Fin 1 → ℤ) (c : ℂ) (t : ℝ) : (Fin 1 → ℤ) → ℂ :=
  fun k ↦
    if k = k₀ then
      c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ))
    else 0

@[simp]
theorem planeKdvLinearWave_apply (k₀ : Fin 1 → ℤ) (c : ℂ) (t : ℝ) (k : Fin 1 → ℤ) :
    planeKdvLinearWave k₀ c t k =
      if k = k₀ then
        c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ))
      else 0 := by rfl

private lemma convProd_planeKdvLinearWave (k₀ : Fin 1 → ℤ) (c : ℂ) (s : ℝ) (k : Fin 1 → ℤ) :
    convProd 1 0 (planeKdvLinearWave k₀ c s) k = planeKdvLinearWave k₀ c s k := by
  classical
  rw [convProd_def]
  let p₀ : (Fin 1 → Fin 1 → ℤ) × (Fin 0 → Fin 1 → ℤ) := (fun _ ↦ k₀, 0)
  have hterm : ∀ p : (Fin 1 → Fin 1 → ℤ) × (Fin 0 → Fin 1 → ℤ),
      (if (∑ i, p.1 i) - (∑ j, p.2 j) = k then
        (∏ i, planeKdvLinearWave k₀ c s (p.1 i)) *
          (∏ j, star (planeKdvLinearWave k₀ c s (p.2 j))) else 0) =
      if p = p₀ then planeKdvLinearWave k₀ c s k else 0 := fun p ↦ by
    by_cases hp : p = p₀
    · subst hp
      by_cases hk : k = k₀
      · subst hk
        simp [p₀, planeKdvLinearWave]
      · have hne : k₀ ≠ k := Ne.symm hk
        simp [p₀, hk, hne, planeKdvLinearWave]
    · simp only [hp, ↓reduceIte]
      have hne : p.1 0 ≠ k₀ := by
        intro h0
        apply hp
        refine Prod.ext (funext fun i ↦ ?_) (Subsingleton.elim _ _)
        fin_cases i; exact h0
      split_ifs
      · rw [Fin.prod_univ_one]
        simp [planeKdvLinearWave_apply, hne]
      · rfl
  rw [tsum_congr hterm, tsum_ite_eq]

/-- For every Fourier mode $k_0 \in \mathbb{Z}$ (including $k_0 \ne 0$), `planeKdvLinearWave k₀ c`
is an exact mild Duhamel solution for `kdvDispSymbol` (`nPos = 1, nNeg = 0`) on `Set.uIcc 0 T`. -/
theorem planeKdvLinearWave_isDuhamelSolution (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) :
    IsDuhamelSolution 1 0 (dispEdgePhase kdvDispSymbol) kdvLinearMult (planeNlsInit k₀ c)
      (planeKdvLinearWave k₀ c) T where
  continuousOn_mode k := by
    by_cases hk : k = k₀
    · subst hk
      have hfun : (fun t : ℝ ↦ planeKdvLinearWave k c t k) =
          fun t : ℝ ↦
            c * Complex.exp (-Complex.I * (t : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ)) :=
        funext fun _ ↦ by simp [planeKdvLinearWave]
      rw [hfun]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).continuousOn
    · have hfun : (fun t : ℝ ↦ planeKdvLinearWave k₀ c t k) = fun _ : ℝ ↦ 0 :=
        funext fun _ ↦ by simp [planeKdvLinearWave, hk]
      rw [hfun]; exact continuousOn_const
  duhamel_eq t _ k := by
    by_cases hk : k = k₀
    · subst hk
      simp only [planeKdvLinearWave, planeNlsInit, ↓reduceIte, kdvLinearMult_apply,
        dispEdgePhase_kdvDispSymbol_t1, dispEdgePhase_kdvDispSymbol_t2, mul_one,
        convProd_planeKdvLinearWave]
      have hint_simp :
          (fun s : ℝ ↦
            Complex.exp (Complex.I * (s : ℂ) * (((k 0 : ℝ) ^ 3 : ℝ) : ℂ)) *
              (c * Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ)))) =
          fun s : ℝ ↦ c * Complex.exp (-Complex.I * (s : ℂ)) := by
        ext s
        have hmul :
            Complex.exp (Complex.I * (s : ℂ) * (((k 0 : ℝ) ^ 3 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ)) =
              Complex.exp (-Complex.I * (s : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [← mul_assoc, mul_comm _ c, mul_assoc, hmul]
      rw [hint_simp]
      let F : ℝ → ℂ := fun s ↦ c * Complex.exp (-Complex.I * (s : ℂ))
      let f : ℝ → ℂ := fun s ↦ -Complex.I * (c * Complex.exp (-Complex.I * (s : ℂ)))
      have hderiv : ∀ s : ℝ, HasDerivAt F (f s) s := fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ)) (-Complex.I) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I)
        exact ((Complex.hasDerivAt_exp _).comp s hlin).const_mul c |>.congr_deriv
          (by dsimp only [f]; ring)
      have hf_cont : Continuous f :=
        continuous_const.mul (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))
      have hftc : (∫ s in (0 : ℝ)..t, f s) = F t - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hf_cont.intervalIntegrable 0 t)
      have hF0 : F 0 = c := by simp [F]
      have hint_eq :
          (-Complex.I) * ∫ s in (0 : ℝ)..t, c * Complex.exp (-Complex.I * (s : ℂ)) = F t - c := by
        rw [← intervalIntegral.integral_const_mul]
        change (∫ s in (0 : ℝ)..t, f s) = F t - c
        rw [hftc, hF0]
      have hexp_prod :
          Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 3) : ℝ) : ℂ)) * F t =
            c * Complex.exp (-Complex.I * (t : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ)) := by
        dsimp only [F]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast; ring
      calc
        c * Complex.exp (-Complex.I * (t : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ))
          = Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 3) : ℝ) : ℂ)) *
              (c + (F t - c)) := by
            rw [add_sub_cancel, hexp_prod]
        _ = Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 3) : ℝ) : ℂ)) * c -
              Complex.I * Complex.exp (Complex.I * (t : ℂ) * ((-((k 0 : ℝ) ^ 3) : ℝ) : ℂ)) *
                ∫ s in (0 : ℝ)..t, c * Complex.exp (-Complex.I * (s : ℂ)) := by
            rw [← hint_eq]; ring
    · simp only [planeKdvLinearWave, planeNlsInit, hk, ↓reduceIte, convProd_planeKdvLinearWave,
        mul_zero, intervalIntegral.integral_zero, sub_zero]

private lemma planeKdvLinearWave_weighted_eq (k₀ : Fin 1 → ℤ) (c : ℂ) (r : ℕ) (s : ℝ) :
    (fun k : Fin 1 → ℤ ↦ duhamelNlsWeight k ^ (r + 1) * ‖planeKdvLinearWave k₀ c s k‖) =
      fun k ↦ if k = k₀ then ‖c‖ else 0 := by
  ext k; by_cases hk : k = k₀
  · subst hk
    have hexp :
        ‖Complex.exp (-Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ))‖ = 1 := by
      have h : -Complex.I * (s : ℂ) * ((((k 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ) =
          ((-(s * ((k 0 : ℝ) ^ 3 + 1)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    simp only [duhamelNlsWeight_apply, planeKdvLinearWave_apply, ↓reduceIte, one_pow, one_mul,
      norm_mul, hexp, mul_one]
  · simp [duhamelNlsWeight_apply, planeKdvLinearWave_apply, hk]

/-- `planeKdvLinearWave k₀ c` satisfies `WeightedL1Bound` with weight `1`, `CW = 1`, `Cμ = 1`,
and `M = ‖c‖`. -/
theorem planeKdvLinearWave_weightedL1Bound (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) :
    WeightedL1Bound kdvLinearMult (planeKdvLinearWave k₀ c) T r duhamelNlsWeight 1 1 ‖c‖ where
  weight_ge_one _ := by simp [duhamelNlsWeight_apply]
  weight_neg _ := by simp [duhamelNlsWeight_apply]
  cw_ge_one := le_refl 1
  weight_zero_le := by simp [duhamelNlsWeight_apply]
  weight_add_le _ _ := by norm_num [duhamelNlsWeight_apply]
  cμ_nonneg := zero_le_one
  mult_le _ _ := by simp
  m_nonneg := norm_nonneg c
  summable_weight s _ := by
    rw [planeKdvLinearWave_weighted_eq]
    exact summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by simp_all
  tsum_weight_le s _ := by
    rw [planeKdvLinearWave_weighted_eq, tsum_ite_eq]

/-- Exact physical-space evaluation of `planeKdvLinearWave k₀ c t`:
$u(t, x) = c \exp(-i t (k_0^3 + 1)) \exp(i k_0 x)$. -/
theorem fourierEval_planeKdvLinearWave (k₀ : Fin 1 → ℤ) (c : ℂ) (t : ℝ) (x : Fin 1 → ℝ) :
    fourierEval (planeKdvLinearWave k₀ c t) x =
      c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k₀ 0 : ℂ) * (x 0 : ℂ)) := by
  rw [fourierEval_def]
  have hfun : (fun k : Fin 1 → ℤ ↦
      planeKdvLinearWave k₀ c t k *
        Complex.exp (Complex.I * ∑ j : Fin 1, (k j : ℂ) * (x j : ℂ))) =
      fun k : Fin 1 → ℤ ↦
        if k = k₀ then
          c * Complex.exp (-Complex.I * (t : ℂ) * ((((k₀ 0 : ℝ) ^ 3 + 1) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (k₀ 0 : ℂ) * (x 0 : ℂ))
        else 0 := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp [mul_assoc]
    · simp [hk]
  rw [hfun, tsum_ite_eq]

/-- Non-degeneracy of the nonzero-mode odd-order plane wave:
`fourierEval (planeKdvLinearWave k₀ c t) x ≠ 0` whenever `c ≠ 0`. -/
theorem planeKdvLinearWave_fourierEval_ne_zero (k₀ : Fin 1 → ℤ) {c : ℂ} (hc : c ≠ 0) (t : ℝ)
    (x : Fin 1 → ℝ) :
    fourierEval (planeKdvLinearWave k₀ c t) x ≠ 0 := by
  rw [fourierEval_planeKdvLinearWave]
  exact mul_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

private lemma rootFreq_unary (π : PlanarShape 1 0) (k₀ : Fin 1 → ℤ) :
    π.rootFreq (fun _ ↦ k₀) = k₀ := by
  induction π with
  | single => rw [PlanarShape.rootFreq_single]
  | node posCh negCh ihpos _ =>
    simp only [PlanarShape.rootFreq_node, ihpos, Fin.sum_univ_one, Fin.sum_univ_zero, sub_zero]

private lemma planeKdvLinearInit_adaptErrLeaf_summable (n : ℕ) (αOrd : ℝ)
    (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) (k : Fin 1 → ℤ) (π : PlanarShape 1 0) :
    Summable fun κ : π.Leaf → Fin 1 → ℤ ↦
      if π.rootFreq κ = k then
        ‖π.leafProd .pos κ (planeNlsInit k₀ c)‖ *
          adaptLocalErrConst n αOrd (dispBasePoly kdvDispSymbol) κ
            (fun p ℓ ↦ kdvLinearMult p (evalSymFreq κ ℓ)) |T| r (π.decorateSym .pos)
      else 0 := by
  classical
  refine summable_of_ne_finset_zero (s := {(fun _ : π.Leaf ↦ k₀)}) fun κ hκ ↦ ?_
  have hne : κ ≠ fun _ ↦ k₀ := by simpa using hκ
  rw [leafProd_planeNlsInit_eq_zero_of_ne_const .pos π k₀ hne c, norm_zero, zero_mul, ite_self]

private lemma planeKdvLinearInit_adaptErrSum_eq_zero_of_ne (n : ℕ) (αOrd : ℝ)
    (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) {k : Fin 1 → ℤ} (hk : k ≠ k₀) :
    adaptLowRegSchemeErrSum 1 0 n αOrd kdvDispSymbol kdvLinearMult |T| r k
      (planeNlsInit k₀ c) = 0 := by
  rw [adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun π _ ↦ ?_
  rw [adaptLocalErrPlanarTerm_def]
  refine (tsum_congr fun κ ↦ ?_).trans tsum_zero
  by_cases hκ : κ = fun _ ↦ k₀
  · subst hκ
    rw [rootFreq_unary, ite_eq_right hk.symm]
  · rw [leafProd_planeNlsInit_eq_zero_of_ne_const .pos π k₀ hκ c, norm_zero, zero_mul, ite_self]

private lemma planeKdvLinearInit_adaptErrMode_summable (n : ℕ) (αOrd : ℝ)
    (k₀ : Fin 1 → ℤ) (c : ℂ) (T : ℝ) (r : ℕ) :
    Summable fun k : Fin 1 → ℤ ↦
      adaptLowRegSchemeErrSum 1 0 n αOrd kdvDispSymbol kdvLinearMult |T| r k
        (planeNlsInit k₀ c) := by
  classical
  refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
  exact planeKdvLinearInit_adaptErrSum_eq_zero_of_ne n αOrd k₀ c T r (by simpa using hk)

/-- Joint non-vacuity witness for `main_low_schemes_adaptive` on the odd-order ($\sigma = 3$,
`nPos = 1, nNeg = 0`) nonzero-mode dispersive wave `planeKdvLinearWave k₀ c`, where
`DispersiveSymmetry` is false. -/
theorem planeKdvLinearWave_main_low_schemes_adaptive (n : ℕ) (αOrd : ℝ) (k₀ : Fin 1 → ℤ)
    (c : ℂ) (T : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin 1 → ℤ) :
    ‖planeKdvLinearWave k₀ c t k -
        adaptLowRegScheme 1 0 n αOrd kdvDispSymbol kdvLinearMult r k t
          (planeNlsInit k₀ c)‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 1 0 r 1 1 ‖c‖ T +
          adaptLowRegSchemeErrSum 1 0 n αOrd kdvDispSymbol kdvLinearMult |T| r k
            (planeNlsInit k₀ c)) :=
  main_low_schemes_adaptive
    (fun h ↦ absurd h (Nat.not_lt_zero _))
    (planeKdvLinearWave_isDuhamelSolution k₀ c T)
    (planeKdvLinearWave_weightedL1Bound k₀ c T r) ht k
    (fun _ _ π _ ↦ planeKdvLinearInit_adaptErrLeaf_summable n αOrd k₀ c T r k π)

/-- Joint non-vacuity witness for `local_error_physical_adaptive` on the odd-order ($\sigma = 3$,
`nPos = 1, nNeg = 0`) nonzero-mode dispersive wave `planeKdvLinearWave k₀ c`, where
`DispersiveSymmetry` is false. -/
theorem planeKdvLinearWave_local_error_physical_adaptive (n : ℕ) (αOrd : ℝ) (k₀ : Fin 1 → ℤ)
    (c : ℂ) (T : ℝ) (r : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (x : Fin 1 → ℝ) :
    ‖fourierEval (planeKdvLinearWave k₀ c t) x -
        fourierEval (fun k ↦ adaptLowRegScheme 1 0 n αOrd kdvDispSymbol kdvLinearMult
          r k t (planeNlsInit k₀ c)) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst 1 0 r 1 1 ‖c‖ T +
          ∑' k : Fin 1 → ℤ,
            adaptLowRegSchemeErrSum 1 0 n αOrd kdvDispSymbol kdvLinearMult |T| r k
              (planeNlsInit k₀ c)) :=
  local_error_physical_adaptive
    (fun h ↦ absurd h (Nat.not_lt_zero _))
    (planeKdvLinearWave_isDuhamelSolution k₀ c T)
    (planeKdvLinearWave_weightedL1Bound k₀ c T r) ht
    (fun k _ _ π _ ↦ planeKdvLinearInit_adaptErrLeaf_summable n αOrd k₀ c T r k π)
    (planeKdvLinearInit_adaptErrMode_summable n αOrd k₀ c T r) x

end Papers.arxiv_2511_07838
