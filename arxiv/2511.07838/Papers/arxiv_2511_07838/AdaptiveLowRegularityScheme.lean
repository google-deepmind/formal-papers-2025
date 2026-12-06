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

public import Papers.arxiv_2511_07838.TreeRenameEquivariance
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic-Leaf Regularity-Adaptive Low-Regularity Scheme

This module formalizes the regularity-adaptive specialization of Section 5 Corollary
`main_low_schemes` (`\eqref{genscheme_low}`–`\eqref{local_low}`) and Remark
`local_error_physical` (`\eqref{eq:deflocalErr}`–`\eqref{eq:deflocalErrBound}`) of
`arXiv:2511.07838` under standard Lean axioms, keeping the symbolic leaf frequencies
$k_1, \dots, k_m$ algebraically independent (`DecTree π.Leaf`) while applying
$\mathcal{P}_{\mathrm{dom}}$ and `adaptWordDom` before numerical evaluation at
$\kappa : \pi.\mathrm{Leaf} \to \mathbb{Z}^d$. In the error theorems, `DispersiveSymmetry` is
required only when `0 < nNeg`, so odd-order dispersion symbols (such as KdV) are covered when
`nNeg = 0`. Nonzero-frequency corolla checks and exact dispersive plane-wave non-vacuity witnesses
are in `AdaptiveSchemeWitnesses.lean`.

## Main declarations

- `PlanarShape.leafInl`, `PlanarShape.leafInr`, `PlanarShape.rootFreqSym`,
  `PlanarShape.decorateSym`, `PlanarShape.isAlternatingTree_decorateSym`,
  `PlanarShape.decTreeMapFreq_decorateSym`, `PlanarShape.treeOsc_decorateSym_eq_decorate`,
  `PlanarShape.elemDiff_decorateSym`, `PlanarShape.treeSymFactor_decorateSym`,
  `exists_leafEquiv_decorateSym_of_toErasedTree_eq`: symbolic leaf-indexed decorated planar
  Duhamel trees and fiber leaf bijections.
- `adaptApproxPlanarTerm`, `adaptApproxUpsilonTreeTerm`, `adaptApproxShapeTerm`,
  `adaptLowRegScheme`, `adaptLowRegScheme_eq_sum_adaptApproxPlanarTerm`,
  `adaptLocalErrPlanarTerm`, `adaptLocalErrUpsilonTerm`, `adaptLocalErrShapeTerm`,
  `adaptLowRegSchemeErrSum`, `adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm`:
  regularity-adaptive B-series scheme $U_k^{n,r}(t, u_0)$ and local-error sum with independent
  symbolic leaf variables.
- `norm_treeSeries_sub_adaptLowRegScheme_le`, `main_low_schemes_adaptive`,
  `tsum_norm_sub_adaptLowRegScheme_le`, `local_error_physical_adaptive`: regularity-adaptive
  Corollary `main_low_schemes` and Remark `local_error_physical`.

## Source correspondence

- Corollary `main_low_schemes` (`arXiv:2511.07838`, Section 5, `\eqref{genscheme_low}`–
  `\eqref{local_low}`, regularity-adaptive splitting): `adaptLowRegScheme`,
  `adaptLowRegSchemeErrSum`, `main_low_schemes_adaptive`, `tsum_norm_sub_adaptLowRegScheme_le`.
- Remark `local_error_physical` (`arXiv:2511.07838`, Section 5, `\eqref{eq:deflocalErr}`–
  `\eqref{eq:deflocalErrBound}`, regularity-adaptive splitting): `local_error_physical_adaptive`.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Symbolic leaf-indexed planar decoration `PlanarShape.decorateSym` -/

/-- Inclusion of the `i`-th positive child's leaves into `(PlanarShape.node posCh negCh).Leaf`. -/
def PlanarShape.leafInl {nPos nNeg : ℕ}
    {posCh : Fin nPos → PlanarShape nPos nNeg} {negCh : Fin nNeg → PlanarShape nPos nNeg}
    (i : Fin nPos) (ℓ : (posCh i).Leaf) : (PlanarShape.node posCh negCh).Leaf :=
  Sum.inl ⟨i, ℓ⟩

/-- Inclusion of the `j`-th conjugate child's leaves into `(PlanarShape.node posCh negCh).Leaf`. -/
def PlanarShape.leafInr {nPos nNeg : ℕ}
    {posCh : Fin nPos → PlanarShape nPos nNeg} {negCh : Fin nNeg → PlanarShape nPos nNeg}
    (j : Fin nNeg) (ℓ : (negCh j).Leaf) : (PlanarShape.node posCh negCh).Leaf :=
  Sum.inr ⟨j, ℓ⟩

/-- Unique leaf element of `PlanarShape.single`. -/
def PlanarShape.leafSingle {nPos nNeg : ℕ} :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).Leaf :=
  PUnit.unit

theorem PlanarShape.leafSingle_def {nPos nNeg : ℕ} :
    (PlanarShape.leafSingle (nPos := nPos) (nNeg := nNeg)) = PUnit.unit := by rfl

theorem PlanarShape.leafInl_def {nPos nNeg : ℕ}
    {posCh : Fin nPos → PlanarShape nPos nNeg} {negCh : Fin nNeg → PlanarShape nPos nNeg}
    (i : Fin nPos) (ℓ : (posCh i).Leaf) :
    PlanarShape.leafInl (posCh := posCh) (negCh := negCh) i ℓ = Sum.inl ⟨i, ℓ⟩ := by rfl

theorem PlanarShape.leafInr_def {nPos nNeg : ℕ}
    {posCh : Fin nPos → PlanarShape nPos nNeg} {negCh : Fin nNeg → PlanarShape nPos nNeg}
    (j : Fin nNeg) (ℓ : (negCh j).Leaf) :
    PlanarShape.leafInr (posCh := posCh) (negCh := negCh) j ℓ = Sum.inr ⟨j, ℓ⟩ := by rfl

/-- Symbolic root frequency $\sum \pm k_\ell \in \mathrm{SymFreq}\,\pi.\mathrm{Leaf}$ of a
planar Duhamel shape `π` with independent leaf variables `symVar ℓ`. -/
noncomputable def PlanarShape.rootFreqSym {nPos nNeg : ℕ} :
    ∀ (π : PlanarShape nPos nNeg), SymFreq π.Leaf
  | .single => symVar (PlanarShape.leafSingle (nPos := nPos) (nNeg := nNeg))
  | .node posCh negCh =>
      (∑ i, Finsupp.mapDomain (PlanarShape.leafInl (posCh := posCh) (negCh := negCh) i)
          (posCh i).rootFreqSym) -
        (∑ j, Finsupp.mapDomain (PlanarShape.leafInr (posCh := posCh) (negCh := negCh) j)
          (negCh j).rootFreqSym)

@[simp]
theorem PlanarShape.rootFreqSym_single {nPos nNeg : ℕ} :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).rootFreqSym =
      symVar (PlanarShape.leafSingle (nPos := nPos) (nNeg := nNeg)) := by rfl

@[simp]
theorem PlanarShape.rootFreqSym_node {nPos nNeg : ℕ}
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg) :
    (PlanarShape.node posCh negCh).rootFreqSym =
      (∑ i, Finsupp.mapDomain (PlanarShape.leafInl (posCh := posCh) (negCh := negCh) i)
          (posCh i).rootFreqSym) -
        (∑ j, Finsupp.mapDomain (PlanarShape.leafInr (posCh := posCh) (negCh := negCh) j)
          (negCh j).rootFreqSym) := by rfl

private lemma evalSymFreq_finset_sum {ι α : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (s : Finset α) (f : α → SymFreq ι) :
    evalSymFreq κ (∑ x ∈ s, f x) = ∑ x ∈ s, evalSymFreq κ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluating `π.rootFreqSym` at `κ : π.Leaf → Fin d → ℤ` recovers `π.rootFreq κ`. -/
@[simp]
theorem PlanarShape.evalSymFreq_rootFreqSym {nPos nNeg d : ℕ} (π : PlanarShape nPos nNeg)
    (κ : π.Leaf → Fin d → ℤ) :
    evalSymFreq κ π.rootFreqSym = π.rootFreq κ := by
  induction π with
  | single =>
    rw [PlanarShape.rootFreqSym_single, PlanarShape.rootFreq_single, evalSymFreq_symVar]
    rfl
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.rootFreqSym_node, PlanarShape.rootFreq_node, evalSymFreq_sub,
      evalSymFreq_finset_sum, evalSymFreq_finset_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [evalSymFreq_mapDomain]
        exact ihpos i _
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [evalSymFreq_mapDomain]
        exact ihneg j _

/-- Symbolic leaf-indexed decorated tree `π.decorateSym a : DecTree π.Leaf` keeping every leaf
variable `k_ℓ = symVar ℓ` algebraically independent before numerical evaluation. -/
noncomputable def PlanarShape.decorateSym {nPos nNeg : ℕ} :
    EdgeParity → ∀ (π : PlanarShape nPos nNeg), DecTree π.Leaf
  | a, .single =>
      leaf a (symVar (PlanarShape.leafSingle (nPos := nPos) (nNeg := nNeg)))
  | a, .node posCh negCh =>
      let k := (PlanarShape.node posCh negCh).rootFreqSym
      plantT1 a k
        {plantT2 a k
          ((Finset.univ.val.map fun i ↦
              decTreeMapFreq
                (Finsupp.mapDomain (PlanarShape.leafInl (posCh := posCh) (negCh := negCh) i))
                ((posCh i).decorateSym a)) +
            (Finset.univ.val.map fun j ↦
              decTreeMapFreq
                (Finsupp.mapDomain (PlanarShape.leafInr (posCh := posCh) (negCh := negCh) j))
                ((negCh j).decorateSym a.flip)))}

@[simp]
theorem PlanarShape.decorateSym_single {nPos nNeg : ℕ} (a : EdgeParity) :
    (PlanarShape.single (nPos := nPos) (nNeg := nNeg)).decorateSym a =
      leaf a (symVar (PlanarShape.leafSingle (nPos := nPos) (nNeg := nNeg))) := by
  rfl

@[simp]
theorem PlanarShape.decorateSym_node {nPos nNeg : ℕ} (a : EdgeParity)
    (posCh : Fin nPos → PlanarShape nPos nNeg) (negCh : Fin nNeg → PlanarShape nPos nNeg) :
    (PlanarShape.node posCh negCh).decorateSym a =
      let k := (PlanarShape.node posCh negCh).rootFreqSym
      plantT1 a k
        {plantT2 a k
          ((Finset.univ.val.map fun i ↦
              decTreeMapFreq
                (Finsupp.mapDomain (PlanarShape.leafInl (posCh := posCh) (negCh := negCh) i))
                ((posCh i).decorateSym a)) +
            (Finset.univ.val.map fun j ↦
              decTreeMapFreq
                (Finsupp.mapDomain (PlanarShape.leafInr (posCh := posCh) (negCh := negCh) j))
                ((negCh j).decorateSym a.flip)))} := by rfl

@[simp]
theorem PlanarShape.decorateSym_rootLabel {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) :
    (π.decorateSym a).rootLabel = (.t1, a) := by
  cases π with
  | single => rw [PlanarShape.decorateSym_single, leaf_def, DecTree.rootLabel_plant]
  | node posCh negCh => rw [PlanarShape.decorateSym_node, plantT1_def, DecTree.rootLabel_plant]

@[simp]
theorem PlanarShape.decorateSym_rootFreq {nPos nNeg : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) :
    (π.decorateSym a).rootFreq = π.rootFreqSym := by
  cases π with
  | single => rw [PlanarShape.decorateSym_single, PlanarShape.rootFreqSym_single, leaf_def,
      DecTree.rootFreq_plant]
  | node posCh negCh => rw [PlanarShape.decorateSym_node, plantT1_def, DecTree.rootFreq_plant]

/-- Every symbolic decorated planar tree `π.decorateSym a` is alternating. -/
theorem PlanarShape.isAlternatingTree_decorateSym {nPos nNeg : ℕ} (π : PlanarShape nPos nNeg)
    (a : EdgeParity) :
    IsAlternatingTree (π.decorateSym a) := by
  induction π generalizing a with
  | single =>
    rw [PlanarShape.decorateSym_single, leaf_def, ← plantT1_def, isAlternatingTree_plantT1]
    exact Or.inl rfl
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.decorateSym_node, isAlternatingTree_plantT1]
    refine Or.inr ⟨_, rfl, by simp [plantT2_def], ?_⟩
    rw [isAlternatingTree_plantT2]
    intro c hc
    rcases Multiset.mem_add.mp hc with h1 | h2
    · rcases Multiset.mem_map.mp h1 with ⟨i, _, rfl⟩
      exact ⟨by simp, isAlternatingTree_decTreeMapFreq _ (ihpos i a)⟩
    · rcases Multiset.mem_map.mp h2 with ⟨j, _, rfl⟩
      exact ⟨by simp, isAlternatingTree_decTreeMapFreq _ (ihneg j a.flip)⟩

/-- Specializing every node frequency of `π.decorateSym a` along `κ` yields `π.decorate a κ`. -/
theorem PlanarShape.decTreeMapFreq_decorateSym {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) :
    decTreeMapFreq (fun ℓ ↦ freqToSym (evalSymFreq κ ℓ)) (π.decorateSym a) = π.decorate a κ := by
  induction π generalizing a with
  | single =>
    rw [PlanarShape.decorateSym_single, PlanarShape.decorate_single, decTreeMapFreq_leaf,
      evalSymFreq_symVar]
    rfl
  | node posCh negCh ihpos ihneg =>
    rw [PlanarShape.decorateSym_node, PlanarShape.decorate_node]
    simp only [decTreeMapFreq_plantT1, Multiset.map_singleton, decTreeMapFreq_plantT2,
      Multiset.map_add, Multiset.map_map, PlanarShape.evalSymFreq_rootFreqSym]
    congr 3; congr 1
    · refine Multiset.map_congr rfl fun i _ ↦ ?_
      rw [Function.comp_apply, decTreeMapFreq_comp]
      have hcomp :
          ((fun ℓ ↦ freqToSym (evalSymFreq κ ℓ)) ∘
              Finsupp.mapDomain (PlanarShape.leafInl (posCh := posCh) (negCh := negCh) i)) =
            fun ℓ ↦ freqToSym (evalSymFreq (fun ℓ' ↦ κ (Sum.inl ⟨i, ℓ'⟩)) ℓ) := by
        funext ℓ; simp [evalSymFreq_mapDomain]; rfl
      rw [hcomp, ihpos i a]
    · refine Multiset.map_congr rfl fun j _ ↦ ?_
      rw [Function.comp_apply, decTreeMapFreq_comp]
      have hcomp :
          ((fun ℓ ↦ freqToSym (evalSymFreq κ ℓ)) ∘
              Finsupp.mapDomain (PlanarShape.leafInr (posCh := posCh) (negCh := negCh) j)) =
            fun ℓ ↦ freqToSym (evalSymFreq (fun ℓ' ↦ κ (Sum.inr ⟨j, ℓ'⟩)) ℓ) := by
        funext ℓ; simp [evalSymFreq_mapDomain]; rfl
      rw [hcomp, ihneg j a.flip]

/-- Exact equality between the oscillatory integral on the symbolic decorated tree
`π.decorateSym a` and the concrete decorated tree `π.decorate a κ`. -/
theorem PlanarShape.treeOsc_decorateSym_eq_decorate {nPos nNeg d σ : ℕ}
    (L : DispersionSymbol d σ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) (t : ℝ) :
    treeOsc (fun o ℓ ↦ evalFreqPoly κ (edgePoly (dispBasePoly L) o ℓ))
        (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) (π.decorateSym a) t =
      treeOsc (liftPhase (dispEdgePhase L)) (liftMult μ) (π.decorate a κ) t := by
  rw [← PlanarShape.decTreeMapFreq_decorateSym a π κ, treeOsc_decTreeMapFreq]
  congr 1
  · ext o ℓ; simp
  · ext p ℓ; simp

private lemma elemDiff_decTreeMapFreq_of_isAlternatingTree {ι₁ ι₂ : Type*} (nPos nNeg : ℕ)
    (f : SymFreq ι₁ → SymFreq ι₂) {T : DecTree ι₁} (halt : IsAlternatingTree T)
    (v : SymFreq ι₂ → ℂ) :
    elemDiff nPos nNeg (decTreeMapFreq f T) v = elemDiff nPos nNeg T (fun k ↦ v (f k)) := by
  classical
  induction T using DecTree.induction with
  | hplant o k F ih =>
    rcases o with ⟨ty, p⟩
    cases ty with
    | t1 =>
      rw [← plantT1_def, isAlternatingTree_plantT1] at halt
      rw [← plantT1_def, decTreeMapFreq_plantT1]
      rcases halt with rfl | ⟨S, rfl, _, hSalt⟩
      · rw [Multiset.map_zero, plantT1_def, plantT1_def, ← leaf_def, ← leaf_def]
        cases p with
        | pos => rw [elemDiff_leaf_pos, elemDiff_leaf_pos]
        | conj => rw [elemDiff_leaf_conj, elemDiff_leaf_conj]
      · rw [Multiset.map_singleton, elemDiff_plantT1_singleton, elemDiff_plantT1_singleton]
        exact ih S (Multiset.mem_singleton_self S) hSalt
    | t2 =>
      rw [← plantT2_def, isAlternatingTree_plantT2] at halt
      rw [← plantT2_def, decTreeMapFreq_plantT2, elemDiff_plantT2, elemDiff_plantT2]
      have hcard : ∀ b : EdgeParity,
          ((F.map (decTreeMapFreq f)).filter fun c ↦ c.rootLabel.2 = b).card =
            (F.filter fun c ↦ c.rootLabel.2 = b).card := fun b ↦ by
        rw [Multiset.filter_map, Multiset.card_map]
        congr 1
        exact Multiset.filter_congr fun c _ ↦ by simp
      have hprod : ((F.map (decTreeMapFreq f)).map fun c ↦ elemDiff nPos nNeg c v).prod =
          (F.map fun c ↦ elemDiff nPos nNeg c fun k ↦ v (f k)).prod := by
        rw [Multiset.map_map]
        exact congrArg Multiset.prod
          (Multiset.map_congr rfl fun c hc ↦ ih c hc (halt c hc).2)
      rw [hcard .pos, hcard .conj, hprod]

/-- Elementary differential of `π.decorateSym a` evaluated on `u₀ ∘ evalSymFreq κ`. -/
theorem PlanarShape.elemDiff_decorateSym {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (κ : π.Leaf → Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    elemDiff nPos nNeg (π.decorateSym a) (fun ℓ ↦ u₀ (evalSymFreq κ ℓ)) =
      (((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℂ) * π.leafProd a κ u₀ := by
  rw [← PlanarShape.elemDiff_decorate a π κ u₀, ← PlanarShape.decTreeMapFreq_decorateSym a π κ,
    elemDiff_decTreeMapFreq_of_isAlternatingTree nPos nNeg _ (π.isAlternatingTree_decorateSym a)]
  simp

/-- Symmetry factor of `π.decorateSym a` equals that of `π.toErasedTree a`. -/
theorem PlanarShape.treeSymFactor_decorateSym {nPos nNeg d : ℕ} (a : EdgeParity)
    (π : PlanarShape nPos nNeg) :
    treeSymFactor (π.decorateSym a) = treeSymFactor (π.toErasedTree (ι := Fin d) a) := by
  rw [← PlanarShape.eraseFreq_decorate a π 0, treeSymFactor_eraseFreq,
    ← PlanarShape.decTreeMapFreq_decorateSym a π 0, treeSymFactor_decTreeMapFreq]

private lemma map_perm_univ_sym {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset.univ.val.map σ = (Finset.univ : Finset (Fin n)).val := by
  have h : Finset.univ.map σ.toEmbedding = Finset.univ := by ext x; simp
  have hv := congrArg Finset.val h
  simpa only [Finset.map_val, Equiv.coe_toEmbedding] using hv

private lemma univ_val_succ_sym (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val =
      (0 : Fin (n + 1)) ::ₘ Finset.univ.val.map Fin.succ := by
  have h : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  rw [h, Finset.insert_val_of_notMem (by simp)]; simp [Finset.map_val]

private lemma exists_perm_of_map_eq_sym {β : Type*} {n : ℕ} (f g : Fin n → β)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  classical
  induction n with
  | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have hmem : f 0 ∈ Finset.univ.val.map g := by
      rw [← h]; exact Multiset.mem_map_of_mem f (Finset.mem_univ (0 : Fin (n + 1)))
    rcases Multiset.mem_map.mp hmem with ⟨j₀, _, hj₀⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    have hgτ0 : g (τ 0) = f 0 := by simp [τ, hj₀]
    have hmap_τ : Finset.univ.val.map (g ∘ τ) = Finset.univ.val.map g := by
      rw [← Multiset.map_map, map_perm_univ_sym]
    have hcons : f 0 ::ₘ Finset.univ.val.map (fun i : Fin n ↦ f i.succ) =
        g (τ 0) ::ₘ Finset.univ.val.map (fun i : Fin n ↦ g (τ i.succ)) := by
      have h' : Finset.univ.val.map f = Finset.univ.val.map (g ∘ τ) := h.trans hmap_τ.symm
      rw [univ_val_succ_sym, Multiset.map_cons, Multiset.map_cons, Multiset.map_map,
        Multiset.map_map] at h'
      exact h'
    rw [hgτ0] at hcons
    obtain ⟨σ', hσ'⟩ := ih (fun i ↦ f i.succ) (fun i ↦ g (τ i.succ))
      ((Multiset.cons_inj_right _).mp hcons)
    let σ_lift : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (σ' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ'.symm i).succ)
        left_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }
    refine ⟨σ_lift.trans τ, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · simp [σ_lift, hgτ0]
    · simpa [σ_lift] using hσ' j

private lemma toErasedTree_node_inj_sym {ι : Type*} {nPos nNeg : ℕ} {a : EdgeParity}
    {pos₁ pos₂ : Fin nPos → PlanarShape nPos nNeg}
    {neg₁ neg₂ : Fin nNeg → PlanarShape nPos nNeg}
    (h : (PlanarShape.node pos₁ neg₁).toErasedTree (ι := ι) a =
      (PlanarShape.node pos₂ neg₂).toErasedTree a) :
    (Finset.univ.val.map fun i ↦ (pos₁ i).toErasedTree (ι := ι) a) =
      (Finset.univ.val.map fun i ↦ (pos₂ i).toErasedTree (ι := ι) a) ∧
    (Finset.univ.val.map fun j ↦ (neg₁ j).toErasedTree (ι := ι) a.flip) =
      (Finset.univ.val.map fun j ↦ (neg₂ j).toErasedTree (ι := ι) a.flip) := by
  simp only [PlanarShape.toErasedTree_node, plantT1_def, plantT2_def] at h
  have hsum : (Finset.univ.val.map fun i ↦ (pos₁ i).toErasedTree (ι := ι) a) +
      (Finset.univ.val.map fun j ↦ (neg₁ j).toErasedTree (ι := ι) a.flip) =
      (Finset.univ.val.map fun i ↦ (pos₂ i).toErasedTree (ι := ι) a) +
      (Finset.univ.val.map fun j ↦ (neg₂ j).toErasedTree (ι := ι) a.flip) :=
    (DecTree.plant_injective (Multiset.singleton_inj.mp (DecTree.plant_injective h).2.2)).2.2
  have hne : a ≠ a.flip := by cases a <;> simp
  have hpos : (Finset.univ.val.map fun i ↦ (pos₁ i).toErasedTree (ι := ι) a) =
      (Finset.univ.val.map fun i ↦ (pos₂ i).toErasedTree (ι := ι) a) := by
    have hfa := congrArg (Multiset.filter fun c : DecTree ι ↦ c.rootLabel.2 = a) hsum
    rw [Multiset.filter_add, Multiset.filter_add] at hfa
    have hf1 : ∀ f : Fin nPos → PlanarShape nPos nNeg,
        (Finset.univ.val.map fun i ↦ (f i).toErasedTree (ι := ι) a).filter
          (fun c ↦ c.rootLabel.2 = a) = Finset.univ.val.map fun i ↦ (f i).toErasedTree a :=
      fun f ↦ Multiset.filter_eq_self.mpr fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨i, _, rfl⟩; simp
    have hf2 : ∀ g : Fin nNeg → PlanarShape nPos nNeg,
        (Finset.univ.val.map fun j ↦ (g j).toErasedTree (ι := ι) a.flip).filter
          (fun c ↦ c.rootLabel.2 = a) = 0 :=
      fun g ↦ Multiset.filter_eq_nil.mpr fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨j, _, rfl⟩; simp [hne.symm]
    rw [hf1 pos₁, hf1 pos₂, hf2 neg₁, hf2 neg₂, add_zero, add_zero] at hfa
    exact hfa
  rw [hpos] at hsum
  exact ⟨hpos, add_left_cancel hsum⟩

/-- Two planar Duhamel shapes with identical edge-only unordered tree admit a leaf bijection
`e : π₁.Leaf ≃ π₂.Leaf` intertwining `rootFreq`, `leafProd`, and `decorateSym`. -/
theorem exists_leafEquiv_decorateSym_of_toErasedTree_eq {nPos nNeg d : ℕ} (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg}
    (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a) :
    ∃ e : π₁.Leaf ≃ π₂.Leaf,
      (∀ κ : π₂.Leaf → Fin d → ℤ, π₁.rootFreq (κ ∘ e) = π₂.rootFreq κ) ∧
      (∀ (κ : π₂.Leaf → Fin d → ℤ) (v : (Fin d → ℤ) → ℂ),
        π₁.leafProd a (κ ∘ e) v = π₂.leafProd a κ v) ∧
      decTreeRename e (π₁.decorateSym a) = π₂.decorateSym a := by
  induction π₁ generalizing a π₂ with
  | single =>
    cases π₂ with
    | single =>
      refine ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
      rw [PlanarShape.decorateSym_single, decTreeRename_def, decTreeMapFreq_leaf]
      simp
    | node _ _ =>
      have hc := congrArg DecTree.children h
      simp [leaf_def, plantT1_def] at hc
  | node pos₁ neg₁ ihpos ihneg =>
    cases π₂ with
    | single =>
      have hc := congrArg DecTree.children h
      simp [leaf_def, plantT1_def] at hc
    | node pos₂ neg₂ =>
      obtain ⟨hpos_eq, hneg_eq⟩ := toErasedTree_node_inj_sym h
      obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq_sym _ _ hpos_eq
      obtain ⟨τ, hτ⟩ := exists_perm_of_map_eq_sym _ _ hneg_eq
      choose ePos hPosFreq hPosProd hPosSym using fun i ↦ ihpos i a (hσ i)
      choose eNeg hNegFreq hNegProd hNegSym using fun j ↦ ihneg j a.flip (hτ j)
      let e : (PlanarShape.node pos₁ neg₁).Leaf ≃ (PlanarShape.node pos₂ neg₂).Leaf :=
        Equiv.sumCongr (Equiv.sigmaCongr σ ePos) (Equiv.sigmaCongr τ eNeg)
      have hrf : ∀ κ : (PlanarShape.node pos₂ neg₂).Leaf → Fin d → ℤ,
          (PlanarShape.node pos₁ neg₁).rootFreq (κ ∘ e) =
            (PlanarShape.node pos₂ neg₂).rootFreq κ := fun κ ↦ by
        simp only [PlanarShape.rootFreq_node]
        congr 1
        · calc
            ∑ i, (pos₁ i).rootFreq (fun ℓ ↦ (κ ∘ e) (Sum.inl ⟨i, ℓ⟩))
              = ∑ i, (pos₂ (σ i)).rootFreq (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩)) :=
                Finset.sum_congr rfl fun i _ ↦ hPosFreq i (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩))
            _ = ∑ i, (pos₂ i).rootFreq (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) :=
                Equiv.sum_comp σ fun i ↦ (pos₂ i).rootFreq (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩))
        · calc
            ∑ j, (neg₁ j).rootFreq (fun ℓ ↦ (κ ∘ e) (Sum.inr ⟨j, ℓ⟩))
              = ∑ j, (neg₂ (τ j)).rootFreq (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩)) :=
                Finset.sum_congr rfl fun j _ ↦ hNegFreq j (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩))
            _ = ∑ j, (neg₂ j).rootFreq (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) :=
                Equiv.sum_comp τ fun j ↦ (neg₂ j).rootFreq (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩))
      have hsymRoot : Finsupp.mapDomain e (PlanarShape.node pos₁ neg₁).rootFreqSym =
          (PlanarShape.node pos₂ neg₂).rootFreqSym := by
        have hposRoot : ∀ i, Finsupp.mapDomain (ePos i) (pos₁ i).rootFreqSym =
            (pos₂ (σ i)).rootFreqSym := fun i ↦ by
          have hrf0 := congrArg DecTree.rootFreq (hPosSym i)
          simpa [decTreeRename_def] using hrf0
        have hnegRoot : ∀ j, Finsupp.mapDomain (eNeg j) (neg₁ j).rootFreqSym =
            (neg₂ (τ j)).rootFreqSym := fun j ↦ by
          have hrf0 := congrArg DecTree.rootFreq (hNegSym j)
          simpa [decTreeRename_def] using hrf0
        rw [PlanarShape.rootFreqSym_node, PlanarShape.rootFreqSym_node,
          show Finsupp.mapDomain e (_ - _) =
              Finsupp.mapDomain e _ - Finsupp.mapDomain e _ from
            map_sub (Finsupp.mapDomain.addMonoidHom (M := ℤ) e) _ _,
          show Finsupp.mapDomain e (∑ i, _) = ∑ i, Finsupp.mapDomain e _ from
            map_sum (Finsupp.mapDomain.addMonoidHom (M := ℤ) e) _ _,
          show Finsupp.mapDomain e (∑ j, _) = ∑ j, Finsupp.mapDomain e _ from
            map_sum (Finsupp.mapDomain.addMonoidHom (M := ℤ) e) _ _]
        congr 1
        · calc
            ∑ i, Finsupp.mapDomain e
                (Finsupp.mapDomain (PlanarShape.leafInl (posCh := pos₁) (negCh := neg₁) i)
                  (pos₁ i).rootFreqSym)
              = ∑ i, Finsupp.mapDomain
                  (PlanarShape.leafInl (posCh := pos₂) (negCh := neg₂) (σ i))
                  (pos₂ (σ i)).rootFreqSym := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Finsupp.mapDomain_comp, ← hposRoot i, ← Finsupp.mapDomain_comp]
                rfl
            _ = ∑ i, Finsupp.mapDomain
                  (PlanarShape.leafInl (posCh := pos₂) (negCh := neg₂) i)
                  (pos₂ i).rootFreqSym :=
                Equiv.sum_comp σ fun i ↦
                  Finsupp.mapDomain (PlanarShape.leafInl (posCh := pos₂) (negCh := neg₂) i)
                    (pos₂ i).rootFreqSym
        · calc
            ∑ j, Finsupp.mapDomain e
                (Finsupp.mapDomain (PlanarShape.leafInr (posCh := pos₁) (negCh := neg₁) j)
                  (neg₁ j).rootFreqSym)
              = ∑ j, Finsupp.mapDomain
                  (PlanarShape.leafInr (posCh := pos₂) (negCh := neg₂) (τ j))
                  (neg₂ (τ j)).rootFreqSym := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finsupp.mapDomain_comp, ← hnegRoot j, ← Finsupp.mapDomain_comp]
                rfl
            _ = ∑ j, Finsupp.mapDomain
                  (PlanarShape.leafInr (posCh := pos₂) (negCh := neg₂) j)
                  (neg₂ j).rootFreqSym :=
                Equiv.sum_comp τ fun j ↦
                  Finsupp.mapDomain (PlanarShape.leafInr (posCh := pos₂) (negCh := neg₂) j)
                    (neg₂ j).rootFreqSym
      refine ⟨e, hrf, fun κ v ↦ ?_, ?_⟩
      · simp only [PlanarShape.leafProd_node]
        congr 1
        · calc
            ∏ i, (pos₁ i).leafProd a (fun ℓ ↦ (κ ∘ e) (Sum.inl ⟨i, ℓ⟩)) v
              = ∏ i, (pos₂ (σ i)).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩)) v :=
                Finset.prod_congr rfl fun i _ ↦ hPosProd i (fun ℓ ↦ κ (Sum.inl ⟨σ i, ℓ⟩)) v
            _ = ∏ i, (pos₂ i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v :=
                Equiv.prod_comp σ fun i ↦ (pos₂ i).leafProd a (fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) v
        · calc
            ∏ j, (neg₁ j).leafProd a.flip (fun ℓ ↦ (κ ∘ e) (Sum.inr ⟨j, ℓ⟩)) v
              = ∏ j, (neg₂ (τ j)).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩)) v :=
                Finset.prod_congr rfl fun j _ ↦ hNegProd j (fun ℓ ↦ κ (Sum.inr ⟨τ j, ℓ⟩)) v
            _ = ∏ j, (neg₂ j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v :=
                Equiv.prod_comp τ fun j ↦ (neg₂ j).leafProd a.flip (fun ℓ ↦ κ (Sum.inr ⟨j, ℓ⟩)) v
      · simp only [PlanarShape.decorateSym_node, decTreeRename_def, decTreeMapFreq_plantT1,
          Multiset.map_singleton, decTreeMapFreq_plantT2, Multiset.map_add, Multiset.map_map,
          hsymRoot]
        congr 3; congr 1
        · have h1 :
              (Finset.univ.val.map (decTreeMapFreq (Finsupp.mapDomain e) ∘ fun i ↦
                decTreeMapFreq
                  (Finsupp.mapDomain (PlanarShape.leafInl (posCh := pos₁) (negCh := neg₁) i))
                  ((pos₁ i).decorateSym a))) =
              Finset.univ.val.map fun i ↦
                decTreeMapFreq
                  (Finsupp.mapDomain (PlanarShape.leafInl (posCh := pos₂) (negCh := neg₂) (σ i)))
                  ((pos₂ (σ i)).decorateSym a) := by
            refine Multiset.map_congr rfl fun i _ ↦ ?_
            rw [Function.comp_apply, decTreeMapFreq_comp, ← hPosSym i, decTreeRename_def,
              decTreeMapFreq_comp]
            congr 1; funext ℓ; rw [Function.comp_apply, Function.comp_apply,
              ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
          rw [h1]
          conv_rhs => rw [← map_perm_univ_sym σ, Multiset.map_map]
          rfl
        · have h1 :
              (Finset.univ.val.map (decTreeMapFreq (Finsupp.mapDomain e) ∘ fun j ↦
                decTreeMapFreq
                  (Finsupp.mapDomain (PlanarShape.leafInr (posCh := pos₁) (negCh := neg₁) j))
                  ((neg₁ j).decorateSym a.flip))) =
              Finset.univ.val.map fun j ↦
                decTreeMapFreq
                  (Finsupp.mapDomain (PlanarShape.leafInr (posCh := pos₂) (negCh := neg₂) (τ j)))
                  ((neg₂ (τ j)).decorateSym a.flip) := by
            refine Multiset.map_congr rfl fun j _ ↦ ?_
            rw [Function.comp_apply, decTreeMapFreq_comp, ← hNegSym j, decTreeRename_def,
              decTreeMapFreq_comp]
            congr 1; funext ℓ; rw [Function.comp_apply, Function.comp_apply,
              ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
          rw [h1]
          conv_rhs => rw [← map_perm_univ_sym τ, Multiset.map_map]
          rfl

/-! ### 2. Symbolic-leaf regularity-adaptive scheme and error theorems -/

private lemma erasedShapesLe_eq_biUnion_sym {ι : Type*} [DecidableEq (DecTree ι)] (nPos nNeg : ℕ)
    (a : EdgeParity) (r : ℕ) :
    erasedShapesLe (ι := ι) nPos nNeg a r =
      (Finset.range (r + 1)).biUnion (erasedShapesOfOrd (ι := ι) nPos nNeg a) := by
  ext T₀
  simp only [mem_erasedShapesLe, mem_planarShapesLe, Finset.mem_biUnion, Finset.mem_range,
    mem_erasedShapesOfOrd, mem_planarShapesOfOrd]
  exact ⟨fun ⟨π, hle, h⟩ ↦ ⟨π.ord, by omega, π, rfl, h⟩,
    fun ⟨m, hm, π, ho, h⟩ ↦ ⟨π, by omega, h⟩⟩

private lemma pairwiseDisjoint_erasedShapesOfOrd_sym {ι : Type*} (nPos nNeg : ℕ)
    (a : EdgeParity) (r : ℕ) :
    Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
      (erasedShapesOfOrd (ι := ι) nPos nNeg a) := by
  intro m₁ _ m₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro T₀ h1 h2
  rcases mem_erasedShapesOfOrd.mp h1 with ⟨π₁, hπ₁, rfl⟩
  rcases mem_erasedShapesOfOrd.mp h2 with ⟨π₂, hπ₂, heq⟩
  have ho1 : treeOrd (π₁.toErasedTree (ι := ι) a) = m₁ := by
    rw [PlanarShape.treeOrd_toErasedTree, mem_planarShapesOfOrd.mp hπ₁]
  have ho2 : treeOrd (π₂.toErasedTree (ι := ι) a) = m₂ := by
    rw [PlanarShape.treeOrd_toErasedTree, mem_planarShapesOfOrd.mp hπ₂]
  exact hne (by rw [← ho1, ← heq, ho2])

private lemma filter_eq_planarFiber_sym {ι : Type*} [DecidableEq (DecTree ι)] (nPos nNeg : ℕ)
    (a : EdgeParity) (m : ℕ) (T₀ : DecTree ι) :
    ((planarShapesOfOrd nPos nNeg m).filter fun π ↦ π.toErasedTree (ι := ι) a = T₀) =
      planarFiber nPos nNeg a m T₀ := by
  ext π; simp [mem_planarFiber]

private lemma abs_le_of_mem_uIcc_zero' {t T : ℝ} (ht : t ∈ Set.uIcc 0 T) : |t| ≤ |T| := by
  rcases Set.mem_uIcc.mp ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
  · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]; linarith

section AdaptSchemeDefs

variable {d σ : ℕ} (nPos nNeg n : ℕ) (αOrd : ℝ) (L : DispersionSymbol d σ)
  (μ : EdgeParity → (Fin d → ℤ) → ℂ)

/-- Planar-shape sum for the symbolic-leaf regularity-adaptive scheme $U_k^{n,r}(t, u_0)$:
`projDom` and `adaptWordDom` act on `π.decorateSym a : DecTree π.Leaf` with independent symbolic
leaf variables before evaluation at `κ`. -/
noncomputable def adaptApproxPlanarTerm (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      π.leafProd a κ u₀ *
        adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
          (π.decorateSym a) t
    else 0

theorem adaptApproxPlanarTerm_def (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptApproxPlanarTerm nPos nNeg n αOrd L μ r a π k t u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          π.leafProd a κ u₀ *
            adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
              (π.decorateSym a) t
        else 0 := by rfl

/-- B-series contribution $\sum_\kappa \frac{\Upsilon(T_{\mathrm{sym}})}{S(T_{\mathrm{sym}})}
(\Pi^{n,r} T_{\mathrm{sym}})(t)$ along a planar representative `π`. -/
noncomputable def adaptApproxUpsilonTreeTerm (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      (elemDiff nPos nNeg (π.decorateSym a) (fun ℓ ↦ u₀ (evalSymFreq κ ℓ)) /
        (treeSymFactor (π.decorateSym a) : ℂ)) *
        adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
          (π.decorateSym a) t
    else 0

theorem adaptApproxUpsilonTreeTerm_def (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptApproxUpsilonTreeTerm nPos nNeg n αOrd L μ r a π k t u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          (elemDiff nPos nNeg (π.decorateSym a) (fun ℓ ↦ u₀ (evalSymFreq κ ℓ)) /
            (treeSymFactor (π.decorateSym a) : ℂ)) *
            adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
              (π.decorateSym a) t
        else 0 := by rfl

theorem adaptApproxUpsilonTreeTerm_eq_scale_adaptApproxPlanarTerm (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptApproxUpsilonTreeTerm nPos nNeg n αOrd L μ r a π k t u₀ =
      ((((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℂ) /
        (treeSymFactor (π.toErasedTree (ι := Fin d) a) : ℂ)) *
        adaptApproxPlanarTerm nPos nNeg n αOrd L μ r a π k t u₀ := by
  rw [adaptApproxUpsilonTreeTerm_def, adaptApproxPlanarTerm_def, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  split_ifs with hk
  · rw [PlanarShape.elemDiff_decorateSym, PlanarShape.treeSymFactor_decorateSym (d := d)]
    ring
  · simp

/-- Unconditional fiber invariance for `adaptApproxPlanarTerm`. -/
theorem adaptApproxPlanarTerm_eq_of_toErasedTree_eq (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptApproxPlanarTerm nPos nNeg n αOrd L μ r a π₁ k t u₀ =
      adaptApproxPlanarTerm nPos nNeg n αOrd L μ r a π₂ k t u₀ := by
  obtain ⟨e, hrf, hlp, hsym⟩ := exists_leafEquiv_decorateSym_of_toErasedTree_eq a h
  let E : (π₂.Leaf → Fin d → ℤ) ≃ (π₁.Leaf → Fin d → ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [adaptApproxPlanarTerm_def, adaptApproxPlanarTerm_def, ← Equiv.tsum_eq E]
  refine tsum_congr fun κ ↦ ?_
  have hE : E κ = κ ∘ e := rfl
  rw [hE, hrf κ, hlp κ u₀, ← hsym, adaptApproxTreeOsc_decTreeRename]

/-- Unconditional fiber invariance for `adaptApproxUpsilonTreeTerm`. -/
theorem adaptApproxUpsilonTreeTerm_eq_of_toErasedTree_eq (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptApproxUpsilonTreeTerm nPos nNeg n αOrd L μ r a π₁ k t u₀ =
      adaptApproxUpsilonTreeTerm nPos nNeg n αOrd L μ r a π₂ k t u₀ := by
  have hord : π₁.ord = π₂.ord := by
    have := congrArg treeOrd h
    simpa [PlanarShape.treeOrd_toErasedTree] using this
  rw [adaptApproxUpsilonTreeTerm_eq_scale_adaptApproxPlanarTerm,
    adaptApproxUpsilonTreeTerm_eq_scale_adaptApproxPlanarTerm, h, hord,
    adaptApproxPlanarTerm_eq_of_toErasedTree_eq nPos nNeg n αOrd L μ r a h]

/-- Canonical unordered shape contribution to the symbolic-leaf regularity-adaptive scheme. -/
noncomputable def adaptApproxShapeTerm (r : ℕ) (a : EdgeParity) (T₀ : DecTree (Fin d))
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) : ℂ := by
  classical
  exact if h : ∃ π : PlanarShape nPos nNeg, π.toErasedTree (ι := Fin d) a = T₀ then
    adaptApproxUpsilonTreeTerm nPos nNeg n αOrd L μ r a h.choose k t u₀
  else 0

@[simp]
theorem adaptApproxShapeTerm_toErasedTree (r : ℕ) (a : EdgeParity) (π : PlanarShape nPos nNeg)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptApproxShapeTerm nPos nNeg n αOrd L μ r a (π.toErasedTree a) k t u₀ =
      adaptApproxUpsilonTreeTerm nPos nNeg n αOrd L μ r a π k t u₀ := by
  classical
  rw [adaptApproxShapeTerm]
  split_ifs with h
  · exact adaptApproxUpsilonTreeTerm_eq_of_toErasedTree_eq nPos nNeg n αOrd L μ r a
      h.choose_spec k t u₀
  · exact absurd ⟨π, rfl⟩ h

/-- Symbolic-leaf regularity-adaptive low-regularity scheme $U_k^{n,r}(t, u_0)$ from Corollary
`main_low_schemes` (`\eqref{genscheme_low}`) with independent leaf variables per tree shape. -/
noncomputable def adaptLowRegScheme (r : ℕ) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
    adaptApproxShapeTerm nPos nNeg n αOrd L μ r .pos T₀ k t u₀

theorem adaptLowRegScheme_def (r : ℕ) (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀ =
      ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
        adaptApproxShapeTerm nPos nNeg n αOrd L μ r .pos T₀ k t u₀ := by rfl

/-- Exact B-series identity equating `adaptLowRegScheme` to the unweighted planar-shape sum. -/
theorem adaptLowRegScheme_eq_sum_adaptApproxPlanarTerm (r : ℕ) (k : Fin d → ℤ) (t : ℝ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀ =
      ∑ m ∈ Finset.range (r + 1),
        ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          adaptApproxPlanarTerm nPos nNeg n αOrd L μ r .pos π k t u₀ := by
  classical
  rw [adaptLowRegScheme_def, erasedShapesLe_eq_biUnion_sym,
    Finset.sum_biUnion (pairwiseDisjoint_erasedShapesOfOrd_sym nPos nNeg .pos r)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := planarShapesOfOrd nPos nNeg m)
    (t := erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos m)
    (g := PlanarShape.toErasedTree (ι := Fin d) .pos)
    (fun π hπ ↦ mem_erasedShapesOfOrd.mpr ⟨π, hπ, rfl⟩)]
  refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
  rcases mem_erasedShapesOfOrd.mp hT₀ with ⟨π₀, hπ₀, rfl⟩
  have hord : π₀.ord = m := mem_planarShapesOfOrd.mp hπ₀
  have hconst : ∀ π ∈ (planarShapesOfOrd nPos nNeg m).filter
      (fun π ↦ π.toErasedTree (ι := Fin d) .pos = π₀.toErasedTree .pos),
      adaptApproxPlanarTerm nPos nNeg n αOrd L μ r .pos π k t u₀ =
        adaptApproxPlanarTerm nPos nNeg n αOrd L μ r .pos π₀ k t u₀ :=
    fun π hπ ↦ adaptApproxPlanarTerm_eq_of_toErasedTree_eq nPos nNeg n αOrd L μ r .pos
      (Finset.mem_filter.mp hπ).2 k t u₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    adaptApproxShapeTerm_toErasedTree, adaptApproxUpsilonTreeTerm_eq_scale_adaptApproxPlanarTerm,
    hord]
  have hcard := card_planarFiber_mul_treeSymFactor nPos nNeg .pos m hT₀
  have hS_ne : (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (treeSymFactor_pos _).ne'
  have hcard_c :
      ((planarFiber nPos nNeg .pos m (π₀.toErasedTree (ι := Fin d) .pos)).card : ℂ) =
        (((nPos.factorial * nNeg.factorial) ^ m : ℕ) : ℂ) /
          (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℂ) := by
    rw [eq_div_iff hS_ne]; exact_mod_cast hcard
  rw [filter_eq_planarFiber_sym]
  exact congrArg (· * adaptApproxPlanarTerm nPos nNeg n αOrd L μ r .pos π₀ k t u₀) hcard_c.symm

/-- Planar-shape sum for the symbolic-leaf regularity-adaptive local-error bound. -/
noncomputable def adaptLocalErrPlanarTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      ‖π.leafProd a κ u₀‖ *
        adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
          (π.decorateSym a)
    else 0

theorem adaptLocalErrPlanarTerm_def (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r a π k u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          ‖π.leafProd a κ u₀‖ *
            adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
              (π.decorateSym a)
        else 0 := by rfl

theorem adaptLocalErrPlanarTerm_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    0 ≤ adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r a π k u₀ := by
  rw [adaptLocalErrPlanarTerm_def]
  refine tsum_nonneg fun κ ↦ ?_
  split_ifs
  · exact mul_nonneg (norm_nonneg _) (adaptLocalErrConst_nonneg n αOrd (dispBasePoly L) κ _ hT r _)
  · exact le_rfl

/-- B-series error contribution along a planar representative `π`. -/
noncomputable def adaptLocalErrUpsilonTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' κ : π.Leaf → (Fin d → ℤ),
    if π.rootFreq κ = k then
      (‖elemDiff nPos nNeg (π.decorateSym a) (fun ℓ ↦ u₀ (evalSymFreq κ ℓ))‖ /
        (treeSymFactor (π.decorateSym a) : ℝ)) *
        adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
          (π.decorateSym a)
    else 0

theorem adaptLocalErrUpsilonTerm_def (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLocalErrUpsilonTerm nPos nNeg n αOrd L μ Tmax r a π k u₀ =
      ∑' κ : π.Leaf → (Fin d → ℤ),
        if π.rootFreq κ = k then
          (‖elemDiff nPos nNeg (π.decorateSym a) (fun ℓ ↦ u₀ (evalSymFreq κ ℓ))‖ /
            (treeSymFactor (π.decorateSym a) : ℝ)) *
            adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
              (π.decorateSym a)
        else 0 := by rfl

theorem adaptLocalErrUpsilonTerm_eq_scale_adaptLocalErrPlanarTerm (Tmax : ℝ) (r : ℕ)
    (a : EdgeParity) (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLocalErrUpsilonTerm nPos nNeg n αOrd L μ Tmax r a π k u₀ =
      ((((nPos.factorial * nNeg.factorial) ^ π.ord : ℕ) : ℝ) /
        (treeSymFactor (π.toErasedTree (ι := Fin d) a) : ℝ)) *
        adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r a π k u₀ := by
  rw [adaptLocalErrUpsilonTerm_def, adaptLocalErrPlanarTerm_def, ← tsum_mul_left]
  refine tsum_congr fun κ ↦ ?_
  split_ifs with hk
  · rw [PlanarShape.elemDiff_decorateSym, norm_mul, Complex.norm_natCast,
      PlanarShape.treeSymFactor_decorateSym (d := d)]
    ring
  · simp

/-- Unconditional fiber invariance for `adaptLocalErrPlanarTerm`. -/
theorem adaptLocalErrPlanarTerm_eq_of_toErasedTree_eq (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r a π₁ k u₀ =
      adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r a π₂ k u₀ := by
  obtain ⟨e, hrf, hlp, hsym⟩ := exists_leafEquiv_decorateSym_of_toErasedTree_eq a h
  let E : (π₂.Leaf → Fin d → ℤ) ≃ (π₁.Leaf → Fin d → ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [adaptLocalErrPlanarTerm_def, adaptLocalErrPlanarTerm_def, ← Equiv.tsum_eq E]
  refine tsum_congr fun κ ↦ ?_
  have hE : E κ = κ ∘ e := rfl
  rw [hE, hrf κ, hlp κ u₀, ← hsym, adaptLocalErrConst_decTreeRename]

/-- Unconditional fiber invariance for `adaptLocalErrUpsilonTerm`. -/
theorem adaptLocalErrUpsilonTerm_eq_of_toErasedTree_eq (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    {π₁ π₂ : PlanarShape nPos nNeg} (h : π₁.toErasedTree (ι := Fin d) a = π₂.toErasedTree a)
    (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLocalErrUpsilonTerm nPos nNeg n αOrd L μ Tmax r a π₁ k u₀ =
      adaptLocalErrUpsilonTerm nPos nNeg n αOrd L μ Tmax r a π₂ k u₀ := by
  have hord : π₁.ord = π₂.ord := by
    have := congrArg treeOrd h
    simpa [PlanarShape.treeOrd_toErasedTree] using this
  rw [adaptLocalErrUpsilonTerm_eq_scale_adaptLocalErrPlanarTerm,
    adaptLocalErrUpsilonTerm_eq_scale_adaptLocalErrPlanarTerm, h, hord,
    adaptLocalErrPlanarTerm_eq_of_toErasedTree_eq nPos nNeg n αOrd L μ Tmax r a h]

/-- Canonical unordered shape contribution to the regularity-adaptive local-error B-series. -/
noncomputable def adaptLocalErrShapeTerm (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (T₀ : DecTree (Fin d)) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) : ℝ := by
  classical
  exact if h : ∃ π : PlanarShape nPos nNeg, π.toErasedTree (ι := Fin d) a = T₀ then
    adaptLocalErrUpsilonTerm nPos nNeg n αOrd L μ Tmax r a h.choose k u₀
  else 0

@[simp]
theorem adaptLocalErrShapeTerm_toErasedTree (Tmax : ℝ) (r : ℕ) (a : EdgeParity)
    (π : PlanarShape nPos nNeg) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLocalErrShapeTerm nPos nNeg n αOrd L μ Tmax r a (π.toErasedTree a) k u₀ =
      adaptLocalErrUpsilonTerm nPos nNeg n αOrd L μ Tmax r a π k u₀ := by
  classical
  rw [adaptLocalErrShapeTerm]
  split_ifs with h
  · exact adaptLocalErrUpsilonTerm_eq_of_toErasedTree_eq nPos nNeg n αOrd L μ Tmax r a
      h.choose_spec k u₀
  · exact absurd ⟨π, rfl⟩ h

/-- Symbolic-leaf regularity-adaptive local-error B-series sum from `\eqref{local_low}`. -/
noncomputable def adaptLowRegSchemeErrSum (Tmax : ℝ) (r : ℕ) (k : Fin d → ℤ)
    (u₀ : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
    adaptLocalErrShapeTerm nPos nNeg n αOrd L μ Tmax r .pos T₀ k u₀

theorem adaptLowRegSchemeErrSum_def (Tmax : ℝ) (r : ℕ) (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ Tmax r k u₀ =
      ∑ T₀ ∈ erasedShapesLe (ι := Fin d) nPos nNeg .pos r,
        adaptLocalErrShapeTerm nPos nNeg n αOrd L μ Tmax r .pos T₀ k u₀ := by rfl

/-- Exact B-series identity equating `adaptLowRegSchemeErrSum` to the unweighted planar sum. -/
theorem adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm (Tmax : ℝ) (r : ℕ)
    (k : Fin d → ℤ) (u₀ : (Fin d → ℤ) → ℂ) :
    adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ Tmax r k u₀ =
      ∑ m ∈ Finset.range (r + 1),
        ∑ π ∈ planarShapesOfOrd nPos nNeg m,
          adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r .pos π k u₀ := by
  classical
  rw [adaptLowRegSchemeErrSum_def, erasedShapesLe_eq_biUnion_sym,
    Finset.sum_biUnion (pairwiseDisjoint_erasedShapesOfOrd_sym nPos nNeg .pos r)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := planarShapesOfOrd nPos nNeg m)
    (t := erasedShapesOfOrd (ι := Fin d) nPos nNeg .pos m)
    (g := PlanarShape.toErasedTree (ι := Fin d) .pos)
    (fun π hπ ↦ mem_erasedShapesOfOrd.mpr ⟨π, hπ, rfl⟩)]
  refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
  rcases mem_erasedShapesOfOrd.mp hT₀ with ⟨π₀, hπ₀, rfl⟩
  have hord : π₀.ord = m := mem_planarShapesOfOrd.mp hπ₀
  have hconst : ∀ π ∈ (planarShapesOfOrd nPos nNeg m).filter
      (fun π ↦ π.toErasedTree (ι := Fin d) .pos = π₀.toErasedTree .pos),
      adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r .pos π k u₀ =
        adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r .pos π₀ k u₀ :=
    fun π hπ ↦ adaptLocalErrPlanarTerm_eq_of_toErasedTree_eq nPos nNeg n αOrd L μ Tmax r .pos
      (Finset.mem_filter.mp hπ).2 k u₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    adaptLocalErrShapeTerm_toErasedTree,
    adaptLocalErrUpsilonTerm_eq_scale_adaptLocalErrPlanarTerm, hord]
  have hcard := card_planarFiber_mul_treeSymFactor nPos nNeg .pos m hT₀
  have hS_ne : (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (treeSymFactor_pos _).ne'
  have hcard_r :
      ((planarFiber nPos nNeg .pos m (π₀.toErasedTree (ι := Fin d) .pos)).card : ℝ) =
        (((nPos.factorial * nNeg.factorial) ^ m : ℕ) : ℝ) /
          (treeSymFactor (π₀.toErasedTree (ι := Fin d) .pos) : ℝ) := by
    rw [eq_div_iff hS_ne]; exact_mod_cast hcard
  rw [filter_eq_planarFiber_sym]
  exact congrArg (· * adaptLocalErrPlanarTerm nPos nNeg n αOrd L μ Tmax r .pos π₀ k u₀) hcard_r.symm

theorem adaptLowRegSchemeErrSum_nonneg {Tmax : ℝ} (hT : 0 ≤ Tmax) (r : ℕ) (k : Fin d → ℤ)
    (u₀ : (Fin d → ℤ) → ℂ) :
    0 ≤ adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ Tmax r k u₀ := by
  rw [adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun π _ ↦
    adaptLocalErrPlanarTerm_nonneg nPos nNeg n αOrd L μ hT r .pos π k u₀

end AdaptSchemeDefs

/-- Per-mode tree-series approximation bound for the symbolic-leaf regularity-adaptive scheme. -/
theorem norm_treeSeries_sub_adaptLowRegScheme_le {d σ nPos nNeg n r : ℕ} {αOrd : ℝ}
    (L : DispersionSymbol d σ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    {Tmax : ℝ} (hT : 0 ≤ Tmax) {t : ℝ} (ht : |t| ≤ Tmax) (k : Fin d → ℤ)
    (u₀ : (Fin d → ℤ) → ℂ)
    (hsumU : ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          π.leafProd .pos κ u₀ *
            treeOsc (liftPhase (dispEdgePhase L)) (liftMult μ) (π.decorate .pos κ) t
        else 0)
    (herrSum : ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
              (π.decorateSym .pos)
        else 0) :
    ‖treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀ -
        adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖ ≤
      |t| ^ (r + 1) * adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ Tmax r k u₀ := by
  rw [treeSeries_eq_sum_planarTerm, adaptLowRegScheme_eq_sum_adaptApproxPlanarTerm,
    adaptLowRegSchemeErrSum_eq_sum_adaptLocalErrPlanarTerm, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hmle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π hπ ↦ ?_)
  rw [planarTerm_def, adaptApproxPlanarTerm_def, adaptLocalErrPlanarTerm_def, ← tsum_mul_left]
  set f : (π.Leaf → Fin d → ℤ) → ℂ := fun κ ↦
    if π.rootFreq κ = k then
      π.leafProd .pos κ u₀ *
        treeOsc (liftPhase (dispEdgePhase L)) (liftMult μ) (π.decorate .pos κ) t
    else 0
  set g : (π.Leaf → Fin d → ℤ) → ℂ := fun κ ↦
    if π.rootFreq κ = k then
      π.leafProd .pos κ u₀ *
        adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
          (π.decorateSym .pos) t
    else 0
  set b : (π.Leaf → Fin d → ℤ) → ℝ := fun κ ↦
    if π.rootFreq κ = k then
      ‖π.leafProd .pos κ u₀‖ *
        adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) Tmax r
          (π.decorateSym .pos)
    else 0
  have hf_sum : Summable f := hsumU m hmle π hπ
  have hb_sum : Summable b := herrSum m hmle π hπ
  have hpt : ∀ κ, ‖f κ - g κ‖ ≤ |t| ^ (r + 1) * b κ := fun κ ↦ by
    simp only [f, g, b]
    split_ifs with hk
    · rw [← mul_sub, norm_mul, ← PlanarShape.treeOsc_decorateSym_eq_decorate L μ .pos π κ t]
      calc
        ‖π.leafProd .pos κ u₀‖ *
            ‖treeOsc (fun o ℓ ↦ evalFreqPoly κ (edgePoly (dispBasePoly L) o ℓ))
              (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) (π.decorateSym .pos) t -
            adaptApproxTreeOsc n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) r
              (π.decorateSym .pos) t‖
          ≤ ‖π.leafProd .pos κ u₀‖ *
              (|t| ^ (r + 1) *
                adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ))
                  Tmax r (π.decorateSym .pos)) :=
            mul_le_mul_of_nonneg_left
              (norm_treeOsc_sub_adaptApproxTreeOsc_le n αOrd (dispBasePoly L) κ
                (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) hT r
                (π.isAlternatingTree_decorateSym .pos) ht) (norm_nonneg _)
        _ = |t| ^ (r + 1) *
              (‖π.leafProd .pos κ u₀‖ *
                adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ))
                  Tmax r (π.decorateSym .pos)) := by ring
    · simp
  have hdiff_norm_sum : Summable fun κ ↦ ‖f κ - g κ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hb_sum.mul_left _)
  have hg_sum : Summable g := by
    have hrew : g = fun κ ↦ f κ - (f κ - g κ) := funext fun κ ↦ by ring
    rw [hrew]
    exact hf_sum.sub (Summable.of_norm hdiff_norm_sum)
  rw [← hf_sum.tsum_sub hg_sum]
  exact (norm_tsum_le_tsum_norm hdiff_norm_sum).trans
    (hdiff_norm_sum.tsum_le_tsum hpt (hb_sum.mul_left _))

private def posOnlySymPhase {d : ℕ} (ω : EdgeLabel → (Fin d → ℤ) → ℝ) :
    EdgeLabel → (Fin d → ℤ) → ℝ
  | (.t1, .pos), k => ω (.t1, .pos) k
  | (.t1, .conj), k => -ω (.t1, .pos) k
  | (.t2, .pos), k => ω (.t2, .pos) k
  | (.t2, .conj), k => -ω (.t2, .pos) k

private def posOnlySymMult {d : ℕ} (μ : EdgeParity → (Fin d → ℤ) → ℂ) :
    EdgeParity → (Fin d → ℤ) → ℂ
  | .pos, k => μ .pos k
  | .conj, k => -star (μ .pos k)

private lemma posOnlySym_dispersiveSymmetry {d : ℕ} (ω : EdgeLabel → (Fin d → ℤ) → ℝ)
    (μ : EdgeParity → (Fin d → ℤ) → ℂ) :
    DispersiveSymmetry (posOnlySymPhase ω) (posOnlySymMult μ) where
  phase_t1_conj _ := rfl
  phase_t2_conj _ := rfl
  mult_conj _ := rfl

private lemma posOnlySym_isDuhamelSolution {d nPos : ℕ}
    {ω : EdgeLabel → (Fin d → ℤ) → ℝ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    (hsol : IsDuhamelSolution nPos 0 ω μ u₀ u T) :
    IsDuhamelSolution nPos 0 (posOnlySymPhase ω) (posOnlySymMult μ) u₀ u T where
  continuousOn_mode := hsol.continuousOn_mode
  duhamel_eq := hsol.duhamel_eq

private lemma posOnlySym_weightedL1Bound {d r : ℕ}
    {μ : EdgeParity → (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hbd : WeightedL1Bound μ u T r W CW Cμ M) :
    WeightedL1Bound (posOnlySymMult μ) u T r W CW Cμ M where
  weight_ge_one := hbd.weight_ge_one
  weight_neg := hbd.weight_neg
  cw_ge_one := hbd.cw_ge_one
  weight_zero_le := hbd.weight_zero_le
  weight_add_le := hbd.weight_add_le
  cμ_nonneg := hbd.cμ_nonneg
  mult_le a k := by
    cases a with
    | pos => exact hbd.mult_le .pos k
    | conj =>
      change ‖-star (μ .pos k)‖ ≤ Cμ * W k
      rw [norm_neg, Complex.star_def, Complex.norm_conj]
      exact hbd.mult_le .pos k
  m_nonneg := hbd.m_nonneg
  summable_weight := hbd.summable_weight
  tsum_weight_le := hbd.tsum_weight_le

private lemma treeOsc_decorate_posOnlySym {d nPos : ℕ}
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (π : PlanarShape nPos 0) (κ : π.Leaf → Fin d → ℤ) (t : ℝ) :
    treeOsc (liftPhase (posOnlySymPhase ω)) (liftMult (posOnlySymMult μ))
        (π.decorate .pos κ) t =
      treeOsc (liftPhase ω) (liftMult μ) (π.decorate .pos κ) t := by
  induction π generalizing t with
  | single =>
    simp only [PlanarShape.decorate_single, leaf_def, ← plantT1_def, treeOsc_plantT1,
      forestOsc_zero, mul_one, liftPhase_apply, symToFreq_freqToSym]
    rfl
  | node posCh negCh ihpos _ =>
    rw [treeOsc_decorate_node, treeOsc_decorate_node]
    set k := (PlanarShape.node posCh negCh).rootFreq κ
    have hμ : posOnlySymMult μ .pos k = μ .pos k := rfl
    have hω1 : posOnlySymPhase ω (.t1, .pos) k = ω (.t1, .pos) k := rfl
    have hω2 : posOnlySymPhase ω (.t2, .pos) k = ω (.t2, .pos) k := rfl
    have hint :
        (fun s : ℝ ↦
          Complex.exp (Complex.I * (s : ℂ) * (posOnlySymPhase ω (.t2, .pos) k : ℂ)) *
            ((∏ i, treeOsc (liftPhase (posOnlySymPhase ω)) (liftMult (posOnlySymMult μ))
                ((posCh i).decorate .pos fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
              (∏ j, treeOsc (liftPhase (posOnlySymPhase ω)) (liftMult (posOnlySymMult μ))
                ((negCh j).decorate EdgeParity.pos.flip fun ℓ ↦
                  κ (Sum.inr ⟨j, ℓ⟩)) s))) =
        (fun s : ℝ ↦
          Complex.exp (Complex.I * (s : ℂ) * (ω (.t2, .pos) k : ℂ)) *
            ((∏ i, treeOsc (liftPhase ω) (liftMult μ)
                ((posCh i).decorate .pos fun ℓ ↦ κ (Sum.inl ⟨i, ℓ⟩)) s) *
              (∏ j, treeOsc (liftPhase ω) (liftMult μ)
                ((negCh j).decorate EdgeParity.pos.flip fun ℓ ↦
                  κ (Sum.inr ⟨j, ℓ⟩)) s))) := by
      funext s
      simp only [hω2, Fintype.prod_empty, mul_one]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ ihpos i _ s
    rw [hμ, hω1, hint]

private lemma treeSeries_posOnlySym_eq {d nPos r : ℕ}
    (ω : EdgeLabel → (Fin d → ℤ) → ℝ) (μ : EdgeParity → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (t : ℝ) (u₀ : (Fin d → ℤ) → ℂ) :
    treeSeries nPos 0 (posOnlySymPhase ω) (posOnlySymMult μ) r k t u₀ =
      treeSeries nPos 0 ω μ r k t u₀ := by
  rw [treeSeries_eq_sum_planarTerm, treeSeries_eq_sum_planarTerm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun π _ ↦ ?_
  rw [planarTerm_def, planarTerm_def]
  refine tsum_congr fun κ ↦ ?_
  split_ifs
  · rw [treeOsc_decorate_posOnlySym]
  · rfl

/-- Regularity-adaptive specialization of **Corollary `main_low_schemes`** (`arXiv:2511.07838`,
Section 5, `\eqref{local_low}`) with independent symbolic leaf variables per tree shape.
Odd-order dispersion symbols are covered when `nNeg = 0`, while `DispersiveSymmetry` is required
when `0 < nNeg`. -/
theorem main_low_schemes_adaptive {d σ nPos nNeg n r : ℕ} {αOrd : ℝ}
    {L : DispersionSymbol d σ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : 0 < nNeg → DispersiveSymmetry (dispEdgePhase L) μ)
    (hsol : IsDuhamelSolution nPos nNeg (dispEdgePhase L) μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T) (k : Fin d → ℤ)
    (herrSum : ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) |T| r
              (π.decorateSym .pos)
        else 0) :
    ‖u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
          adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀) := by
  have hts :
      ‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖ ≤
        |t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T := by
    by_cases hnNeg : 0 < nNeg
    · exact norm_sub_treeSeries_le (hsym hnNeg) hsol hbd ht k
    · have hn0 : nNeg = 0 := Nat.eq_zero_of_not_pos hnNeg
      subst hn0
      have hts' := norm_sub_treeSeries_le
        (posOnlySym_dispersiveSymmetry (dispEdgePhase L) μ)
        (posOnlySym_isDuhamelSolution hsol)
        (posOnlySym_weightedL1Bound hbd) ht k
      rwa [treeSeries_posOnlySym_eq] at hts'
  have hsch := norm_treeSeries_sub_adaptLowRegScheme_le L μ (abs_nonneg T)
    (abs_le_of_mem_uIcc_zero' ht) k u₀
    (fun _ hm _ hπ ↦ oscLeaf_summable_of_weightedL1 hsol hbd k t hm hπ) herrSum
  have hrew : u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀ =
      (u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀) +
        (treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀ -
          adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀) := by ring
  rw [hrew, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hts hsch)

/-- Global $\ell^1(\mathbb{Z}^d)$ error estimate for the symbolic-leaf regularity-adaptive
scheme `adaptLowRegScheme`. Odd-order dispersion symbols are covered when `nNeg = 0`, while
`DispersiveSymmetry` is required when `0 < nNeg`. -/
theorem tsum_norm_sub_adaptLowRegScheme_le {d σ nPos nNeg n r : ℕ} {αOrd : ℝ}
    {L : DispersionSymbol d σ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : 0 < nNeg → DispersiveSymmetry (dispEdgePhase L) μ)
    (hsol : IsDuhamelSolution nPos nNeg (dispEdgePhase L) μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T)
    (herrLeaf : ∀ k, ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) |T| r
              (π.decorateSym .pos)
        else 0)
    (herrMode : Summable fun k : Fin d → ℤ ↦
      adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀) :
    (Summable fun k : Fin d → ℤ ↦
        ‖u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖) ∧
      (∑' k : Fin d → ℤ, ‖u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖) ≤
        |t| ^ (r + 1) *
          (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
            ∑' k : Fin d → ℤ, adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀) := by
  have hts :
      (Summable fun k : Fin d → ℤ ↦
          ‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖) ∧
        (∑' k : Fin d → ℤ, ‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖) ≤
          |t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T := by
    by_cases hnNeg : 0 < nNeg
    · exact tsum_norm_sub_treeSeries_le (hsym hnNeg) hsol hbd ht
    · have hn0 : nNeg = 0 := Nat.eq_zero_of_not_pos hnNeg
      subst hn0
      have hts' := tsum_norm_sub_treeSeries_le
        (posOnlySym_dispersiveSymmetry (dispEdgePhase L) μ)
        (posOnlySym_isDuhamelSolution hsol)
        (posOnlySym_weightedL1Bound hbd) ht
      simp_rw [treeSeries_posOnlySym_eq] at hts'
      exact hts'
  have hpt : ∀ k : Fin d → ℤ,
      ‖treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀ -
          adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖ ≤
        |t| ^ (r + 1) * adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀ := fun k ↦
    norm_treeSeries_sub_adaptLowRegScheme_le L μ (abs_nonneg T) (abs_le_of_mem_uIcc_zero' ht) k u₀
      (fun _ hm _ hπ ↦ oscLeaf_summable_of_weightedL1 hsol hbd k t hm hπ) (herrLeaf k)
  have hdom : ∀ k : Fin d → ℤ,
      ‖u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖ ≤
        ‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖ +
          |t| ^ (r + 1) * adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀ := fun k ↦ by
    have hrew : u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀ =
        (u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀) +
          (treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀ -
            adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀) := by ring
    rw [hrew]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hpt k))
  have hrhs_sum : Summable fun k : Fin d → ℤ ↦
      ‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖ +
        |t| ^ (r + 1) * adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀ :=
    hts.1.add (herrMode.mul_left _)
  have hsum : Summable fun k : Fin d → ℤ ↦
      ‖u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hrhs_sum
  refine ⟨hsum, ?_⟩
  calc
    ∑' k, ‖u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖
      ≤ ∑' k, (‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖ +
          |t| ^ (r + 1) * adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀) :=
        hsum.tsum_le_tsum hdom hrhs_sum
    _ = (∑' k, ‖u t k - treeSeries nPos nNeg (dispEdgePhase L) μ r k t u₀‖) +
          |t| ^ (r + 1) * ∑' k, adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀ := by
        rw [hts.1.tsum_add (herrMode.mul_left _), tsum_mul_left]
    _ ≤ |t| ^ (r + 1) * duhamelTreeErrConst nPos nNeg r CW Cμ M T +
          |t| ^ (r + 1) * ∑' k, adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀ :=
        add_le_add hts.2 le_rfl
    _ = |t| ^ (r + 1) *
          (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
            ∑' k, adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀) := by ring

/-- Regularity-adaptive specialization of **Remark `local_error_physical`** (`arXiv:2511.07838`,
Section 5, `\eqref{eq:deflocalErr}`–`\eqref{eq:deflocalErrBound}`). Odd-order dispersion symbols
are covered when `nNeg = 0`, while `DispersiveSymmetry` is required when `0 < nNeg`. -/
theorem local_error_physical_adaptive {d σ nPos nNeg n r : ℕ} {αOrd : ℝ}
    {L : DispersionSymbol d σ} {μ : EdgeParity → (Fin d → ℤ) → ℂ}
    {u₀ : (Fin d → ℤ) → ℂ} {u : ℝ → (Fin d → ℤ) → ℂ} {T : ℝ}
    {W : (Fin d → ℤ) → ℝ} {CW Cμ M : ℝ}
    (hsym : 0 < nNeg → DispersiveSymmetry (dispEdgePhase L) μ)
    (hsol : IsDuhamelSolution nPos nNeg (dispEdgePhase L) μ u₀ u T)
    (hbd : WeightedL1Bound μ u T r W CW Cμ M)
    {t : ℝ} (ht : t ∈ Set.uIcc 0 T)
    (herrLeaf : ∀ k, ∀ m ≤ r, ∀ π ∈ planarShapesOfOrd nPos nNeg m,
      Summable fun κ : π.Leaf → Fin d → ℤ ↦
        if π.rootFreq κ = k then
          ‖π.leafProd .pos κ u₀‖ *
            adaptLocalErrConst n αOrd (dispBasePoly L) κ (fun p ℓ ↦ μ p (evalSymFreq κ ℓ)) |T| r
              (π.decorateSym .pos)
        else 0)
    (herrMode : Summable fun k : Fin d → ℤ ↦
      adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀)
    (x : Fin d → ℝ) :
    ‖fourierEval (u t) x -
        fourierEval (fun k ↦ adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀) x‖ ≤
      |t| ^ (r + 1) *
        (duhamelTreeErrConst nPos nNeg r CW Cμ M T +
          ∑' k : Fin d → ℤ, adaptLowRegSchemeErrSum nPos nNeg n αOrd L μ |T| r k u₀) := by
  have hl1 := tsum_norm_sub_adaptLowRegScheme_le hsym hsol hbd ht herrLeaf herrMode
  have hu_sum : Summable fun k : Fin d → ℤ ↦ ‖u t k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hbd.weight_ge_one k)))
      (hbd.summable_weight t ht)
  have hsch_sum : Summable fun k : Fin d → ℤ ↦
      ‖adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hu_sum.add hl1.1)
    have hrew : adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀ =
        u t k - (u t k - adaptLowRegScheme nPos nNeg n αOrd L μ r k t u₀) := by ring
    conv_lhs => rw [hrew]
    exact norm_sub_le (u t k) _
  exact (norm_fourierEval_sub_le_tsum hu_sum hsch_sum x).trans hl1.2


end Papers.arxiv_2511_07838
