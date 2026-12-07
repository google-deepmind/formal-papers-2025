module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.DiagramInsertion

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting-Map Morphisms and Extended Multi-Index Insertion

Formalizes the counting-map morphism identities (`prop:morphism`, `counting_map_morphism`),
closure of populated multi-indices under single and simultaneous insertion, lifted multi-index
insertions (`insertMAlg`, `simInsertMFull`, `simInsertM`), and the primitive-extended
simultaneous insertion (`barSimInsertM`) together with its `tensorInnerM` duality with
`deltaMMinus` under standard Lean axioms, following Bruned and Hou (`arXiv:2501.08151v3`,
Sections 3.2 and 4.2, `multi_indices_QFT.tex` L2062–2109, L2235–2240, L2701–2710).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

private noncomputable def spanMToRawBasis (M : MultiIndexForest) : MvPolynomial ℕ ℝ := by
  classical
  exact if h : ∃ β : MultiIndex, M = Finsupp.single β 1 then
    MvPolynomial.monomial h.choose.1 (1 : ℝ)
  else 0

private theorem sum_spanMToRawBasis_subset (p : MultiIndexForestAlg) {T : Finset MultiIndexForest}
    (hT : p.support ⊆ T) :
    (∑ M ∈ p.support, p.coeff M • spanMToRawBasis M) =
      ∑ M ∈ T, p.coeff M • spanMToRawBasis M :=
  Finset.sum_subset hT fun _ _ hnot ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]

private theorem forestInnerM_zero_left (y : MultiIndexForestAlg) : forestInnerM 0 y = 0 := by
  simp [forestInnerM_def]

private theorem forestInnerM_zero_right (x : MultiIndexForestAlg) : forestInnerM x 0 = 0 := by
  rw [forestInnerM_comm, forestInnerM_zero_left]

public section

/-! ### Counting-Map Morphisms -/

/-- Linear map sending degree-1 generators `MvPolynomial.X β` in `MultiIndexForestAlg` to
`MvPolynomial.monomial β.1 1` in `MvPolynomial ℕ ℝ`, and all other monomials to `0`. -/
noncomputable def spanMToRawPoly : MultiIndexForestAlg →ₗ[ℝ] MvPolynomial ℕ ℝ where
  toFun p := ∑ M ∈ p.support, p.coeff M • spanMToRawBasis M
  map_add' p q := by
    classical
    let T := p.support ∪ q.support
    have hpq : (p + q).support ⊆ T := MvPolynomial.support_add
    rw [sum_spanMToRawBasis_subset (p + q) hpq,
      sum_spanMToRawBasis_subset p Finset.subset_union_left,
      sum_spanMToRawBasis_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun M _ ↦ by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' r p := by
    rw [RingHom.id_apply, sum_spanMToRawBasis_subset (r • p) MvPolynomial.support_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

@[simp] theorem spanMToRawPoly_X (β : MultiIndex) :
    spanMToRawPoly (MvPolynomial.X β) = MvPolynomial.monomial β.1 1 := by
  classical
  change (∑ M ∈ (MvPolynomial.X β : MultiIndexForestAlg).support,
    (MvPolynomial.X β : MultiIndexForestAlg).coeff M • spanMToRawBasis M) = _
  have hsupp : (MvPolynomial.X β : MultiIndexForestAlg).support ⊆ {Finsupp.single β 1} := by
    rw [MvPolynomial.X]; exact MvPolynomial.support_monomial_subset
  rw [sum_spanMToRawBasis_subset _ hsupp, Finset.sum_singleton, MvPolynomial.X,
    MvPolynomial.coeff_monomial]
  simp only [↓reduceIte, one_smul]
  dsimp only [spanMToRawBasis]
  split_ifs with h
  · rw [((Finsupp.single_left_inj Nat.one_ne_zero).mp h.choose_spec).symm]
  · exact absurd ⟨β, rfl⟩ h

/-- Linear raw counting map `DiagramForestAlg →ₗ[ℝ] MvPolynomial ℕ ℝ`. -/
noncomputable def rawCountingLinear : DiagramForestAlg →ₗ[ℝ] MvPolynomial ℕ ℝ :=
  spanMToRawPoly.comp countingMapAlg.toLinearMap

/-- Unfolding lemma for `rawCountingLinear`. -/
theorem rawCountingLinear_def :
    rawCountingLinear = spanMToRawPoly.comp countingMapAlg.toLinearMap := by rfl

@[simp] theorem rawCountingLinear_X (Γ : FeynmanDiagram) :
    rawCountingLinear (MvPolynomial.X Γ) = MvPolynomial.monomial (countingMap Γ).1 1 := by
  simp [rawCountingLinear]

private theorem pderivList_sum (l : List ℕ) {ι : Type*} (t : Finset ι)
    (f : ι → MvPolynomial ℕ ℝ) :
    pderivList l (∑ x ∈ t, f x) = ∑ x ∈ t, pderivList l (f x) := by
  induction l generalizing f with
  | nil => simp only [pderivList_nil]
  | cons a l ihl =>
    simp only [pderivList_cons, map_sum]; exact ihl (fun x ↦ MvPolynomial.pderiv a (f x))

private theorem sum_emb_eq_pderivList {n : ℕ} (Gbar : ConcreteDiagram) (k : Fin n → ℕ) :
    (Fintype.card { emb : Fin n ↪ Fin Gbar.nv // ∀ i : Fin n, Gbar.arity (emb i) = k i } : ℝ) •
        MvPolynomial.monomial (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (k i) 1) 1 =
      pderivList (List.ofFn k) (MvPolynomial.monomial Gbar.countingMapRaw 1) := by
  classical
  suffices h : ∀ (m : ℕ) (S : Finset (Fin Gbar.nv)) (k : Fin m → ℕ),
      (Fintype.card { emb : Fin m ↪ S // ∀ i : Fin m, Gbar.arity (emb i).1 = k i } : ℝ) •
          MvPolynomial.monomial ((∑ v ∈ S, Finsupp.single (Gbar.arity v) 1) -
            ∑ i : Fin m, Finsupp.single (k i) 1) 1 =
        pderivList (List.ofFn k)
          (MvPolynomial.monomial (∑ v ∈ S, Finsupp.single (Gbar.arity v) 1) 1) by
    have h0 := h n Finset.univ k
    rw [← ConcreteDiagram.countingMapRaw_def] at h0
    let eS : Fin Gbar.nv ≃ (Finset.univ : Finset (Fin Gbar.nv)) :=
      ⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard : Fintype.card { emb : Fin n ↪ Fin Gbar.nv // ∀ i, Gbar.arity (emb i) = k i } =
        Fintype.card { emb : Fin n ↪ (Finset.univ : Finset (Fin Gbar.nv)) //
          ∀ i, Gbar.arity (emb i).1 = k i } :=
      Fintype.card_congr
        ⟨fun ⟨emb, he⟩ ↦ ⟨emb.trans eS.toEmbedding, fun i ↦ he i⟩,
          fun ⟨emb, he⟩ ↦ ⟨emb.trans eS.symm.toEmbedding, fun i ↦ he i⟩,
          fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; rfl), fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; rfl)⟩
    rw [hcard]; exact h0
  intro m
  induction m with
  | zero =>
    intro S k
    let _ : Unique { emb : Fin 0 ↪ S // ∀ i : Fin 0, Gbar.arity (emb i).1 = k i } :=
      ⟨⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i⟩⟩,
        fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; exact Fin.elim0 i)⟩
    simp [Fintype.card_unique]
  | succ m ih =>
    intro S k
    rw [List.ofFn_succ, pderivList_cons, MvPolynomial.pderiv_monomial]
    let k0 := k 0; let k' : Fin m → ℕ := fun i ↦ k i.succ
    let S0 : Finset (Fin Gbar.nv) := S.filter fun v ↦ Gbar.arity v = k0
    have hcoeff : (∑ v ∈ S, Finsupp.single (Gbar.arity v) (1 : ℕ)) k0 = S0.card := by
      change (Finsupp.applyAddHom k0) (∑ v ∈ S, Finsupp.single (Gbar.arity v) 1) = _
      rw [map_sum]; simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, S0,
        Finset.card_filter]
    rw [hcoeff]
    have hsmul : MvPolynomial.monomial
          ((∑ v ∈ S, Finsupp.single (Gbar.arity v) 1) - Finsupp.single k0 1) (1 * (S0.card : ℝ)) =
        ∑ v ∈ S0, MvPolynomial.monomial
          (∑ u ∈ S.erase v, Finsupp.single (Gbar.arity u) 1) (1 : ℝ) := by
      have hterm : ∀ v ∈ S0,
          (∑ u ∈ S.erase v, Finsupp.single (Gbar.arity u) 1) =
            (∑ u ∈ S, Finsupp.single (Gbar.arity u) 1) - Finsupp.single k0 1 := fun v hv ↦ by
        have hadd := Finset.add_sum_erase S (fun u ↦ Finsupp.single (Gbar.arity u) 1)
          (Finset.mem_filter.mp hv).1
        rw [(Finset.mem_filter.mp hv).2, add_comm] at hadd
        rw [← hadd, add_tsub_cancel_right]
      calc MvPolynomial.monomial _ (1 * (S0.card : ℝ))
          = (S0.card : ℝ) • MvPolynomial.monomial
              ((∑ v ∈ S, Finsupp.single (Gbar.arity v) 1) - Finsupp.single k0 1) (1 : ℝ) := by
            rw [one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        _ = ∑ _v ∈ S0, MvPolynomial.monomial
              ((∑ v ∈ S, Finsupp.single (Gbar.arity v) 1) - Finsupp.single k0 1) (1 : ℝ) := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        _ = _ := Finset.sum_congr rfl fun v hv ↦ by rw [hterm v hv]
    rw [hsmul, pderivList_sum]
    have hstep : ∀ v ∈ S0,
        pderivList (List.ofFn k')
          (MvPolynomial.monomial (∑ u ∈ S.erase v, Finsupp.single (Gbar.arity u) 1) 1) =
        (Fintype.card { emb : Fin m ↪ S.erase v // ∀ i : Fin m, Gbar.arity (emb i).1 = k' i } : ℝ) •
          MvPolynomial.monomial ((∑ u ∈ S, Finsupp.single (Gbar.arity u) 1) -
            ∑ i : Fin (m + 1), Finsupp.single (k i) 1) 1 := by
      intro v hv
      rw [← ih (S.erase v) k']; congr 2
      have hadd := Finset.add_sum_erase S (fun u ↦ Finsupp.single (Gbar.arity u) 1)
        (Finset.mem_filter.mp hv).1
      rw [(Finset.mem_filter.mp hv).2, add_comm] at hadd
      rw [Fin.sum_univ_succ, tsub_add_eq_tsub_tsub, ← hadd, add_tsub_cancel_right]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_smul, ← Nat.cast_sum]
    congr 1; congr 1
    let LHS := { emb : Fin (m + 1) ↪ S // ∀ i : Fin (m + 1), Gbar.arity (emb i).1 = k i }
    let RHS := Σ v : S0, { emb : Fin m ↪ S.erase v.1 // ∀ i : Fin m, Gbar.arity (emb i).1 = k' i }
    let fSub : (v : S0) → ({ emb : Fin m ↪ S.erase v.1 //
        ∀ i : Fin m, Gbar.arity (emb i).1 = k' i }) → Fin (m + 1) → S :=
      fun v ⟨emb', _⟩ ↦ Fin.cases ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
        (fun i ↦ ⟨(emb' i).1, (Finset.mem_erase.mp (emb' i).2).2⟩)
    let toR : LHS → RHS := fun ⟨emb, he⟩ ↦
      ⟨⟨(emb 0).1, Finset.mem_filter.mpr ⟨(emb 0).2, he 0⟩⟩,
        ⟨⟨fun i ↦ ⟨(emb i.succ).1, Finset.mem_erase.mpr
            ⟨fun hEq ↦ Fin.succ_ne_zero i (emb.injective (Subtype.ext hEq)), (emb i.succ).2⟩⟩,
          fun a b hEq ↦ by
            dsimp only at hEq
            exact Fin.succ_injective _ (emb.injective (Subtype.ext (Subtype.mk.inj hEq)))⟩,
          fun i ↦ he i.succ⟩⟩
    let invR : RHS → LHS := fun ⟨v, x⟩ ↦
      ⟨⟨fSub v x,
        fun a b hab ↦ by
          rcases x with ⟨emb', he'⟩
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => rfl
            | succ j =>
              dsimp only [fSub, Fin.cases_zero, Fin.cases_succ] at hab
              exact absurd (Subtype.mk.inj hab).symm (Finset.mem_erase.mp (emb' j).2).1
          | succ i =>
            cases b using Fin.cases with
            | zero =>
              dsimp only [fSub, Fin.cases_zero, Fin.cases_succ] at hab
              exact absurd (Subtype.mk.inj hab) (Finset.mem_erase.mp (emb' i).2).1
            | succ j =>
              dsimp only [fSub, Fin.cases_succ] at hab
              exact congrArg Fin.succ (emb'.injective (Subtype.ext (Subtype.mk.inj hab)))⟩,
        fun i ↦ by
          rcases x with ⟨emb', he'⟩
          cases i using Fin.cases with
          | zero => exact (Finset.mem_filter.mp v.2).2
          | succ j => exact he' j⟩
    have hbij : LHS ≃ RHS :=
      { toFun := toR
        invFun := invR
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; cases i using Fin.cases <;> rfl)
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Sigma.ext (Subtype.ext rfl)
          (heq_of_eq (Subtype.ext (by ext i; rfl))) }
    change Fintype.card LHS = _
    rw [Fintype.card_congr hbij, Fintype.card_sigma, ← Finset.sum_coe_sort S0]

/-- Exact raw counting-map morphism for concrete simultaneous insertion. -/
theorem rawCountingLinear_concreteSimInsertF {n : ℕ} (Gs : Fin n → ConcreteDiagram)
    (Gbar : ConcreteDiagram) :
    rawCountingLinear (concreteSimInsertF Gs Gbar) =
      simInsertMRaw (∑ i : Fin n, Finsupp.single (countingMap (Gs i).toFeynmanDiagram) 1)
        Gbar.countingMapRaw := by
  classical
  let L : List MultiIndex := List.ofFn fun i ↦ countingMap (Gs i).toFeynmanDiagram
  have hL : (L : Multiset MultiIndex) =
      forestToMultiset (∑ i : Fin n, Finsupp.single (countingMap (Gs i).toFeynmanDiagram) 1) := by
    have haux : ∀ (m : ℕ) (f : Fin m → MultiIndex),
        forestToMultiset (∑ i : Fin m, Finsupp.single (f i) 1) =
          (List.ofFn f : Multiset MultiIndex) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro f; rw [Fin.sum_univ_succ, forestToMultiset_add, forestToMultiset_single, ih,
          List.ofFn_succ]; simp
    exact (haux n _).symm
  rw [simInsertMRaw_eq_sum_fin hL Gbar.countingMapRaw]
  have hlen : L.length = n := List.length_ofFn
  let eFin : (Fin L.length → ℕ) ≃ (Fin n → ℕ) := Equiv.arrowCongr (finCongr hlen) (Equiv.refl ℕ)
  have hRHS_reidx :
      (∑ k ∈ Fintype.piFinset (fun _ : Fin L.length ↦ Gbar.countingMapRaw.support),
        (∏ i : Fin L.length, derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)) *
          pderivList (List.ofFn k) (MvPolynomial.monomial Gbar.countingMapRaw 1)) =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Gbar.countingMapRaw.support),
        (∏ i : Fin n, derivD^[k i] (MvPolynomial.monomial (Gs i).countingMapRaw 1)) *
          pderivList (List.ofFn k) (MvPolynomial.monomial Gbar.countingMapRaw 1) := by
    refine Finset.sum_equiv eFin (fun k ↦ ?_) (fun k _ ↦ ?_)
    · simp only [Fintype.mem_piFinset, eFin, Equiv.arrowCongr_apply]
      exact ⟨fun h i ↦ h _, fun h i ↦ by simpa using h (i.cast hlen)⟩
    · congr 1
      · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i ↦ ?_
        have hLi : (L.get i).1 = (Gs (i.cast hlen)).countingMapRaw := by simp [L, Fin.cast]
        rw [hLi]; simp [eFin]
      · congr 1; refine List.ext_get (by simp [hlen]) fun j _ _ ↦ by simp [eFin]
  rw [hRHS_reidx, concreteSimInsertF_def, map_sum]
  have hinner : ∀ emb : Fin n ↪ Fin Gbar.nv,
      rawCountingLinear (∑ φ : SimGraftAttach Gs Gbar emb,
          MvPolynomial.X (simGraft Gs Gbar emb φ).toFeynmanDiagram) =
        (∏ i : Fin n,
          derivD^[Gbar.arity (emb i)] (MvPolynomial.monomial (Gs i).countingMapRaw 1)) *
          MvPolynomial.monomial
            (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (Gbar.arity (emb i)) 1) 1 := by
    intro emb; rw [map_sum]
    simp only [rawCountingLinear_X, countingMap_val, countingMapRaw_mk, simGraft_countingMapRaw]
    have hprod_m : ∀ (s : Finset (Fin n)) (f : Fin n → RawMultiIndex),
        (∏ i ∈ s, MvPolynomial.monomial (f i) (1 : ℝ)) =
          MvPolynomial.monomial (∑ i ∈ s, f i) 1 := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
          one_mul]
    have hfactor : ∀ φ : SimGraftAttach Gs Gbar emb,
        MvPolynomial.monomial
            ((∑ i : Fin n, ∑ u : Fin (Gs i).nv,
              Finsupp.single ((Gs i).arity u +
                (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ φ i e = u).card) 1) +
            (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (Gbar.arity (emb i)) 1)) (1 : ℝ) =
          (∏ i : Fin n, MvPolynomial.monomial (∑ u : Fin (Gs i).nv,
              Finsupp.single ((Gs i).arity u +
                (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ φ i e = u).card) 1) 1) *
            MvPolynomial.monomial
              (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (Gbar.arity (emb i)) 1) 1 := by
      intro φ; rw [hprod_m, MvPolynomial.monomial_mul_monomial, one_mul]
    simp only [hfactor, ← Finset.sum_mul]; congr 1
    have hswap : (∑ φ : SimGraftAttach Gs Gbar emb, ∏ i : Fin n,
        MvPolynomial.monomial (∑ u : Fin (Gs i).nv,
          Finsupp.single ((Gs i).arity u +
            (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ φ i e = u).card) 1) (1 : ℝ)) =
      ∏ i : Fin n, ∑ ψ : Gbar.incEdges (emb i) → Fin (Gs i).nv,
        MvPolynomial.monomial (∑ u : Fin (Gs i).nv,
          Finsupp.single ((Gs i).arity u +
            (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ ψ e = u).card) 1) 1 :=
      (Fintype.prod_sum fun (i : Fin n) (ψ : Gbar.incEdges (emb i) → Fin (Gs i).nv) ↦
        MvPolynomial.monomial (∑ u : Fin (Gs i).nv,
          Finsupp.single ((Gs i).arity u +
            (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ ψ e = u).card) 1) (1 : ℝ)).symm
    rw [hswap]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ConcreteDiagram.countingMapRaw_def, derivD_pow_monomial]
    let g : (Gbar.incEdges (emb i) → Fin (Gs i).nv) → (Fin (Gs i).nv → ℕ) :=
      fun ψ u ↦ (Finset.univ.filter fun e : Gbar.incEdges (emb i) ↦ ψ e = u).card
    have hg_mem : ∀ ψ : Gbar.incEdges (emb i) → Fin (Gs i).nv,
        g ψ ∈ (Finset.univ : Finset (Fin (Gs i).nv)).piAntidiag (Gbar.arity (emb i)) := fun ψ ↦ by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hsum := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Gbar.incEdges (emb i))))
        (t := (Finset.univ : Finset (Fin (Gs i).nv))) (f := ψ) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_coe, ← Gbar.arity_eq_card_incEdges] at hsum
      exact hsum.symm
    rw [← Finset.sum_fiberwise_of_maps_to (fun ψ _ ↦ hg_mem ψ)]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hsumℓ : ∑ u : Fin (Gs i).nv, ℓ u = Fintype.card (Gbar.incEdges (emb i)) := by
      rw [Fintype.card_coe, ← Gbar.arity_eq_card_incEdges]; exact (Finset.mem_piAntidiag.mp hℓ).1
    have hcongr : ∀ ψ ∈ Finset.univ.filter (fun ψ ↦ g ψ = ℓ),
        MvPolynomial.monomial (∑ u : Fin (Gs i).nv,
            Finsupp.single ((Gs i).arity u + g ψ u) 1) (1 : ℝ) =
          MvPolynomial.monomial (∑ u : Fin (Gs i).nv,
            Finsupp.single ((Gs i).arity u + ℓ u) 1) 1 := fun ψ hψ ↦ by
      rw [(Finset.mem_filter.mp hψ).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one, one_mul]
    congr 1; congr 1
    have hcard : (Finset.univ.filter fun ψ : Gbar.incEdges (emb i) → Fin (Gs i).nv ↦
          g ψ = ℓ).card =
        Fintype.card { ψ : Gbar.incEdges (emb i) → Fin (Gs i).nv //
          ∀ u : Fin (Gs i).nv, (Finset.univ.filter fun e ↦ ψ e = u).card = ℓ u } := by
      rw [Fintype.card_subtype]
      congr 1
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, funext_iff]
    have hcard2 : Fintype.card { ψ : Gbar.incEdges (emb i) → Fin (Gs i).nv //
          ∀ u : Fin (Gs i).nv, (Finset.univ.filter fun e ↦ ψ e = u).card = ℓ u } =
        Nat.multinomial Finset.univ ℓ := by
      convert card_fun_fiber_eq_multinomial ℓ hsumℓ
    rw [hcard, hcard2]
  rw [Finset.sum_congr rfl fun emb _ ↦ hinner emb]
  let arTuple : (Fin n ↪ Fin Gbar.nv) → (Fin n → ℕ) := fun emb i ↦ Gbar.arity (emb i)
  have har_mem : ∀ emb : Fin n ↪ Fin Gbar.nv,
      arTuple emb ∈ Fintype.piFinset (fun _ : Fin n ↦ Gbar.countingMapRaw.support) := fun emb ↦ by
    rw [Fintype.mem_piFinset]; intro i
    rw [Finsupp.mem_support_iff, ConcreteDiagram.countingMapRaw_def]
    change (Finsupp.applyAddHom (Gbar.arity (emb i)))
      (∑ v : Fin Gbar.nv, Finsupp.single (Gbar.arity v) 1) ≠ 0
    rw [map_sum]
    have hge : 1 ≤ ∑ v : Fin Gbar.nv,
        (Finsupp.applyAddHom (Gbar.arity (emb i))) (Finsupp.single (Gbar.arity v) (1 : ℕ)) :=
      le_trans (by simp) (Finset.single_le_sum
        (f := fun v ↦ (Finsupp.applyAddHom (Gbar.arity (emb i)))
          (Finsupp.single (Gbar.arity v) (1 : ℕ)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (emb i)))
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (fun emb _ ↦ har_mem emb)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ emb ∈ Finset.univ.filter (fun emb ↦ arTuple emb = k),
      (∏ i : Fin n,
          derivD^[Gbar.arity (emb i)] (MvPolynomial.monomial (Gs i).countingMapRaw 1)) *
        MvPolynomial.monomial
          (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (Gbar.arity (emb i)) 1) 1 =
      (∏ i : Fin n, derivD^[k i] (MvPolynomial.monomial (Gs i).countingMapRaw 1)) *
        MvPolynomial.monomial (Gbar.countingMapRaw - ∑ i : Fin n, Finsupp.single (k i) 1) 1 := by
    intro emb hemb
    have hk : ∀ i : Fin n, Gbar.arity (emb i) = k i := congrFun (Finset.mem_filter.mp hemb).2
    simp only [hk]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul_comm]
  have hcard : (Finset.univ.filter fun emb : Fin n ↪ Fin Gbar.nv ↦ arTuple emb = k).card =
      Fintype.card { emb : Fin n ↪ Fin Gbar.nv // ∀ i : Fin n, Gbar.arity (emb i) = k i } := by
    rw [Fintype.card_subtype]; congr 1; ext emb; simp [arTuple, funext_iff]
  rw [hcard]; congr 1; exact sum_emb_eq_pderivList Gbar k

/-- Counting-map morphism for simultaneous insertion at raw polynomial level. -/
theorem counting_map_morphism_raw (F : DiagramForest) (Γbar : FeynmanDiagram) :
    rawCountingLinear (simInsertFFull F Γbar) =
      simInsertMRaw (forestCountingMap F) (countingMap Γbar).1 := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultisetF F)
  induction Γbar using FeynmanDiagram.ind with
  | _ Gbar =>
    let Gs : Fin L.length → ConcreteDiagram := fun i ↦ (L.get i).out
    have hF : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
        forestToMultisetF F := by
      simp only [Gs, FeynmanDiagram.out_eq, List.ofFn_get]; exact hL
    rw [simInsertFFull_eq_concrete hF Gbar, rawCountingLinear_concreteSimInsertF,
      countingMap_val, countingMapRaw_mk]
    congr 1
    have hFsum : F = ∑ i : Fin L.length, Finsupp.single (Gs i).toFeynmanDiagram 1 := by
      have hcount : ∀ (H : DiagramForest) (Γ : FeynmanDiagram),
          Multiset.count Γ (forestToMultisetF H) = H Γ := by
        intro H Γ; induction H using Finsupp.induction with
        | zero => simp
        | single_add Δ c H _ _ ih =>
          rw [forestToMultisetF_add, forestToMultisetF_single, Multiset.count_add,
            Multiset.count_replicate, ih, Finsupp.add_apply, Finsupp.single_apply]
      have haux : ∀ (m : ℕ) (f : Fin m → FeynmanDiagram),
          forestToMultisetF (∑ i : Fin m, Finsupp.single (f i) 1) =
            (List.ofFn f : Multiset FeynmanDiagram) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro f; rw [Fin.sum_univ_succ, forestToMultisetF_add, forestToMultisetF_single, ih,
            List.ofFn_succ]; simp
      ext Γ
      rw [← hcount F Γ, ← hcount _ Γ, haux, hF]
    conv_rhs => rw [hFsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (forestCountingMap_single _ 1).symm

/-- Single-insertion counting-map morphism at raw polynomial level. -/
theorem prop_morphism_raw (Γ₁ Γ₂ : FeynmanDiagram) :
    rawCountingLinear (insertFFull Γ₁ Γ₂) = insertMRaw (countingMap Γ₁).1 (countingMap Γ₂).1 := by
  rw [insertFFull_def, counting_map_morphism_raw, forestCountingMap_single,
    simInsertMRaw_single_one]

/-- Closure of populated multi-indices under simultaneous insertion. -/
theorem isPopulatedMultiIndex_of_mem_support_simInsertMRaw {M : MultiIndexForest}
    {α : MultiIndex} {γ : RawMultiIndex} (hγ : γ ∈ (simInsertMRaw M α.1).support) :
    IsPopulatedMultiIndex γ := by
  classical
  obtain ⟨F, hF⟩ := forestFiberFinset_nonempty M
  obtain ⟨Γbar, hΓbar⟩ := fiberFinset_nonempty α
  rw [mem_forestFiberFinset] at hF; rw [mem_fiberFinset] at hΓbar
  rw [← hF, ← hΓbar, ← counting_map_morphism_raw] at hγ
  have hne := MvPolynomial.mem_support_iff.mp hγ
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultisetF F)
  induction Γbar using FeynmanDiagram.ind with
  | _ Gbar =>
    let Gs : Fin L.length → ConcreteDiagram := fun i ↦ (L.get i).out
    have hFL : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
        forestToMultisetF F := by
      simp only [Gs, FeynmanDiagram.out_eq, List.ofFn_get]; exact hL
    rw [simInsertFFull_eq_concrete hFL Gbar, concreteSimInsertF_def, map_sum,
      MvPolynomial.coeff_sum] at hne
    obtain ⟨emb, _, hemb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [map_sum, MvPolynomial.coeff_sum] at hemb
    obtain ⟨φ, _, hφ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hemb
    rw [rawCountingLinear_X, MvPolynomial.coeff_monomial] at hφ
    split_ifs at hφ with hEq
    · exact (isPopulatedMultiIndex_iff γ).mpr
        ⟨(simGraft Gs Gbar emb φ).toFeynmanDiagram, by simpa [countingMap_val] using hEq⟩
    · exact absurd rfl hφ

/-- Closure of populated multi-indices under single insertion. -/
theorem isPopulatedMultiIndex_of_mem_support_insertMRaw {β α : MultiIndex} {γ : RawMultiIndex}
    (hγ : γ ∈ (insertMRaw β.1 α.1).support) : IsPopulatedMultiIndex γ := by
  have h' : γ ∈ (simInsertMRaw (Finsupp.single β 1) α.1).support := by
    rw [simInsertMRaw_single_one]; exact hγ
  exact isPopulatedMultiIndex_of_mem_support_simInsertMRaw h'

/-- Lift a raw polynomial supported on populated multi-indices to `MultiIndexForestAlg`. -/
noncomputable def rawPolyToMultiForestAlg (p : MvPolynomial ℕ ℝ) : MultiIndexForestAlg := by
  classical
  exact ∑ γ ∈ p.support,
    if h : IsPopulatedMultiIndex γ then p.coeff γ • MvPolynomial.X ⟨γ, h⟩ else 0

/-- Unfolding lemma for `rawPolyToMultiForestAlg`. -/
theorem rawPolyToMultiForestAlg_def (p : MvPolynomial ℕ ℝ) :
    rawPolyToMultiForestAlg p = by
      classical
      exact ∑ γ ∈ p.support,
        if h : IsPopulatedMultiIndex γ then p.coeff γ • MvPolynomial.X ⟨γ, h⟩ else 0 := by rfl

@[simp] theorem rawPolyToMultiForestAlg_zero : rawPolyToMultiForestAlg 0 = 0 := by
  simp [rawPolyToMultiForestAlg]

/-- Coefficient of `rawPolyToMultiForestAlg p` at a single generator `MvPolynomial.X β`. -/
theorem coeff_rawPolyToMultiForestAlg_single (p : MvPolynomial ℕ ℝ) (β : MultiIndex) :
    (rawPolyToMultiForestAlg p).coeff (Finsupp.single β 1) = p.coeff β.1 := by
  classical
  rw [rawPolyToMultiForestAlg, MvPolynomial.coeff_sum]
  have hterm : ∀ γ ∈ p.support,
      (if h : IsPopulatedMultiIndex γ then p.coeff γ • MvPolynomial.X ⟨γ, h⟩ else 0).coeff
        (Finsupp.single β 1) = if γ = β.1 then p.coeff γ else 0 := fun γ _ ↦ by
    split_ifs with hpop hEq hEq
    · rw [MvPolynomial.coeff_smul, MvPolynomial.X, MvPolynomial.coeff_monomial, smul_eq_mul]
      have : Finsupp.single (⟨γ, hpop⟩ : MultiIndex) 1 = Finsupp.single β 1 := by
        congr 1; exact Subtype.ext hEq
      simp [this]
    · rw [MvPolynomial.coeff_smul, MvPolynomial.X, MvPolynomial.coeff_monomial, smul_eq_mul]
      have : Finsupp.single (⟨γ, hpop⟩ : MultiIndex) 1 ≠ Finsupp.single β 1 := fun h ↦
        hEq (congrArg Subtype.val ((Finsupp.single_left_inj Nat.one_ne_zero).mp h))
      simp [this]
    · subst hEq; exact absurd β.2 hpop
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

/-- `rawPolyToMultiForestAlg` vanishes on non-degree-1 monomials. -/
theorem coeff_rawPolyToMultiForestAlg_of_ne_single (p : MvPolynomial ℕ ℝ)
    {M : MultiIndexForest} (hM : ∀ β : MultiIndex, M ≠ Finsupp.single β 1) :
    (rawPolyToMultiForestAlg p).coeff M = 0 := by
  classical
  rw [rawPolyToMultiForestAlg, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  split_ifs with hpop
  · rw [MvPolynomial.coeff_smul, MvPolynomial.X, MvPolynomial.coeff_monomial]
    simp [Ne.symm (hM _)]
  · simp

/-- `rawPolyToMultiForestAlg` sends a populated monomial `MvPolynomial.monomial β.1 1` to
`MvPolynomial.X β`. -/
@[simp] theorem rawPolyToMultiForestAlg_monomial_one (β : MultiIndex) :
    rawPolyToMultiForestAlg (MvPolynomial.monomial β.1 1) = MvPolynomial.X β := by
  classical
  ext M
  by_cases h : ∃ γ : MultiIndex, M = Finsupp.single γ 1
  · obtain ⟨γ, rfl⟩ := h
    rw [coeff_rawPolyToMultiForestAlg_single, MvPolynomial.X, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]
    by_cases hγ : β = γ
    · subst hγ; simp
    · have h1 : β.1 ≠ γ.1 := fun heq ↦ hγ (Subtype.ext heq)
      have h2 : Finsupp.single β 1 ≠ Finsupp.single γ 1 := fun heq ↦
        hγ ((Finsupp.single_left_inj Nat.one_ne_zero).mp heq)
      simp [h1, h2]
  · push Not at h
    rw [coeff_rawPolyToMultiForestAlg_of_ne_single _ h, MvPolynomial.X, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm (h β)]

/-- Pairing `rawPolyToMultiForestAlg p` with `MvPolynomial.X β` under `forestInnerM` equals
`rawInnerM p (MvPolynomial.monomial β.1 1)`. -/
theorem forestInnerM_rawPolyToMultiForestAlg (p : MvPolynomial ℕ ℝ) (β : MultiIndex) :
    forestInnerM (rawPolyToMultiForestAlg p) (MvPolynomial.X β) =
      rawInnerM p (MvPolynomial.monomial β.1 1) := by
  rw [← forestMonomialM_single_one β, forestInnerM_monomial_right, forestSymmFactorM_single_one,
    coeff_rawPolyToMultiForestAlg_single, rawInnerM_monomial_right, symmFactorM_def]

/-- `rawPolyToMultiForestAlg` is left inverse to `spanMToRawPoly` on degree-1 polynomials. -/
theorem rawPolyToMultiForestAlg_spanMToRawPoly_eq {x : MultiIndexForestAlg}
    (hx : ∀ M ∈ x.support, ∃ β : MultiIndex, M = Finsupp.single β 1) :
    rawPolyToMultiForestAlg (spanMToRawPoly x) = x := by
  classical
  ext M
  by_cases h1 : ∃ β : MultiIndex, M = Finsupp.single β 1
  · obtain ⟨β, rfl⟩ := h1
    rw [coeff_rawPolyToMultiForestAlg_single]
    have hxsum : x = ∑ M' ∈ x.support, x.coeff M' • forestMonomialM M' := by
      conv_lhs => rw [x.as_sum]
      exact Finset.sum_congr rfl fun M' _ ↦ by
        rw [forestMonomialM_def, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [hxsum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ M' ∈ x.support,
        (spanMToRawPoly (x.coeff M' • forestMonomialM M')).coeff β.1 =
          if M' = Finsupp.single β 1 then x.coeff M' else 0 := fun M' hM' ↦ by
      obtain ⟨γ, rfl⟩ := hx M' hM'
      rw [forestMonomialM_single_one, map_smul, spanMToRawPoly_X, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hγ : γ = β
      · subst hγ; simp
      · have hne1 : γ.1 ≠ β.1 := fun h ↦ hγ (Subtype.ext h)
        have hne2 : Finsupp.single γ 1 ≠ Finsupp.single β 1 := fun h ↦
          hγ ((Finsupp.single_left_inj Nat.one_ne_zero).mp h)
        simp [hne1, hne2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · push Not at h1
    rw [coeff_rawPolyToMultiForestAlg_of_ne_single _ h1]
    symm
    exact MvPolynomial.notMem_support_iff.mp fun hmem ↦
      let ⟨β, hβ⟩ := hx M hmem; h1 β hβ

/-- Single multi-index insertion lifted to `MultiIndexForestAlg`. -/
noncomputable def insertMAlg (β α : MultiIndex) : MultiIndexForestAlg :=
  rawPolyToMultiForestAlg (insertMRaw β.1 α.1)

/-- Unfolding lemma for `insertMAlg`. -/
theorem insertMAlg_def (β α : MultiIndex) :
    insertMAlg β α = rawPolyToMultiForestAlg (insertMRaw β.1 α.1) := by rfl

/-- Unrestricted simultaneous multi-index insertion lifted to `MultiIndexForestAlg`. -/
noncomputable def simInsertMFull (M : MultiIndexForest) (α : MultiIndex) : MultiIndexForestAlg :=
  rawPolyToMultiForestAlg (simInsertMRaw M α.1)

/-- Unfolding lemma for `simInsertMFull`. -/
theorem simInsertMFull_def (M : MultiIndexForest) (α : MultiIndex) :
    simInsertMFull M α = rawPolyToMultiForestAlg (simInsertMRaw M α.1) := by rfl

@[simp] theorem simInsertMFull_zero (α : MultiIndex) :
    simInsertMFull 0 α = MvPolynomial.X α := by
  rw [simInsertMFull_def, simInsertMRaw_zero, rawPolyToMultiForestAlg_monomial_one]

@[simp] theorem simInsertMFull_single_one (β α : MultiIndex) :
    simInsertMFull (Finsupp.single β 1) α = insertMAlg β α := by
  rw [simInsertMFull_def, simInsertMRaw_single_one, insertMAlg_def]

/-- Degree-restricted simultaneous multi-index insertion in `MultiIndexForestAlg`. -/
noncomputable def simInsertM (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) (α : MultiIndex) :
    MultiIndexForestAlg := by
  classical
  exact if IsNegDegMultiForest d ℓ M then simInsertMFull M α else 0

/-- Unfolding lemma for `simInsertM`. -/
theorem simInsertM_def (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) (α : MultiIndex) :
    simInsertM d ℓ M α = by
      classical
      exact if IsNegDegMultiForest d ℓ M then simInsertMFull M α else 0 := by rfl

theorem simInsertM_of_negDeg {d : ℕ} {ℓ : ℝ} {M : MultiIndexForest}
    (hM : IsNegDegMultiForest d ℓ M) (α : MultiIndex) :
    simInsertM d ℓ M α = simInsertMFull M α := by
  classical
  rw [simInsertM_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hM hn

theorem simInsertM_of_not_negDeg {d : ℕ} {ℓ : ℝ} {M : MultiIndexForest}
    (hM : ¬ IsNegDegMultiForest d ℓ M) (α : MultiIndex) :
    simInsertM d ℓ M α = 0 := by
  classical
  rw [simInsertM_def]
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hM

/-- `forestInnerM` with `simInsertMFull M α` agrees with `rawInnerM` against `simInsertMRaw`. -/
theorem forestInnerM_simInsertMFull (β : MultiIndex) (M : MultiIndexForest) (α : MultiIndex) :
    forestInnerM (MvPolynomial.X β) (simInsertMFull M α) =
      rawInnerM (simInsertMRaw M α.1) (MvPolynomial.monomial β.1 1) := by
  rw [forestInnerM_comm, simInsertMFull_def, forestInnerM_rawPolyToMultiForestAlg]

/-- Adjoint identity between degree-restricted `simInsertM` and `deltaM` in
`MultiIndexForestAlg`. -/
theorem tensorInnerM_deltaM_eq_forestInnerM_simInsertM (d : ℕ) (ℓ : ℝ)
    (M : MultiIndexForest) (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaM d ℓ β) =
      forestInnerM (simInsertM d ℓ M α) (MvPolynomial.X β) := by
  by_cases hM : IsNegDegMultiForest d ℓ M
  · rw [tensorInnerM_deltaM_of_negDeg hM, simInsertM_of_negDeg hM, forestInnerM_comm,
      forestInnerM_simInsertMFull]
  · rw [tensorInnerM_deltaM_of_not_negDeg hM, simInsertM_of_not_negDeg hM,
      forestInnerM_zero_left]

/-- Simultaneous-insertion counting-map morphism in `MultiIndexForestAlg`. -/
theorem counting_map_morphism (F : DiagramForest) (Γbar : FeynmanDiagram) :
    countingMapAlg (simInsertFFull F Γbar) =
      simInsertMFull (forestCountingMap F) (countingMap Γbar) := by
  rw [simInsertMFull, ← counting_map_morphism_raw, rawCountingLinear, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  refine (rawPolyToMultiForestAlg_spanMToRawPoly_eq fun M hM ↦ ?_).symm
  classical
  have hne := MvPolynomial.mem_support_iff.mp hM
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultisetF F)
  induction Γbar using FeynmanDiagram.ind with
  | _ Gbar =>
    let Gs : Fin L.length → ConcreteDiagram := fun i ↦ (L.get i).out
    have hFL : (List.ofFn (fun i ↦ (Gs i).toFeynmanDiagram) : Multiset FeynmanDiagram) =
        forestToMultisetF F := by
      simp only [Gs, FeynmanDiagram.out_eq, List.ofFn_get]; exact hL
    rw [simInsertFFull_eq_concrete hFL Gbar, concreteSimInsertF_def, map_sum,
      MvPolynomial.coeff_sum] at hne
    obtain ⟨emb, _, hemb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [map_sum, MvPolynomial.coeff_sum] at hemb
    obtain ⟨φ, _, hφ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hemb
    rw [countingMapAlg_X, MvPolynomial.X, MvPolynomial.coeff_monomial] at hφ
    split_ifs at hφ with hEq
    · exact ⟨countingMap (simGraft Gs Gbar emb φ).toFeynmanDiagram, hEq.symm⟩
    · exact absurd rfl hφ

/-- Single-insertion counting-map morphism in `MultiIndexForestAlg`. -/
theorem prop_morphism (Γ₁ Γ₂ : FeynmanDiagram) :
    countingMapAlg (insertFFull Γ₁ Γ₂) = insertMAlg (countingMap Γ₁) (countingMap Γ₂) := by
  rw [insertFFull_def, counting_map_morphism, forestCountingMap_single, simInsertMFull_single_one]

/-- Degree-restricted counting-map morphism. -/
theorem counting_map_morphism_negDeg (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γbar : FeynmanDiagram) :
    countingMapAlg (simInsertF d ℓ F Γbar) =
      simInsertM d ℓ (forestCountingMap F) (countingMap Γbar) := by
  classical
  rw [simInsertF_def, simInsertM_def, ← isNegDegForest_iff_forestCountingMap]
  split_ifs with h
  · exact counting_map_morphism F Γbar
  · exact map_zero _

/-- `countingMapAlg` intertwines the rule projections `projRuleF` and `projRuleM`. -/
theorem countingMapAlg_projRuleF (R : Set ℕ) (x : DiagramForestAlg) :
    countingMapAlg (projRuleF R x) = projRuleM R (countingMapAlg x) := by
  classical
  have hcomp : countingMapAlg.comp (projRuleF R) = (projRuleM R).comp countingMapAlg := by
    apply MvPolynomial.algHom_ext; intro Γ
    simp only [AlgHom.comp_apply, projRuleF_X, countingMapAlg_X, projRuleM_X, isRuleDiagram_iff]
    split_ifs with h
    · exact countingMapAlg_X Γ
    · exact map_zero _
  exact AlgHom.congr_fun hcomp x

/-! ### Primitive-Extended Multi-Index Simultaneous Insertion (`\bar\star_\mathbf{M}`) -/

/-- Primitive-extended simultaneous multi-index insertion `\bar\star_\mathbf{M}` on pairs of
multi-index forests, extending `barSimInsertMRaw` and `simInsertM` by the empty-forest unit laws
and degree restrictions. -/
noncomputable def barSimInsertM (d : ℕ) (ℓ : ℝ) (M N : MultiIndexForest) :
    MultiIndexForestAlg := by
  classical
  exact if N = 0 then
    if IsNegDegMultiForestOrEmpty d ℓ M then forestMonomialM M else 0
  else if h : ∃ α : MultiIndex, N = Finsupp.single α 1 then
    rawPolyToMultiForestAlg (barSimInsertMRaw d ℓ M h.choose.1)
  else if M = 0 then
    forestMonomialM N
  else
    0

/-- Unfolding lemma for `barSimInsertM`. -/
theorem barSimInsertM_def (d : ℕ) (ℓ : ℝ) (M N : MultiIndexForest) :
    barSimInsertM d ℓ M N = by
      classical
      exact if N = 0 then
        if IsNegDegMultiForestOrEmpty d ℓ M then forestMonomialM M else 0
      else if h : ∃ α : MultiIndex, N = Finsupp.single α 1 then
        rawPolyToMultiForestAlg (barSimInsertMRaw d ℓ M h.choose.1)
      else if M = 0 then
        forestMonomialM N
      else
        0 := by rfl

/-- Right empty-forest evaluation of `barSimInsertM`. -/
theorem barSimInsertM_zero_right (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) :
    barSimInsertM d ℓ M 0 = by
      classical
      exact if IsNegDegMultiForestOrEmpty d ℓ M then forestMonomialM M else 0 := by
  classical
  simp [barSimInsertM]

/-- Inserting `M \in \mathcal{M}_- \cup \{\emptyset_\mathbf{M}\}` into the empty forest returns
`forestMonomialM M`. -/
theorem barSimInsertM_zero_right_of_negDeg {d : ℕ} {ℓ : ℝ} {M : MultiIndexForest}
    (hM : IsNegDegMultiForestOrEmpty d ℓ M) :
    barSimInsertM d ℓ M 0 = forestMonomialM M := by
  classical
  rw [barSimInsertM_zero_right]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hM hn

/-- Evaluation of `barSimInsertM` on a single-component right forest `Finsupp.single α 1`. -/
@[simp] theorem barSimInsertM_single_right (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest)
    (α : MultiIndex) :
    barSimInsertM d ℓ M (Finsupp.single α 1) =
      rawPolyToMultiForestAlg (barSimInsertMRaw d ℓ M α.1) := by
  classical
  have hN : Finsupp.single α 1 ≠ (0 : MultiIndexForest) :=
    Finsupp.single_ne_zero.mpr Nat.one_ne_zero
  rw [barSimInsertM_def]
  simp only [hN, ↓reduceIte]
  split_ifs with hex
  · have hchoose : hex.choose = α :=
      ((Finsupp.single_left_inj Nat.one_ne_zero).mp hex.choose_spec).symm
    rw [hchoose]
  · exact absurd ⟨α, rfl⟩ hex
  · exact absurd ⟨α, rfl⟩ hex

/-- Left empty-forest unit law `\emptyset_\mathbf{M} \bar\star_\mathbf{M} N = N`. -/
@[simp] theorem barSimInsertM_zero_left (d : ℕ) (ℓ : ℝ) (N : MultiIndexForest) :
    barSimInsertM d ℓ 0 N = forestMonomialM N := by
  classical
  by_cases hN : N = 0
  · subst hN
    have h0 : IsNegDegMultiForestOrEmpty d ℓ 0 :=
      (isNegDegMultiForestOrEmpty_iff d ℓ 0).mpr (by simp)
    exact barSimInsertM_zero_right_of_negDeg h0
  · by_cases hex : ∃ α : MultiIndex, N = Finsupp.single α 1
    · obtain ⟨α, rfl⟩ := hex
      rw [barSimInsertM_single_right, barSimInsertMRaw_zero, rawPolyToMultiForestAlg_monomial_one,
        forestMonomialM_single_one]
    · rw [barSimInsertM_def]
      simp [hN, hex]

/-- Equivalence of `IsNegDegForestOrEmpty` and `IsNegDegMultiForestOrEmpty` under
`forestCountingMap`. -/
theorem isNegDegForestOrEmpty_iff_forestCountingMap (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    IsNegDegForestOrEmpty d ℓ F ↔ IsNegDegMultiForestOrEmpty d ℓ (forestCountingMap F) := by
  simp only [isNegDegForestOrEmpty_iff, isNegDegMultiForestOrEmpty_iff,
    mem_support_forestCountingMap]
  constructor
  · rintro h β ⟨Γ, hΓ, rfl⟩
    exact (isNegDegDiagram_iff_multiIndex d ℓ Γ).mp (h Γ hΓ)
  · intro h Γ hΓ
    exact (isNegDegDiagram_iff_multiIndex d ℓ Γ).mpr (h (countingMap Γ) ⟨Γ, hΓ, rfl⟩)

/-- Counting-map morphism for `barSimInsertF` at `none` (empty right forest). -/
theorem counting_map_morphism_bar_none (d : ℕ) (ℓ : ℝ) (F : DiagramForest) :
    countingMapAlg (barSimInsertF d ℓ F none) = barSimInsertM d ℓ (forestCountingMap F) 0 := by
  classical
  rw [barSimInsertF_none, barSimInsertM_zero_right, ← isNegDegForestOrEmpty_iff_forestCountingMap]
  split_ifs with h
  · exact countingMapAlg_forestMonomialF F
  · exact map_zero _

/-- Duality between `barSimInsertM` at `N = 0` and `deltaMMinus` on generators. -/
theorem tensorInnerM_deltaMMinus_barSimInsertM_zero (d : ℕ) (ℓ : ℝ)
    (M : MultiIndexForest) (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] 1) (deltaMMinus d ℓ β) =
      forestInnerM (barSimInsertM d ℓ M 0) (MvPolynomial.X β) := by
  classical
  rw [tensorInnerM_deltaMMinus_one, barSimInsertM_zero_right, projNegM_X]
  by_cases hMβ : M = Finsupp.single β 1
  · subst hMβ
    have hiff : IsNegDegMultiForestOrEmpty d ℓ (Finsupp.single β 1) ↔
        IsNegDegMultiIndex d ℓ β := by
      rw [isNegDegMultiForestOrEmpty_iff]
      refine ⟨fun h ↦ h β (Finsupp.mem_support_iff.mpr (by simp)), fun h γ hγ ↦ ?_⟩
      have hEq : γ = β := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hγ (Finsupp.single_eq_of_ne hne)
      exact hEq ▸ h
    rw [hiff]
    split_ifs with hdeg
    · rfl
    · rw [forestInnerM_zero_right, forestInnerM_zero_left]
  · split_ifs with hdeg₁ hdeg₂ hdeg₂
    · rfl
    · rw [← forestMonomialM_single_one β, forestInnerM_monomial_ne hMβ, forestInnerM_zero_left]
    · rw [← forestMonomialM_single_one β, forestInnerM_monomial_ne hMβ, forestInnerM_zero_right]
    · rw [forestInnerM_zero_right, forestInnerM_zero_left]

/-- Duality between `barSimInsertM` at `N = Finsupp.single α 1` and `deltaMMinus` on generators. -/
theorem tensorInnerM_deltaMMinus_barSimInsertM_single (d : ℕ) (ℓ : ℝ)
    (M : MultiIndexForest) (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaMMinus d ℓ β) =
      forestInnerM (barSimInsertM d ℓ M (Finsupp.single α 1)) (MvPolynomial.X β) := by
  rw [tensorInnerM_deltaMMinus, barSimInsertM_single_right, forestInnerM_rawPolyToMultiForestAlg]

/-- Unified `tensorInnerM` duality between `barSimInsertM` on `MultiIndexForest × MultiIndexForest`
and `deltaMMinus` whenever the right forest is empty or a single multi-index (`\mathbf{M} \cup
\{\emptyset_\mathbf{M}\}`). -/
theorem tensorInnerM_deltaMMinus_eq_forestInnerM_barSimInsertM (d : ℕ) (ℓ : ℝ)
    (M N : MultiIndexForest) (hN : N = 0 ∨ ∃ α : MultiIndex, N = Finsupp.single α 1)
    (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] forestMonomialM N) (deltaMMinus d ℓ β) =
      forestInnerM (barSimInsertM d ℓ M N) (MvPolynomial.X β) := by
  rcases hN with rfl | ⟨α, rfl⟩
  · rw [forestMonomialM_zero, tensorInnerM_deltaMMinus_barSimInsertM_zero]
  · rw [forestMonomialM_single_one, tensorInnerM_deltaMMinus_barSimInsertM_single]

end

end Papers.arxiv_2501_08151
