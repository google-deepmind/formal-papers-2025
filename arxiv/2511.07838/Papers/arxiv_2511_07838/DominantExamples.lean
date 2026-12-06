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

public import Papers.arxiv_2511_07838.DominantInvariance
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Proposition `proof_dis` and Cubic NLS Dominant-Phase Example

Genuine-carrier counterexamples establishing the sharpness of the repaired Proposition `proof_dis`
in `DominantFormula` and `DominantInvariance`, together with the Section 5 cubic nonlinear
Schrödinger verification example on $T_1, T_2, T_3$.

## Main declarations

- `proof_dis_printed_congruence_unsatisfiable`: unsatisfiability of the printed mod-2 congruences
  for every even dispersion order $\sigma$.
- `proof_dis_printed_formula_sign_counterexample`: 1D cubic NLS conjugated corolla refuting the
  printed formula without the leading sign $(-1)^{a_r(1 + \sigma)}$.
- `quarticLowerDispersion`, `lowerPartCounterexSub`, `lowerPartCounterexRoot`,
  `lowerPartCounterexTree`, `proof_dis_lowerPart_counterexample`: counterexample on
  $\mathcal{L}(k) = k^4 + k^2$ (`lowerPart ≠ 0`, `oppLeaves T = 0`) refuting both the
  dominant-phase formula and Assumption `Assumption_1`.
- `kdvDispersion1`, `oddSigmaCounterexSub`, `oddSigmaCounterexRoot`, `oddSigmaCounterexTree`,
  `oddSigmaCounterex_invariants_and_phases`: 2-leaf unaligned odd-order ($\sigma = 3$, KdV)
  witness with `L.lowerPart = 0`, `oppLeaves T ≠ 0`, and mixed-sign top slice $2 k_1^3 - 2 k_2^3$.
- `nlsExT1`, `nlsExT2`, `nlsExT3`, `arbo_nls_ex_T3`, `mem_support_arbo_nls_ex_T3`,
  `treeDom_nls_ex_T2`, `treeDom_nls_ex_T3`, `wordDom_nls_ex_T2T1`,
  `satisfiesAssumption1_nls_ex_T3`: Section 5 cubic NLS verification example.

## Source correspondence

- Proposition `proof_dis` counterexample witnesses (`arXiv:2511.07838`, Section 5):
  `proof_dis_printed_congruence_unsatisfiable`, `proof_dis_printed_formula_sign_counterexample`,
  `proof_dis_lowerPart_counterexample`, `oddSigmaCounterex_invariants_and_phases`.
- Cubic NLS verification example (`arXiv:2511.07838`, Section 5): `nlsExT1`, `nlsExT2`, `nlsExT3`,
  `treeDom_nls_ex_T2`, `treeDom_nls_ex_T3`, `wordDom_nls_ex_T2T1`, `satisfiesAssumption1_nls_ex_T3`.
  See `Papers/arxiv_2511_07838/README.md` (`## Formalization Notes`) for full documentation of
  the four discrepancies in the printed statement of Proposition `proof_dis`.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 0. Local helpers for concrete trees -/

private lemma leaf_invariants {ι : Type*} (p : EdgeParity) (k : SymFreq ι) :
    IsAlternatingTree (leaf p k) ∧ IsParityMatched (leaf p k) ∧
      HasT1Leaves (leaf p k) ∧ IsFreqBalanced (leaf p k) :=
  ⟨by rw [leaf_def, ← plantT1_def, isAlternatingTree_plantT1]; exact Or.inl rfl,
   by rw [leaf_def, isParityMatched_plant]; simp,
   by rw [leaf_def, hasT1Leaves_plant]; simp,
   by rw [leaf_def, isFreqBalanced_plant]; simp⟩

private lemma projDom_dim_zero {ι : Type*} (P : FreqPoly ι 0) : projDom P = 0 :=
  projDom_eq_zero_of_freqDeg_eq_zero <| Nat.eq_zero_of_le_zero <| freqDeg_le_iff.mpr fun _ _ ↦
    monomFreqDeg_le_iff.mpr fun _ ↦ by simp [monomDegAt_def]

private lemma mem_support_wordBasis_self {ι : Type*} (w : Word ι) : w ∈ (wordBasis w).support := by
  rw [wordBasis_def, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero

private lemma leafCorolla_invariants {ι : Type*} (p : EdgeParity) (k : SymFreq ι)
    (M : Multiset (EdgeParity × ι)) (hM : M ≠ 0) (hnd : (M.map Prod.snd).Nodup)
    (hbal_eq : p.sign • k = (M.map fun q ↦ q.1.sign • symVar q.2).sum) :
    let T := plantT2 p k (M.map fun q ↦ leaf q.1 (symVar q.2))
    IsLetter T ∧ IsAlternatingTree T ∧ IsParityMatched T ∧ HasT1Leaves T ∧
      IsFreqBalanced T ∧ HasDistinctLeafVars T ∧
      treeLeaves T = M.map (fun q ↦ (q.1, symVar q.2)) ∧ leavesWithParity T = M := by
  intro T
  have hFne : (M.map fun q ↦ leaf q.1 (symVar q.2)) ≠ 0 := by simpa using hM
  have hlet : IsLetter T := by
    rw [isLetter_iff, show T = plantT2 p k _ from rfl, plantT2_def, DecTree.rootLabel_plant,
      DecTree.children_plant]
    exact ⟨rfl, fun c hc ↦ by rcases Multiset.mem_map.mp hc with ⟨q, _, rfl⟩; simp [leaf_def]⟩
  have hleaves : treeLeaves T = M.map fun q ↦ (q.1, symVar q.2) := by
    rw [show T = plantT2 p k _ from rfl, plantT2_def, treeLeaves_plant_of_ne_zero _ _ hFne,
      Multiset.bind_map]; simp only [treeLeaves_leaf, Multiset.bind_singleton]
  have hlwp : leavesWithParity T = M := by
    rw [show T = plantT2 p k _ from rfl, plantT2_def, leavesWithParity_plant_of_ne_zero _ _ hFne,
      Multiset.bind_map]
    simp only [leavesWithParity_leaf_symVar, Multiset.bind_singleton, Multiset.map_id']
  refine ⟨hlet, hlet.isAlternatingTree, ?_, ?_, ?_, ?_, hleaves, hlwp⟩
  · rw [show T = plantT2 p k _ from rfl, plantT2_def, isParityMatched_plant]
    exact ⟨by simp, fun c hc ↦ by
      rcases Multiset.mem_map.mp hc with ⟨q, _, rfl⟩; exact (leaf_invariants _ _).2.1⟩
  · rw [show T = plantT2 p k _ from rfl, plantT2_def, hasT1Leaves_plant]
    exact ⟨fun h ↦ absurd h hFne, fun c hc ↦ by
      rcases Multiset.mem_map.mp hc with ⟨q, _, rfl⟩; exact (leaf_invariants _ _).2.2.1⟩
  · rw [show T = plantT2 p k _ from rfl, plantT2_def, isFreqBalanced_plant]
    exact ⟨fun _ ↦ by rw [Multiset.map_map]; simpa [Function.comp_def, leaf_def] using hbal_eq,
      fun c hc ↦ by
        rcases Multiset.mem_map.mp hc with ⟨q, _, rfl⟩; exact (leaf_invariants _ _).2.2.2⟩
  · rw [hasDistinctLeafVars_iff, hleaves, hlwp]
    exact ⟨fun r hr ↦ by rcases Multiset.mem_map.mp hr with ⟨q, _, rfl⟩; exact ⟨q.2, rfl⟩, hnd⟩

private lemma arbo_single_t1_child {ι : Type*} (p q : EdgeParity) (k ℓ : SymFreq ι)
    {u : DecTree ι} (hu_let : IsLetter u) :
    arbo (treeBasis (plantT2 p k {plantT1 q ℓ {u}})) = wordBasis [u, plantT2 p k {leaf q ℓ}] := by
  classical
  set T := plantT2 p k {plantT1 q ℓ {u}}; set Tr := plantT2 p k {leaf q ℓ}
  have hTr_let : IsLetter Tr := by
    rw [isLetter_iff, show Tr = plantT2 p k {leaf q ℓ} from rfl, plantT2_def,
      DecTree.rootLabel_plant, DecTree.children_plant]
    exact ⟨rfl, fun c hc ↦ by rw [Multiset.mem_singleton.mp hc, leaf_def]; simp⟩
  have hT_not_let : ¬ IsLetter T := fun h ↦ by
    have hc0 := (((isLetter_iff T).mp h).2 _ (by
      rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, plantT2_def, DecTree.children_plant]
      exact Multiset.mem_singleton_self _)).2
    rw [plantT1_def, DecTree.children_plant] at hc0; exact Multiset.singleton_ne_zero u hc0
  have hordT : 0 < forestOrd ({T} : Forest ι) := by
    rw [forestOrd_singleton, show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, plantT2_def,
      treeOrd_plant]; simp
  have hg_mid : graftAdj (treeBasis (plantT1 q ℓ {u})) =
      treeBasis u ⊗ₜ[ℂ] treeBasis (leaf q ℓ) := by
    rw [graftAdj_plantT1, ← treeBasis_def, graftAdj_of_isLetter hu_let, LinearMap.lTensor_tmul,
      ← forestBasis_zero, plantLin_forestBasis, ← leaf_def]
  have hgT : graftAdj (treeBasis T) =
      treeBasis u ⊗ₜ[ℂ] treeBasis Tr + treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
    have hpl : plantLin (.t2, p) k (treeBasis (leaf q ℓ)) = treeBasis Tr := by
      rw [treeBasis_def, plantLin_forestBasis, ← plantT2_def]
    rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, graftAdj_plantT2, ← treeBasis_def,
      hg_mid, LinearMap.lTensor_tmul, hpl]
  rw [treeBasis_def, arbo_eq_concat_graftAdj hordT, ← treeBasis_def, hgT, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul, projA_treeBasis, projA_treeBasis,
    ite_eq_left hu_let, ite_eq_right hT_not_let, TensorProduct.zero_tmul, map_zero, add_zero,
    arbo_of_isLetter hTr_let, concatLin_treeBasis, prependWordAlg_wordBasis]

private lemma single_t1_child_invariants {ι : Type*} (p q : EdgeParity) (k ℓ : SymFreq ι)
    {u : DecTree ι} (hu_let : IsLetter u) (hu_pm : IsParityMatched u) (hu_t1 : HasT1Leaves u)
    (hu_bal : IsFreqBalanced u) (hu_dist : HasDistinctLeafVars u) (hup : u.rootLabel.2 = q)
    (hufreq : u.rootFreq = ℓ) (hbal_top : p.sign • k = q.sign • ℓ) :
    let T := plantT2 p k {plantT1 q ℓ {u}}
    T.rootLabel.1 = .t2 ∧ IsAlternatingTree T ∧ IsParityMatched T ∧ HasT1Leaves T ∧
      IsFreqBalanced T ∧ HasDistinctLeafVars T ∧ leavesWithParity T = leavesWithParity u := by
  intro T
  have hleaves : treeLeaves T = treeLeaves u := by
    rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, plantT2_def,
      treeLeaves_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero _), Multiset.singleton_bind,
      plantT1_def, treeLeaves_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero _),
      Multiset.singleton_bind]
  have hlwp : leavesWithParity T = leavesWithParity u := by
    rw [leavesWithParity_def, leavesWithParity_def, hleaves]
  refine ⟨by simp [T, plantT2_def], ?_, ?_, ?_, ?_, ?_, hlwp⟩
  · rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, isAlternatingTree_plantT2]
    intro c hc; rw [Multiset.mem_singleton.mp hc]
    exact ⟨by simp [plantT1_def], (isAlternatingTree_plantT1 _ _ _).mpr
      (Or.inr ⟨u, rfl, ((isLetter_iff u).mp hu_let).1, hu_let.isAlternatingTree⟩)⟩
  · rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, plantT2_def, isParityMatched_plant]
    exact ⟨by simp, fun c hc ↦ by
      rw [Multiset.mem_singleton.mp hc, plantT1_def, isParityMatched_plant]
      exact ⟨fun _ d hd ↦ by rw [Multiset.mem_singleton.mp hd, hup],
        fun d hd ↦ by rw [Multiset.mem_singleton.mp hd]; exact hu_pm⟩⟩
  · rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, plantT2_def, hasT1Leaves_plant]
    exact ⟨by simp, fun c hc ↦ by
      rw [Multiset.mem_singleton.mp hc, plantT1_def, hasT1Leaves_plant]
      exact ⟨by simp, fun d hd ↦ by rw [Multiset.mem_singleton.mp hd]; exact hu_t1⟩⟩
  · rw [show T = plantT2 p k {plantT1 q ℓ {u}} from rfl, plantT2_def, isFreqBalanced_plant]
    exact ⟨fun _ ↦ by simpa [plantT1_def] using hbal_top, fun c hc ↦ by
      rw [Multiset.mem_singleton.mp hc, plantT1_def, isFreqBalanced_plant]
      exact ⟨fun _ ↦ by simp [hup, hufreq],
        fun d hd ↦ by rw [Multiset.mem_singleton.mp hd]; exact hu_bal⟩⟩
  · rw [hasDistinctLeafVars_iff, hleaves, hlwp]; exact (hasDistinctLeafVars_iff u).mp hu_dist

/-! ### 1. Erratum 1: Unsatisfiability of the printed mod-2 congruences -/

/-- **Counterexample 1 to Proposition `proof_dis`**: for every even dispersion order $\sigma$,
the printed mod-2 congruences $(1 + \sigma) a_r \equiv \sigma b_r \pmod 2$ (with $a_r = 1$)
and $(1 + \sigma) a_j + 1 \equiv \sigma b_j \pmod 2$ (with $a_j = 0$) have no integer solutions. -/
theorem proof_dis_printed_congruence_unsatisfiable {σ : ℕ} (heven : Even σ) :
    (¬ ∃ b : ℤ, ((1 + (σ : ℤ)) * 1) % 2 = ((σ : ℤ) * b) % 2) ∧
      (¬ ∃ b : ℤ, ((1 + (σ : ℤ)) * 0 + 1) % 2 = ((σ : ℤ) * b) % 2) := by
  rcases heven with ⟨m, rfl⟩
  have h1 : (1 + ((m + m : ℕ) : ℤ)) = 2 * (m : ℤ) + 1 := by push_cast; ring
  constructor <;> rintro ⟨b, hb⟩ <;>
    have h2 : ((m + m : ℕ) : ℤ) * b = 2 * ((m : ℤ) * b) := by push_cast; ring
  · rw [h1, h2] at hb; omega
  · rw [h2] at hb; omega

/-! ### 2. Erratum 2: Omitted $(-1)^{a_r (1 + \sigma)}$ sign in the printed formula -/

/-- **Counterexample 2 to Proposition `proof_dis`**: on the 1D cubic NLS conjugated corolla
$T = \mathrm{nlsCorollaConj}(k_1, k_2, k_3)$ with $\sigma = 2$, $d = 1$, and
$L = \mathrm{nlsDispersion}(1)$, all standing structural hypotheses hold, the true dominant
phase is $-2 k_1^2$, and it cannot equal $2^{1 - 2} \ell^2$ for any symbolic frequency $\ell$. -/
theorem proof_dis_printed_formula_sign_counterexample :
    let T : DecTree (Fin 3) := nlsCorollaConj (symVar 0) (symVar 1) (symVar 2)
    T.rootLabel.1 = .t2 ∧ IsAlternatingTree T ∧ IsParityMatched T ∧ HasT1Leaves T ∧
      IsFreqBalanced T ∧ HasDistinctLeafVars T ∧ oppLeaves T ≠ 0 ∧
      treeDom (dispBasePoly (nlsDispersion 1)) T =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0) ∧
      ∀ ℓ : SymFreq (Fin 3),
        treeDom (dispBasePoly (nlsDispersion 1)) T ≠
          MvPolynomial.C ((2 : ℝ) ^ (1 - (2 : ℤ))) * symFreqPow 1 2 ℓ := by
  classical
  intro T
  let M : Multiset (EdgeParity × Fin 3) := {(.pos, 0), (.conj, 1), (.conj, 2)}
  have hinv := leafCorolla_invariants .conj (-symVar (0 : Fin 3) + symVar 1 + symVar 2) M
    (by simp [M]) (by simp [M, Multiset.insert_eq_cons])
    (by simp only [M, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, EdgeParity.sign_conj, EdgeParity.sign_pos,
      neg_one_zsmul, one_zsmul]; abel)
  rw [show plantT2 .conj (-symVar (0 : Fin 3) + symVar 1 + symVar 2)
    (M.map fun q ↦ leaf q.1 (symVar q.2)) = T by
    rw [show T = nlsCorollaConj (symVar 0) (symVar 1) (symVar 2) from rfl, nlsCorollaConj_def]
    simp [M, Multiset.insert_eq_cons]] at hinv
  obtain ⟨hlet, halt, hpm, ht1, hbal, hdist, _, hlwp⟩ := hinv
  have ht2 : T.rootLabel.1 = .t2 := ((isLetter_iff T).mp hlet).1
  have hrp : T.rootLabel.2 = .conj := by simp [T, nlsCorollaConj_def, plantT2_def]
  have hopp_eq : oppLeaves T = {(.pos, (0 : Fin 3))} := by
    rw [oppLeaves_def, hlwp, hrp]; simp [M, Multiset.insert_eq_cons, Multiset.filter_singleton]
  have hopp_ne : oppLeaves T ≠ 0 := by rw [hopp_eq]; exact Multiset.singleton_ne_zero _
  have hdom : treeDom (dispBasePoly (nlsDispersion 1)) T =
      MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0) := by
    rw [treeDom_eq_dominant_formula (by omega) (by norm_num) (nlsDispersion 1) ht2 halt hpm ht1
      hbal hdist (Or.inl hopp_ne), hrp, domCoeff_conj, oppSum_def, hopp_eq]; simp
  refine ⟨ht2, halt, hpm, ht1, hbal, hdist, hopp_ne, hdom, fun ℓ heq ↦ ?_⟩
  let κ : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
  have heval := congrArg (evalFreqPoly κ) (hdom.symm.trans heq)
  simp only [map_mul, evalFreqPoly_C, evalFreqPoly_symFreqPow, freqVecPow_def, Fin.sum_univ_one,
    evalSymFreq_symVar] at heval
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (2 : ℤ)) * ((evalSymFreq κ ℓ 0 : ℤ) : ℝ) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hlhs : (-2 : ℝ) * ((κ 0 0 : ℤ) : ℝ) ^ 2 = -2 := by norm_num [κ]
  linarith

/-! ### 3. Erratum 3: Necessity of `oppLeaves T ≠ 0 ∨ L.lowerPart = 0` (even $\sigma = 4$) -/

/-- One-dimensional quartic dispersion symbol $\mathcal{L}(\nabla)(k) = k^4 + k^2$. -/
noncomputable def quarticLowerDispersion : DispersionSymbol 1 4 where
  lowerPart := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2
  lowerDeg_lt := fun μ hμ ↦ by
    rw [MvPolynomial.X_pow_eq_monomial] at hμ
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ); simp

theorem quarticLowerDispersion_lowerPart :
    quarticLowerDispersion.lowerPart = (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 2 := by rfl

/-- Inner conjugated 1-leaf corolla letter $u$ for the `lowerPart ≠ 0` counterexample. -/
noncomputable def lowerPartCounterexSub : DecTree (Fin 1) :=
  plantT2 .conj (-symVar 0) {leaf .pos (symVar 0)}

theorem lowerPartCounterexSub_def :
    lowerPartCounterexSub = plantT2 .conj (-symVar 0) {leaf .pos (symVar 0)} := by rfl

/-- Root corolla $T_r$ for the `lowerPart ≠ 0` counterexample. -/
noncomputable def lowerPartCounterexRoot : DecTree (Fin 1) :=
  plantT2 .pos (symVar 0) {leaf .conj (-symVar 0)}

theorem lowerPartCounterexRoot_def :
    lowerPartCounterexRoot = plantT2 .pos (symVar 0) {leaf .conj (-symVar 0)} := by rfl

/-- Order-2 1-leaf tree $T$ with `oppLeaves T = 0` refuting both the dominant-phase formula and
Assumption `Assumption_1` when `L.lowerPart ≠ 0`. -/
noncomputable def lowerPartCounterexTree : DecTree (Fin 1) :=
  plantT2 .pos (symVar 0) {plantT1 .conj (-symVar 0) {lowerPartCounterexSub}}

theorem lowerPartCounterexTree_def :
    lowerPartCounterexTree =
      plantT2 .pos (symVar 0) {plantT1 .conj (-symVar 0) {lowerPartCounterexSub}} := by rfl

/-- **Counterexample 3 to Proposition `proof_dis`**: even for an even dispersion order $\sigma = 4$
with $\mathcal{L}(k) = k^4 + k^2$ (`lowerPart ≠ 0`), `lowerPartCounterexTree` satisfies all
structural hypotheses with `oppLeaves T = 0`, yet $\mathscr{F}_{\mathrm{dom}}(T) = 2 k_1^2 \neq 0$
and $\mathscr{F}_{\mathrm{dom}}([u, T_r]) = -2 k_1^2 \neq 2 k_1^2 = \mathscr{F}_{\mathrm{dom}}(T)$,
so both the dominant-phase formula and Assumption `Assumption_1` fail simultaneously. -/
theorem proof_dis_lowerPart_counterexample :
    quarticLowerDispersion.lowerPart ≠ 0 ∧ lowerPartCounterexTree.rootLabel.1 = .t2 ∧
      IsAlternatingTree lowerPartCounterexTree ∧ IsParityMatched lowerPartCounterexTree ∧
      HasT1Leaves lowerPartCounterexTree ∧ IsFreqBalanced lowerPartCounterexTree ∧
      HasDistinctLeafVars lowerPartCounterexTree ∧ oppLeaves lowerPartCounterexTree = 0 ∧
      [lowerPartCounterexSub, lowerPartCounterexRoot] ∈
        (arbo (treeBasis lowerPartCounterexTree)).support ∧
      treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree =
        MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) ∧
      wordDom (treePhase (dispBasePoly quarticLowerDispersion))
          [lowerPartCounterexSub, lowerPartCounterexRoot] =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0) ∧
      treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree ≠
        MvPolynomial.C (domCoeff lowerPartCounterexTree.rootLabel.2 4 : ℝ) *
          symFreqPow 1 4 (oppSum lowerPartCounterexTree) ∧
      wordDom (treePhase (dispBasePoly quarticLowerDispersion))
          [lowerPartCounterexSub, lowerPartCounterexRoot] ≠
        treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree ∧
      ¬ SatisfiesAssumption1 (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree := by
  classical
  have hlow_ne : quarticLowerDispersion.lowerPart ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun P : MvPolynomial (Fin 1) ℝ ↦ P.coeff (Finsupp.single 0 2)) h0
    rw [quarticLowerDispersion_lowerPart, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc; simp at hc
  have hu_inv := leafCorolla_invariants .conj (-symVar (0 : Fin 1)) {(.pos, 0)} (by simp) (by simp)
    (by simp)
  rw [Multiset.map_singleton, ← lowerPartCounterexSub_def] at hu_inv
  obtain ⟨hu_let, _, hu_pm, hu_t1, hu_bal, hu_dist, _, hu_lwp⟩ := hu_inv
  have hinv := single_t1_child_invariants .pos .conj (symVar (0 : Fin 1)) (-symVar 0)
    hu_let hu_pm hu_t1 hu_bal hu_dist (by simp [lowerPartCounterexSub_def, plantT2_def])
    (by simp [lowerPartCounterexSub_def, plantT2_def]) (by simp)
  rw [← lowerPartCounterexTree_def] at hinv
  obtain ⟨ht2, halt, hpm, ht1, hbal, hdist, hlwp⟩ := hinv
  have hopp0 : oppLeaves lowerPartCounterexTree = 0 := by
    rw [oppLeaves_def, hlwp, hu_lwp, lowerPartCounterexTree_def, plantT2_def,
      DecTree.rootLabel_plant]; simp [Multiset.filter_singleton]
  have hmem : [lowerPartCounterexSub, lowerPartCounterexRoot] ∈
      (arbo (treeBasis lowerPartCounterexTree)).support := by
    rw [lowerPartCounterexTree_def, lowerPartCounterexRoot_def,
      arbo_single_t1_child .pos .conj (symVar 0) (-symVar 0) hu_let]
    exact mem_support_wordBasis_self _
  have heval : ∀ ℓ : SymFreq (Fin 1),
      quarticLowerDispersion.evalSym ℓ = symFreqPow 1 4 ℓ + symFreqPow 1 2 ℓ := fun ℓ ↦ by
    rw [DispersionSymbol.evalSym_eq, quarticLowerDispersion_lowerPart, map_pow,
      MvPolynomial.aeval_X]; congr 1; rw [symFreqPow_def, Fin.sum_univ_one]
  have hphase_1 : ∀ (p q : EdgeParity) (k ℓ : SymFreq (Fin 1)), p ≠ q → p.sign • k = symVar 0 →
      q.sign • ℓ = symVar 0 → treePhase (dispBasePoly quarticLowerDispersion)
        (plantT2 p k {leaf q ℓ}) =
        MvPolynomial.C ((2 * p.sign : ℤ) : ℝ) * symFreqPow 1 4 (symVar 0) +
        MvPolynomial.C ((2 * p.sign : ℤ) : ℝ) * symFreqPow 1 2 (symVar 0) := by
    intro p q k ℓ hpq hk hℓ
    rw [plantT2_def, treePhase_plant, forestPhase_singleton, leaf_def, treePhase_plant,
      forestPhase_zero, add_zero, edgePoly_def, edgePoly_def]
    simp only [dispBasePoly_t2, dispBasePoly_t1, hk, hℓ, heval]
    cases p <;> cases q <;> simp_all [map_ofNat] <;> ring
  have hphase_u : treePhase (dispBasePoly quarticLowerDispersion) lowerPartCounterexSub =
      MvPolynomial.C (-2 : ℝ) * symFreqPow 1 4 (symVar 0) +
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0) := by
    simpa [lowerPartCounterexSub_def] using
      hphase_1 .conj .pos (-symVar 0) (symVar 0) (by decide) (by simp) (by simp)
  have hphase_Tr : treePhase (dispBasePoly quarticLowerDispersion) lowerPartCounterexRoot =
      MvPolynomial.C 2 * symFreqPow 1 4 (symVar 0) +
        MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) := by
    simpa [lowerPartCounterexRoot_def] using
      hphase_1 .pos .conj (symVar 0) (-symVar 0) (by decide) (by simp) (by simp)
  have hdeg2 : ∀ c : ℝ, freqDeg (MvPolynomial.C c * symFreqPow 1 2 (symVar (0 : Fin 1))) < 4 :=
    fun c ↦ (freqDeg_C_mul_le _ _).trans_lt ((freqDeg_symFreqPow_le 1 2 _).trans_lt (by norm_num))
  have hproj : ∀ (p : ℕ) (a : ℤ), 1 ≤ p → a ≠ 0 → ∀ R : FreqPoly (Fin 1) 1, freqDeg R < p →
      projDom (MvPolynomial.C (a : ℝ) * symFreqPow 1 p (symVar 0) + R) =
        MvPolynomial.C (a : ℝ) * symFreqPow 1 p (symVar 0) := fun p a hp ha R hR ↦ by
    simpa only [Finset.sum_singleton] using projDom_of_purePow_add_lower (ι := Fin 1) (d := 1)
      (p := p) hp (by norm_num) ha (S := {0}) (Finset.singleton_nonempty 0) hR
  have hdom_T : treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) := by
    have hdom_u : treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexSub =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 4 (symVar 0) := by
      rw [treeDom_of_isLetter _ hu_let, hphase_u]
      simpa using hproj 4 (-2) (by omega) (by decide) _ (hdeg2 (-2))
    rw [treeDom_eq_projDom _ ht2,
      show rootCorolla lowerPartCounterexTree = lowerPartCounterexRoot by
        rw [rootCorolla_def, lowerPartCounterexTree_def, plantT2_def, DecTree.rootLabel_plant,
          DecTree.rootFreq_plant, DecTree.children_plant, Multiset.map_singleton, plantT1_def,
          DecTree.rootLabel_plant, DecTree.rootFreq_plant, lowerPartCounterexRoot_def, plantT2_def],
      show upperForest lowerPartCounterexTree = {lowerPartCounterexSub} by
        rw [upperForest_def, lowerPartCounterexTree_def, plantT2_def, DecTree.children_plant,
          Multiset.singleton_bind, plantT1_def, DecTree.children_plant],
      Multiset.map_singleton, Multiset.sum_singleton, hphase_Tr, hdom_u,
      show (MvPolynomial.C (2 : ℝ) * symFreqPow 1 4 (symVar (0 : Fin 1)) +
        MvPolynomial.C (2 : ℝ) * symFreqPow 1 2 (symVar 0)) +
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 4 (symVar 0) =
        MvPolynomial.C (2 : ℝ) * symFreqPow 1 2 (symVar 0) + 0 by simp only [map_neg]; ring]
    simpa using hproj 2 2 (by omega) (by decide) 0 (by simp)
  have hword_uTr : wordDom (treePhase (dispBasePoly quarticLowerDispersion))
      [lowerPartCounterexSub, lowerPartCounterexRoot] =
      MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0) := by
    have hTr : wordDom (treePhase (dispBasePoly quarticLowerDispersion))
        [lowerPartCounterexRoot] = MvPolynomial.C 2 * symFreqPow 1 4 (symVar 0) := by
      rw [wordDom_cons, wordDom_nil, add_zero, hphase_Tr]
      simpa using hproj 4 2 (by omega) (by decide) _ (hdeg2 2)
    rw [wordDom_cons, hphase_u, hTr, show (MvPolynomial.C (-2 : ℝ) *
        symFreqPow 1 4 (symVar (0 : Fin 1)) + MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0)) +
        MvPolynomial.C (2 : ℝ) * symFreqPow 1 4 (symVar 0) =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 2 (symVar 0) + 0 by simp only [map_neg]; ring]
    simpa using hproj 2 (-2) (by omega) (by decide) 0 (by simp)
  have hdom_ne_form : treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree ≠
      MvPolynomial.C (domCoeff lowerPartCounterexTree.rootLabel.2 4 : ℝ) *
        symFreqPow 1 4 (oppSum lowerPartCounterexTree) := fun h0 ↦ by
    rw [hdom_T, oppSum_def, hopp0, Multiset.map_zero, Multiset.sum_zero,
      symFreqPow_zero_of_ne_zero (by omega), mul_zero] at h0
    have hv := congrArg (evalFreqPoly (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℤ))) h0
    simp [freqVecPow_def] at hv
  have hword_ne_tree : wordDom (treePhase (dispBasePoly quarticLowerDispersion))
      [lowerPartCounterexSub, lowerPartCounterexRoot] ≠
      treeDom (dispBasePoly quarticLowerDispersion) lowerPartCounterexTree := fun heq ↦ by
    rw [hword_uTr, hdom_T] at heq
    have hv := congrArg (evalFreqPoly (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℤ))) heq
    simp [freqVecPow_def] at hv; norm_num at hv
  exact ⟨hlow_ne, ht2, halt, hpm, ht1, hbal, hdist, hopp0, hmem, hdom_T, hword_uTr, hdom_ne_form,
    hword_ne_tree, fun hA1 ↦ hword_ne_tree ((satisfiesAssumption1_iff _ _).mp hA1 _ hmem)⟩

/-! ### 4. Erratum 4 witness: Unaligned odd-order ($\sigma = 3$) KdV tree -/

/-- One-dimensional pure cubic KdV dispersion symbol $\mathcal{L}(\nabla)(k) = k^3$. -/
noncomputable def kdvDispersion1 : DispersionSymbol 1 3 := ⟨0, by simp⟩

theorem kdvDispersion1_lowerPart : kdvDispersion1.lowerPart = 0 := by rfl

/-- Inner conjugated mixed-parity 2-leaf letter $u$ for the odd-order ($\sigma = 3$) witness. -/
noncomputable def oddSigmaCounterexSub : DecTree (Fin 2) :=
  plantT2 .conj (-symVar 0 + symVar 1) {leaf .pos (symVar 0), leaf .conj (symVar 1)}

theorem oddSigmaCounterexSub_def : oddSigmaCounterexSub =
    plantT2 .conj (-symVar 0 + symVar 1) {leaf .pos (symVar 0), leaf .conj (symVar 1)} := by rfl

/-- Root corolla $T_r$ for the odd-order ($\sigma = 3$) witness. -/
noncomputable def oddSigmaCounterexRoot : DecTree (Fin 2) :=
  plantT2 .pos (symVar 0 - symVar 1) {leaf .conj (-symVar 0 + symVar 1)}

theorem oddSigmaCounterexRoot_def : oddSigmaCounterexRoot =
    plantT2 .pos (symVar 0 - symVar 1) {leaf .conj (-symVar 0 + symVar 1)} := by rfl

/-- Order-2 unaligned 2-leaf tree $T$ with `oppLeaves T ≠ 0` violating `HasAlignedOppSubtrees`
for odd dispersion order $\sigma = 3$ and `L.lowerPart = 0`. -/
noncomputable def oddSigmaCounterexTree : DecTree (Fin 2) :=
  plantT2 .pos (symVar 0 - symVar 1) {plantT1 .conj (-symVar 0 + symVar 1) {oddSigmaCounterexSub}}

theorem oddSigmaCounterexTree_def : oddSigmaCounterexTree =
    plantT2 .pos (symVar 0 - symVar 1)
      {plantT1 .conj (-symVar 0 + symVar 1) {oddSigmaCounterexSub}} := by rfl

/-- Structural invariants, arborification, tree-recursive dominant phase, and mixed-sign top
slice obstruction for the odd-order ($\sigma = 3$, KdV) counterexample tree $T$:
$\mathscr{F}_{\mathrm{dom}}(T) = -2 k_2^3$ and $\mathcal{P}_{\mathrm{dom}}(\mathscr{F}(u))
= -2 k_1^3$, while $\mathscr{F}(T_r) = 2 (k_1 - k_2)^3$ has top-degree slice $2 k_1^3 - 2 k_2^3$,
outside the pure-power range of $\mathcal{P}_{\mathrm{dom}}$. -/
theorem oddSigmaCounterex_invariants_and_phases :
    oddSigmaCounterexTree.rootLabel.1 = .t2 ∧ IsAlternatingTree oddSigmaCounterexTree ∧
      IsParityMatched oddSigmaCounterexTree ∧ HasT1Leaves oddSigmaCounterexTree ∧
      IsFreqBalanced oddSigmaCounterexTree ∧ HasDistinctLeafVars oddSigmaCounterexTree ∧
      oppLeaves oddSigmaCounterexTree ≠ 0 ∧
      ¬ HasAlignedOppSubtrees oddSigmaCounterexTree.rootLabel.2 oddSigmaCounterexTree ∧
      [oddSigmaCounterexSub, oddSigmaCounterexRoot] ∈
        (arbo (treeBasis oddSigmaCounterexTree)).support ∧
      treeDom (dispBasePoly kdvDispersion1) oddSigmaCounterexTree =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 1) ∧
      projDom (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexSub) =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 0) ∧
      treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot =
        MvPolynomial.C 2 * symFreqPow 1 3 (symVar 0 - symVar 1) ∧
      freqDeg (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot) = 3 ∧
      (¬ ∃ (a : ℤ) (S : Finset (Fin 2)),
        topFreqSlice (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot) =
          MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow 1 3 (symVar i)) ∧
      wordDom (treePhase (dispBasePoly kdvDispersion1))
          [oddSigmaCounterexSub, oddSigmaCounterexRoot] =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 0) ∧
      wordDom (treePhase (dispBasePoly kdvDispersion1))
          [oddSigmaCounterexSub, oddSigmaCounterexRoot] ≠
        treeDom (dispBasePoly kdvDispersion1) oddSigmaCounterexTree ∧
      ¬ SatisfiesAssumption1 (dispBasePoly kdvDispersion1) oddSigmaCounterexTree := by
  classical
  let Mu : Multiset (EdgeParity × Fin 2) := {(.pos, 0), (.conj, 1)}
  have hu_inv := leafCorolla_invariants .conj (-symVar (0 : Fin 2) + symVar 1) Mu
    (by simp [Mu]) (by simp [Mu, Multiset.insert_eq_cons])
    (by simp only [Mu, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, EdgeParity.sign_conj, EdgeParity.sign_pos,
      neg_one_zsmul, one_zsmul]; abel)
  rw [show plantT2 .conj (-symVar (0 : Fin 2) + symVar 1) (Mu.map fun q ↦ leaf q.1 (symVar q.2)) =
    oddSigmaCounterexSub by rw [oddSigmaCounterexSub_def]; simp [Mu, Multiset.insert_eq_cons]]
    at hu_inv
  obtain ⟨hu_let, _, hu_pm, hu_t1, hu_bal, hu_dist, hu_leaves, hu_lwp⟩ := hu_inv
  have hinv := single_t1_child_invariants .pos .conj (symVar (0 : Fin 2) - symVar 1)
    (-symVar 0 + symVar 1) hu_let hu_pm hu_t1 hu_bal hu_dist
    (by simp [oddSigmaCounterexSub_def, plantT2_def])
    (by simp [oddSigmaCounterexSub_def, plantT2_def])
    (by simp only [EdgeParity.sign_pos, EdgeParity.sign_conj, one_zsmul, neg_one_zsmul]; abel)
  rw [← oddSigmaCounterexTree_def] at hinv
  obtain ⟨ht2, halt, hpm, ht1, hbal, hdist, hlwp⟩ := hinv
  have hopp_eq : oppLeaves oddSigmaCounterexTree = {(.conj, (1 : Fin 2))} := by
    rw [oppLeaves_def, hlwp, hu_lwp, oddSigmaCounterexTree_def, plantT2_def,
      DecTree.rootLabel_plant]; simp [Mu, Multiset.insert_eq_cons, Multiset.filter_singleton]
  have hopp_ne : oppLeaves oddSigmaCounterexTree ≠ 0 := by
    rw [hopp_eq]; exact Multiset.singleton_ne_zero _
  have hnot_al : ¬ HasAlignedOppSubtrees oddSigmaCounterexTree.rootLabel.2
      oddSigmaCounterexTree := fun hal ↦ by
    rw [oddSigmaCounterexTree_def, plantT2_def, DecTree.rootLabel_plant,
      hasAlignedOppSubtrees_plant] at hal
    have hc := hal.2 _ (Multiset.mem_singleton_self _)
    rw [plantT1_def, hasAlignedOppSubtrees_plant] at hc
    have hmem0 : (.pos, symVar (0 : Fin 2)) ∈
        treeLeaves (DecTree.plant (.t1, .conj) (-symVar 0 + symVar 1) {oddSigmaCounterexSub}) := by
      rw [treeLeaves_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero _), Multiset.singleton_bind,
        hu_leaves]; simp [Mu, Multiset.insert_eq_cons]
    have hbad := hc.1 (by decide) (.pos, symVar 0) hmem0 0
      (Finsupp.mem_support_iff.mpr (by simp)); simp at hbad
  have hmem : [oddSigmaCounterexSub, oddSigmaCounterexRoot] ∈
      (arbo (treeBasis oddSigmaCounterexTree)).support := by
    rw [oddSigmaCounterexTree_def, oddSigmaCounterexRoot_def,
      arbo_single_t1_child .pos .conj (symVar 0 - symVar 1) (-symVar 0 + symVar 1) hu_let]
    exact mem_support_wordBasis_self _
  have hdom_T : treeDom (dispBasePoly kdvDispersion1) oddSigmaCounterexTree =
      MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 1) := by
    rw [treeDom_eq_dominant_formula (by omega) (by norm_num) kdvDispersion1 ht2 halt hpm ht1 hbal
      hdist (Or.inl hopp_ne),
      show oddSigmaCounterexTree.rootLabel.2 = .pos by
        simp [oddSigmaCounterexTree_def, plantT2_def],
      domCoeff_pos, oppSum_def, hopp_eq]; simp
  have hL_eval : ∀ ℓ : SymFreq (Fin 2), kdvDispersion1.evalSym ℓ = symFreqPow 1 3 ℓ := fun ℓ ↦ by
    rw [DispersionSymbol.evalSym_eq, kdvDispersion1_lowerPart, map_zero, add_zero]
  let X0 : FreqPoly (Fin 2) 1 := MvPolynomial.X ((0 : Fin 2), (0 : Fin 1))
  let X1 : FreqPoly (Fin 2) 1 := MvPolynomial.X ((1 : Fin 2), (0 : Fin 1))
  let m21 : (Fin 2 × Fin 1) →₀ ℕ :=
    Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 2 + Finsupp.single ((1 : Fin 2), (0 : Fin 1)) 1
  let m12 : (Fin 2 × Fin 1) →₀ ℕ :=
    Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 1 + Finsupp.single ((1 : Fin 2), (0 : Fin 1)) 2
  have hX21 : X0 ^ 2 * X1 = MvPolynomial.monomial m21 (1 : ℝ) := by
    dsimp only [X0, X1, m21]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hX12 : X0 * X1 ^ 2 = MvPolynomial.monomial m12 (1 : ℝ) := by
    dsimp only [X0, X1, m12]
    rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hproj_u : projDom (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexSub) =
      MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 0) := by
    have hphase_u : treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexSub =
        MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 0) +
          (MvPolynomial.C 3 * (X0 ^ 2 * X1) - MvPolynomial.C 3 * (X0 * X1 ^ 2)) := by
      rw [oddSigmaCounterexSub_def, plantT2_def, treePhase_plant, forestPhase_def,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, leaf_def, leaf_def, treePhase_plant, treePhase_plant,
        forestPhase_zero, add_zero, add_zero, edgePoly_def, edgePoly_def, edgePoly_def]
      simp only [dispBasePoly_t2, dispBasePoly_t1, EdgeParity.sign_conj, EdgeParity.sign_pos,
        neg_one_zsmul, one_zsmul, hL_eval, symFreqPow_def, Fin.sum_univ_one, symFreqCoord_neg,
        symFreqCoord_add, symFreqCoord_symVar, Int.cast_neg, Int.cast_one, map_neg, map_one,
        map_ofNat, X0, X1]; ring
    have hdeg_cross : freqDeg (MvPolynomial.C (3 : ℝ) * (X0 ^ 2 * X1) -
        MvPolynomial.C 3 * (X0 * X1 ^ 2)) < 3 := (freqDeg_sub_le _ _).trans_lt <| max_lt
      ((freqDeg_C_mul_le _ _).trans_lt <| by
        rw [hX21, freqDeg_monomial _ one_ne_zero, monomFreqDeg_single_add_single_of_ne (by decide)]
        norm_num)
      ((freqDeg_C_mul_le _ _).trans_lt <| by
        rw [hX12, freqDeg_monomial _ one_ne_zero, monomFreqDeg_single_add_single_of_ne (by decide)]
        norm_num)
    rw [hphase_u]
    simpa only [Finset.sum_singleton, Int.cast_neg, Int.cast_ofNat] using
      projDom_of_purePow_add_lower (ι := Fin 2) (d := 1) (p := 3) (by omega) (by norm_num)
        (a := -2) (by decide) (S := {0}) (Finset.singleton_nonempty 0) hdeg_cross
  have hphase_Tr : treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot =
      MvPolynomial.C 2 * symFreqPow 1 3 (symVar 0 - symVar 1) := by
    rw [oddSigmaCounterexRoot_def, plantT2_def, treePhase_plant, forestPhase_singleton, leaf_def,
      treePhase_plant, forestPhase_zero, add_zero, edgePoly_def, edgePoly_def]
    simp only [dispBasePoly_t2, dispBasePoly_t1, EdgeParity.sign_conj, EdgeParity.sign_pos,
      neg_one_zsmul, one_zsmul, hL_eval, symFreqPow_def, Fin.sum_univ_one, symFreqCoord_neg,
      symFreqCoord_add, symFreqCoord_sub, symFreqCoord_symVar, Int.cast_neg, Int.cast_one,
      map_neg, map_one, map_ofNat]; ring
  have h3 : (3 : ℕ) ≠ 0 := by omega
  have hcoeff_Tr : ∀ j : Fin 2, (treePhase (dispBasePoly kdvDispersion1)
      oddSigmaCounterexRoot).coeff (Finsupp.single (j, (0 : Fin 1)) 3) =
      if j = 0 then 2 else -2 := fun j ↦ by
    have hexp : treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot =
        MvPolynomial.C 2 * symFreqPow 1 3 (symVar 0) - MvPolynomial.C 2 * symFreqPow 1 3 (symVar 1)
        - MvPolynomial.C 6 * (X0 ^ 2 * X1) + MvPolynomial.C 6 * (X0 * X1 ^ 2) := by
      rw [hphase_Tr]; simp only [symFreqPow_def, Fin.sum_univ_one, symFreqCoord_sub,
        symFreqCoord_symVar, map_ofNat, X0, X1]; ring
    have hc21 : ∀ i : Fin 2, (X0 ^ 2 * X1).coeff (Finsupp.single (i, (0 : Fin 1)) 3) = 0 := by
      intro i; rw [hX21, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have hv := congrArg (· (i, (0 : Fin 1))) h; fin_cases i <;> simp [m21] at hv
    have hc12 : ∀ i : Fin 2, (X0 * X1 ^ 2).coeff (Finsupp.single (i, (0 : Fin 1)) 3) = 0 := by
      intro i; rw [hX12, MvPolynomial.coeff_monomial, ite_eq_right]
      intro h; have hv := congrArg (· (i, (0 : Fin 1))) h; fin_cases i <;> simp [m12] at hv
    rw [hexp]; fin_cases j <;> simp [coeff_symFreqPow_symVar_single h3, hc21, hc12]
  have hdeg_Tr : freqDeg (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot) = 3 := by
    refine le_antisymm
      (by rw [hphase_Tr]; exact (freqDeg_C_mul_le _ _).trans (freqDeg_symFreqPow_le 1 3 _)) ?_
    have hmem0 : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) 3 ∈
        (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_Tr 0]; norm_num
    simpa using le_freqDeg_of_mem_support hmem0
  have hnot_pure : ¬ ∃ (a : ℤ) (S : Finset (Fin 2)),
      topFreqSlice (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot) =
        MvPolynomial.C (a : ℝ) * ∑ i ∈ S, symFreqPow 1 3 (symVar i) := by
    rintro ⟨a, S, htop⟩
    have hc : ∀ j : Fin 2, (topFreqSlice (treePhase (dispBasePoly kdvDispersion1)
        oddSigmaCounterexRoot)).coeff (Finsupp.single (j, 0) 3) =
        if j ∈ S then (a : ℝ) else 0 := fun j ↦ by
      rw [htop, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      by_cases hj : j ∈ S
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j]
        · simp [coeff_symFreqPow_symVar_single h3]
        · intro x _ hx; simp [coeff_symFreqPow_symVar_single h3, hx]
        · exact fun hn ↦ absurd hj hn
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), Finset.sum_eq_zero, mul_zero]
        intro x hx; have hxj : x ≠ j := fun h ↦ hj (h ▸ hx)
        simp [coeff_symFreqPow_symVar_single h3, hxj]
    have hc0 := hc 0; have hc1 := hc 1
    simp only [coeff_topFreqSlice, monomFreqDeg_single, hdeg_Tr, ↓reduceIte, hcoeff_Tr] at hc0 hc1
    norm_num at hc0 hc1; split_ifs at hc0 hc1 <;> linarith
  have hproj_Tr0 : projDom (treePhase (dispBasePoly kdvDispersion1) oddSigmaCounterexRoot) = 0 :=
    projDom_eq_zero_of_not_purePow (by simpa only [hdeg_Tr] using hnot_pure)
  have hword_eq : wordDom (treePhase (dispBasePoly kdvDispersion1))
      [oddSigmaCounterexSub, oddSigmaCounterexRoot] =
      MvPolynomial.C (-2 : ℝ) * symFreqPow 1 3 (symVar 0) := by
    rw [wordDom_cons, wordDom_cons, wordDom_nil, add_zero, hproj_Tr0, add_zero, hproj_u]
  have hword_ne_tree : wordDom (treePhase (dispBasePoly kdvDispersion1))
      [oddSigmaCounterexSub, oddSigmaCounterexRoot] ≠
      treeDom (dispBasePoly kdvDispersion1) oddSigmaCounterexTree := by
    rw [hword_eq, hdom_T]; intro heq
    have hv := congrArg (evalFreqPoly (fun (i : Fin 2) (_ : Fin 1) ↦
      if i = 0 then (1 : ℤ) else 0)) heq
    simp [freqVecPow_def] at hv
  exact ⟨ht2, halt, hpm, ht1, hbal, hdist, hopp_ne, hnot_al, hmem, hdom_T, hproj_u, hphase_Tr,
    hdeg_Tr, hnot_pure, hword_eq, hword_ne_tree,
    fun hA1 ↦ hword_ne_tree ((satisfiesAssumption1_iff _ _).mp hA1 _ hmem)⟩

/-! ### 5. Section 5 Cubic NLS Verification Example (`T_1, T_2, T_3`) -/

/-- Corolla letter $T_2$ of the Section 5 cubic NLS verification example ($k_1, k_2, k_3$). -/
noncomputable def nlsExT2 : DecTree (Fin 5) := nlsCorolla (symVar 0) (symVar 1) (symVar 2)

theorem nlsExT2_def : nlsExT2 = nlsCorolla (symVar 0) (symVar 1) (symVar 2) := by rfl

/-- Root corolla letter $T_1$ of the Section 5 cubic NLS verification example. -/
noncomputable def nlsExT1 : DecTree (Fin 5) :=
  nlsCorolla (symVar 3) (-symVar 0 + symVar 1 + symVar 2) (symVar 4)

theorem nlsExT1_def :
    nlsExT1 = nlsCorolla (symVar 3) (-symVar 0 + symVar 1 + symVar 2) (symVar 4) := by rfl

/-- Order-2 tree $T_3$ of the Section 5 cubic NLS verification example. -/
noncomputable def nlsExT3 : DecTree (Fin 5) :=
  let ℓ₁ : SymFreq (Fin 5) := -symVar 0 + symVar 1 + symVar 2
  plantT2 .pos (-symVar 3 + ℓ₁ + symVar 4)
    {leaf .conj (symVar 3), plantT1 .pos ℓ₁ {nlsExT2}, leaf .pos (symVar 4)}

theorem nlsExT3_def : nlsExT3 =
    plantT2 .pos (-symVar 3 + (-symVar 0 + symVar 1 + symVar 2) + symVar 4)
      {leaf .conj (symVar 3), plantT1 .pos (-symVar 0 + symVar 1 + symVar 2) {nlsExT2},
        leaf .pos (symVar 4)} := by rfl

/-- Arborification of the Section 5 cubic NLS tree: $\mathfrak{a}(T_3) = T_2 T_1$. -/
theorem arbo_nls_ex_T3 : arbo (treeBasis nlsExT3) = wordBasis [nlsExT2, nlsExT1] :=
  arbo_nlsT2Inner (symVar (0 : Fin 5)) (symVar 1) (symVar 2) (symVar 3) (symVar 4)

/-- The word $[T_2, T_1]$ lies in the support of $\mathfrak{a}(T_3)$. -/
theorem mem_support_arbo_nls_ex_T3 :
    [nlsExT2, nlsExT1] ∈ (arbo (treeBasis nlsExT3)).support := by
  rw [arbo_nls_ex_T3]; exact mem_support_wordBasis_self [nlsExT2, nlsExT1]

private lemma nlsExT2_invariants :
    nlsExT2.rootLabel.1 = .t2 ∧ IsAlternatingTree nlsExT2 ∧ IsParityMatched nlsExT2 ∧
      HasT1Leaves nlsExT2 ∧ IsFreqBalanced nlsExT2 ∧ HasDistinctLeafVars nlsExT2 ∧
      treeLeaves nlsExT2 = {(.conj, symVar (0 : Fin 5)), (.pos, symVar 1), (.pos, symVar 2)} ∧
      leavesWithParity nlsExT2 = {(.conj, (0 : Fin 5)), (.pos, 1), (.pos, 2)} ∧
      oppLeaves nlsExT2 = {(.conj, (0 : Fin 5))} := by
  classical
  let M : Multiset (EdgeParity × Fin 5) := {(.conj, 0), (.pos, 1), (.pos, 2)}
  have hinv := leafCorolla_invariants .pos (-symVar (0 : Fin 5) + symVar 1 + symVar 2) M
    (by simp [M]) (by simp [M, Multiset.insert_eq_cons])
    (by simp only [M, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, EdgeParity.sign_pos, EdgeParity.sign_conj,
      one_zsmul, neg_one_zsmul]; abel)
  rw [show plantT2 .pos (-symVar (0 : Fin 5) + symVar 1 + symVar 2)
    (M.map fun q ↦ leaf q.1 (symVar q.2)) = nlsExT2 by
    rw [nlsExT2_def, nlsCorolla_def]; simp [M, Multiset.insert_eq_cons]] at hinv
  obtain ⟨hlet, halt, hpm, ht1, hbal, hdist, hleaves, hlwp⟩ := hinv
  refine ⟨((isLetter_iff _).mp hlet).1, halt, hpm, ht1, hbal, hdist,
    by rw [hleaves]; simp [M, Multiset.insert_eq_cons], hlwp, ?_⟩
  rw [oppLeaves_def, hlwp,
    show nlsExT2.rootLabel.2 = .pos by simp [nlsExT2_def, nlsCorolla_def, plantT2_def]]
  simp [M, Multiset.insert_eq_cons, Multiset.filter_singleton]

private lemma nlsExT3_invariants :
    nlsExT3.rootLabel.1 = .t2 ∧ IsAlternatingTree nlsExT3 ∧ IsParityMatched nlsExT3 ∧
      HasT1Leaves nlsExT3 ∧ IsFreqBalanced nlsExT3 ∧ HasDistinctLeafVars nlsExT3 ∧
      oppLeaves nlsExT3 = {(.conj, (3 : Fin 5)), (.conj, (0 : Fin 5))} := by
  classical
  obtain ⟨ht2_2, halt_2, hpm_2, ht1_2, hbal_2, _, hleaves_2, hlwp_2, _⟩ := nlsExT2_invariants
  let F : Forest (Fin 5) :=
    {leaf .conj (symVar 3), plantT1 .pos (-symVar 0 + symVar 1 + symVar 2) {nlsExT2},
      leaf .pos (symVar 4)}
  have hch : ∀ c ∈ F, c.rootLabel.1 = .t1 ∧ IsAlternatingTree c ∧ IsParityMatched c ∧
      HasT1Leaves c ∧ IsFreqBalanced c := fun c hc ↦ by
    rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact ⟨by simp [leaf_def], leaf_invariants _ _⟩
    · rcases Multiset.mem_cons.mp hc with rfl | hc
      · refine ⟨by simp [plantT1_def],
          (isAlternatingTree_plantT1 _ _ _).mpr (Or.inr ⟨nlsExT2, rfl, ht2_2, halt_2⟩), ?_, ?_, ?_⟩
        · rw [plantT1_def, isParityMatched_plant]
          exact ⟨fun _ d hd ↦ by
            rw [Multiset.mem_singleton.mp hd]; simp [nlsExT2_def, nlsCorolla_def, plantT2_def],
            fun d hd ↦ by rw [Multiset.mem_singleton.mp hd]; exact hpm_2⟩
        · rw [plantT1_def, hasT1Leaves_plant]
          exact ⟨by simp, fun d hd ↦ by rw [Multiset.mem_singleton.mp hd]; exact ht1_2⟩
        · rw [plantT1_def, isFreqBalanced_plant]
          exact ⟨fun _ ↦ by simp [nlsExT2_def, nlsCorolla_def, plantT2_def],
            fun d hd ↦ by rw [Multiset.mem_singleton.mp hd]; exact hbal_2⟩
      · rw [Multiset.mem_singleton.mp hc]; exact ⟨by simp [leaf_def], leaf_invariants _ _⟩
  have hleaves : treeLeaves nlsExT3 =
      {(.conj, symVar (3 : Fin 5))} + treeLeaves nlsExT2 + {(.pos, symVar 4)} := by
    rw [nlsExT3_def, plantT2_def, treeLeaves_plant_of_ne_zero _ _ (by simp),
      Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.cons_bind,
      Multiset.singleton_bind, treeLeaves_leaf, treeLeaves_leaf, plantT1_def,
      treeLeaves_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero _), Multiset.singleton_bind]; abel
  have hlwp : leavesWithParity nlsExT3 =
      {(.conj, (3 : Fin 5))} + leavesWithParity nlsExT2 + {(.pos, 4)} := by
    rw [nlsExT3_def, plantT2_def, leavesWithParity_plant_of_ne_zero _ _ (by simp),
      Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.cons_bind,
      Multiset.singleton_bind, leavesWithParity_leaf_symVar, leavesWithParity_leaf_symVar,
      plantT1_def, leavesWithParity_plant_of_ne_zero _ _ (Multiset.singleton_ne_zero _),
      Multiset.singleton_bind]; abel
  refine ⟨by rw [nlsExT3_def, plantT2_def]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nlsExT3_def, isAlternatingTree_plantT2]; exact fun c hc ↦ ⟨(hch c hc).1, (hch c hc).2.1⟩
  · rw [nlsExT3_def, plantT2_def, isParityMatched_plant]
    exact ⟨by simp, fun c hc ↦ (hch c hc).2.2.1⟩
  · rw [nlsExT3_def, plantT2_def, hasT1Leaves_plant]
    exact ⟨by simp, fun c hc ↦ (hch c hc).2.2.2.1⟩
  · rw [nlsExT3_def, plantT2_def, isFreqBalanced_plant]
    refine ⟨fun _ ↦ ?_, fun c hc ↦ (hch c hc).2.2.2.2⟩
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, leaf_def, plantT1_def, DecTree.rootLabel_plant,
      DecTree.rootFreq_plant, EdgeParity.sign_pos, EdgeParity.sign_conj, one_zsmul, neg_one_zsmul]
    abel
  · rw [hasDistinctLeafVars_iff, hleaves, hlwp, hleaves_2, hlwp_2]
    refine ⟨fun p hp ↦ ?_, by simp [Multiset.insert_eq_cons]⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons,
      Multiset.mem_singleton] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | rfl <;> exact ⟨_, rfl⟩
  · rw [oppLeaves_def, hlwp, hlwp_2,
      show nlsExT3.rootLabel.2 = .pos by simp [nlsExT3_def, plantT2_def]]
    simpa [Multiset.insert_eq_cons, Multiset.filter_add, Multiset.filter_singleton] using
      Multiset.cons_swap (EdgeParity.conj, (0 : Fin 5)) (EdgeParity.conj, (3 : Fin 5)) 0

/-- Section 5 cubic NLS verification example: $\mathscr{F}_{\mathrm{dom}}(T_2) = 2 k_1^2$. -/
theorem treeDom_nls_ex_T2 (d : ℕ) :
    treeDom (dispBasePoly (nlsDispersion d)) nlsExT2 =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by
  obtain ⟨ht2, halt, hpm, ht1, hbal, hdist, _, _, hopp⟩ := nlsExT2_invariants
  rcases eq_or_ne d 0 with rfl | hd
  · rw [treeDom_eq_projDom _ ht2, projDom_dim_zero, symFreqPow_zero_dim, mul_zero]
  · rw [treeDom_eq_dominant_formula (by omega) (Nat.pos_of_ne_zero hd) (nlsDispersion d) ht2 halt
      hpm ht1 hbal hdist (Or.inr (nlsDispersion_lowerPart d)),
      show nlsExT2.rootLabel.2 = .pos by simp [nlsExT2_def, nlsCorolla_def, plantT2_def],
      domCoeff_pos, oppSum_def, hopp]; simp

/-- Section 5 cubic NLS verification example:
$\mathscr{F}_{\mathrm{dom}}(T_3) = 2 (k_1 + k_4)^2$. -/
theorem treeDom_nls_ex_T3 (d : ℕ) :
    treeDom (dispBasePoly (nlsDispersion d)) nlsExT3 =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0 + symVar 3) := by
  obtain ⟨ht2, halt, hpm, ht1, hbal, hdist, hopp⟩ := nlsExT3_invariants
  rcases eq_or_ne d 0 with rfl | hd
  · rw [treeDom_eq_projDom _ ht2, projDom_dim_zero, symFreqPow_zero_dim, mul_zero]
  · rw [treeDom_eq_dominant_formula (by omega) (Nat.pos_of_ne_zero hd) (nlsDispersion d) ht2 halt
      hpm ht1 hbal hdist (Or.inr (nlsDispersion_lowerPart d)),
      show nlsExT3.rootLabel.2 = .pos by simp [nlsExT3_def, plantT2_def],
      domCoeff_pos, oppSum_def, hopp]; simp [Multiset.insert_eq_cons, add_comm]

/-- Section 5 cubic NLS verification example:
$\mathscr{F}_{\mathrm{dom}}(T_2 T_1) = 2 (k_1 + k_4)^2$. -/
theorem wordDom_nls_ex_T2T1 (d : ℕ) :
    wordDom (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0 + symVar 3) := by
  obtain ⟨ht2, halt, hpm, ht1, hbal, hdist, hopp⟩ := nlsExT3_invariants
  rcases eq_or_ne d 0 with rfl | hd
  · rw [wordDom_cons, projDom_dim_zero, symFreqPow_zero_dim, mul_zero]
  · rw [wordDom_eq_dominant_formula (by omega) ⟨1, rfl⟩ (Nat.pos_of_ne_zero hd)
      (nlsDispersion d) ht2 halt hpm ht1 hbal hdist (Or.inr (nlsDispersion_lowerPart d))
      mem_support_arbo_nls_ex_T3,
      show nlsExT3.rootLabel.2 = .pos by simp [nlsExT3_def, plantT2_def],
      domCoeff_pos, oppSum_def, hopp]; simp [Multiset.insert_eq_cons, add_comm]

/-- Section 5 cubic NLS verification example: $T_3$ satisfies Assumption `Assumption_1`. -/
theorem satisfiesAssumption1_nls_ex_T3 (d : ℕ) :
    SatisfiesAssumption1 (dispBasePoly (nlsDispersion d)) nlsExT3 := by
  obtain ⟨ht2, halt, hpm, ht1, hbal, hdist, _⟩ := nlsExT3_invariants
  rcases eq_or_ne d 0 with rfl | hd
  · refine (satisfiesAssumption1_iff _ _).mpr fun w hw ↦ ?_
    rw [arbo_nls_ex_T3, wordBasis_def] at hw
    obtain rfl : w = [nlsExT2, nlsExT1] :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rw [wordDom_cons, treeDom_eq_projDom _ ht2, projDom_dim_zero, projDom_dim_zero]
  · exact satisfiesAssumption1_of_even_dispersion (by omega) ⟨1, rfl⟩ (Nat.pos_of_ne_zero hd)
      (nlsDispersion d) ht2 halt hpm ht1 hbal hdist (Or.inr (nlsDispersion_lowerPart d))

end Papers.arxiv_2511_07838
