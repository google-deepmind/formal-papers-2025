module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.DistDefs

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Countable
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.DistPQPToPSPACE
import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# Section 5.1 Lemma 5.1 Note: Necessity of Indexed Distribution Access for Averaged `PQP^D`

This module complements `Papers.arxiv_2504_19470.DistPQPToPSPACE` and
`Papers.arxiv_2504_19470.Section51Counterexample` by proving unconditionally under standard Lean
axioms that in Lemma 5.1 (`quantum_oracle.tex:415-428`), indexed distribution access
(`indexedDistOracle D`) is mathematically necessary for draw-averaged `PQP^D ⊆ PSPACE^D`: under
single-draw oracle access `D.oracle r`, even bounded-error single-draw `PSPACE^D` (`2/3` vs `1/3`
averaged over `r`) fails to contain draw-averaged `PQP^D`
(`exists_distributionalOracle_PQP_not_subset_PSPACESingleDraw`).
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Finset Turing.MultiTapeTM

section Helpers

private theorem countable_polynomial_nat : Countable (Polynomial ℕ) :=
  Function.Injective.countable
    (f := fun p : Polynomial ℕ => (List.range (p.natDegree + 1)).map p.coeff) fun p q h => by
      ext k
      have hlen : p.natDegree = q.natDegree := by
        have := congrArg List.length h
        simp only [List.length_map, List.length_range] at this
        omega
      by_cases hk : k < p.natDegree + 1
      · have := congrArg (fun l => l[k]?) h
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hk,
          List.getElem?_range (by omega)] at this
        exact Option.some.inj this
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]


private theorem extendPrefix_update (D : DistributionalOracle) (M n : ℕ) (hn : n ≤ M)
    (r : ∀ m : Fin (M + 1), Fin (D.indexBits m.1) → Bool) (u : Fin (D.indexBits n) → Bool) :
    D.extendPrefix M (Function.update r ⟨n, Nat.lt_succ_of_le hn⟩ u) =
      Function.update (D.extendPrefix M r) n u := by
  funext m
  by_cases hmn : m = n
  · subst hmn
    simp [DistributionalOracle.extendPrefix_of_le, hn]
  · rw [Function.update_of_ne hmn]
    by_cases hm : m ≤ M
    · have hne : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (M + 1)) ≠ ⟨n, Nat.lt_succ_of_le hn⟩ := by
        intro h; exact hmn (congrArg Fin.val h)
      simp [DistributionalOracle.extendPrefix_of_le, hm, Function.update_of_ne hne]
    · simp [DistributionalOracle.extendPrefix_of_gt, Nat.lt_of_not_ge hm]

private theorem expectUpTo_split_coord (D : DistributionalOracle) (M n : ℕ) (hn : n ≤ M)
    (f : (∀ m, Fin (D.indexBits m) → Bool) → ℝ) :
    D.expectUpTo M f =
      (∑ u : Fin (D.indexBits n) → Bool,
        D.expectUpTo M fun r => f (Function.update r n u)) /
        (Fintype.card (Fin (D.indexBits n) → Bool) : ℝ) := by
  let RAll := ∀ m : Fin (M + 1), Fin (D.indexBits m.1) → Bool
  let n₀ : Fin (M + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  let C : ℕ := Fintype.card (Fin (D.indexBits n) → Bool)
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hRpos : (0 : ℝ) < (Fintype.card RAll : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinner (u : Fin (D.indexBits n) → Bool) :
      (∑ r : RAll, f (Function.update (D.extendPrefix M r) n u)) =
        (C : ℝ) * ∑ r' ∈ Finset.univ.filter (fun r' : RAll => r' n₀ = u),
          f (D.extendPrefix M r') := by
    let Sub := {r' : RAll // r' n₀ = u}
    let e : RAll ≃ (Fin (D.indexBits n) → Bool) × Sub :=
      { toFun := fun r => (r n₀, ⟨Function.update r n₀ u, Function.update_self n₀ u r⟩)
        invFun := fun p => Function.update p.2.1 n₀ p.1
        left_inv := fun r => by
          funext m
          by_cases hm : m = n₀
          · subst hm; simp
          · simp [hm]
        right_inv := fun ⟨v, ⟨r', hr'⟩⟩ => by
          refine Prod.ext (by simp) (Subtype.ext (funext fun m => ?_))
          by_cases hm : m = n₀
          · subst hm; simp [hr']
          · simp [hm] }
    have h1 : (∑ r : RAll, f (Function.update (D.extendPrefix M r) n u)) =
        ∑ p : (Fin (D.indexBits n) → Bool) × Sub, f (D.extendPrefix M p.2.1) := by
      refine Fintype.sum_equiv e _ _ fun r => ?_
      rw [← extendPrefix_update D M n hn r u]
      rfl
    rw [h1, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    refine (Finset.sum_subtype (Finset.univ.filter fun r' : RAll => r' n₀ = u)
      (fun r' => by simp) (fun r' => f (D.extendPrefix M r'))).symm
  have hsum : (∑ u : Fin (D.indexBits n) → Bool,
      ∑ r : RAll, f (Function.update (D.extendPrefix M r) n u)) =
      (C : ℝ) * ∑ r' : RAll, f (D.extendPrefix M r') := by
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_fiberwise Finset.univ (fun r' : RAll => r' n₀)
      (fun r' => f (D.extendPrefix M r'))
  simp only [DistributionalOracle.expectUpTo_eq_div]
  rw [← Finset.sum_div, hsum, div_div, mul_comm (Fintype.card RAll : ℝ) (C : ℝ),
    mul_div_mul_left _ _ hCpos.ne']

private def castIndexBits {D : DistributionalOracle} {a b : ℕ} (h : a = b)
    (f : Fin (D.indexBits a) → Bool) : Fin (D.indexBits b) → Bool :=
  h ▸ f

private theorem castIndexBits_heq {D : DistributionalOracle} {a b : ℕ} (h : a = b)
    (f : Fin (D.indexBits a) → Bool) : castIndexBits h f ≍ f := by
  subst h; rfl

private theorem expectUpTo_le_eq (D : DistributionalOracle) {S₁ S₂ : ℕ} (hS : S₁ ≤ S₂)
    (f : (∀ n, Fin (D.indexBits n) → Bool) → ℝ)
    (hf : ∀ r₁ r₂, (∀ m ≤ S₁, r₁ m = r₂ m) → f r₁ = f r₂) :
    D.expectUpTo S₂ f = D.expectUpTo S₁ f := by
  let R₁ := ∀ m : Fin (S₁ + 1), Fin (D.indexBits m.1) → Bool
  let R₂ := ∀ m : Fin (S₂ + 1), Fin (D.indexBits m.1) → Bool
  let RTail := ∀ m : Fin (S₂ - S₁), Fin (D.indexBits (S₁ + 1 + m.1)) → Bool
  let e : R₂ ≃ R₁ × RTail :=
    { toFun := fun r => (fun m => r ⟨m.1, by omega⟩, fun m => r ⟨S₁ + 1 + m.1, by omega⟩)
      invFun := fun p m =>
        if h : m.1 ≤ S₁ then p.1 ⟨m.1, Nat.lt_succ_of_le h⟩
        else castIndexBits (by omega : S₁ + 1 + (m.1 - (S₁ + 1)) = m.1)
          (p.2 ⟨m.1 - (S₁ + 1), by omega⟩)
      left_inv := fun r => by
        funext m
        by_cases h : m.1 ≤ S₁
        · simp [h]
        · simp only [h, ↓reduceDIte]
          apply eq_of_heq
          refine (castIndexBits_heq _ _).trans ?_
          have hfin : (⟨S₁ + 1 + (m.1 - (S₁ + 1)), by omega⟩ : Fin (S₂ + 1)) = m :=
            Fin.ext (by dsimp only; omega)
          have hcong : ∀ {i j : Fin (S₂ + 1)}, i = j → r i ≍ r j := fun hij => by subst hij; rfl
          exact hcong hfin
      right_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
        · have hm : m.1 ≤ S₁ := Nat.lt_succ_iff.mp m.2
          simp [hm]
        · have hnot : ¬(S₁ + 1 + m.1 ≤ S₁) := by omega
          simp only [hnot, ↓reduceDIte]
          apply eq_of_heq
          refine (castIndexBits_heq _ _).trans ?_
          have hfin : (⟨S₁ + 1 + m.1 - (S₁ + 1), by omega⟩ : Fin (S₂ - S₁)) = m :=
            Fin.ext (by dsimp only; omega)
          have hcong : ∀ {i j : Fin (S₂ - S₁)}, i = j → p₂ i ≍ p₂ j := fun hij => by
            subst hij; rfl
          exact hcong hfin }
  have hsum : ∑ r : R₂, f (D.extendPrefix S₂ r) =
      (Fintype.card RTail : ℝ) * ∑ r₁ : R₁, f (D.extendPrefix S₁ r₁) := by
    have h1 : ∑ r : R₂, f (D.extendPrefix S₂ r) =
        ∑ p : R₁ × RTail, f (D.extendPrefix S₁ p.1) := by
      refine Fintype.sum_equiv e _ _ fun r => hf _ _ fun m hm => ?_
      simp [e, DistributionalOracle.extendPrefix_of_le, hm, hm.trans hS]
    rw [h1, Fintype.sum_prod_type_right]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card R₂ : ℝ) = (Fintype.card RTail : ℝ) * (Fintype.card R₁ : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (by rw [Fintype.card_prod, mul_comm])
  have hTpos : (0 : ℝ) < (Fintype.card RTail : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [DistributionalOracle.expectUpTo_eq_div]
  rw [hsum, hcard, mul_div_mul_left _ _ hTpos.ne']

/-- Reversible Toffoli prefix-AND gadget computing `AND_{i < n} x_i` on qubit `accBase + n`. -/
private def andPrefixCodes (n accBase : ℕ) : List GateCode :=
  (false, accBase, []) ::
    (List.range n).map fun i => (false, accBase + i + 1, [i, accBase + i])

private theorem isClassical_andPrefixCodes {W n accBase : ℕ}
    (hn : n ≤ accBase) (hW : accBase + n < W) :
    IsClassical W (andPrefixCodes n accBase) := by
  rw [andPrefixCodes, IsClassical.cons]
  refine ⟨⟨rfl, by simp [GateCode.WellFormed]; omega⟩, fun g hg => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hi
  refine ⟨rfl, ?_⟩
  simp only [GateCode.WellFormed, List.length_cons, List.length_nil, Nat.reduceAdd,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, or_false, not_or,
    List.nodup_nil, and_true, forall_eq_or_imp, forall_eq]
  refine ⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega, by omega⟩

private theorem readBit_classicalRun_andPrefixCodes {W n accBase : ℕ}
    (hn : n ≤ accBase) (hW : accBase + n < W) (X : Fin W → Bool)
    (hzero : ∀ j ≤ n, readBit X (accBase + j) = false) :
    (readBit (classicalRun (andPrefixCodes n accBase) X) (accBase + n) =
        decide (∀ i < n, readBit X i = true)) ∧
      (∀ p, (p < accBase ∨ accBase + n < p) →
        readBit (classicalRun (andPrefixCodes n accBase) X) p = readBit X p) := by
  have hne_tgt : ∀ k ≤ n, ∀ p, (p < accBase ∨ accBase + k < p) →
      ∀ g ∈ ((false, accBase, []) ::
        (List.range k).map fun i => (false, accBase + i + 1, [i, accBase + i])),
        GateCode.target g ≠ p := by
    intro k hk p hp g hg
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hg
    rcases hg with rfl | ⟨i, hi, rfl⟩
    · simp only [GateCode.target_mk]; omega
    · simp only [GateCode.target_mk]; omega
  have hmain : ∀ k ≤ n,
      readBit (classicalRun ((false, accBase, []) ::
        (List.range k).map fun i => (false, accBase + i + 1, [i, accBase + i])) X) (accBase + k) =
        decide (∀ i < k, readBit X i = true) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.map_nil, classicalRun_cons, classicalRun_nil,
        Nat.add_zero, readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        List.all_nil, Bool.and_true]
      have h0 := hzero 0 (Nat.zero_le n)
      simp only [Nat.add_zero] at h0
      rw [h0]
      simp only [show accBase < W by omega, and_self, decide_true, Bool.false_xor]
      symm
      exact decide_eq_true fun i hi => absurd hi (Nat.not_lt_zero i)
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
        classicalRun_append, classicalRun_cons, classicalRun_nil]
      set Xk := classicalRun ((false, accBase, []) ::
        (List.range k).map fun i => (false, accBase + i + 1, [i, accBase + i])) X
      have hXk_k : readBit Xk (accBase + k) = decide (∀ i < k, readBit X i = true) :=
        ih (Nat.le_of_succ_le hk)
      have hXk_next : readBit Xk (accBase + k + 1) = false := by
        rw [readBit_classicalRun_of_forall_ne (hne_tgt k (Nat.le_of_succ_le hk) (accBase + k + 1)
          (Or.inr (by omega)))]
        exact hzero (k + 1) hk
      have hXk_in : readBit Xk k = readBit X k :=
        readBit_classicalRun_of_forall_ne (hne_tgt k (Nat.le_of_succ_le hk) k
          (Or.inl (by omega))) X
      rw [readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
        show accBase + (k + 1) = accBase + k + 1 by omega, hXk_next, Bool.false_xor]
      simp only [show accBase + k + 1 < W by omega, and_self, decide_true, Bool.true_and,
        List.all_cons, List.all_nil, Bool.and_true, hXk_in, hXk_k]
      by_cases hall : ∀ i < k, readBit X i = true
      · simp only [decide_eq_true hall, Bool.and_true]
        by_cases hxk : readBit X k = true
        · simp only [hxk]
          symm
          exact decide_eq_true fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hall i hlt
            · exact hxk
        · simp only [Bool.eq_false_iff.mpr hxk]
          symm
          exact decide_eq_false fun h => hxk (h k (Nat.lt_succ_self k))
      · simp only [decide_eq_false hall, Bool.and_false]
        symm
        exact decide_eq_false fun h => hall fun i hi => h i (Nat.lt_succ_of_lt hi)
  refine ⟨hmain n le_rfl, fun p hp => ?_⟩
  exact readBit_classicalRun_of_forall_ne (hne_tgt n le_rfl p hp) X

private theorem computableInPolyTime_andPrefixCodes {accBase : ℕ → ℕ}
    (ha : ComputableInPolyTime accBase encUnary encUnary) :
    ComputableInPolyTime (fun n => andPrefixCodes n (accBase n))
      encUnary (encList encGateCode) := by
  have hhead : ComputableInPolyTime (fun n => ((false, accBase n, []) : GateCode))
      encUnary encGateCode := by fun_prop
  have hitem : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((false, p.1 + p.2 + 1, [p.2, p.1 + p.2]) : GateCode))
      (encPair encUnary encUnary) encGateCode := by fun_prop
  have hmap := ComputableInPolyTime.mapWith hitem ha
    (ComputableInPolyTime.range.comp ComputableInPolyTime.id')
  exact (ComputableInPolyTime.cons encGateCode).comp (hhead.prod hmap)

end Helpers

/-! ### Single-Draw `PSPACE^D` Fails for Averaged `PQP^D` (`Lemma 5.1`) -/

section AveragedPQPNotSubsetSingleDrawPSPACE

private def bitsVal : ∀ m : ℕ, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsVal _ (Fin.tail f)

private theorem bitsVal_lt : ∀ (m : ℕ) (f : Fin m → Bool), bitsVal m f < 2 ^ m
  | 0, _ => by simp [bitsVal]
  | m + 1, f => by
    have ih := bitsVal_lt m (Fin.tail f)
    simp only [bitsVal, pow_succ']
    cases f 0 <;> simp <;> omega

private theorem bitsVal_inj : ∀ (m : ℕ) {f₁ f₂ : Fin m → Bool},
    bitsVal m f₁ = bitsVal m f₂ → f₁ = f₂
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | m + 1, f₁, f₂, h => by
    simp only [bitsVal] at h
    have h0 : f₁ 0 = f₂ 0 := by
      cases h1 : f₁ 0 <;> cases h2 : f₂ 0 <;>
        simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h <;> first | rfl | omega
    have htail : bitsVal m (Fin.tail f₁) = bitsVal m (Fin.tail f₂) := by
      rw [h0] at h; omega
    have htail_eq := bitsVal_inj m htail
    funext i
    exact Fin.cases h0 (fun j => congrFun htail_eq j) i

private def idx7 (f : Fin 7 → Bool) : Fin 128 :=
  ⟨bitsVal 7 f, bitsVal_lt 7 f⟩

private theorem idx7_bijective : Function.Bijective idx7 := by
  refine (Fintype.bijective_iff_injective_and_card idx7).mpr ⟨fun f₁ f₂ h => ?_, ?_⟩
  · exact bitsVal_inj 7 (congrArg Fin.val h)
  · simp [Fintype.card_bool, Fintype.card_fin]

private noncomputable def idx7Equiv : (Fin 7 → Bool) ≃ Fin 128 :=
  Equiv.ofBijective idx7 idx7_bijective

private theorem card_idx7_filter (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u : Fin 7 → Bool => p (idx7 u).1).card =
      (Finset.univ.filter fun k : Fin 128 => p k.1).card :=
  Finset.card_bij (fun u _ => idx7 u) (fun _ hu => by simpa using hu)
    (fun _ _ _ _ h => idx7_bijective.injective h)
    (fun k hk => ⟨idx7Equiv.symm k, by
      have h : idx7 (idx7Equiv.symm k) = k := idx7Equiv.apply_symm_apply k
      simpa [h] using hk,
      idx7Equiv.apply_symm_apply k⟩)

private theorem card_idx7_lt_65 :
    (Finset.univ.filter fun u : Fin 7 → Bool => (idx7 u).1 < 65).card = 65 := by
  rw [card_idx7_filter (· < 65)]; decide

private theorem card_idx7_lt_64 :
    (Finset.univ.filter fun u : Fin 7 → Bool => (idx7 u).1 < 64).card = 64 := by
  rw [card_idx7_filter (· < 64)]; decide

private theorem card_idx7_eq_64 :
    (Finset.univ.filter fun u : Fin 7 → Bool => (idx7 u).1 = 64).card = 1 := by
  rw [card_idx7_filter (· = 64)]; decide

private def diagPQPDOIndexQuery (r : ℕ → Fin 7 → Bool) : List Bool → Bool
  | false :: b0 :: b1 :: b2 :: rest =>
    if rest = List.replicate rest.length false then
      let jVal :=
        (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0)
      if h7 : jVal < 7 then r rest.length ⟨jVal, h7⟩ else false
    else false
  | _ => false

private theorem diagPQPDOIndexQuery_local_dep {r₁ r₂ : ℕ → Fin 7 → Bool} (q : List Bool)
    (h : ∀ m ≤ q.length, r₁ m = r₂ m) :
    diagPQPDOIndexQuery r₁ q = diagPQPDOIndexQuery r₂ q := by
  rcases q with _ | ⟨a, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a <;> rfl
  · cases a
    · dsimp only [diagPQPDOIndexQuery]
      rw [h rest.length (by simp only [List.length_cons]; omega)]
    · rfl

private def diagPQPDO (b : ℕ → Bool) : DistributionalOracle where
  indexBits _ := 7
  polyIndexBits := ⟨Polynomial.C 7, fun _ => by simp⟩
  oracle r q :=
    if _ : 1 ≤ q.length then
      if q = List.replicate q.length true then
        if b q.length then decide ((idx7 (r q.length)).1 < 65)
        else decide ((idx7 (r q.length)).1 < 64)
      else diagPQPDOIndexQuery r q
    else false
  local_dep r₁ r₂ q h := by
    by_cases h1 : 1 ≤ q.length
    · by_cases hrep : q = List.replicate q.length true
      · rw [dite_eq_left h1, ite_eq_left hrep, dite_eq_left h1, ite_eq_left hrep]
        by_cases hb : b q.length
        · simp [hb, h q.length le_rfl]
        · simp [hb, h q.length le_rfl]
      · rw [dite_eq_left h1, ite_eq_right hrep, dite_eq_left h1, ite_eq_right hrep]
        exact diagPQPDOIndexQuery_local_dep q h
    · simp [h1]

private theorem expectUpTo_diagPQPDO_congr {b₁ b₂ : ℕ → Bool} (M : ℕ)
    {f g : (ℕ → Fin 7 → Bool) → ℝ}
    (h : ∀ r : ℕ → Fin 7 → Bool, f r = g r) :
    (diagPQPDO b₁).expectUpTo M f = (diagPQPDO b₂).expectUpTo M g := by
  change (diagPQPDO b₁).expectUpTo M
      (fun r : ∀ n, Fin ((diagPQPDO b₁).indexBits n) → Bool => f r) =
    (diagPQPDO b₂).expectUpTo M
      (fun r : ∀ n, Fin ((diagPQPDO b₂).indexBits n) → Bool => g r)
  rw [DistributionalOracle.expectUpTo_eq_div, DistributionalOracle.expectUpTo_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun r _ => h _

private def diagPQPGates (n : ℕ) : List UnitaryOracleGateCode :=
  embedClassicalCodes (andPrefixCodes n (n + 1)) ++
    oracleKickbackCodes (2 * n + 2) (List.range n) ++
    embedClassicalCodes
      ([(false, 2 * n + 3, [2 * n + 1, 2 * n + 2])] ++ swapCodes (2 * n + 3))

private def diagPQPCircuit : UniformUnitaryOracleCircuitFamily where
  width n := 2 * n + 4
  gates := diagPQPGates
  le_width n := by omega
  width_pos n := by omega
  computableInPolyTime_width := by fun_prop
  wellFormed n g hg := by
    unfold diagPQPGates at hg
    rw [List.mem_append, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact wellFormed_embedClassicalCodes
        (isClassical_andPrefixCodes (by omega) (by omega)) g hg
    · simp only [oracleKickbackCodes_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · simp [UnitaryOracleGateCode.wellFormed_gate, PhaseGateCode.WellFormed,
          GateCode.WellFormed]
      · refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_range⟩, ?_⟩
        · simp only [List.mem_range]; omega
        · intro i hi
          simp only [List.mem_cons, List.mem_range] at hi
          rcases hi with rfl | hi <;> omega
      · simp [UnitaryOracleGateCode.wellFormed_gate, PhaseGateCode.WellFormed,
          GateCode.WellFormed]
    · refine wellFormed_embedClassicalCodes ?_ g hg
      rw [IsClassical.append]
      refine ⟨fun c hc => ?_, isClassical_swapCodes (by omega) (by omega)⟩
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨rfl, by simp [GateCode.WellFormed]⟩
  computableInPolyTime_gates := by
    have h1 := computableInPolyTime_embedClassicalCodes
      (computableInPolyTime_andPrefixCodes (by fun_prop :
        ComputableInPolyTime (fun n => n + 1) encUnary encUnary))
    have h2 : ComputableInPolyTime
        (fun n => oracleKickbackCodes (2 * n + 2) (List.range n))
        encUnary (encList encUnitaryOracleGateCode) := by
      have ha : ComputableInPolyTime (fun n => 2 * n + 2) encUnary encUnary := by fun_prop
      have hr : ComputableInPolyTime List.range encUnary (encList encUnary) :=
        ComputableInPolyTime.range
      have ho : ComputableInPolyTime
          (fun n => UnitaryOracleGateCode.oracle .fwd (some (2 * n + 2)) (List.range n))
          encUnary encUnitaryOracleGateCode := by
        have hpay : ComputableInPolyTime
            (fun n => (OracleOpKind.fwd, some (2 * n + 2), List.range n))
            encUnary encOracleCallPayload :=
          (ComputableInPolyTime.const OracleOpKind.fwd).prod
            (((ComputableInPolyTime.optionSome encUnary).comp ha).prod hr)
        exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
          hpay).of_enc_eq fun _ => rfl
      have hH : ComputableInPolyTime
          (fun n => UnitaryOracleGateCode.gate (false, true, 2 * n + 2, []))
          encUnary encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
      simp only [oracleKickbackCodes_eq]; fun_prop
    have h3cl : ComputableInPolyTime
        (fun n => [(false, 2 * n + 3, [2 * n + 1, 2 * n + 2])] ++ swapCodes (2 * n + 3))
        encUnary (encList encGateCode) := by
      have ht : ComputableInPolyTime
          (fun n => ([(false, 2 * n + 3, [2 * n + 1, 2 * n + 2])] : List GateCode))
          encUnary (encList encGateCode) := by fun_prop
      have hsw : ComputableInPolyTime (fun n => swapCodes (2 * n + 3))
          encUnary (encList encGateCode) := by
        unfold swapCodes swapWireCodes; fun_prop
      exact (ComputableInPolyTime.listAppend encGateCode).comp (ht.prod hsw)
    have h3 := computableInPolyTime_embedClassicalCodes h3cl
    have happ := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
    exact happ.comp ((happ.comp (h1.prod h2)).prod h3)

private theorem diagPQPCircuit_acceptProb (O : ClassicalOracle) (x : List Bool) :
    diagPQPCircuit.acceptProb (classicalPhaseOracle O) x =
      if x = List.replicate x.length true ∧ O x = true then 1 else 0 := by
  set n := x.length
  let W := diagPQPCircuit.width n
  have hW_eq : W = 2 * n + 4 := rfl
  let step1 := andPrefixCodes n (n + 1)
  let step3 := [(false, 2 * n + 3, [2 * n + 1, 2 * n + 2])] ++ swapCodes (2 * n + 3)
  have hcl1 : IsClassical W step1 := isClassical_andPrefixCodes (by omega) (by omega)
  have hcl3 : IsClassical W step3 := by
    rw [IsClassical.append]
    refine ⟨fun c hc => ?_, isClassical_swapCodes (by omega) (by omega)⟩
    rw [List.mem_singleton] at hc; subst hc
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  let X0 := inputState W x
  have hX0_in {i : ℕ} (hi : i < n) : readBit X0 i = x.getD i false := by
    rw [readBit_inputState (by dsimp only [W]; omega)]
  have hX0_hi {p : ℕ} (hp : n ≤ p) : readBit X0 p = false :=
    readBit_inputState_of_le (by omega)
  have hrun := readBit_classicalRun_andPrefixCodes (W := W) (n := n) (accBase := n + 1)
    (by omega) (by omega) X0 (fun j hj => hX0_hi (by omega))
  set X1 := classicalRun step1 X0
  have hX1_in : ∀ i < n, readBit X1 i = x.getD i false := fun i hi => by
    rw [hrun.2 i (Or.inl (by omega)), hX0_in hi]
  have hX1_and : readBit X1 (2 * n + 1) = decide (x = List.replicate n true) := by
    rw [show (2 * n + 1 : ℕ) = (n + 1) + n by omega, hrun.1]
    congr 1
    apply propext
    constructor
    · intro h
      refine List.ext_getElem (by simp [n]) fun i hi _ => ?_
      have h1 := h i (by simpa [n] using hi)
      rw [hX0_in (by simpa [n] using hi), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at h1
      simpa using h1
    · intro hx i hi
      rw [hX0_in hi, hx, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hi]
      rfl
  have hX1_ora : readBit X1 (2 * n + 2) = false := by
    rw [hrun.2 (2 * n + 2) (Or.inr (by omega)), hX0_hi (by omega)]
  have hX1_out : readBit X1 (2 * n + 3) = false := by
    rw [hrun.2 (2 * n + 3) (Or.inr (by omega)), hX0_hi (by omega)]
  have hqs : ((List.range n).map (readBit X1)) = x := by
    refine List.ext_getElem (by simp [n]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [hX1_in i (by simpa [n] using hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [n] using hi), Option.getD_some]
  set X2 := Function.update X1 ⟨2 * n + 2, by omega⟩ (O x)
  set X3 := classicalRun step3 X2
  have heval : (ofOracleCodes W (classicalPhaseOracle O) (diagPQPGates n)).eval (ket X0) =
      ket X3 := by
    unfold diagPQPGates
    rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
      eval_embedClassicalCodes_ket _ hcl1,
      eval_oracleKickbackCodes_ket O (2 * n + 2) (List.range n) (by omega)
        (fun q hq => by rw [List.mem_range] at hq; omega)
        (List.nodup_cons.mpr ⟨fun h => by rw [List.mem_range] at h; omega, List.nodup_range⟩)
        X1 (by rw [← readBit_of_lt X1 (by omega : 2 * n + 2 < W)]; exact hX1_ora),
      hqs, eval_embedClassicalCodes_ket _ hcl3]
  have hmem : X3 ∈ accepting W ↔ x = List.replicate n true ∧ O x = true := by
    rw [mem_accepting (by omega : 0 < W), ← readBit_of_lt X3 (by omega : 0 < W)]
    have hX2_a : readBit X2 (2 * n + 1) = decide (x = List.replicate n true) := by
      have hne : (⟨2 * n + 1, by omega⟩ : Fin W) ≠ ⟨2 * n + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; exact absurd this (by dsimp only; omega)
      rw [readBit_of_lt X2 (by omega : 2 * n + 1 < W)]
      dsimp only [X2]
      rw [Function.update_of_ne hne, ← readBit_of_lt X1 (by omega : 2 * n + 1 < W)]
      exact hX1_and
    have hX2_b : readBit X2 (2 * n + 2) = O x := by
      rw [readBit_of_lt X2 (by omega : 2 * n + 2 < W)]
      dsimp only [X2]
      rw [Function.update_self]
    have hX2_c : readBit X2 (2 * n + 3) = false := by
      have hne : (⟨2 * n + 3, by omega⟩ : Fin W) ≠ ⟨2 * n + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; exact absurd this (by dsimp only; omega)
      rw [readBit_of_lt X2 (by omega : 2 * n + 3 < W)]
      dsimp only [X2]
      rw [Function.update_of_ne hne, ← readBit_of_lt X1 (by omega : 2 * n + 3 < W)]
      exact hX1_out
    rw [show X3 = classicalRun ([(false, 2 * n + 3, [2 * n + 1, 2 * n + 2])] ++
        swapCodes (2 * n + 3)) X2 from rfl,
      classicalRun_append, readBit_classicalRun_swapCodes (by omega) (by omega : 2 * n + 3 < W),
      classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp only [GateCode.target_mk, GateCode.controls_mk, show 2 * n + 3 < W by omega, and_self,
      decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, hX2_c, hX2_a, hX2_b,
      Bool.false_xor, Bool.and_eq_true, decide_eq_true_eq]
  rw [UniformUnitaryOracleCircuitFamily.acceptProb_eq, oracleAcceptProb_eq]
  change measureProb ((ofOracleCodes W (classicalPhaseOracle O) (diagPQPGates n)).eval (ket X0))
      (accepting W) = _
  rw [heval, measureProb_ket]
  by_cases h : x = List.replicate n true ∧ O x = true
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hmem.mp h), ite_eq_right h]

private def diagPQPLang (b : ℕ → Bool) : Set (List Bool) :=
  {x | 1 ≤ x.length ∧ x = List.replicate x.length true ∧ b x.length = true}

private theorem diagPQPLang_mem_PQP (b : ℕ → Bool) :
    diagPQPLang b ∈ PQPWithDistOracle (diagPQPDO b) := by
  refine ⟨Polynomial.C 7, diagPQPCircuit, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [PromiseProblem.yes_ofSet, diagPQPLang, Set.mem_ofPred_eq] at hx
    rcases hx with ⟨hn1, hx_rep, hbn⟩
    rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo]
    rw [expectUpTo_split_coord (diagPQPDO b) (diagPQPCircuit.width x.length) x.length
      (diagPQPCircuit.le_width x.length)]
    have hinner (u : Fin ((diagPQPDO b).indexBits x.length) → Bool) :
        (diagPQPDO b).expectUpTo (diagPQPCircuit.width x.length)
          (fun r => diagPQPCircuit.acceptProb
            (classicalPhaseOracle ((diagPQPDO b).oracle (Function.update r x.length u))) x) =
          if (idx7 u).1 < 65 then 1 else 0 := by
      have hconst : ∀ r, diagPQPCircuit.acceptProb
          (classicalPhaseOracle ((diagPQPDO b).oracle (Function.update r x.length u))) x =
          if (idx7 u).1 < 65 then 1 else 0 := fun r => by
        rw [diagPQPCircuit_acceptProb]
        have horc : (diagPQPDO b).oracle (Function.update r x.length u) x =
            decide ((idx7 u).1 < 65) := by
          have hup : Function.update r x.length u x.length = u := Function.update_self _ _ _
          have hOracle : ∀ f : (∀ m, Fin ((diagPQPDO b).indexBits m) → Bool),
              (diagPQPDO b).oracle f x = decide ((idx7 (f x.length)).1 < 65) := fun f => by
            simp only [diagPQPDO, hn1, ↓reduceDIte, hbn, ↓reduceIte]
            exact ite_eq_left hx_rep
          rw [hOracle, hup]
        rw [horc]
        by_cases hu : (idx7 u).1 < 65
        · simp only [hu, decide_true, and_true]; exact ite_eq_left hx_rep
        · simp only [hu, decide_false, Bool.false_eq_true, and_false, ↓reduceIte]
      simp_rw [hconst]
      rw [DistributionalOracle.expectUpTo_eq_div]
      have hpos : (0 : ℝ) <
          (Fintype.card (∀ m : Fin (diagPQPCircuit.width x.length + 1),
            Fin ((diagPQPDO b).indexBits m.1) → Bool) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
    simp_rw [hinner]
    have hsum : (∑ u : Fin 7 → Bool, if (idx7 u).1 < 65 then (1 : ℝ) else 0) = 65 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_idx7_lt_65]
      norm_num
    have hcard7 :
        (Fintype.card (Fin ((diagPQPDO b).indexBits x.length) → Bool) : ℝ) = 128 := by
      simp [diagPQPDO]
    rw [hcard7]
    change (∑ u : Fin 7 → Bool, if (idx7 u).1 < 65 then (1 : ℝ) else 0) / 128 ≥ _
    rw [hsum]
    simp only [Polynomial.eval_C]
    norm_num
  · simp only [PromiseProblem.no_ofSet, Set.mem_compl_iff, diagPQPLang,
      Set.mem_ofPred_eq] at hx
    have hx' : ¬(1 ≤ x.length ∧ x = List.replicate x.length true ∧ b x.length = true) := hx
    rw [not_and, not_and] at hx'
    by_cases hn1 : 1 ≤ x.length
    · by_cases hx_rep : x = List.replicate x.length true
      · have hbn : b x.length = false := Bool.eq_false_iff.mpr (hx' hn1 hx_rep)
        rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo]
        rw [expectUpTo_split_coord (diagPQPDO b) (diagPQPCircuit.width x.length) x.length
          (diagPQPCircuit.le_width x.length)]
        have hinner (u : Fin ((diagPQPDO b).indexBits x.length) → Bool) :
            (diagPQPDO b).expectUpTo (diagPQPCircuit.width x.length)
              (fun r => diagPQPCircuit.acceptProb
                (classicalPhaseOracle ((diagPQPDO b).oracle (Function.update r x.length u))) x) =
              if (idx7 u).1 < 64 then 1 else 0 := by
          have hconst : ∀ r, diagPQPCircuit.acceptProb
              (classicalPhaseOracle ((diagPQPDO b).oracle (Function.update r x.length u))) x =
              if (idx7 u).1 < 64 then 1 else 0 := fun r => by
            rw [diagPQPCircuit_acceptProb]
            have horc : (diagPQPDO b).oracle (Function.update r x.length u) x =
                decide ((idx7 u).1 < 64) := by
              have hup : Function.update r x.length u x.length = u := Function.update_self _ _ _
              have hOracle : ∀ f : (∀ m, Fin ((diagPQPDO b).indexBits m) → Bool),
                  (diagPQPDO b).oracle f x = decide ((idx7 (f x.length)).1 < 64) := fun f => by
                simp only [diagPQPDO, hn1, ↓reduceDIte, hbn, Bool.false_eq_true, ↓reduceIte]
                exact ite_eq_left hx_rep
              rw [hOracle, hup]
            rw [horc]
            by_cases hu : (idx7 u).1 < 64
            · simp only [hu, decide_true, and_true]; exact ite_eq_left hx_rep
            · simp only [hu, decide_false, Bool.false_eq_true, and_false, ↓reduceIte]
          simp_rw [hconst]
          rw [DistributionalOracle.expectUpTo_eq_div]
          have hpos : (0 : ℝ) <
              (Fintype.card (∀ m : Fin (diagPQPCircuit.width x.length + 1),
                Fin ((diagPQPDO b).indexBits m.1) → Bool) : ℝ) := by
            exact_mod_cast Fintype.card_pos
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
        simp_rw [hinner]
        have hsum : (∑ u : Fin 7 → Bool, if (idx7 u).1 < 64 then (1 : ℝ) else 0) = 64 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_idx7_lt_64]
          norm_num
        have hcard7 :
            (Fintype.card (Fin ((diagPQPDO b).indexBits x.length) → Bool) : ℝ) = 128 := by
          simp [diagPQPDO]
        rw [hcard7]
        change (∑ u : Fin 7 → Bool, if (idx7 u).1 < 64 then (1 : ℝ) else 0) / 128 ≤ _
        rw [hsum]
        norm_num
      · have hacc : ∀ r, diagPQPCircuit.acceptProb
            (classicalPhaseOracle ((diagPQPDO b).oracle r)) x = 0 := fun r => by
          rw [diagPQPCircuit_acceptProb]
          exact ite_eq_right fun h => hx_rep h.1
        simp_rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo, hacc]
        rw [DistributionalOracle.expectUpTo_eq_div, Finset.sum_const_zero, zero_div]
        norm_num
    · have hacc : ∀ r, diagPQPCircuit.acceptProb
          (classicalPhaseOracle ((diagPQPDO b).oracle r)) x = 0 := fun r => by
        rw [diagPQPCircuit_acceptProb]
        exact ite_eq_right fun ⟨_, horc⟩ => by simp [diagPQPDO, hn1] at horc
      simp_rw [DistributionalOracle.circuitAcceptProb_eq_expectUpTo, hacc]
      rw [DistributionalOracle.expectUpTo_eq_div, Finset.sum_const_zero, zero_div]
      norm_num

private def runStepsRaw (step : List Bool × List Bool → OracleSpaceAction)
    (O : ClassicalOracle) (x : List Bool) : ℕ → List Bool → Option Bool
  | 0, _ => none
  | fuel + 1, mem =>
    match step (x, mem) with
    | .halt b => some b
    | .next mem' => runStepsRaw step O x fuel mem'
    | .query q m0 m1 => runStepsRaw step O x fuel (if O q then m1 else m0)

private theorem runStepsRaw_eq_runSteps (M : OracleSpaceMachine) (O : ClassicalOracle)
    (x : List Bool) :
    ∀ fuel mem, runStepsRaw M.step O x fuel mem = M.runSteps O x fuel mem
  | 0, _ => rfl
  | fuel + 1, mem => by
    rw [runStepsRaw, OracleSpaceMachine.runSteps_succ]
    cases M.step (x, mem) with
    | next mem' => exact runStepsRaw_eq_runSteps M O x fuel mem'
    | query q m0 m1 => exact runStepsRaw_eq_runSteps M O x fuel _
    | halt _ => rfl

private theorem runStepsRaw_mono (step : List Bool × List Bool → OracleSpaceAction)
    (O : ClassicalOracle) (x : List Bool) :
    ∀ {f₁ f₂ : ℕ} (_hle : f₁ ≤ f₂) (mem : List Bool) {b : Bool},
      runStepsRaw step O x f₁ mem = some b → runStepsRaw step O x f₂ mem = some b
  | 0, _, _, _, _, h => by simp [runStepsRaw] at h
  | f₁ + 1, 0, hle, _, _, _ => by omega
  | f₁ + 1, f₂ + 1, hle, mem, b, h => by
    simp only [runStepsRaw] at h ⊢
    cases hst : step (x, mem) with
    | halt b' => simpa [hst] using h
    | next mem' =>
      rw [hst] at h
      exact runStepsRaw_mono step O x (Nat.le_of_succ_le_succ hle) mem' h
    | query q m0 m1 =>
      rw [hst] at h
      exact runStepsRaw_mono step O x (Nat.le_of_succ_le_succ hle) _ h

private theorem runStepsRaw_congr_bound (step : List Bool × List Bool → OracleSpaceAction)
    {O₁ O₂ : ClassicalOracle} (x : List Bool) (S : ℕ)
    (hstep : ∀ mem, mem.length ≤ S →
      match step (x, mem) with
      | .next mem' => mem'.length ≤ S
      | .query q m0 m1 => q.length ≤ S ∧ m0.length ≤ S ∧ m1.length ≤ S
      | .halt _ => True)
    (hO : ∀ q : List Bool, q.length ≤ S → O₁ q = O₂ q) :
    ∀ (f : ℕ) (mem : List Bool), mem.length ≤ S →
      runStepsRaw step O₁ x f mem = runStepsRaw step O₂ x f mem
  | 0, _, _ => rfl
  | f + 1, mem, hmem => by
    simp only [runStepsRaw]
    have hwf := hstep mem hmem
    cases hst : step (x, mem) with
    | halt _ => rfl
    | next mem' =>
      rw [hst] at hwf
      exact runStepsRaw_congr_bound step x S hstep hO f mem' hwf
    | query q m0 m1 =>
      rw [hst] at hwf
      dsimp only
      rw [hO q hwf.1]
      by_cases hq : O₂ q <;> simp only [hq]
      · exact runStepsRaw_congr_bound step x S hstep hO f m1 hwf.2.2
      · exact runStepsRaw_congr_bound step x S hstep hO f m0 hwf.2.1

private theorem oracleSpaceMachine_run_congr (M : OracleSpaceMachine) {O₁ O₂ : ClassicalOracle}
    (x : List Bool) (hO : ∀ q : List Bool, q.length ≤ M.space x.length → O₁ q = O₂ q) :
    M.run O₁ x = M.run O₂ x := by
  simp only [OracleSpaceMachine.run_eq, ← runStepsRaw_eq_runSteps]
  exact runStepsRaw_congr_bound M.step x (M.space x.length) (M.step_len x) hO
    (M.maxSteps x.length) (M.initMem x) (M.initMem_len x)

private theorem oracleSpaceMachine_run_eq_raw_of_isSome (M : OracleSpaceMachine)
    (O : ClassicalOracle) (x : List Bool) {B : ℕ} (hB : M.space x.length ≤ B)
    (hs : (M.run O x).isSome) :
    M.run O x = runStepsRaw M.step O x (2 ^ (B + 1)) (M.initMem x) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [hb]
  have h1 : runStepsRaw M.step O x (M.maxSteps x.length) (M.initMem x) = some b := by
    rwa [runStepsRaw_eq_runSteps, ← OracleSpaceMachine.run_eq]
  have hle : M.maxSteps x.length ≤ 2 ^ (B + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hB)
  exact (runStepsRaw_mono M.step O x hle (M.initMem x) h1).symm

private structure PQPvsPSPACEStage where
  cutoff : ℕ
  hcut1 : 1 ≤ cutoff
  b : ℕ → Bool
  falseAbove : ∀ m, cutoff ≤ m → b m = false

private noncomputable def pqpVsPspaceNextStage (st : PQPvsPSPACEStage)
    (initMem : List Bool → List Bool)
    (step : List Bool × List Bool → OracleSpaceAction)
    (p : Polynomial ℕ) : PQPvsPSPACEStage :=
  let n := st.cutoff
  let x := List.replicate n true
  let Mbound := max n (p.eval n)
  let Dfalse := diagPQPDO st.b
  let avgFalse := Dfalse.expectUpTo Mbound fun r =>
    if runStepsRaw step (Dfalse.oracle r) x (2 ^ (p.eval n + 1)) (initMem x) = some true then 1
    else 0
  let branch := (1 : ℝ) / 3 < avgFalse
  { cutoff := max (n + 1) (p.eval n + 1)
    hcut1 := le_trans st.hcut1 (le_trans (Nat.le_succ n) (le_max_left _ _))
    b := if branch then st.b else Function.update st.b n true
    falseAbove := fun m hm => by
      have hne : m ≠ n := by omega
      split_ifs
      · exact st.falseAbove m (by omega)
      · rw [Function.update_of_ne hne]; exact st.falseAbove m (by omega) }

/-- **Lemma 5.1 necessity of `indexedDistOracle` for draw-averaged `PQP^D`**:
under single-draw oracle access `D.oracle r` (even for bounded-error `2/3` vs `1/3` machines
averaging over draws `r`, `PromisePSPACESingleDrawAvgWithDistOracle`), draw-averaged `PQP^D` is not
contained in single-draw `PSPACE^D`. Thus `indexedDistOracle D` in `PromisePSPACEWithDistOracle D`
is mathematically required for the draw-averaged form of Lemma 5.1, while
`PromisePQPPerDrawWithDistOracle_subset_PromisePSPACEPerDrawWithDistOracle` requires no indexing. -/
theorem exists_distributionalOracle_PQP_not_subset_PSPACESingleDraw :
    ∃ D : DistributionalOracle,
      ¬(PQPWithDistOracle D ⊆ PSPACESingleDrawAvgWithDistOracle D) ∧
      ¬(PromisePQPWithDistOracle D ⊆ PromisePSPACESingleDrawAvgWithDistOracle D) ∧
      ¬(PromisePQPWithDistOracle D ⊆ PromisePSPACEPerDrawWithDistOracle D) := by
  classical
  have hc1 := countable_setOf_isComputable encBits encBits
  have hc2 := countable_setOf_isComputable (encPair encBits encBits) encOracleSpaceAction
  let InitTy := {f : List Bool → List Bool // IsComputable f encBits encBits}
  let StepTy := {g : List Bool × List Bool → OracleSpaceAction //
    IsComputable g (encPair encBits encBits) encOracleSpaceAction}
  have : Countable InitTy := Set.countable_coe_iff.mpr hc1
  have : Countable StepTy := Set.countable_coe_iff.mpr hc2
  have : Countable (Polynomial ℕ) := countable_polynomial_nat
  let Triple := InitTy × StepTy × Polynomial ℕ
  have : Countable Triple := inferInstance
  have hne : Nonempty Triple := by
    let dummyM : OracleSpaceMachine :=
      { space := fun _ => 0
        initMem := fun _ => []
        step := fun _ => .halt false
        computableInPolyTime_initMem := by fun_prop
        computableInPolyTime_step := by fun_prop
        polySpace := ⟨0, fun _ => by simp⟩
        initMem_len := fun _ => le_rfl
        step_len := fun _ _ _ => trivial }
    exact ⟨(⟨dummyM.initMem, dummyM.computableInPolyTime_initMem.isComputable⟩,
      ⟨dummyM.step, dummyM.computableInPolyTime_step.isComputable⟩, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Triple
  let initStage : PQPvsPSPACEStage :=
    { cutoff := 1
      hcut1 := le_rfl
      b := fun _ => false
      falseAbove := fun _ _ => rfl }
  let stages : ℕ → PQPvsPSPACEStage := Nat.rec initStage fun k st =>
    let (initM, stepM, p) := enum k
    pqpVsPspaceNextStage st initM.1 stepM.1 p
  have hmono_cut (k : ℕ) : (stages k).cutoff < (stages (k + 1)).cutoff := by
    change (stages k).cutoff <
      (pqpVsPspaceNextStage (stages k) (enum k).1.1 (enum k).2.1.1 (enum k).2.2).cutoff
    unfold pqpVsPspaceNextStage
    dsimp only
    omega
  have hcut_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (stages k₁).cutoff ≤ (stages k₂).cutoff := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono_cut _).le
  have hstab : ∀ k₁ k₂ m, k₁ ≤ k₂ → m < (stages k₁).cutoff →
      (stages k₂).b m = (stages k₁).b m := by
    intro k₁ k₂ m hle hm
    induction hle with
    | refl => exact rfl
    | @step k₂ hle ih =>
      have hm2 : m < (stages k₂).cutoff := lt_of_lt_of_le hm (hcut_le hle)
      have hne : m ≠ (stages k₂).cutoff := hm2.ne
      change (pqpVsPspaceNextStage (stages k₂) (enum k₂).1.1 (enum k₂).2.1.1 (enum k₂).2.2).b m = _
      unfold pqpVsPspaceNextStage
      dsimp only
      split_ifs
      · exact ih
      · rw [Function.update_of_ne hne, ih]
  let bInf : ℕ → Bool := fun m => (stages (m + 1)).b m
  have hcut_ge_add (k : ℕ) : k + 1 ≤ (stages k).cutoff := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono_cut k))
  have hagree : ∀ k m, m < (stages k).cutoff → bInf m = (stages k).b m := by
    intro k m hm
    rcases le_or_gt (m + 1) k with hk | hk
    · exact (hstab (m + 1) k m hk (lt_of_lt_of_le (by omega) (hcut_ge_add (m + 1)))).symm
    · exact hstab k (m + 1) m (Nat.le_of_lt hk) hm
  let D : DistributionalOracle := diagPQPDO bInf
  have hnot_sub : ¬(PQPWithDistOracle D ⊆ PSPACESingleDrawAvgWithDistOracle D) := by
    intro hsub
    have hpqp : diagPQPLang bInf ∈ PQPWithDistOracle D := diagPQPLang_mem_PQP bInf
    obtain ⟨M, hhalt, hyes, hno⟩ := hsub hpqp
    obtain ⟨p, hp⟩ := M.polySpace
    obtain ⟨k, hk⟩ := henum
      (⟨M.initMem, M.computableInPolyTime_initMem.isComputable⟩,
       ⟨M.step, M.computableInPolyTime_step.isComputable⟩, p)
    let st := stages k
    let n := st.cutoff
    have hn1 : 1 ≤ n := st.hcut1
    let x := List.replicate n true
    have hx_len : x.length = n := List.length_replicate
    have hnext_cut : p.eval n < (stages (k + 1)).cutoff := by
      change p.eval n < (pqpVsPspaceNextStage st (enum k).1.1 (enum k).2.1.1 (enum k).2.2).cutoff
      rw [hk]
      unfold pqpVsPspaceNextStage
      dsimp only [n]
      omega
    have hstep_agree : ∀ m ≤ p.eval n, m ≠ n → bInf m = st.b m := by
      intro m hm hne
      rcases lt_or_ge m n with hlt | hge
      · exact hagree k m hlt
      · have h1 := hagree (k + 1) m (lt_of_le_of_lt hm hnext_cut)
        have hnxt : (stages (k + 1)).b m = st.b m := by
          change (pqpVsPspaceNextStage st (enum k).1.1 (enum k).2.1.1 (enum k).2.2).b m = st.b m
          rw [hk]
          unfold pqpVsPspaceNextStage
          dsimp only
          split_ifs
          · rfl
          · exact Function.update_of_ne hne true st.b
        exact h1.trans hnxt
    let Mbound := max n (p.eval n)
    let Dfalse := diagPQPDO st.b
    let avgFalse := Dfalse.expectUpTo Mbound fun r =>
      if runStepsRaw M.step (Dfalse.oracle r) x (2 ^ (p.eval n + 1)) (M.initMem x) = some true
      then (1 : ℝ) else 0
    have hS_le_M : M.space x.length ≤ Mbound := by
      rw [hx_len]; exact le_trans (hp n) (le_max_right _ _)
    have hS_le_p : M.space x.length ≤ p.eval n := by rw [hx_len]; exact hp n
    have hM_avg_eq :
        D.expectUpTo (M.space x.length)
            (fun r => if M.run (D.oracle r) x = some true then 1 else 0) =
          D.expectUpTo Mbound fun r =>
            if M.run (D.oracle r) x = some true then (1 : ℝ) else 0 := by
      symm
      refine expectUpTo_le_eq D hS_le_M _ fun r₁ r₂ h => ?_
      have hrun := oracleSpaceMachine_run_congr M (O₁ := D.oracle r₁) (O₂ := D.oracle r₂) x
        fun q hq => D.local_dep r₁ r₂ q fun m hm => h m (hm.trans hq)
      rw [hrun]
    by_cases hbr : (1 : ℝ) / 3 < avgFalse
    · have hb_n : bInf n = false := by
        have h1 := hagree (k + 1) n (by
          change n < (pqpVsPspaceNextStage st (enum k).1.1 (enum k).2.1.1 (enum k).2.2).cutoff
          rw [hk]; dsimp only [pqpVsPspaceNextStage]; omega)
        have hnxt : (stages (k + 1)).b n = false := by
          change (pqpVsPspaceNextStage st (enum k).1.1 (enum k).2.1.1 (enum k).2.2).b n = false
          rw [hk]
          dsimp only [pqpVsPspaceNextStage]
          rw [ite_eq_left hbr]
          exact st.falseAbove n le_rfl
        exact h1.trans hnxt
      have hx_mem : x ∈ (PromiseProblem.ofSet (diagPQPLang bInf)).no := by
        simp [diagPQPLang, x, hb_n]
      have hno_x := hno x hx_mem
      rw [hM_avg_eq] at hno_x
      have hD_eq :
          (D.expectUpTo Mbound fun r =>
            if M.run (D.oracle r) x = some true then (1 : ℝ) else 0) = avgFalse := by
        refine expectUpTo_diagPQPDO_congr Mbound fun r => ?_
        have hraw := oracleSpaceMachine_run_eq_raw_of_isSome M (D.oracle r) x hS_le_p
          (hhalt x (Or.inr hx_mem) r)
        rw [hraw]
        have hcongr : runStepsRaw M.step (D.oracle r) x (2 ^ (p.eval n + 1)) (M.initMem x) =
            runStepsRaw M.step (Dfalse.oracle r) x (2 ^ (p.eval n + 1)) (M.initMem x) := by
          refine runStepsRaw_congr_bound M.step x (M.space x.length) (M.step_len x)
            (fun q hq => ?_) (2 ^ (p.eval n + 1)) (M.initMem x) (M.initMem_len x)
          have hq_le : q.length ≤ p.eval n := hq.trans hS_le_p
          change (diagPQPDO bInf).oracle r q = (diagPQPDO st.b).oracle r q
          by_cases h1 : 1 ≤ q.length
          · by_cases hrep : q = List.replicate q.length true
            · dsimp only [diagPQPDO]
              rw [dite_eq_left h1, ite_eq_left hrep, dite_eq_left h1, ite_eq_left hrep]
              by_cases hmn : q.length = n
              · rw [hmn, hb_n, st.falseAbove n le_rfl]
              · rw [hstep_agree q.length hq_le hmn]
            · dsimp only [diagPQPDO]
              rw [dite_eq_left h1, ite_eq_right hrep, dite_eq_left h1, ite_eq_right hrep]
          · dsimp only [diagPQPDO]
            rw [dite_eq_right h1, dite_eq_right h1]
        rw [hcongr]
      rw [hD_eq] at hno_x
      linarith only [hno_x, hbr]
    · push Not at hbr
      have hb_n : bInf n = true := by
        have h1 := hagree (k + 1) n (by
          change n < (pqpVsPspaceNextStage st (enum k).1.1 (enum k).2.1.1 (enum k).2.2).cutoff
          rw [hk]; dsimp only [pqpVsPspaceNextStage]; omega)
        have hnxt : (stages (k + 1)).b n = true := by
          change (pqpVsPspaceNextStage st (enum k).1.1 (enum k).2.1.1 (enum k).2.2).b n = true
          rw [hk]
          dsimp only [pqpVsPspaceNextStage]
          rw [ite_eq_right (not_lt.mpr hbr)]
          exact Function.update_self _ _ _
        exact h1.trans hnxt
      have hx_mem : x ∈ (PromiseProblem.ofSet (diagPQPLang bInf)).yes := by
        simp [diagPQPLang, x, hn1, hb_n]
      have hyes_x := hyes x hx_mem
      rw [hM_avg_eq] at hyes_x
      let fTrue : (∀ m, Fin (D.indexBits m) → Bool) → ℝ :=
        fun r => if M.run (D.oracle r) x = some true then 1 else 0
      let fFalse : (∀ m, Fin (Dfalse.indexBits m) → Bool) → ℝ :=
        fun r =>
          if runStepsRaw M.step (Dfalse.oracle r) x (2 ^ (p.eval n + 1)) (M.initMem x) = some true
          then 1 else 0
      have hsplit_true := expectUpTo_split_coord D Mbound n (le_max_left _ _) fTrue
      have hsplit_false := expectUpTo_split_coord Dfalse Mbound n (le_max_left _ _) fFalse
      have hcardD : (Fintype.card (Fin (D.indexBits n) → Bool) : ℝ) = 128 := by
        simp [D, diagPQPDO, Fintype.card_bool, Fintype.card_fin]
      have hcardDf : (Fintype.card (Fin (Dfalse.indexBits n) → Bool) : ℝ) = 128 := by
        simp [Dfalse, diagPQPDO, Fintype.card_bool, Fintype.card_fin]
      have hdiff_u (u : Fin 7 → Bool) (hu : (idx7 u).1 ≠ 64) :
          D.expectUpTo Mbound (fun r => fTrue (Function.update r n u)) =
            Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u)) := by
        refine expectUpTo_diagPQPDO_congr Mbound fun r => ?_
        dsimp only [fTrue, fFalse]
        have hraw := oracleSpaceMachine_run_eq_raw_of_isSome M
          (D.oracle (Function.update r n u)) x hS_le_p
          (hhalt x (Or.inl hx_mem) (Function.update r n u))
        rw [hraw]
        have hcongr : runStepsRaw M.step
            (D.oracle (Function.update r n u)) x (2 ^ (p.eval n + 1)) (M.initMem x) =
            runStepsRaw M.step
              (Dfalse.oracle (Function.update r n u)) x (2 ^ (p.eval n + 1)) (M.initMem x) := by
          refine runStepsRaw_congr_bound M.step x (M.space x.length) (M.step_len x)
            (fun q hq => ?_) (2 ^ (p.eval n + 1)) (M.initMem x) (M.initMem_len x)
          have hq_le : q.length ≤ p.eval n := hq.trans hS_le_p
          change (diagPQPDO bInf).oracle (Function.update r n u) q =
            (diagPQPDO st.b).oracle (Function.update r n u) q
          by_cases h1 : 1 ≤ q.length
          · by_cases hrep : q = List.replicate q.length true
            · dsimp only [diagPQPDO]
              rw [dite_eq_left h1, ite_eq_left hrep, dite_eq_left h1, ite_eq_left hrep]
              by_cases hmn : q.length = n
              · rw [hmn, hb_n, st.falseAbove n le_rfl]
                simp -zeta only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
                by_cases h64 : (idx7 u).1 < 64
                · simp [h64, Nat.lt_succ_of_lt h64]
                · have h65 : ¬((idx7 u).1 < 65) := by omega
                  simp [h64, h65]
              · simp -zeta only [Function.update_of_ne hmn, hstep_agree q.length hq_le hmn]
            · dsimp only [diagPQPDO]
              rw [dite_eq_left h1, ite_eq_right hrep, dite_eq_left h1, ite_eq_right hrep]
          · dsimp only [diagPQPDO]
            rw [dite_eq_right h1, dite_eq_right h1]
        rw [hcongr]
      have hterm_le (u : Fin 7 → Bool) :
          D.expectUpTo Mbound (fun r => fTrue (Function.update r n u)) ≤
            Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u)) +
              if (idx7 u).1 = 64 then 1 else 0 := by
        by_cases hu : (idx7 u).1 = 64
        · rw [ite_eq_left hu]
          have hle1 : D.expectUpTo Mbound (fun r => fTrue (Function.update r n u)) ≤ 1 :=
            D.expectUpTo_le_one Mbound fun r => by dsimp only [fTrue]; split_ifs <;> norm_num
          have hge0 :
              0 ≤ Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u)) :=
            Dfalse.expectUpTo_nonneg Mbound fun r => by dsimp only [fFalse]; split_ifs <;> norm_num
          linarith only [hle1, hge0]
        · rw [ite_eq_right hu, add_zero, hdiff_u u hu]
      have hsum_le :
          (∑ u : Fin 7 → Bool, D.expectUpTo Mbound (fun r => fTrue (Function.update r n u))) ≤
            (∑ u : Fin 7 → Bool,
              Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u))) + 1 := by
        have h1 : (∑ u : Fin 7 → Bool, if (idx7 u).1 = 64 then (1 : ℝ) else 0) = 1 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_idx7_eq_64]
          norm_num
        calc (∑ u : Fin 7 → Bool, D.expectUpTo Mbound (fun r => fTrue (Function.update r n u)))
            ≤ ∑ u : Fin 7 → Bool,
                (Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u)) +
                  if (idx7 u).1 = 64 then 1 else 0) :=
              Finset.sum_le_sum fun u _ => hterm_le u
          _ = (∑ u : Fin 7 → Bool,
                Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u))) + 1 := by
              rw [Finset.sum_add_distrib, h1]
      have havg_bound : D.expectUpTo Mbound fTrue ≤ avgFalse + 1 / 128 := by
        rw [hsplit_true, hcardD]
        have h2 : avgFalse =
            (∑ u : Fin 7 → Bool,
              Dfalse.expectUpTo Mbound (fun r => fFalse (Function.update r n u))) / 128 := by
          change Dfalse.expectUpTo Mbound fFalse = _
          rw [hsplit_false, hcardDf]
          rfl
        rw [h2]
        change (∑ u : Fin 7 → Bool,
            D.expectUpTo Mbound (fun r => fTrue (Function.update r n u))) / 128 ≤ _
        linarith only [hsum_le]
      change (2 : ℝ) / 3 ≤ D.expectUpTo Mbound fTrue at hyes_x
      linarith only [hyes_x, havg_bound, hbr]
  refine ⟨D, hnot_sub, fun hsub => hnot_sub fun A hA => hsub hA,
    fun hsub => hnot_sub fun A hA => ?_⟩
  exact
    PromisePSPACEPerDrawWithDistOracle_subset_PromisePSPACESingleDrawAvgWithDistOracle
      D (hsub hA)

end AveragedPQPNotSubsetSingleDrawPSPACE

end Papers.arxiv_2504_19470
