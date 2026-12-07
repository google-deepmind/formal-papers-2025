module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Tian, Y. Zheng, Xiaoting Wang, Ching-Yi
   Lai, "Enhancing Fault-Tolerant Surface Code Decoding with Iterative Lattice Reweighting",
   arXiv:2509.06756 (v2), https://arxiv.org/abs/2509.06756. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06756.SurfaceCode

/-!
# Planar Surface Code Distance: $X$-Stabilizer Column Sweeping

Proves that any $n$-qubit Pauli operator $E$ of weight $\mathrm{wt}(E) < L$ with trivial
$Z$-syndrome has pure-$X$ component $E_X$ belonging to the $X$-stabilizer subgroup of the
$[[L^2 + (L - 1)^2, 1, L]]$ planar surface code, via column-by-column gauge fixing from a
weight-free horizontal column.

## Main declarations

- `Papers.arxiv_2509_06756.xComponent_mem_xStabilizer_of_weight_lt`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`, Section IV.A.2):
  minimum distance $d = L$ of the $[[L^2 + (L - 1)^2, 1, L]]$ planar surface code ($X$-part).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

open QuantumInformation

section XSweep

private lemma xor_eq_false_of_add_zmod2_x {a b : Bool} (h : boolToZMod2 a + boolToZMod2 b = 0) :
    a = b := by
  cases a <;> cases b <;> simp_all [boolToZMod2_def]

private lemma exists_zero_hCol_of_weight_lt {L : ℕ} (x : Fin (surfaceDataCount L) → Bool)
    (hx : hammingWeightBool x < L) :
    ∃ c₀ : Fin L, ∀ r : Fin L, x (hQubit L r c₀) = false := by
  classical
  by_contra hall
  push Not at hall
  have hcol_card :
      L ≤ (Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦ x q = true).card := by
    have hsub :
        (Finset.univ.image fun c : Fin L ↦ hQubit L (Classical.choose (hall c)) c) ⊆
          Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦ x q = true := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Bool.eq_true_of_not_eq_false (Classical.choose_spec (hall c))
    calc
      L = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
      _ = (Finset.univ.image fun c : Fin L ↦ hQubit L (Classical.choose (hall c)) c).card := by
        refine (Finset.card_image_of_injective _ fun c₁ c₂ h ↦ ?_).symm
        have h' := (surfaceQubitEquiv L).injective h
        exact (Prod.mk.inj (Sum.inl.inj h')).2
      _ ≤ (Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦ x q = true).card :=
        Finset.card_le_card hsub
  rw [hammingWeightBool_eq_card] at hx
  omega

private structure PureXState (L : ℕ) where
  op : pauliQubitGroup (surfaceDataCount L)
  mem : op ∈ (surfaceCSSCode L).xStabilizerSubgroup
  phase0 : pauliPhaseCoord op = 0
  z0 : pauliZVec op = fun _ ↦ false

private noncomputable def PureXState.one (L : ℕ) : PureXState L where
  op := 1
  mem := (surfaceCSSCode L).xStabilizerSubgroup.one_mem
  phase0 := pauliPhaseCoord_one
  z0 := pauliZVec_one

private noncomputable def PureXState.mulXGen {L : ℕ} (st : PureXState L)
    (rx : Fin (L - 1)) (cx : Fin L) : PureXState L where
  op := st.op * (surfaceCSSCode L).xGenerator (finProdFinEquiv (rx, cx))
  mem := (surfaceCSSCode L).xStabilizerSubgroup.mul_mem st.mem
    (Subgroup.subset_closure ⟨finProdFinEquiv (rx, cx), rfl⟩)
  phase0 := by
    conv_lhs =>
      rw [← mkPauli_coords st.op,
        ← mkPauli_coords ((surfaceCSSCode L).xGenerator (finProdFinEquiv (rx, cx))),
        mkPauli_mul]
    rw [surfaceCSSCode_xGenerator, st.phase0, st.z0]
    simp only [pauliPhaseCoord_mkPauli, pauliZVec_mkPauli, pauliXVec_mkPauli, zero_add]
    have hzero : ∀ x : Fin (surfaceDataCount L),
        pauliMulPhase (pauliXVec st.op x) false (surfaceXCheck L (rx, cx) x) false = 0 := by
      intro x
      cases pauliXVec st.op x <;> cases surfaceXCheck L (rx, cx) x <;> decide
    simp [hzero]
  z0 := by
    rw [surfaceCSSCode_xGenerator]
    simp [st.z0]

private lemma PureXState.mulXGen_xVec {L : ℕ} (st : PureXState L)
    (rx : Fin (L - 1)) (cx : Fin L) (q : Fin (surfaceDataCount L)) :
    pauliXVec (st.mulXGen rx cx).op q =
      xor (pauliXVec st.op q) (surfaceXCheck L (rx, cx) q) := by
  dsimp only [PureXState.mulXGen]
  rw [surfaceCSSCode_xGenerator]
  simp

private lemma sweepXRightCol {L : ℕ} (E : pauliQubitGroup (surfaceDataCount L))
    (hSyn : (surfaceCSSCode L).zSyndrome E = 0)
    (c : ℕ) (hc : c + 1 < L) (st₀ : PureXState L)
    (hcol_c : ∀ r : Fin L, xor (pauliXVec E (hQubit L r ⟨c, by omega⟩))
      (pauliXVec st₀.op (hQubit L r ⟨c, by omega⟩)) = false) :
    ∃ st₁ : PureXState L,
      (∀ j : Fin L, j.val ≤ c → ∀ r : Fin L,
        pauliXVec st₁.op (hQubit L r j) = pauliXVec st₀.op (hQubit L r j)) ∧
      (∀ j : Fin (L - 1), j.val < c → ∀ r : Fin (L - 1),
        pauliXVec st₁.op (vQubit L r j) = pauliXVec st₀.op (vQubit L r j)) ∧
      (∀ r : Fin L, xor (pauliXVec E (hQubit L r ⟨c + 1, hc⟩))
        (pauliXVec st₁.op (hQubit L r ⟨c + 1, hc⟩)) = false) ∧
      (∀ r : Fin (L - 1), xor (pauliXVec E (vQubit L r ⟨c, by omega⟩))
        (pauliXVec st₁.op (vQubit L r ⟨c, by omega⟩)) = false) := by
  let cx1 : Fin L := ⟨c + 1, hc⟩
  let cz : Fin (L - 1) := ⟨c, by omega⟩
  have hrow_ind : ∀ (k : ℕ) (hk : k ≤ L - 1),
      ∃ st : PureXState L,
        (∀ j : Fin L, j.val ≤ c → ∀ r : Fin L,
          pauliXVec st.op (hQubit L r j) = pauliXVec st₀.op (hQubit L r j)) ∧
        (∀ j : Fin (L - 1), j.val < c → ∀ r : Fin (L - 1),
          pauliXVec st.op (vQubit L r j) = pauliXVec st₀.op (vQubit L r j)) ∧
        (∀ r : Fin L, r.val < k →
          xor (pauliXVec E (hQubit L r cx1)) (pauliXVec st.op (hQubit L r cx1)) = false) ∧
        (∀ r : Fin (L - 1), r.val < k →
          xor (pauliXVec E (vQubit L r cz)) (pauliXVec st.op (vQubit L r cz)) = false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨st₀, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ hr ↦ by omega, fun _ hr ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨st, hH_le, hV_lt, hH_rows, hV_rows⟩ := ih (by omega)
      let rk : Fin (L - 1) := ⟨k, by omega⟩
      let rkL : Fin L := ⟨k, by omega⟩
      let needFlip : Bool :=
        xor (pauliXVec E (hQubit L rkL cx1)) (pauliXVec st.op (hQubit L rkL cx1))
      let st' : PureXState L := if needFlip then st.mulXGen rk cx1 else st
      have hsyn_rk := congrFun hSyn (finProdFinEquiv (rkL, cz))
      have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
        ((surfaceCSSCode L).xStabilizerSubgroup_le st.mem)).1
      have hsyn_st := congrFun hst_syn (finProdFinEquiv (rkL, cz))
      change _ = (0 : ZMod 2) at hsyn_rk hsyn_st
      rw [surfaceCSSCode_zSyndrome_apply, zCheck_binaryDot_expand] at hsyn_rk hsyn_st
      have htot_rk :
          boolToZMod2 (xor (pauliXVec E (hQubit L rkL ⟨c, by omega⟩))
            (pauliXVec st.op (hQubit L rkL ⟨c, by omega⟩))) +
          boolToZMod2 (xor (pauliXVec E (hQubit L rkL cx1))
            (pauliXVec st.op (hQubit L rkL cx1))) +
          (if h0 : 0 < k then
            boolToZMod2 (xor (pauliXVec E (vQubit L ⟨k - 1, by omega⟩ cz))
              (pauliXVec st.op (vQubit L ⟨k - 1, by omega⟩ cz))) else 0) +
          boolToZMod2 (xor (pauliXVec E (vQubit L rk cz))
            (pauliXVec st.op (vQubit L rk cz))) = 0 := by
        have hsum := congrArg₂ (· + ·) hsyn_rk hsyn_st
        simp only [rkL, rk, cz, cx1, boolToZMod2_xor, add_zero] at hsum ⊢
        by_cases h0 : 0 < k <;> simp only [h0, dite_true, dite_false,
          show k + 1 < L by omega] at hsum ⊢
        · linear_combination hsum
        · linear_combination hsum
      have hc_zero : xor (pauliXVec E (hQubit L rkL ⟨c, by omega⟩))
          (pauliXVec st.op (hQubit L rkL ⟨c, by omega⟩)) = false := by
        rw [hH_le ⟨c, by omega⟩ (le_refl c) rkL]
        exact hcol_c rkL
      have hv_prev_zero : (if h0 : 0 < k then
          boolToZMod2 (xor (pauliXVec E (vQubit L ⟨k - 1, by omega⟩ cz))
            (pauliXVec st.op (vQubit L ⟨k - 1, by omega⟩ cz))) else 0) = 0 := by
        split_ifs with h0
        · rw [hV_rows ⟨k - 1, by omega⟩ (by dsimp; omega)]
          rfl
        · rfl
      rw [hc_zero, hv_prev_zero, boolToZMod2_false, zero_add, add_zero] at htot_rk
      have hv_eq_h :
          xor (pauliXVec E (vQubit L rk cz)) (pauliXVec st.op (vQubit L rk cz)) = needFlip :=
        (xor_eq_false_of_add_zmod2_x htot_rk).symm
      refine ⟨st', ?_, ?_, ?_, ?_⟩
      · intro j hj r
        dsimp only [st']
        split_ifs
        · rw [PureXState.mulXGen_xVec, surfaceXCheck_hQubit]
          have hne : j ≠ cx1 := fun h ↦ by
            have := congrArg Fin.val h; simp [cx1] at this; omega
          simp [hne, hH_le j hj r]
        · exact hH_le j hj r
      · intro j hj r
        dsimp only [st']
        split_ifs
        · rw [PureXState.mulXGen_xVec, surfaceXCheck_vQubit]
          have hne1 : j.val + 1 ≠ cx1.val := by simp [cx1]; omega
          have hne2 : j.val ≠ cx1.val := by simp [cx1]; omega
          simp [hne1, hne2, hV_lt j hj r]
        · exact hV_lt j hj r
      · intro r hr
        by_cases hrk : r.val = k
        · have hr_eq : r = rkL := Fin.ext hrk
          subst hr_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_hQubit]
            simp only [rkL, rk]
            cases hx1 : pauliXVec E (hQubit L ⟨k, by omega⟩ cx1) <;>
              cases hx2 : pauliXVec st.op (hQubit L ⟨k, by omega⟩ cx1) <;>
              simp_all [needFlip, rkL]
          · simp only [Bool.not_eq_true] at hfl
            exact hfl
        · have hr_lt : r.val < k := by omega
          rw [← hH_rows r hr_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_hQubit]
            have hne1 : r.val ≠ rk.val := by simp [rk]; omega
            have hne2 : r.val ≠ rk.val + 1 := by simp [rk]; omega
            simp [hne1, hne2]
          · rfl
      · intro r hr
        by_cases hrk : r.val = k
        · have hr_eq : r = rk := Fin.ext hrk
          subst hr_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_vQubit]
            have hcz_val : cz.val + 1 = cx1.val := by simp [cz, cx1]
            simp only [hcz_val, true_or, and_self, decide_true]
            cases hv1 : pauliXVec E (vQubit L rk cz) <;>
              cases hv2 : pauliXVec st.op (vQubit L rk cz) <;>
              simp_all [needFlip]
          · simp only [Bool.not_eq_true] at hfl
            rw [hv_eq_h, hfl]
        · have hr_lt : r.val < k := by omega
          rw [← hV_rows r hr_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_vQubit]
            have hne : r ≠ rk := fun h ↦ hrk (congrArg Fin.val h)
            simp [hne]
          · rfl
  obtain ⟨st₁, hH_le, hV_lt, hH_rows, hV_rows⟩ := hrow_ind (L - 1) (le_refl _)
  refine ⟨st₁, hH_le, hV_lt, ?_, fun r ↦ hV_rows r r.isLt⟩
  intro r
  by_cases hrlast : r.val < L - 1
  · exact hH_rows r hrlast
  · have hlt := r.isLt
    have hr_eq : r = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hr_eq]
    have hsyn_last := congrFun hSyn (finProdFinEquiv (⟨L - 1, by omega⟩, cz))
    have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
      ((surfaceCSSCode L).xStabilizerSubgroup_le st₁.mem)).1
    have hsyn_st := congrFun hst_syn (finProdFinEquiv (⟨L - 1, by omega⟩, cz))
    change _ = (0 : ZMod 2) at hsyn_last hsyn_st
    rw [surfaceCSSCode_zSyndrome_apply, zCheck_binaryDot_expand] at hsyn_last hsyn_st
    have htot_last :
        boolToZMod2 (xor (pauliXVec E (hQubit L ⟨L - 1, by omega⟩ ⟨c, by omega⟩))
          (pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ ⟨c, by omega⟩))) +
        boolToZMod2 (xor (pauliXVec E (hQubit L ⟨L - 1, by omega⟩ cx1))
          (pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ cx1))) +
        (if h0 : 0 < L - 1 then
          boolToZMod2 (xor (pauliXVec E (vQubit L ⟨L - 1 - 1, by omega⟩ cz))
            (pauliXVec st₁.op (vQubit L ⟨L - 1 - 1, by omega⟩ cz))) else 0) = 0 := by
      have hsum := congrArg₂ (· + ·) hsyn_last hsyn_st
      have hnotlt : ¬((L - 1) + 1 < L) := by omega
      simp only [cz, cx1, hnotlt, dite_false, boolToZMod2_xor, add_zero] at hsum ⊢
      by_cases h0 : 0 < L - 1 <;> simp only [h0, dite_true, dite_false] at hsum ⊢
      · linear_combination hsum
      · linear_combination hsum
    have hc_zero : xor (pauliXVec E (hQubit L ⟨L - 1, by omega⟩ ⟨c, by omega⟩))
        (pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ ⟨c, by omega⟩)) = false := by
      rw [hH_le ⟨c, by omega⟩ (le_refl c) ⟨L - 1, by omega⟩]
      exact hcol_c ⟨L - 1, by omega⟩
    have hv_zero : (if h0 : 0 < L - 1 then
        boolToZMod2 (xor (pauliXVec E (vQubit L ⟨L - 1 - 1, by omega⟩ cz))
          (pauliXVec st₁.op (vQubit L ⟨L - 1 - 1, by omega⟩ cz))) else 0) = 0 := by
      split_ifs with h0
      · rw [hV_rows ⟨L - 1 - 1, by omega⟩ (by dsimp; omega)]
        rfl
      · rfl
    rw [hc_zero, hv_zero, boolToZMod2_false, zero_add, add_zero] at htot_last
    cases hx1 : pauliXVec E (hQubit L ⟨L - 1, by omega⟩ cx1) <;>
      cases hx2 : pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ cx1) <;>
      simp_all [boolToZMod2_def]

private lemma sweepXLeftCol {L : ℕ} (E : pauliQubitGroup (surfaceDataCount L))
    (hSyn : (surfaceCSSCode L).zSyndrome E = 0)
    (c : ℕ) (hc : c + 1 < L) (st₀ : PureXState L)
    (hcol_c1 : ∀ r : Fin L, xor (pauliXVec E (hQubit L r ⟨c + 1, hc⟩))
      (pauliXVec st₀.op (hQubit L r ⟨c + 1, hc⟩)) = false) :
    ∃ st₁ : PureXState L,
      (∀ j : Fin L, c + 1 ≤ j.val → ∀ r : Fin L,
        pauliXVec st₁.op (hQubit L r j) = pauliXVec st₀.op (hQubit L r j)) ∧
      (∀ j : Fin (L - 1), c < j.val → ∀ r : Fin (L - 1),
        pauliXVec st₁.op (vQubit L r j) = pauliXVec st₀.op (vQubit L r j)) ∧
      (∀ r : Fin L, xor (pauliXVec E (hQubit L r ⟨c, by omega⟩))
        (pauliXVec st₁.op (hQubit L r ⟨c, by omega⟩)) = false) ∧
      (∀ r : Fin (L - 1), xor (pauliXVec E (vQubit L r ⟨c, by omega⟩))
        (pauliXVec st₁.op (vQubit L r ⟨c, by omega⟩)) = false) := by
  let cx0 : Fin L := ⟨c, by omega⟩
  let cz : Fin (L - 1) := ⟨c, by omega⟩
  have hrow_ind : ∀ (k : ℕ) (hk : k ≤ L - 1),
      ∃ st : PureXState L,
        (∀ j : Fin L, c + 1 ≤ j.val → ∀ r : Fin L,
          pauliXVec st.op (hQubit L r j) = pauliXVec st₀.op (hQubit L r j)) ∧
        (∀ j : Fin (L - 1), c < j.val → ∀ r : Fin (L - 1),
          pauliXVec st.op (vQubit L r j) = pauliXVec st₀.op (vQubit L r j)) ∧
        (∀ r : Fin L, r.val < k →
          xor (pauliXVec E (hQubit L r cx0)) (pauliXVec st.op (hQubit L r cx0)) = false) ∧
        (∀ r : Fin (L - 1), r.val < k →
          xor (pauliXVec E (vQubit L r cz)) (pauliXVec st.op (vQubit L r cz)) = false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨st₀, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ hr ↦ by omega, fun _ hr ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨st, hH_ge, hV_gt, hH_rows, hV_rows⟩ := ih (by omega)
      let rk : Fin (L - 1) := ⟨k, by omega⟩
      let rkL : Fin L := ⟨k, by omega⟩
      let needFlip : Bool :=
        xor (pauliXVec E (hQubit L rkL cx0)) (pauliXVec st.op (hQubit L rkL cx0))
      let st' : PureXState L := if needFlip then st.mulXGen rk cx0 else st
      have hsyn_rk := congrFun hSyn (finProdFinEquiv (rkL, cz))
      have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
        ((surfaceCSSCode L).xStabilizerSubgroup_le st.mem)).1
      have hsyn_st := congrFun hst_syn (finProdFinEquiv (rkL, cz))
      change _ = (0 : ZMod 2) at hsyn_rk hsyn_st
      rw [surfaceCSSCode_zSyndrome_apply, zCheck_binaryDot_expand] at hsyn_rk hsyn_st
      have htot_rk :
          boolToZMod2 (xor (pauliXVec E (hQubit L rkL cx0))
            (pauliXVec st.op (hQubit L rkL cx0))) +
          boolToZMod2 (xor (pauliXVec E (hQubit L rkL ⟨c + 1, hc⟩))
            (pauliXVec st.op (hQubit L rkL ⟨c + 1, hc⟩))) +
          (if h0 : 0 < k then
            boolToZMod2 (xor (pauliXVec E (vQubit L ⟨k - 1, by omega⟩ cz))
              (pauliXVec st.op (vQubit L ⟨k - 1, by omega⟩ cz))) else 0) +
          boolToZMod2 (xor (pauliXVec E (vQubit L rk cz))
            (pauliXVec st.op (vQubit L rk cz))) = 0 := by
        have hsum := congrArg₂ (· + ·) hsyn_rk hsyn_st
        simp only [rkL, rk, cz, cx0, boolToZMod2_xor, add_zero] at hsum ⊢
        by_cases h0 : 0 < k <;> simp only [h0, dite_true, dite_false,
          show k + 1 < L by omega] at hsum ⊢
        · linear_combination hsum
        · linear_combination hsum
      have hc1_zero : xor (pauliXVec E (hQubit L rkL ⟨c + 1, hc⟩))
          (pauliXVec st.op (hQubit L rkL ⟨c + 1, hc⟩)) = false := by
        rw [hH_ge ⟨c + 1, hc⟩ (by simp) rkL]
        exact hcol_c1 rkL
      have hv_prev_zero : (if h0 : 0 < k then
          boolToZMod2 (xor (pauliXVec E (vQubit L ⟨k - 1, by omega⟩ cz))
            (pauliXVec st.op (vQubit L ⟨k - 1, by omega⟩ cz))) else 0) = 0 := by
        split_ifs with h0
        · rw [hV_rows ⟨k - 1, by omega⟩ (by dsimp; omega)]
          rfl
        · rfl
      rw [hc1_zero, hv_prev_zero, boolToZMod2_false, add_zero, add_zero] at htot_rk
      have hv_eq_h :
          xor (pauliXVec E (vQubit L rk cz)) (pauliXVec st.op (vQubit L rk cz)) = needFlip :=
        (xor_eq_false_of_add_zmod2_x htot_rk).symm
      refine ⟨st', ?_, ?_, ?_, ?_⟩
      · intro j hj r
        dsimp only [st']
        split_ifs
        · rw [PureXState.mulXGen_xVec, surfaceXCheck_hQubit]
          have hne : j ≠ cx0 := fun h ↦ by
            have := congrArg Fin.val h; simp [cx0] at this; omega
          simp [hne, hH_ge j hj r]
        · exact hH_ge j hj r
      · intro j hj r
        dsimp only [st']
        split_ifs
        · rw [PureXState.mulXGen_xVec, surfaceXCheck_vQubit]
          have hne1 : j.val + 1 ≠ cx0.val := by simp [cx0]; omega
          have hne2 : j.val ≠ cx0.val := by simp [cx0]; omega
          simp [hne1, hne2, hV_gt j hj r]
        · exact hV_gt j hj r
      · intro r hr
        by_cases hrk : r.val = k
        · have hr_eq : r = rkL := Fin.ext hrk
          subst hr_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_hQubit]
            simp only [rkL, rk]
            cases hx1 : pauliXVec E (hQubit L ⟨k, by omega⟩ cx0) <;>
              cases hx2 : pauliXVec st.op (hQubit L ⟨k, by omega⟩ cx0) <;>
              simp_all [needFlip, rkL]
          · simp only [Bool.not_eq_true] at hfl
            exact hfl
        · have hr_lt : r.val < k := by omega
          rw [← hH_rows r hr_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_hQubit]
            have hne1 : r.val ≠ rk.val := by simp [rk]; omega
            have hne2 : r.val ≠ rk.val + 1 := by simp [rk]; omega
            simp [hne1, hne2]
          · rfl
      · intro r hr
        by_cases hrk : r.val = k
        · have hr_eq : r = rk := Fin.ext hrk
          subst hr_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_vQubit]
            simp only [cz, cx0, or_true, and_self, decide_true]
            cases hv1 : pauliXVec E (vQubit L rk cz) <;>
              cases hv2 : pauliXVec st.op (vQubit L rk cz) <;>
              simp_all [needFlip]
          · simp only [Bool.not_eq_true] at hfl
            rw [hv_eq_h, hfl]
        · have hr_lt : r.val < k := by omega
          rw [← hV_rows r hr_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureXState.mulXGen_xVec, surfaceXCheck_vQubit]
            have hne : r ≠ rk := fun h ↦ hrk (congrArg Fin.val h)
            simp [hne]
          · rfl
  obtain ⟨st₁, hH_ge, hV_gt, hH_rows, hV_rows⟩ := hrow_ind (L - 1) (le_refl _)
  refine ⟨st₁, hH_ge, hV_gt, ?_, fun r ↦ hV_rows r r.isLt⟩
  intro r
  by_cases hrlast : r.val < L - 1
  · exact hH_rows r hrlast
  · have hlt := r.isLt
    have hr_eq : r = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hr_eq]
    have hsyn_last := congrFun hSyn (finProdFinEquiv (⟨L - 1, by omega⟩, cz))
    have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
      ((surfaceCSSCode L).xStabilizerSubgroup_le st₁.mem)).1
    have hsyn_st := congrFun hst_syn (finProdFinEquiv (⟨L - 1, by omega⟩, cz))
    change _ = (0 : ZMod 2) at hsyn_last hsyn_st
    rw [surfaceCSSCode_zSyndrome_apply, zCheck_binaryDot_expand] at hsyn_last hsyn_st
    have htot_last :
        boolToZMod2 (xor (pauliXVec E (hQubit L ⟨L - 1, by omega⟩ cx0))
          (pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ cx0))) +
        boolToZMod2 (xor (pauliXVec E (hQubit L ⟨L - 1, by omega⟩ ⟨c + 1, hc⟩))
          (pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ ⟨c + 1, hc⟩))) +
        (if h0 : 0 < L - 1 then
          boolToZMod2 (xor (pauliXVec E (vQubit L ⟨L - 1 - 1, by omega⟩ cz))
            (pauliXVec st₁.op (vQubit L ⟨L - 1 - 1, by omega⟩ cz))) else 0) = 0 := by
      have hsum := congrArg₂ (· + ·) hsyn_last hsyn_st
      have hnotlt : ¬((L - 1) + 1 < L) := by omega
      simp only [cz, cx0, hnotlt, dite_false, boolToZMod2_xor, add_zero] at hsum ⊢
      by_cases h0 : 0 < L - 1 <;> simp only [h0, dite_true, dite_false] at hsum ⊢
      · linear_combination hsum
      · linear_combination hsum
    have hc1_zero : xor (pauliXVec E (hQubit L ⟨L - 1, by omega⟩ ⟨c + 1, hc⟩))
        (pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ ⟨c + 1, hc⟩)) = false := by
      rw [hH_ge ⟨c + 1, hc⟩ (by simp) ⟨L - 1, by omega⟩]
      exact hcol_c1 ⟨L - 1, by omega⟩
    have hv_zero : (if h0 : 0 < L - 1 then
        boolToZMod2 (xor (pauliXVec E (vQubit L ⟨L - 1 - 1, by omega⟩ cz))
          (pauliXVec st₁.op (vQubit L ⟨L - 1 - 1, by omega⟩ cz))) else 0) = 0 := by
      split_ifs with h0
      · rw [hV_rows ⟨L - 1 - 1, by omega⟩ (by dsimp; omega)]
        rfl
      · rfl
    rw [hc1_zero, hv_zero, boolToZMod2_false, add_zero, add_zero] at htot_last
    cases hx1 : pauliXVec E (hQubit L ⟨L - 1, by omega⟩ cx0) <;>
      cases hx2 : pauliXVec st₁.op (hQubit L ⟨L - 1, by omega⟩ cx0) <;>
      simp_all [boolToZMod2_def]

/-- Any $n$-qubit Pauli operator of weight $< L$ with trivial $Z$-syndrome has pure-$X$ component
in the $X$-stabilizer subgroup of `surfaceCSSCode L`. -/
theorem xComponent_mem_xStabilizer_of_weight_lt {L : ℕ}
    (E : pauliQubitGroup (surfaceDataCount L))
    (hSyn : (surfaceCSSCode L).zSyndrome E = 0)
    (hWt : pauliWeight E < L) :
    pauliXComponent E ∈ (surfaceCSSCode L).xStabilizerSubgroup := by
  have hxWt : hammingWeightBool (pauliXVec E) < L := by
    rw [← pauliWeight_pauliXComponent]
    exact lt_of_le_of_lt (pauliWeight_pauliXComponent_le E) hWt
  obtain ⟨c₀, hc₀⟩ := exists_zero_hCol_of_weight_lt (pauliXVec E) hxWt
  have hc₀_lt := c₀.isLt
  have hRight : ∀ (d : ℕ) (hd : c₀.val + d < L),
      ∃ st : PureXState L,
        (∀ j : Fin L, j.val ≤ c₀.val → ∀ r : Fin L,
          pauliXVec st.op (hQubit L r j) = false) ∧
        (∀ j : Fin (L - 1), j.val < c₀.val → ∀ r : Fin (L - 1),
          pauliXVec st.op (vQubit L r j) = false) ∧
        (∀ j : Fin L, c₀.val ≤ j.val → j.val ≤ c₀.val + d → ∀ r : Fin L,
          xor (pauliXVec E (hQubit L r j)) (pauliXVec st.op (hQubit L r j)) = false) ∧
        (∀ j : Fin (L - 1), c₀.val ≤ j.val → j.val < c₀.val + d → ∀ r : Fin (L - 1),
          xor (pauliXVec E (vQubit L r j)) (pauliXVec st.op (vQubit L r j)) = false) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨PureXState.one L, fun _ _ _ ↦ by simp [PureXState.one],
        fun _ _ _ ↦ by simp [PureXState.one], ?_, fun _ h1 h2 _ ↦ by omega⟩
      intro j h1 h2 r
      have hj : j = c₀ := Fin.ext (by omega)
      subst hj
      simp [PureXState.one, hc₀ r]
    | succ d ih =>
      intro hd
      obtain ⟨st, hH_le, hV_lt, hH_mid, hV_mid⟩ := ih (by omega)
      obtain ⟨st', hH_le', hV_lt', hH_new, hV_new⟩ :=
        sweepXRightCol E hSyn (c₀.val + d) hd st
          (fun r ↦ hH_mid ⟨c₀.val + d, by omega⟩ (by simp) (le_rfl) r)
      refine ⟨st', ?_, ?_, ?_, ?_⟩
      · intro j hj r
        rw [hH_le' j (by omega) r, hH_le j hj r]
      · intro j hj r
        rw [hV_lt' j (by omega) r, hV_lt j hj r]
      · intro j h1 h2 r
        by_cases hlast : j.val = c₀.val + d + 1
        · have hj : j = ⟨c₀.val + d + 1, hd⟩ := Fin.ext hlast
          rw [hj]
          exact hH_new r
        · rw [hH_le' j (by omega) r]
          exact hH_mid j h1 (by omega) r
      · intro j h1 h2 r
        by_cases hlast : j.val = c₀.val + d
        · have hj : j = ⟨c₀.val + d, by omega⟩ := Fin.ext hlast
          rw [hj]
          exact hV_new r
        · rw [hV_lt' j (by omega) r]
          exact hV_mid j h1 (by omega) r
  obtain ⟨stR, _, _, hR_Hge, hR_Vge⟩ := hRight (L - 1 - c₀.val) (by omega)
  have hLeft : ∀ (d : ℕ) (hd : d ≤ c₀.val),
      ∃ st : PureXState L,
        (∀ j : Fin L, c₀.val - d ≤ j.val → ∀ r : Fin L,
          xor (pauliXVec E (hQubit L r j)) (pauliXVec st.op (hQubit L r j)) = false) ∧
        (∀ j : Fin (L - 1), c₀.val - d ≤ j.val → ∀ r : Fin (L - 1),
          xor (pauliXVec E (vQubit L r j)) (pauliXVec st.op (vQubit L r j)) = false) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨stR, ?_, ?_⟩
      · intro j hj r
        simpa using hR_Hge j (by omega) (by omega) r
      · intro j hj r
        simpa using hR_Vge j (by omega) (by omega) r
    | succ d ih =>
      intro hd
      obtain ⟨st, hH_ge, hV_ge⟩ := ih (by omega)
      let c := c₀.val - (d + 1)
      obtain ⟨st', hH_keep, hV_keep, hH_new, hV_new⟩ :=
        sweepXLeftCol E hSyn c (by omega) st (fun r ↦ hH_ge ⟨c + 1, by omega⟩
          (by dsimp [c]; omega) r)
      refine ⟨st', ?_, ?_⟩
      · intro j hj r
        by_cases hfirst : j.val = c
        · have hj_eq : j = ⟨c, by omega⟩ := Fin.ext hfirst
          rw [hj_eq]
          exact hH_new r
        · rw [hH_keep j (by dsimp [c] at hj hfirst ⊢; omega) r]
          exact hH_ge j (by dsimp [c] at hj hfirst ⊢; omega) r
      · intro j hj r
        by_cases hfirst : j.val = c
        · have hj_eq : j = ⟨c, by omega⟩ := Fin.ext hfirst
          rw [hj_eq]
          exact hV_new r
        · rw [hV_keep j (by dsimp [c] at hj hfirst ⊢; omega) r]
          exact hV_ge j (by dsimp [c] at hj hfirst ⊢; omega) r
  obtain ⟨stFinal, hAllH, hAllV⟩ := hLeft c₀.val (le_refl _)
  have hvec_eq : pauliXVec stFinal.op = pauliXVec E := by
    funext q
    rcases hq : (surfaceQubitEquiv L).symm q with ⟨r, c⟩ | ⟨r, c⟩
    · have hq' : q = hQubit L r c := by
        rw [hQubit_def, ← hq, (surfaceQubitEquiv L).apply_symm_apply]
      subst hq'
      have h0 := hAllH c (by simp) r
      cases hx1 : pauliXVec E (hQubit L r c) <;>
        cases hx2 : pauliXVec stFinal.op (hQubit L r c) <;> simp_all
    · have hq' : q = vQubit L r c := by
        rw [vQubit_def, ← hq, (surfaceQubitEquiv L).apply_symm_apply]
      subst hq'
      have h0 := hAllV c (by simp) r
      cases hx1 : pauliXVec E (vQubit L r c) <;>
        cases hx2 : pauliXVec stFinal.op (vQubit L r c) <;> simp_all
  have hop_eq : pauliXComponent E = stFinal.op := by
    conv_rhs => rw [← mkPauli_coords stFinal.op]
    rw [pauliXComponent_def, stFinal.phase0, stFinal.z0, hvec_eq]
  rw [hop_eq]
  exact stFinal.mem

end XSweep

end Papers.arxiv_2509_06756
