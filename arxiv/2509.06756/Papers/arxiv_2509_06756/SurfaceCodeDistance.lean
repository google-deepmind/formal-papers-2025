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

public import Papers.arxiv_2509_06756.SurfaceCodeXSweep

/-!
# Planar Surface Code Distance $d = L$ and $[[13, 1, 3]]$ Specialization

Completes the minimum-distance proof of the $[[L^2 + (L - 1)^2, 1, L]]$ planar surface code by
proving via row-by-row gauge fixing that any Pauli operator $E$ with $\mathrm{wt}(E) < L$ and
trivial $X$-syndrome has pure-$Z$ component $E_Z$ in the $Z$-stabilizer subgroup, combining with
`xComponent_mem_xStabilizer_of_weight_lt` and the weight-$L$ logical $\overline{X}$ operator to
establish `isCodeDistance_surfaceCSSCode` for all $L \ge 1$ and
`isCodeDistance_surfaceCSSCode_three` for the $[[13, 1, 3]]$ code of Fig. 1.

## Main declarations

- `Papers.arxiv_2509_06756.zComponent_mem_zStabilizer_of_weight_lt`.
- `Papers.arxiv_2509_06756.isCodeDistance_surfaceCSSCode`.
- `Papers.arxiv_2509_06756.isCodeDistance_surfaceCSSCode_three`.

## Source correspondence

- `main_v1.4.tex` (`arXiv:2509.06756v2`, Section IV.A.2, Fig. 1):
  minimum distance $d = L$ of the $[[L^2 + (L - 1)^2, 1, L]]$ planar surface code and the
  $[[13, 1, 3]]$ instance.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06756

open QuantumInformation

section DistanceProof

private lemma xor_eq_false_of_add_zmod2_z {a b : Bool} (h : boolToZMod2 a + boolToZMod2 b = 0) :
    a = b := by
  cases a <;> cases b <;> simp_all [boolToZMod2_def]

private lemma exists_zero_hRow_of_weight_lt {L : ℕ} (z : Fin (surfaceDataCount L) → Bool)
    (hz : hammingWeightBool z < L) :
    ∃ r₀ : Fin L, ∀ c : Fin L, z (hQubit L r₀ c) = false := by
  classical
  by_contra hall
  push Not at hall
  have hrow_card :
      L ≤ (Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦ z q = true).card := by
    have hsub :
        (Finset.univ.image fun r : Fin L ↦ hQubit L r (Classical.choose (hall r))) ⊆
          Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦ z q = true := by
      intro q hq
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Bool.eq_true_of_not_eq_false (Classical.choose_spec (hall r))
    calc
      L = (Finset.univ : Finset (Fin L)).card := (Finset.card_fin L).symm
      _ = (Finset.univ.image fun r : Fin L ↦ hQubit L r (Classical.choose (hall r))).card := by
        refine (Finset.card_image_of_injective _ fun r₁ r₂ h ↦ ?_).symm
        have h' := (surfaceQubitEquiv L).injective h
        exact (Prod.mk.inj (Sum.inl.inj h')).1
      _ ≤ (Finset.univ.filter fun q : Fin (surfaceDataCount L) ↦ z q = true).card :=
        Finset.card_le_card hsub
  rw [hammingWeightBool_eq_card] at hz
  omega

private structure PureZState (L : ℕ) where
  op : pauliQubitGroup (surfaceDataCount L)
  mem : op ∈ (surfaceCSSCode L).zStabilizerSubgroup
  phase0 : pauliPhaseCoord op = 0
  x0 : pauliXVec op = fun _ ↦ false

private noncomputable def PureZState.one (L : ℕ) : PureZState L where
  op := 1
  mem := (surfaceCSSCode L).zStabilizerSubgroup.one_mem
  phase0 := pauliPhaseCoord_one
  x0 := pauliXVec_one

private noncomputable def PureZState.mulZGen {L : ℕ} (st : PureZState L)
    (rz : Fin L) (cz : Fin (L - 1)) : PureZState L where
  op := st.op * (surfaceCSSCode L).zGenerator (finProdFinEquiv (rz, cz))
  mem := (surfaceCSSCode L).zStabilizerSubgroup.mul_mem st.mem
    (Subgroup.subset_closure ⟨finProdFinEquiv (rz, cz), rfl⟩)
  phase0 := by
    conv_lhs =>
      rw [← mkPauli_coords st.op,
        ← mkPauli_coords ((surfaceCSSCode L).zGenerator (finProdFinEquiv (rz, cz))),
        mkPauli_mul]
    rw [surfaceCSSCode_zGenerator, st.phase0, st.x0]
    simp only [pauliPhaseCoord_mkPauli, pauliXVec_mkPauli, pauliZVec_mkPauli, zero_add]
    have hzero : ∀ x : Fin (surfaceDataCount L),
        pauliMulPhase false (pauliZVec st.op x) false (surfaceZCheck L (rz, cz) x) = 0 := by
      intro x
      cases pauliZVec st.op x <;> cases surfaceZCheck L (rz, cz) x <;> decide
    simp [hzero]
  x0 := by
    rw [surfaceCSSCode_zGenerator]
    simp [st.x0]

private lemma PureZState.mulZGen_zVec {L : ℕ} (st : PureZState L)
    (rz : Fin L) (cz : Fin (L - 1)) (q : Fin (surfaceDataCount L)) :
    pauliZVec (st.mulZGen rz cz).op q =
      xor (pauliZVec st.op q) (surfaceZCheck L (rz, cz) q) := by
  dsimp only [PureZState.mulZGen]
  rw [surfaceCSSCode_zGenerator]
  simp

private lemma sweepZDownRow {L : ℕ} (E : pauliQubitGroup (surfaceDataCount L))
    (hSyn : (surfaceCSSCode L).xSyndrome E = 0)
    (r : ℕ) (hr : r + 1 < L) (st₀ : PureZState L)
    (hrow_r : ∀ c : Fin L, xor (pauliZVec E (hQubit L ⟨r, by omega⟩ c))
      (pauliZVec st₀.op (hQubit L ⟨r, by omega⟩ c)) = false) :
    ∃ st₁ : PureZState L,
      (∀ i : Fin L, i.val ≤ r → ∀ c : Fin L,
        pauliZVec st₁.op (hQubit L i c) = pauliZVec st₀.op (hQubit L i c)) ∧
      (∀ i : Fin (L - 1), i.val < r → ∀ c : Fin (L - 1),
        pauliZVec st₁.op (vQubit L i c) = pauliZVec st₀.op (vQubit L i c)) ∧
      (∀ c : Fin L, xor (pauliZVec E (hQubit L ⟨r + 1, hr⟩ c))
        (pauliZVec st₁.op (hQubit L ⟨r + 1, hr⟩ c)) = false) ∧
      (∀ c : Fin (L - 1), xor (pauliZVec E (vQubit L ⟨r, by omega⟩ c))
        (pauliZVec st₁.op (vQubit L ⟨r, by omega⟩ c)) = false) := by
  let rz1 : Fin L := ⟨r + 1, hr⟩
  let rx : Fin (L - 1) := ⟨r, by omega⟩
  have hcol_ind : ∀ (k : ℕ) (hk : k ≤ L - 1),
      ∃ st : PureZState L,
        (∀ i : Fin L, i.val ≤ r → ∀ c : Fin L,
          pauliZVec st.op (hQubit L i c) = pauliZVec st₀.op (hQubit L i c)) ∧
        (∀ i : Fin (L - 1), i.val < r → ∀ c : Fin (L - 1),
          pauliZVec st.op (vQubit L i c) = pauliZVec st₀.op (vQubit L i c)) ∧
        (∀ c : Fin L, c.val < k →
          xor (pauliZVec E (hQubit L rz1 c)) (pauliZVec st.op (hQubit L rz1 c)) = false) ∧
        (∀ c : Fin (L - 1), c.val < k →
          xor (pauliZVec E (vQubit L rx c)) (pauliZVec st.op (vQubit L rx c)) = false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨st₀, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ hc ↦ by omega, fun _ hc ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨st, hH_le, hV_lt, hH_cols, hV_cols⟩ := ih (by omega)
      let ck : Fin (L - 1) := ⟨k, by omega⟩
      let ckL : Fin L := ⟨k, by omega⟩
      let needFlip : Bool :=
        xor (pauliZVec E (hQubit L rz1 ckL)) (pauliZVec st.op (hQubit L rz1 ckL))
      let st' : PureZState L := if needFlip then st.mulZGen rz1 ck else st
      have hsyn_ck := congrFun hSyn (finProdFinEquiv (rx, ckL))
      have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
        ((surfaceCSSCode L).zStabilizerSubgroup_le st.mem)).2
      have hsyn_st := congrFun hst_syn (finProdFinEquiv (rx, ckL))
      change _ = (0 : ZMod 2) at hsyn_ck hsyn_st
      rw [surfaceCSSCode_xSyndrome_apply, xCheck_binaryDot_expand] at hsyn_ck hsyn_st
      have htot_ck :
          boolToZMod2 (xor (pauliZVec E (hQubit L ⟨r, by omega⟩ ckL))
            (pauliZVec st.op (hQubit L ⟨r, by omega⟩ ckL))) +
          boolToZMod2 (xor (pauliZVec E (hQubit L rz1 ckL))
            (pauliZVec st.op (hQubit L rz1 ckL))) +
          (if h0 : 0 < k then
            boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨k - 1, by omega⟩))
              (pauliZVec st.op (vQubit L rx ⟨k - 1, by omega⟩))) else 0) +
          boolToZMod2 (xor (pauliZVec E (vQubit L rx ck))
            (pauliZVec st.op (vQubit L rx ck))) = 0 := by
        have hsum := congrArg₂ (· + ·) hsyn_ck hsyn_st
        simp only [ckL, ck, rx, rz1, boolToZMod2_xor, add_zero] at hsum ⊢
        by_cases h0 : 0 < k <;> simp only [h0, dite_true, dite_false,
          show k + 1 < L by omega] at hsum ⊢
        · linear_combination hsum
        · linear_combination hsum
      have hr_zero : xor (pauliZVec E (hQubit L ⟨r, by omega⟩ ckL))
          (pauliZVec st.op (hQubit L ⟨r, by omega⟩ ckL)) = false := by
        rw [hH_le ⟨r, by omega⟩ (le_refl r) ckL]
        exact hrow_r ckL
      have hv_prev_zero : (if h0 : 0 < k then
          boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨k - 1, by omega⟩))
            (pauliZVec st.op (vQubit L rx ⟨k - 1, by omega⟩))) else 0) = 0 := by
        split_ifs with h0
        · rw [hV_cols ⟨k - 1, by omega⟩ (by dsimp; omega)]
          rfl
        · rfl
      rw [hr_zero, hv_prev_zero, boolToZMod2_false, zero_add, add_zero] at htot_ck
      have hv_eq_h :
          xor (pauliZVec E (vQubit L rx ck)) (pauliZVec st.op (vQubit L rx ck)) = needFlip :=
        (xor_eq_false_of_add_zmod2_z htot_ck).symm
      refine ⟨st', ?_, ?_, ?_, ?_⟩
      · intro i hi c
        dsimp only [st']
        split_ifs
        · rw [PureZState.mulZGen_zVec, surfaceZCheck_hQubit]
          have hne : i ≠ rz1 := fun h ↦ by
            have := congrArg Fin.val h; simp [rz1] at this; omega
          simp [hne, hH_le i hi c]
        · exact hH_le i hi c
      · intro i hi c
        dsimp only [st']
        split_ifs
        · rw [PureZState.mulZGen_zVec, surfaceZCheck_vQubit]
          have hne1 : i.val + 1 ≠ rz1.val := by simp [rz1]; omega
          have hne2 : i.val ≠ rz1.val := by simp [rz1]; omega
          simp [hne1, hne2, hV_lt i hi c]
        · exact hV_lt i hi c
      · intro c hc
        by_cases hck : c.val = k
        · have hc_eq : c = ckL := Fin.ext hck
          subst hc_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_hQubit]
            simp only [ckL, ck]
            cases hz1 : pauliZVec E (hQubit L rz1 ⟨k, by omega⟩) <;>
              cases hz2 : pauliZVec st.op (hQubit L rz1 ⟨k, by omega⟩) <;>
              simp_all [needFlip, ckL]
          · simp only [Bool.not_eq_true] at hfl
            exact hfl
        · have hc_lt : c.val < k := by omega
          rw [← hH_cols c hc_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_hQubit]
            have hne1 : c.val ≠ ck.val := by simp [ck]; omega
            have hne2 : c.val ≠ ck.val + 1 := by simp [ck]; omega
            simp [hne1, hne2]
          · rfl
      · intro c hc
        by_cases hck : c.val = k
        · have hc_eq : c = ck := Fin.ext hck
          subst hc_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_vQubit]
            have hrx_val : rx.val + 1 = rz1.val := by simp [rx, rz1]
            simp only [hrx_val, true_or, and_self, decide_true]
            cases hv1 : pauliZVec E (vQubit L rx ck) <;>
              cases hv2 : pauliZVec st.op (vQubit L rx ck) <;>
              simp_all [needFlip]
          · simp only [Bool.not_eq_true] at hfl
            rw [hv_eq_h, hfl]
        · have hc_lt : c.val < k := by omega
          rw [← hV_cols c hc_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_vQubit]
            have hne : c ≠ ck := fun h ↦ hck (congrArg Fin.val h)
            simp [hne]
          · rfl
  obtain ⟨st₁, hH_le, hV_lt, hH_cols, hV_cols⟩ := hcol_ind (L - 1) (le_refl _)
  refine ⟨st₁, hH_le, hV_lt, ?_, fun c ↦ hV_cols c c.isLt⟩
  intro c
  by_cases hclast : c.val < L - 1
  · exact hH_cols c hclast
  · have hlt := c.isLt
    have hc_eq : c = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hc_eq]
    have hsyn_last := congrFun hSyn (finProdFinEquiv (rx, ⟨L - 1, by omega⟩))
    have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
      ((surfaceCSSCode L).zStabilizerSubgroup_le st₁.mem)).2
    have hsyn_st := congrFun hst_syn (finProdFinEquiv (rx, ⟨L - 1, by omega⟩))
    change _ = (0 : ZMod 2) at hsyn_last hsyn_st
    rw [surfaceCSSCode_xSyndrome_apply, xCheck_binaryDot_expand] at hsyn_last hsyn_st
    have htot_last :
        boolToZMod2 (xor (pauliZVec E (hQubit L ⟨r, by omega⟩ ⟨L - 1, by omega⟩))
          (pauliZVec st₁.op (hQubit L ⟨r, by omega⟩ ⟨L - 1, by omega⟩))) +
        boolToZMod2 (xor (pauliZVec E (hQubit L rz1 ⟨L - 1, by omega⟩))
          (pauliZVec st₁.op (hQubit L rz1 ⟨L - 1, by omega⟩))) +
        (if h0 : 0 < L - 1 then
          boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨L - 1 - 1, by omega⟩))
            (pauliZVec st₁.op (vQubit L rx ⟨L - 1 - 1, by omega⟩))) else 0) = 0 := by
      have hsum := congrArg₂ (· + ·) hsyn_last hsyn_st
      have hnotlt : ¬((L - 1) + 1 < L) := by omega
      simp only [rx, rz1, hnotlt, dite_false, boolToZMod2_xor, add_zero] at hsum ⊢
      by_cases h0 : 0 < L - 1 <;> simp only [h0, dite_true, dite_false] at hsum ⊢
      · linear_combination hsum
      · linear_combination hsum
    have hr_zero : xor (pauliZVec E (hQubit L ⟨r, by omega⟩ ⟨L - 1, by omega⟩))
        (pauliZVec st₁.op (hQubit L ⟨r, by omega⟩ ⟨L - 1, by omega⟩)) = false := by
      rw [hH_le ⟨r, by omega⟩ (le_refl r) ⟨L - 1, by omega⟩]
      exact hrow_r ⟨L - 1, by omega⟩
    have hv_zero : (if h0 : 0 < L - 1 then
        boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨L - 1 - 1, by omega⟩))
          (pauliZVec st₁.op (vQubit L rx ⟨L - 1 - 1, by omega⟩))) else 0) = 0 := by
      split_ifs with h0
      · rw [hV_cols ⟨L - 1 - 1, by omega⟩ (by dsimp; omega)]
        rfl
      · rfl
    rw [hr_zero, hv_zero, boolToZMod2_false, zero_add, add_zero] at htot_last
    cases hz1 : pauliZVec E (hQubit L rz1 ⟨L - 1, by omega⟩) <;>
      cases hz2 : pauliZVec st₁.op (hQubit L rz1 ⟨L - 1, by omega⟩) <;>
      simp_all [boolToZMod2_def]

private lemma sweepZUpRow {L : ℕ} (E : pauliQubitGroup (surfaceDataCount L))
    (hSyn : (surfaceCSSCode L).xSyndrome E = 0)
    (r : ℕ) (hr : r + 1 < L) (st₀ : PureZState L)
    (hrow_r1 : ∀ c : Fin L, xor (pauliZVec E (hQubit L ⟨r + 1, hr⟩ c))
      (pauliZVec st₀.op (hQubit L ⟨r + 1, hr⟩ c)) = false) :
    ∃ st₁ : PureZState L,
      (∀ i : Fin L, r + 1 ≤ i.val → ∀ c : Fin L,
        pauliZVec st₁.op (hQubit L i c) = pauliZVec st₀.op (hQubit L i c)) ∧
      (∀ i : Fin (L - 1), r < i.val → ∀ c : Fin (L - 1),
        pauliZVec st₁.op (vQubit L i c) = pauliZVec st₀.op (vQubit L i c)) ∧
      (∀ c : Fin L, xor (pauliZVec E (hQubit L ⟨r, by omega⟩ c))
        (pauliZVec st₁.op (hQubit L ⟨r, by omega⟩ c)) = false) ∧
      (∀ c : Fin (L - 1), xor (pauliZVec E (vQubit L ⟨r, by omega⟩ c))
        (pauliZVec st₁.op (vQubit L ⟨r, by omega⟩ c)) = false) := by
  let rz0 : Fin L := ⟨r, by omega⟩
  let rx : Fin (L - 1) := ⟨r, by omega⟩
  have hcol_ind : ∀ (k : ℕ) (hk : k ≤ L - 1),
      ∃ st : PureZState L,
        (∀ i : Fin L, r + 1 ≤ i.val → ∀ c : Fin L,
          pauliZVec st.op (hQubit L i c) = pauliZVec st₀.op (hQubit L i c)) ∧
        (∀ i : Fin (L - 1), r < i.val → ∀ c : Fin (L - 1),
          pauliZVec st.op (vQubit L i c) = pauliZVec st₀.op (vQubit L i c)) ∧
        (∀ c : Fin L, c.val < k →
          xor (pauliZVec E (hQubit L rz0 c)) (pauliZVec st.op (hQubit L rz0 c)) = false) ∧
        (∀ c : Fin (L - 1), c.val < k →
          xor (pauliZVec E (vQubit L rx c)) (pauliZVec st.op (vQubit L rx c)) = false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨st₀, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ hc ↦ by omega, fun _ hc ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨st, hH_ge, hV_gt, hH_cols, hV_cols⟩ := ih (by omega)
      let ck : Fin (L - 1) := ⟨k, by omega⟩
      let ckL : Fin L := ⟨k, by omega⟩
      let needFlip : Bool :=
        xor (pauliZVec E (hQubit L rz0 ckL)) (pauliZVec st.op (hQubit L rz0 ckL))
      let st' : PureZState L := if needFlip then st.mulZGen rz0 ck else st
      have hsyn_ck := congrFun hSyn (finProdFinEquiv (rx, ckL))
      have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
        ((surfaceCSSCode L).zStabilizerSubgroup_le st.mem)).2
      have hsyn_st := congrFun hst_syn (finProdFinEquiv (rx, ckL))
      change _ = (0 : ZMod 2) at hsyn_ck hsyn_st
      rw [surfaceCSSCode_xSyndrome_apply, xCheck_binaryDot_expand] at hsyn_ck hsyn_st
      have htot_ck :
          boolToZMod2 (xor (pauliZVec E (hQubit L rz0 ckL))
            (pauliZVec st.op (hQubit L rz0 ckL))) +
          boolToZMod2 (xor (pauliZVec E (hQubit L ⟨r + 1, hr⟩ ckL))
            (pauliZVec st.op (hQubit L ⟨r + 1, hr⟩ ckL))) +
          (if h0 : 0 < k then
            boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨k - 1, by omega⟩))
              (pauliZVec st.op (vQubit L rx ⟨k - 1, by omega⟩))) else 0) +
          boolToZMod2 (xor (pauliZVec E (vQubit L rx ck))
            (pauliZVec st.op (vQubit L rx ck))) = 0 := by
        have hsum := congrArg₂ (· + ·) hsyn_ck hsyn_st
        simp only [ckL, ck, rx, rz0, boolToZMod2_xor, add_zero] at hsum ⊢
        by_cases h0 : 0 < k <;> simp only [h0, dite_true, dite_false,
          show k + 1 < L by omega] at hsum ⊢
        · linear_combination hsum
        · linear_combination hsum
      have hr1_zero : xor (pauliZVec E (hQubit L ⟨r + 1, hr⟩ ckL))
          (pauliZVec st.op (hQubit L ⟨r + 1, hr⟩ ckL)) = false := by
        rw [hH_ge ⟨r + 1, hr⟩ (by simp) ckL]
        exact hrow_r1 ckL
      have hv_prev_zero : (if h0 : 0 < k then
          boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨k - 1, by omega⟩))
            (pauliZVec st.op (vQubit L rx ⟨k - 1, by omega⟩))) else 0) = 0 := by
        split_ifs with h0
        · rw [hV_cols ⟨k - 1, by omega⟩ (by dsimp; omega)]
          rfl
        · rfl
      rw [hr1_zero, hv_prev_zero, boolToZMod2_false, add_zero, add_zero] at htot_ck
      have hv_eq_h :
          xor (pauliZVec E (vQubit L rx ck)) (pauliZVec st.op (vQubit L rx ck)) = needFlip :=
        (xor_eq_false_of_add_zmod2_z htot_ck).symm
      refine ⟨st', ?_, ?_, ?_, ?_⟩
      · intro i hi c
        dsimp only [st']
        split_ifs
        · rw [PureZState.mulZGen_zVec, surfaceZCheck_hQubit]
          have hne : i ≠ rz0 := fun h ↦ by
            have := congrArg Fin.val h; simp [rz0] at this; omega
          simp [hne, hH_ge i hi c]
        · exact hH_ge i hi c
      · intro i hi c
        dsimp only [st']
        split_ifs
        · rw [PureZState.mulZGen_zVec, surfaceZCheck_vQubit]
          have hne1 : i.val + 1 ≠ rz0.val := by simp [rz0]; omega
          have hne2 : i.val ≠ rz0.val := by simp [rz0]; omega
          simp [hne1, hne2, hV_gt i hi c]
        · exact hV_gt i hi c
      · intro c hc
        by_cases hck : c.val = k
        · have hc_eq : c = ckL := Fin.ext hck
          subst hc_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_hQubit]
            simp only [ckL, ck]
            cases hz1 : pauliZVec E (hQubit L rz0 ⟨k, by omega⟩) <;>
              cases hz2 : pauliZVec st.op (hQubit L rz0 ⟨k, by omega⟩) <;>
              simp_all [needFlip, ckL]
          · simp only [Bool.not_eq_true] at hfl
            exact hfl
        · have hc_lt : c.val < k := by omega
          rw [← hH_cols c hc_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_hQubit]
            have hne1 : c.val ≠ ck.val := by simp [ck]; omega
            have hne2 : c.val ≠ ck.val + 1 := by simp [ck]; omega
            simp [hne1, hne2]
          · rfl
      · intro c hc
        by_cases hck : c.val = k
        · have hc_eq : c = ck := Fin.ext hck
          subst hc_eq
          dsimp only [st']
          split_ifs with hfl
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_vQubit]
            simp only [rx, rz0, or_true, and_self, decide_true]
            cases hv1 : pauliZVec E (vQubit L rx ck) <;>
              cases hv2 : pauliZVec st.op (vQubit L rx ck) <;>
              simp_all [needFlip]
          · simp only [Bool.not_eq_true] at hfl
            rw [hv_eq_h, hfl]
        · have hc_lt : c.val < k := by omega
          rw [← hV_cols c hc_lt]
          congr 1
          dsimp only [st']
          split_ifs
          · rw [PureZState.mulZGen_zVec, surfaceZCheck_vQubit]
            have hne : c ≠ ck := fun h ↦ hck (congrArg Fin.val h)
            simp [hne]
          · rfl
  obtain ⟨st₁, hH_ge, hV_gt, hH_cols, hV_cols⟩ := hcol_ind (L - 1) (le_refl _)
  refine ⟨st₁, hH_ge, hV_gt, ?_, fun c ↦ hV_cols c c.isLt⟩
  intro c
  by_cases hclast : c.val < L - 1
  · exact hH_cols c hclast
  · have hlt := c.isLt
    have hc_eq : c = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hc_eq]
    have hsyn_last := congrFun hSyn (finProdFinEquiv (rx, ⟨L - 1, by omega⟩))
    have hst_syn := ((surfaceCSSCode L).hasTrivialSyndrome_of_mem_stabilizerGroup
      ((surfaceCSSCode L).zStabilizerSubgroup_le st₁.mem)).2
    have hsyn_st := congrFun hst_syn (finProdFinEquiv (rx, ⟨L - 1, by omega⟩))
    change _ = (0 : ZMod 2) at hsyn_last hsyn_st
    rw [surfaceCSSCode_xSyndrome_apply, xCheck_binaryDot_expand] at hsyn_last hsyn_st
    have htot_last :
        boolToZMod2 (xor (pauliZVec E (hQubit L rz0 ⟨L - 1, by omega⟩))
          (pauliZVec st₁.op (hQubit L rz0 ⟨L - 1, by omega⟩))) +
        boolToZMod2 (xor (pauliZVec E (hQubit L ⟨r + 1, hr⟩ ⟨L - 1, by omega⟩))
          (pauliZVec st₁.op (hQubit L ⟨r + 1, hr⟩ ⟨L - 1, by omega⟩))) +
        (if h0 : 0 < L - 1 then
          boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨L - 1 - 1, by omega⟩))
            (pauliZVec st₁.op (vQubit L rx ⟨L - 1 - 1, by omega⟩))) else 0) = 0 := by
      have hsum := congrArg₂ (· + ·) hsyn_last hsyn_st
      have hnotlt : ¬((L - 1) + 1 < L) := by omega
      simp only [rx, rz0, hnotlt, dite_false, boolToZMod2_xor, add_zero] at hsum ⊢
      by_cases h0 : 0 < L - 1 <;> simp only [h0, dite_true, dite_false] at hsum ⊢
      · linear_combination hsum
      · linear_combination hsum
    have hr1_zero : xor (pauliZVec E (hQubit L ⟨r + 1, hr⟩ ⟨L - 1, by omega⟩))
        (pauliZVec st₁.op (hQubit L ⟨r + 1, hr⟩ ⟨L - 1, by omega⟩)) = false := by
      rw [hH_ge ⟨r + 1, hr⟩ (by simp) ⟨L - 1, by omega⟩]
      exact hrow_r1 ⟨L - 1, by omega⟩
    have hv_zero : (if h0 : 0 < L - 1 then
        boolToZMod2 (xor (pauliZVec E (vQubit L rx ⟨L - 1 - 1, by omega⟩))
          (pauliZVec st₁.op (vQubit L rx ⟨L - 1 - 1, by omega⟩))) else 0) = 0 := by
      split_ifs with h0
      · rw [hV_cols ⟨L - 1 - 1, by omega⟩ (by dsimp; omega)]
        rfl
      · rfl
    rw [hr1_zero, hv_zero, boolToZMod2_false, add_zero, add_zero] at htot_last
    cases hz1 : pauliZVec E (hQubit L rz0 ⟨L - 1, by omega⟩) <;>
      cases hz2 : pauliZVec st₁.op (hQubit L rz0 ⟨L - 1, by omega⟩) <;>
      simp_all [boolToZMod2_def]

/-- Any $n$-qubit Pauli operator of weight $< L$ with trivial $X$-syndrome has pure-$Z$ component
in the $Z$-stabilizer subgroup of `surfaceCSSCode L`. -/
theorem zComponent_mem_zStabilizer_of_weight_lt {L : ℕ}
    (E : pauliQubitGroup (surfaceDataCount L))
    (hSyn : (surfaceCSSCode L).xSyndrome E = 0)
    (hWt : pauliWeight E < L) :
    pauliZComponent E ∈ (surfaceCSSCode L).zStabilizerSubgroup := by
  have hzWt : hammingWeightBool (pauliZVec E) < L := by
    rw [← pauliWeight_pauliZComponent]
    exact lt_of_le_of_lt (pauliWeight_pauliZComponent_le E) hWt
  obtain ⟨r₀, hr₀⟩ := exists_zero_hRow_of_weight_lt (pauliZVec E) hzWt
  have hr₀_lt := r₀.isLt
  have hDown : ∀ (d : ℕ) (hd : r₀.val + d < L),
      ∃ st : PureZState L,
        (∀ i : Fin L, i.val ≤ r₀.val → ∀ c : Fin L,
          pauliZVec st.op (hQubit L i c) = false) ∧
        (∀ i : Fin (L - 1), i.val < r₀.val → ∀ c : Fin (L - 1),
          pauliZVec st.op (vQubit L i c) = false) ∧
        (∀ i : Fin L, r₀.val ≤ i.val → i.val ≤ r₀.val + d → ∀ c : Fin L,
          xor (pauliZVec E (hQubit L i c)) (pauliZVec st.op (hQubit L i c)) = false) ∧
        (∀ i : Fin (L - 1), r₀.val ≤ i.val → i.val < r₀.val + d → ∀ c : Fin (L - 1),
          xor (pauliZVec E (vQubit L i c)) (pauliZVec st.op (vQubit L i c)) = false) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨PureZState.one L, fun _ _ _ ↦ by simp [PureZState.one],
        fun _ _ _ ↦ by simp [PureZState.one], ?_, fun _ h1 h2 _ ↦ by omega⟩
      intro i h1 h2 c
      have hi : i = r₀ := Fin.ext (by omega)
      subst hi
      simp [PureZState.one, hr₀ c]
    | succ d ih =>
      intro hd
      obtain ⟨st, hH_le, hV_lt, hH_mid, hV_mid⟩ := ih (by omega)
      obtain ⟨st', hH_le', hV_lt', hH_new, hV_new⟩ :=
        sweepZDownRow E hSyn (r₀.val + d) hd st
          (fun c ↦ hH_mid ⟨r₀.val + d, by omega⟩ (by simp) (le_rfl) c)
      refine ⟨st', ?_, ?_, ?_, ?_⟩
      · intro i hi c
        rw [hH_le' i (by omega) c, hH_le i hi c]
      · intro i hi c
        rw [hV_lt' i (by omega) c, hV_lt i hi c]
      · intro i h1 h2 c
        by_cases hlast : i.val = r₀.val + d + 1
        · have hi : i = ⟨r₀.val + d + 1, hd⟩ := Fin.ext hlast
          rw [hi]
          exact hH_new c
        · rw [hH_le' i (by omega) c]
          exact hH_mid i h1 (by omega) c
      · intro i h1 h2 c
        by_cases hlast : i.val = r₀.val + d
        · have hi : i = ⟨r₀.val + d, by omega⟩ := Fin.ext hlast
          rw [hi]
          exact hV_new c
        · rw [hV_lt' i (by omega) c]
          exact hV_mid i h1 (by omega) c
  obtain ⟨stD, _, _, hD_Hge, hD_Vge⟩ := hDown (L - 1 - r₀.val) (by omega)
  have hUp : ∀ (d : ℕ) (hd : d ≤ r₀.val),
      ∃ st : PureZState L,
        (∀ i : Fin L, r₀.val - d ≤ i.val → ∀ c : Fin L,
          xor (pauliZVec E (hQubit L i c)) (pauliZVec st.op (hQubit L i c)) = false) ∧
        (∀ i : Fin (L - 1), r₀.val - d ≤ i.val → ∀ c : Fin (L - 1),
          xor (pauliZVec E (vQubit L i c)) (pauliZVec st.op (vQubit L i c)) = false) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨stD, ?_, ?_⟩
      · intro i hi c
        simpa using hD_Hge i (by omega) (by omega) c
      · intro i hi c
        simpa using hD_Vge i (by omega) (by omega) c
    | succ d ih =>
      intro hd
      obtain ⟨st, hH_ge, hV_ge⟩ := ih (by omega)
      let r := r₀.val - (d + 1)
      obtain ⟨st', hH_keep, hV_keep, hH_new, hV_new⟩ :=
        sweepZUpRow E hSyn r (by omega) st (fun c ↦ hH_ge ⟨r + 1, by omega⟩
          (by dsimp [r]; omega) c)
      refine ⟨st', ?_, ?_⟩
      · intro i hi c
        by_cases hfirst : i.val = r
        · have hi_eq : i = ⟨r, by omega⟩ := Fin.ext hfirst
          rw [hi_eq]
          exact hH_new c
        · rw [hH_keep i (by dsimp [r] at hi hfirst ⊢; omega) c]
          exact hH_ge i (by dsimp [r] at hi hfirst ⊢; omega) c
      · intro i hi c
        by_cases hfirst : i.val = r
        · have hi_eq : i = ⟨r, by omega⟩ := Fin.ext hfirst
          rw [hi_eq]
          exact hV_new c
        · rw [hV_keep i (by dsimp [r] at hi hfirst ⊢; omega) c]
          exact hV_ge i (by dsimp [r] at hi hfirst ⊢; omega) c
  obtain ⟨stFinal, hAllH, hAllV⟩ := hUp r₀.val (le_refl _)
  have hvec_eq : pauliZVec stFinal.op = pauliZVec E := by
    funext q
    rcases hq : (surfaceQubitEquiv L).symm q with ⟨r, c⟩ | ⟨r, c⟩
    · have hq' : q = hQubit L r c := by
        rw [hQubit_def, ← hq, (surfaceQubitEquiv L).apply_symm_apply]
      subst hq'
      have h0 := hAllH r (by simp) c
      cases hz1 : pauliZVec E (hQubit L r c) <;>
        cases hz2 : pauliZVec stFinal.op (hQubit L r c) <;> simp_all
    · have hq' : q = vQubit L r c := by
        rw [vQubit_def, ← hq, (surfaceQubitEquiv L).apply_symm_apply]
      subst hq'
      have h0 := hAllV r (by simp) c
      cases hz1 : pauliZVec E (vQubit L r c) <;>
        cases hz2 : pauliZVec stFinal.op (vQubit L r c) <;> simp_all
  have hop_eq : pauliZComponent E = stFinal.op := by
    conv_rhs => rw [← mkPauli_coords stFinal.op]
    rw [pauliZComponent_def, stFinal.phase0, stFinal.x0, hvec_eq]
  rw [hop_eq]
  exact stFinal.mem

/-- The $[[L^2 + (L - 1)^2, 1, L]]$ planar surface code has exact minimum distance $d = L$ for
every $L \ge 1$. -/
theorem isCodeDistance_surfaceCSSCode {L : ℕ} (hL : 1 ≤ L) :
    (surfaceCSSCode L).IsCodeDistance L := by
  refine ⟨hL, ?_, ⟨surfaceLogicalX L, hasTrivialSyndrome_surfaceLogicalX L,
    pauliWeight_surfaceLogicalX hL, not_inStabilizerModPhase_surfaceLogicalX hL⟩⟩
  intro E hSyn hWt
  exact CSSCode.inStabilizerModPhase_of_components _
    (xComponent_mem_xStabilizer_of_weight_lt E hSyn.1 hWt)
    (zComponent_mem_zStabilizer_of_weight_lt E hSyn.2 hWt)

/-- Concrete specialization to the $[[13, 1, 3]]$ planar surface code of Fig. 1. -/
theorem isCodeDistance_surfaceCSSCode_three :
    (surfaceCSSCode 3).IsCodeDistance 3 :=
  isCodeDistance_surfaceCSSCode (by decide)

end DistanceProof

end Papers.arxiv_2509_06756
