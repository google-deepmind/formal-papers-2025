module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "A new perspective on Willems' fundamental lemma: Universality of persistently
   exciting inputs", arXiv:2503.12489 (v2), https://arxiv.org/abs/2503.12489v2, DOI:
   https://doi.org/10.1109/LCSYS.2025.3576276. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12489.TrajectoryRollout

/-!
# Universality of Persistently Exciting Inputs and Rank-Deficient Trajectory Constructions

This module proves the main results of Shakouri, van Waarde, and Camlibel (`arXiv:2503.12489v2`):

1. **Trajectory rollouts for the backward matrix sequence** (`\label{eq:statetraj-1}`,
`\label{eq:final_arg1}`–`\label{eq:final_arg3}`): closed-form
   formulas for `x(t)` on `[0, s]` and `[s + 1, s + n - 1]` and left-contraction with `ξ`
   annihilating `E_i` for `i ≥ L`.
2. **Lemma 3**: `exists_rank_deficient_state_of_not_isPersistentlyExciting` —
   if `u_[0,T-1]` is not persistently exciting of order `n + L` (for `1 ≤ n, m, L` and `L ≤ T`),
   there exist a controllable pair `(A, B)`, a state trajectory `x_[0,T-L]`, `v`, and `w ≠ 0`
   such that `vᵀ H_L(u) + wᵀ H_1(x) = 0`.
3. **Theorem 2**: `isUniversalInput_iff_isPersistentlyExciting` — an input
   `u_[0,T-1]` is universal for determining the `L`-restricted behavior if and only if it is
   persistently exciting of order `n + L`.
4. **Proposition 4**: `rank_stateHankel_eq_of_isPersistentlyExciting` — if
   `u_[0,T-1]` is persistently exciting of order `n` and `(A, B)` is controllable, then
   `H_1(x_[0,T])` has full row rank `n`.
5. **Corollary 5 (Section IV-A)**:
   `forall_isControllable_rank_stateHankel_eq_iff_isPersistentlyExciting` — full row rank of
   `H_1(x_[0,T])` across all controllable `(A, B)` and all generated state trajectories holds if
   and only if `u_[0,T-1]` is persistently exciting of order `n`.
6. **Proposition 6**:
   `exists_rank_deficient_state_of_disjoint_complexSpectrum` — in the single-input case `m = 1`,
   for any `(A, B)` with `spec A ∩ Λ(η) = ∅`, there exists a state trajectory `x_[0,T-L]` such
   that `rank [H_L(u); H_1(x)] < n + L`.

## Main declarations

- `Papers.arxiv_2503_12489.exists_rank_deficient_state_of_not_isPersistentlyExciting`:
  Lemma `\label{lem:henk}`.
- `Papers.arxiv_2503_12489.isUniversalInput_iff_isPersistentlyExciting`:
  Theorem `\label{th:2}`.
- `Papers.arxiv_2503_12489.rank_stateHankel_eq_of_isPersistentlyExciting`:
  Proposition `\label{prop:cor}`.
- `Papers.arxiv_2503_12489.forall_isControllable_rank_stateHankel_eq_iff_isPersistentlyExciting`:
  Corollary in Section IV-A.
- `Papers.arxiv_2503_12489.exists_rank_deficient_state_of_disjoint_complexSpectrum`:
  Proposition `\label{prop:m1}`.

## Source correspondence

- `root.tex`, Section III:
  - `\label{th:2}`: `isUniversalInput_iff_isPersistentlyExciting`.
  - `\label{lem:henk}`, `\label{eq:lem:henk-1}`:
    `exists_rank_deficient_state_of_not_isPersistentlyExciting`.
- `root.tex`, Section IV-A:
  - `\label{prop:cor}`, `\label{eq:prop:cor}`: `rank_stateHankel_eq_of_isPersistentlyExciting`.
  - Unlabelled corollary (lines 467–472):
    `forall_isControllable_rank_stateHankel_eq_iff_isPersistentlyExciting`.
- `root.tex`, Section IV-B:
  - `\label{prop:m1}`, `\label{eq:rank_deficient}`:
    `exists_rank_deficient_state_of_disjoint_complexSpectrum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_12489

open Matrix Polynomial PaperLib.Matrix

/-! ### Lemma 3, Theorem 2, and Section IV results -/

section MainTheorems

/-- If a nonzero row vector `w` annihilates `M` on the left (`w ᵥ* M = 0`), then `M.rank` is
strictly less than the row dimension `Fintype.card r`. -/
theorem rank_lt_card_of_vecMul_eq_zero {r c : Type*} [Fintype r] [Fintype c]
    {M : Matrix r c ℝ} {w : r → ℝ}
    (hw_ne : w ≠ 0) (hw_zero : w ᵥ* M = 0) :
    M.rank < Fintype.card r := by
  have hker_mem : w ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.mulVec_transpose]
    exact hw_zero
  have hker_nontriv : Nontrivial (LinearMap.ker Mᵀ.mulVecLin) :=
    ⟨⟨⟨w, hker_mem⟩, ⟨0, Submodule.zero_mem _⟩, Subtype.coe_ne_coe.mp hw_ne⟩⟩
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) :=
    Module.finrank_pos_iff.mpr hker_nontriv
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have htr : M.rank = Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
    rw [← Matrix.rank_transpose, Matrix.rank]
  omega

/-- Shared rank-deficiency construction for any `L : ℕ` (`L = 0` for Corollary 5, `1 ≤ L` for
Lemma `\label{lem:henk}`): if `u : Fin T → Fin m → ℝ` is not persistently exciting of order
`n + L` (with `1 ≤ n`, `1 ≤ m`, `L ≤ T`), there exist a controllable pair `(A, B)`, a state
trajectory `x : Fin (T - L + 1) → Fin n → ℝ` in `𝔹_{T-L+1}(A, B)`, `v`, and `w ≠ 0` such that
`vᵀ H_L(u) + wᵀ H_1(x) = 0`. -/
private lemma exists_rank_deficient_state_general {n m T L : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hLT : L ≤ T)
    (u : Fin T → Fin m → ℝ) (hnotPE : ¬ IsPersistentlyExciting (n + L) u) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (x : Fin (T - L + 1) → Fin n → ℝ) (v : (Fin L × Fin m) → ℝ) (w : Fin n → ℝ),
      IsControllable A B ∧
      (∀ (t : ℕ) (ht : t < T - L),
        x ⟨t + 1, by omega⟩ = A *ᵥ x ⟨t, by omega⟩ + B *ᵥ u ⟨t, by omega⟩) ∧
      w ≠ 0 ∧
      Sum.elim v (fun q : Fin 1 × Fin n ↦ w q.2) ᵥ* stateInputHankelMatrix L hLT u x = 0 := by
  let u_ext : ℕ → Fin m → ℝ := fun r ↦ if hr : r < T then u ⟨r, hr⟩ else 0
  by_cases hshort : T < n + L - 1
  · let A := jordanShiftMatrix n 0
    let B : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun row col ↦ if col = ⟨0, by omega⟩ then lastCoordVec n hn1 row else 0
    have hctrl : IsControllable A B := by
      have hJ := isControllable_jordanShiftMatrix hn1 0
      rw [isControllable_iff, Submodule.eq_top_iff'] at hJ ⊢
      intro z
      have hz := hJ z
      rw [reachableSubmodule_def] at hz ⊢
      have hsub :
          (⨆ r : ℕ, LinearMap.range
            ((A ^ r * Matrix.replicateCol (Fin 1) (lastCoordVec n hn1)).mulVecLin)) ≤
            ⨆ r : ℕ, LinearMap.range ((A ^ r * B).mulVecLin) := by
        refine iSup_le fun r ↦ ?_
        rintro _ ⟨q, rfl⟩
        refine le_iSup (fun s : ℕ ↦ LinearMap.range ((A ^ s * B).mulVecLin)) r
          ⟨fun col : Fin m ↦ if col = ⟨0, by omega⟩ then q 0 else 0, ?_⟩
        ext row
        simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.replicateCol_apply, Fin.sum_univ_one, B, Matrix.of_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hsub hz
    let x : Fin (T - L + 1) → Fin n → ℝ := fun t ↦ controlTrajectory A B 0 u_ext t
    have hx_step : ∀ (t : ℕ) (ht : t < T - L),
        x ⟨t + 1, by omega⟩ = A *ᵥ x ⟨t, by omega⟩ + B *ᵥ u ⟨t, by omega⟩ := by
      intro t ht
      dsimp [x]
      simp [u_ext, show t < T by omega]
    let M : Matrix (Fin n) (Fin (T - L + 1)) ℝ :=
      Matrix.of fun row (j : Fin (T - L + 1)) ↦ x j row
    have hfin_lt : Module.finrank ℝ (Fin (T - L + 1) → ℝ) <
        Module.finrank ℝ (Fin n → ℝ) := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hnot_inj : ¬ Function.Injective M.vecMulLinear := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hnot_inj
    obtain ⟨w, hw_ker, hw_ne⟩ := hnot_inj
    refine ⟨A, B, x, 0, w, hctrl, hx_step, hw_ne, ?_⟩
    ext j
    have hwj := congrFun hw_ker j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      stateInputHankelMatrix_apply_inr, Fintype.sum_prod_type, Fin.sum_univ_one] at hwj ⊢
    exact hwj
  · push Not at hshort
    let k := n + L
    have hk1 : 1 ≤ k := by omega
    have hex_eta : ∃ η : Fin k → Fin m → ℝ,
        η ≠ 0 ∧ ∀ (t : ℕ) (ht : t + k ≤ T),
          ∑ i : Fin k, η i ⬝ᵥ u ⟨t + (i : ℕ), by have := i.isLt; omega⟩ = 0 := by
      by_cases hkT_le : k ≤ T
      · have hnot_inj :
            ¬ Function.Injective (hankelMatrix k hkT_le u).vecMul := by
          intro hinj
          apply hnotPE
          rw [isPersistentlyExciting_iff_injective_vecMul]
          exact ⟨hkT_le, hinj⟩
        rw [show (hankelMatrix k hkT_le u).vecMul = (hankelMatrix k hkT_le u).vecMulLinear from rfl,
          ← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hnot_inj
        obtain ⟨η_flat, hη_ker, hη_ne⟩ := hnot_inj
        let η : Fin k → Fin m → ℝ := fun i a ↦ η_flat (i, a)
        have hη_ne' : η ≠ 0 := by
          intro h0
          apply hη_ne
          ext ⟨i, a⟩
          exact congrFun (congrFun h0 i) a
        have hη_vec : (fun q ↦ η q.1 q.2) ᵥ* hankelMatrix k hkT_le u = 0 := hη_ker
        refine ⟨η, hη_ne', fun t ht ↦ ?_⟩
        exact kernel_sum_eq_zero hkT_le hη_vec (by omega)
      · let η : Fin k → Fin m → ℝ :=
          fun i a ↦ if i = ⟨0, by omega⟩ ∧ a = ⟨0, by omega⟩ then 1 else 0
        refine ⟨η, ?_, fun t ht ↦ by omega⟩
        intro h0
        have h := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
        simp [η] at h
    obtain ⟨η, hη_ne, hker⟩ := hex_eta
    obtain ⟨c, hc⟩ := exists_real_not_mem_polyRootSet hη_ne
    let A := jordanShiftMatrix n c
    let ζ := lastCoordVec n hn1
    let E := backwardMatrixSeq A ζ η
    let B := E 0
    have hctrl : IsControllable A B :=
      isControllable_jordanShiftMatrix_of_not_mem_polyRootSet hn1 hc
    let x₀ := specialInitialState k (fun i ↦ E (i + 1)) u
    let x : Fin (T - L + 1) → Fin n → ℝ := fun j ↦ controlTrajectory A B x₀ u_ext j
    have hx_step : ∀ (t : ℕ) (ht : t < T - L),
        x ⟨t + 1, by omega⟩ = A *ᵥ x ⟨t, by omega⟩ + B *ᵥ u ⟨t, by omega⟩ := by
      intro t ht
      dsimp [x]
      simp [u_ext, show t < T by omega]
    let ξ := firstCoordVec n hn1
    let v : (Fin L × Fin m) → ℝ := fun q ↦ (ξ ᵥ* E ((q.1 : ℕ) + 1)) q.2
    refine ⟨A, B, x, v, ξ, hctrl, hx_step, firstCoordVec_ne_zero n hn1, ?_⟩
    ext j
    have horth := left_orth_trajectory_identity hn1 hshort A ζ ξ
      (fun r hr ↦ firstCoordVec_dotProduct_pow_mulVec_eq_zero hn1 c hr)
      η u hker (show (j : ℕ) ≤ T - L by have := j.isLt; omega)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, stateInputHankelMatrix_apply_inl,
      stateInputHankelMatrix_apply_inr, hankelMatrix_apply, Fin.sum_univ_one, Pi.zero_apply]
    rw [add_comm]
    refine Eq.trans ?_ horth
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun r ↦ ξ ᵥ* backwardMatrixSeq A ζ η (r + 1) ⬝ᵥ u_ext ((j : ℕ) + r)) L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hijT : (j : ℕ) + (i : ℕ) < T := by have := j.isLt; omega
    simp only [u_ext, hijT, ↓reduceDIte, v, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 2
    exact Fin.ext (by dsimp; omega)

/-- **Lemma 3**: if `u_[0,T-1]` is not persistently
exciting of order `n + L` (for `1 ≤ n, m, L` and `L ≤ T`), then there exist a controllable pair
`(A, B)`, a state trajectory `x_[0,T-L]` satisfying `(u_[0,T-L], x_[0,T-L]) ∈ 𝔹_{T-L+1}(A, B)`,
`v : (Fin L × Fin m) → ℝ`, and `w : Fin n → ℝ` with `w ≠ 0` such that
`[vᵀ wᵀ] [H_L(u); H_1(x)] = 0`. -/
theorem exists_rank_deficient_state_of_not_isPersistentlyExciting {n m T L : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hL1 : 1 ≤ L) (hLT : L ≤ T)
    (u : Fin T → Fin m → ℝ) (hnotPE : ¬ IsPersistentlyExciting (n + L) u) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (x : Fin (T - L + 1) → Fin n → ℝ) (v : (Fin L × Fin m) → ℝ) (w : Fin n → ℝ),
      IsControllable A B ∧
      (stackTraj (fun t : Fin (T - L + 1) ↦
        u ⟨(t : ℕ), by have := t.isLt; omega⟩), stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ)
          (T - L + 1) ∧
      w ≠ 0 ∧
      Sum.elim v (fun q : Fin 1 × Fin n ↦ w q.2) ᵥ* stateInputHankelMatrix L hLT u x = 0 := by
  obtain ⟨A, B, x, v, w, hctrl, hx_step, hw_ne, horth⟩ :=
    exists_rank_deficient_state_general hn1 hm1 hLT u hnotPE
  refine ⟨A, B, x, v, w, hctrl, ?_, hw_ne, horth⟩
  refine stackTraj_mem_ltiBehavior_iff.mpr ⟨x 0, fun t ↦ ?_⟩
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    simp [ltiOutput_apply]
  | succ t ih =>
    have ht' : t < T - L := by omega
    rw [hx_step t ht']
    simp only [ltiOutput_apply, controlTrajectory_succ, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero]
    have hih := ih (by omega)
    simp only [ltiOutput_apply, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hih
    rw [← hih]
    simp [show t < T - L + 1 by omega]

/-- **Theorem 2** (`\label{th:2}` — Main theorem): for `1 ≤ n, m, p, L` and `hL : L ≤ T`, an input
signal `u : Fin T → Fin m → ℝ` is universal for determining the `L`-restricted behavior if and
only if `u` is persistently exciting of order `n + L`. -/
theorem isUniversalInput_iff_isPersistentlyExciting {n m p T L : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hp1 : 1 ≤ p) (hL1 : 1 ≤ L) (hL : L ≤ T)
    (u : Fin T → Fin m → ℝ) :
    IsUniversalInput n p hL u ↔ IsPersistentlyExciting (n + L) u := by
  constructor
  · intro huniv
    by_contra hnotPE
    obtain ⟨A, B, x, v, w, hctrl, hx_beh, hw_ne, horth⟩ :=
      exists_rank_deficient_state_of_not_isPersistentlyExciting hn1 hm1 hL1 hL u hnotPE
    let C : Matrix (Fin p) (Fin n) ℝ :=
      Matrix.of fun row col ↦ if row = ⟨0, by omega⟩ then w col else 0
    let D : Matrix (Fin p) (Fin m) ℝ := 0
    let u_ext : ℕ → Fin m → ℝ := fun r ↦ if hr : r < T then u ⟨r, hr⟩ else 0
    let y : Fin T → Fin p → ℝ := fun t ↦ ltiOutput A B C D (x 0) u_ext t
    have hy_mem : (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D T := by
      refine stackTraj_mem_ltiBehavior_iff.mpr ⟨x 0, fun t ↦ ?_⟩
      simp only [y, ltiOutput_apply, D, Matrix.zero_mulVec, add_zero]
      rfl
    obtain ⟨x₀', hx₀'⟩ := stackTraj_mem_ltiBehavior_iff.mp hx_beh
    have hx0_eq : x 0 = x₀' := by
      have h0 := hx₀' ⟨0, by omega⟩
      simpa [ltiOutput_apply] using h0
    have hx_agree : ∀ j : Fin (T - L + 1),
        x j = controlTrajectory A B (x 0) u_ext j := by
      intro j
      have hj := hx₀' j
      simp only [ltiOutput_apply, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hj
      rw [hj, hx0_eq]
      refine controlTrajectory_congr fun k hk ↦ ?_
      have hjlt := j.isLt
      simp [u_ext, show k < T - L + 1 by omega, show k < T by omega]
    let e₁ : (Fin L × Fin p) → ℝ := fun q ↦ if q = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0
    have hψ_hankel : ∀ z ∈ ioHankelSpan L hL u y,
        v ⬝ᵥ z.1 + e₁ ⬝ᵥ z.2 = 0 := by
      rintro ⟨u_s, y_s⟩ hz
      obtain ⟨g, rfl, rfl⟩ := (mem_ioHankelSpan_iff hL u y).mp hz
      have hsum_j :
          v ⬝ᵥ (hankelMatrix L hL u *ᵥ g) + e₁ ⬝ᵥ (hankelMatrix L hL y *ᵥ g) =
            ∑ j : Fin (T - L + 1), g j *
              ((Sum.elim v (fun q : Fin 1 × Fin n ↦ w q.2) ᵥ*
                stateInputHankelMatrix L hL u x) j) := by
        simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fin.sum_univ_one, stateInputHankelMatrix_apply_inl,
          stateInputHankelMatrix_apply_inr, hankelMatrix_apply, Sum.elim_inl, Sum.elim_inr,
          e₁, Finset.mul_sum]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))
            (t := (Finset.univ : Finset (Fin (T - L + 1))))]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
            (t := (Finset.univ : Finset (Fin L)))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
        · rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))
            (t := (Finset.univ : Finset (Fin (T - L + 1))))]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
            (t := (Finset.univ : Finset (Fin L)))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hyj : y ⟨(j : ℕ), by have := j.isLt; omega⟩ ⟨0, by omega⟩ = w ⬝ᵥ x j := by
            simp [y, ltiOutput_apply, C, D, Matrix.mulVec_apply, dotProduct, hx_agree j]
          have hleft :
              (∑ x_1 : Fin L, ∑ x_2 : Fin p,
                (if (x_1, x_2) = (⟨0, by omega⟩, ⟨0, by omega⟩) then (1 : ℝ) else 0) *
                  (y ⟨(x_1 : ℕ) + (j : ℕ), by have := x_1.isLt; have := j.isLt; omega⟩ x_2 * g j)) =
                y ⟨(j : ℕ), by have := j.isLt; omega⟩ ⟨0, by omega⟩ * g j := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp
              · intro b _ hb
                simp [hb]
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
            · intro l _ hl
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              have hne : (l, b) ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h ↦ hl (congrArg Prod.fst h)
              simp [hne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          rw [hleft, hyj, dotProduct, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
      rw [hsum_j, horth]
      simp
    let y_bar : Fin L → Fin p → ℝ := fun t ↦ ltiOutput A B C D w 0 t
    have hbar_mem : (0, stackTraj y_bar) ∈ ltiBehavior A B C D L := by
      have h0 : (0 : (Fin L × Fin m) → ℝ) = stackTraj (fun _ : Fin L ↦ (0 : Fin m → ℝ)) := by
        ext ⟨i, a⟩
        simp [stackTraj_apply]
      rw [h0]
      exact ltiOutput_mem_ltiBehavior A B C D L w 0
    have heq_beh := huniv A B C D y hctrl hy_mem
    rw [heq_beh] at hbar_mem
    have hzero_bar := hψ_hankel (0, stackTraj y_bar) hbar_mem
    simp only [dotProduct_zero, zero_add] at hzero_bar
    have hww : w ⬝ᵥ w = 0 := by
      have hleft :
          e₁ ⬝ᵥ stackTraj y_bar = y_bar ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        simp only [dotProduct, Fintype.sum_prod_type, e₁, stackTraj_apply]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · intro l _ hl
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : (l, b) ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h ↦ hl (congrArg Prod.fst h)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hy0 : y_bar ⟨0, by omega⟩ ⟨0, by omega⟩ = w ⬝ᵥ w := by
        simp [y_bar, ltiOutput_apply, C, D, Matrix.mulVec, dotProduct]
      rw [← hy0, ← hleft]
      exact hzero_bar
    have hw_zero : w = 0 := by
      ext r
      have hsq_sum : ∑ i : Fin n, w i * w i = 0 := hww
      have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * w i := fun i _ ↦ mul_self_nonneg (w i)
      have hr_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq_sum r (Finset.mem_univ r)
      exact mul_self_eq_zero.mp hr_zero
    exact hw_ne hw_zero
  · intro hPE A B C D y hctrl hy_mem
    exact willems_fundamental_lemma_paper hctrl hPE hy_mem

/-- **Proposition 4**: if `(A, B)` is controllable and
`u_[0,T-1]` is persistently exciting of order `n`, then for every state trajectory `x_[0,T]`
satisfying `(u_[0,T], x_[0,T]) ∈ 𝔹_{T+1}(A, B)`, the matrix `H_1(x_[0,T])` has full row rank
`n`. -/
theorem rank_stateHankel_eq_of_isPersistentlyExciting {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (u : Fin (T + 1) → Fin m → ℝ) (x : Fin (T + 1) → Fin n → ℝ)
    (hctrl : IsControllable A B)
    (hPE : IsPersistentlyExciting n (fun t : Fin T ↦ u t.castSucc))
    (hx : (stackTraj u, stackTraj x) ∈
      ltiBehavior A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) (T + 1)) :
    (hankelMatrix 1 (by omega) x).rank = n := by
  let u_prev : Fin T → Fin m → ℝ := fun t ↦ u t.castSucc
  have hPE0 : IsPersistentlyExciting (0 + Fintype.card (Fin n)) u_prev := by
    simpa [Fintype.card_fin] using hPE
  have hrank0 := rank_stateInputMatrix_of_isControllable (x₀ := x 0) hctrl hPE0
  simp only [Fintype.card_fin, zero_mul, add_zero] at hrank0
  obtain ⟨x₀, hx₀⟩ := stackTraj_mem_ltiBehavior_iff.mp hx
  have hx0_eq : x 0 = x₀ := by
    have h0 := hx₀ ⟨0, by omega⟩
    simpa [ltiOutput_apply] using h0
  let u_ext : ℕ → Fin m → ℝ := fun k ↦ if hk : k < T then u_prev ⟨k, hk⟩ else 0
  have hx_roll : ∀ j : Fin (T + 1), x j = controlTrajectory A B (x 0) u_ext j := by
    intro j
    have hj := hx₀ j
    simp only [ltiOutput_apply, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hj
    rw [hj, hx0_eq]
    refine controlTrajectory_congr fun k hk ↦ ?_
    have hjlt := j.isLt
    have hkT : k < T := by omega
    have hkT1 : k < T + 1 := by omega
    simp [u_ext, u_prev, hkT, hkT1]
  let e : (Fin 1 × Fin n) ≃ (Fin n ⊕ (Fin 0 × Fin m)) :=
    { toFun := fun q ↦ Sum.inl q.2
      invFun := Sum.elim (fun i ↦ (0, i)) (fun q ↦ Fin.elim0 q.1)
      left_inv := fun ⟨k, i⟩ ↦ by fin_cases k; rfl
      right_inv := fun s ↦ by
        rcases s with i | ⟨k, _⟩
        · rfl
        · exact Fin.elim0 k }
  have hsub : hankelMatrix 1 (by omega) x =
      (stateInputMatrix 0 (Nat.zero_le T) A B (x 0) u_prev).submatrix e id := by
    ext ⟨k, i⟩ j
    fin_cases k
    simp only [hankelMatrix_apply, Nat.zero_add, Matrix.submatrix_apply, e, id_eq,
      Equiv.coe_fn_mk, stateInputMatrix_apply_inl]
    exact congrFun (hx_roll j) i
  let L_eq : ((Fin n ⊕ (Fin 0 × Fin m)) → ℝ) ≃ₗ[ℝ] ((Fin 1 × Fin n) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ e
  have hmap :
      LinearMap.range (hankelMatrix 1 (by omega) x).mulVecLin =
        Submodule.map L_eq.toLinearMap
          (LinearMap.range (stateInputMatrix 0 (Nat.zero_le T) A B (x 0) u_prev).mulVecLin) := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map, mulVecLin_apply, LinearEquiv.coe_coe]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨stateInputMatrix 0 (Nat.zero_le T) A B (x 0) u_prev *ᵥ g, ⟨g, rfl⟩, ?_⟩,
      fun ⟨_, ⟨g, rfl⟩, hg⟩ ↦ ⟨g, ?_⟩⟩
    · rw [← hg, hsub]; ext q; rfl
    · rw [← hg, hsub]; ext q; rfl
  rw [Matrix.rank, hmap, L_eq.finrank_map_eq, ← Matrix.rank, hrank0]

/-- **Corollary 5 (Section IV-A)**: for `1 ≤ n, m, T` and `u : Fin (T + 1) → Fin m → ℝ`,
`H_1(x_[0,T])` has full row rank `n` for all controllable `(A, B)` and all state trajectories
`x_[0,T]` satisfying `(u_[0,T], x_[0,T]) ∈ 𝔹_{T+1}(A, B)` if and only if `u_[0,T-1]` is
persistently exciting of order `n`. -/
theorem forall_isControllable_rank_stateHankel_eq_iff_isPersistentlyExciting {n m T : ℕ}
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (u : Fin (T + 1) → Fin m → ℝ) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (x : Fin (T + 1) → Fin n → ℝ),
      IsControllable A B →
      (stackTraj u, stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) (T + 1) →
      (hankelMatrix 1 (by omega) x).rank = n) ↔
      IsPersistentlyExciting n (fun t : Fin T ↦ u t.castSucc) := by
  constructor
  · intro hall
    by_contra hnotPE
    let u_prev : Fin T → Fin m → ℝ := fun t ↦ u t.castSucc
    have hnotPE0 : ¬ IsPersistentlyExciting (n + 0) u_prev := by simpa using hnotPE
    obtain ⟨A, B, x, _, w, hctrl, hx_step, hw_ne, horth⟩ :=
      exists_rank_deficient_state_general hn1 hm1 (Nat.zero_le T) u_prev hnotPE0
    have hx_beh : (stackTraj u, stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) (T + 1) := by
      refine stackTraj_mem_ltiBehavior_iff.mpr ⟨x 0, fun t ↦ ?_⟩
      rcases t with ⟨t, ht⟩
      induction t with
      | zero => simp [ltiOutput_apply]
      | succ t ih =>
        have ht' : t < T - 0 := by omega
        rw [hx_step t ht']
        simp only [ltiOutput_apply, controlTrajectory_succ, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero]
        have hih := ih (by omega)
        simp only [ltiOutput_apply, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hih
        rw [← hih]
        simp [u_prev, Fin.castSucc, show t < T + 1 by omega]
    have hrank := hall A B x hctrl hx_beh
    have hw_vecMul : (fun q : Fin 1 × Fin n ↦ w q.2) ᵥ* hankelMatrix 1 (by omega) x = 0 := by
      ext j
      have hj := congrFun horth j
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, stateInputHankelMatrix_apply_inr]
        using hj
    have hw_lift_ne : (fun q : Fin 1 × Fin n ↦ w q.2) ≠ 0 := by
      intro h0
      apply hw_ne
      ext r
      exact congrFun h0 (0, r)
    have hlt := rank_lt_card_of_vecMul_eq_zero hw_lift_ne hw_vecMul
    simp only [Fintype.card_prod, Fintype.card_fin, one_mul] at hlt
    omega
  · intro hPE A B x hctrl hx
    exact rank_stateHankel_eq_of_isPersistentlyExciting u x hctrl hPE hx

/-- **Proposition 6** (`\label{prop:m1}`, `\label{eq:rank_deficient}` — Single-input case):
let `m = 1`, `1 ≤ n, L`, `n + L ≤ T`, `u : Fin T → Fin 1 → ℝ`, and `η : Fin (n + L) → Fin 1 → ℝ`
be nonzero with `ηᵀ H_{n+L}(u) = 0`. Then for every `(A, B)` such that `spec A ∩ Λ(η) = ∅`,
there exists a state trajectory `x_[0,T-L]` satisfying `(u_[0,T-L], x_[0,T-L]) ∈ 𝔹_{T-L+1}(A, B)`
such that `rank [H_L(u); H_1(x)] < n + L`. -/
theorem exists_rank_deficient_state_of_disjoint_complexSpectrum {n T L : ℕ}
    (hn1 : 1 ≤ n) (hL1 : 1 ≤ L) (hNL : n + L ≤ T)
    (u : Fin T → Fin 1 → ℝ) (η : Fin (n + L) → Fin 1 → ℝ)
    (hη_ne : η ≠ 0)
    (hker : (fun q : Fin (n + L) × Fin 1 ↦ η q.1 q.2) ᵥ* hankelMatrix (n + L) hNL u = 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (hdisj : Disjoint (complexSpectrum A) (polyRootSet η)) :
    ∃ x : Fin (T - L + 1) → Fin n → ℝ,
      (stackTraj (fun t : Fin (T - L + 1) ↦
        u ⟨(t : ℕ), by have := t.isLt; omega⟩), stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin 1) ℝ)
          (T - L + 1) ∧
      (stateInputHankelMatrix L (by omega) u x).rank < n + L := by
  have _ := hη_ne
  let P : ℝ[X] := coordPoly η 0
  obtain ⟨U, hU⟩ := isUnit_aeval_of_disjoint_complexSpectrum hdisj
  let ζ : Fin n → ℝ := U.inv *ᵥ (fun r : Fin n ↦ B r 0)
  let E := backwardMatrixSeq A ζ η
  have hE0_eq : E 0 = B := by
    have hsum := backwardMatrixSeq_eq_sum (i := 0) A ζ η
    have hIco : Finset.Ico 0 (n + L) = Finset.range (n + L) := Nat.Ico_zero_eq_range (n + L)
    have hPζ : Polynomial.aeval A P *ᵥ ζ = fun r : Fin n ↦ B r 0 := by
      dsimp [ζ, P]
      rw [mulVec_mulVec, ← hU, Units.mul_inv, one_mulVec]
    ext row col
    fin_cases col
    have hrow := congrFun (congrFun hsum row) 0
    have hPζ_row := congrFun hPζ row
    dsimp [E]
    rw [hrow, hIco, Matrix.sum_apply,
      ← Fin.sum_univ_eq_sum_range _ (n + L), ← hPζ_row]
    dsimp [P]
    rw [coordPoly_def, Polynomial.aeval_def, eval₂_finset_sum_poly, sum_mulVec,
      Finset.sum_apply row]
    refine Finset.sum_congr rfl fun (i : Fin (n + L)) _ ↦ ?_
    simp only [Fin.is_lt, Polynomial.eval₂_mul', Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Matrix.mul_apply, outerVecMat_apply, Matrix.mulVec, dotProduct,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun (mid : Fin n) _ ↦ by ring
  let x₀ := specialInitialState (n + L) (fun i ↦ E (i + 1)) u
  let u_ext : ℕ → Fin 1 → ℝ := fun r ↦ if hr : r < T then u ⟨r, hr⟩ else 0
  let x : Fin (T - L + 1) → Fin n → ℝ := fun j ↦ controlTrajectory A B x₀ u_ext j
  have hx_beh :
      (stackTraj (fun t : Fin (T - L + 1) ↦
        u ⟨(t : ℕ), by have := t.isLt; omega⟩), stackTraj x) ∈
      ltiBehavior A B (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin 1) ℝ)
        (T - L + 1) := by
    refine stackTraj_mem_ltiBehavior_iff.mpr ⟨x 0, fun t ↦ ?_⟩
    rcases t with ⟨t, ht⟩
    induction t with
    | zero => simp [x, ltiOutput_apply]
    | succ t ih =>
      have ht' : t < T - L := by omega
      have hstep : x ⟨t + 1, ht⟩ = A *ᵥ x ⟨t, by omega⟩ + B *ᵥ u ⟨t, by omega⟩ := by
        dsimp [x]
        simp [u_ext, show t < T by omega]
      rw [hstep]
      simp only [ltiOutput_apply, controlTrajectory_succ, Matrix.one_mulVec, Matrix.zero_mulVec,
        add_zero]
      have hih := ih (by omega)
      simp only [ltiOutput_apply, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hih
      rw [← hih]
      simp [show t < T - L + 1 by omega]
  let Kmat : Matrix (Fin n) (Fin (n - 1)) ℝ :=
    Matrix.of fun row (j : Fin (n - 1)) ↦ ((A ^ (j : ℕ)) *ᵥ ζ) row
  have hfin_lt : Module.finrank ℝ (Fin (n - 1) → ℝ) <
      Module.finrank ℝ (Fin n → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hnot_inj : ¬ Function.Injective Kmat.vecMulLinear := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hnot_inj
  obtain ⟨ξ, hξ_ker, hξ_ne⟩ := hnot_inj
  have hξ_orth : ∀ r : ℕ, r + 1 < n → ξ ⬝ᵥ ((A ^ r) *ᵥ ζ) = 0 := by
    intro r hr
    have hrj := congrFun hξ_ker ⟨r, by omega⟩
    simpa [Kmat, Matrix.vecMul, dotProduct] using hrj
  let v : (Fin L × Fin 1) → ℝ := fun q ↦ (ξ ᵥ* E ((q.1 : ℕ) + 1)) q.2
  have hvec_zero :
      Sum.elim v (fun q : Fin 1 × Fin n ↦ ξ q.2) ᵥ*
        stateInputHankelMatrix L (by omega) u x = 0 := by
    ext j
    have horth := left_orth_trajectory_identity hn1 (by omega) A ζ ξ hξ_orth
      η u (fun t ht ↦ kernel_sum_eq_zero hNL hker (by omega))
      (show (j : ℕ) ≤ T - L by have := j.isLt; omega)
    have hx_eq : controlTrajectory A (E 0) x₀ u_ext j = x j := by
      dsimp [x]
      rw [hE0_eq]
    dsimp only at horth
    rw [hx_eq] at horth
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, stateInputHankelMatrix_apply_inl,
      stateInputHankelMatrix_apply_inr, hankelMatrix_apply, Fin.sum_univ_one, Pi.zero_apply]
    rw [add_comm]
    refine Eq.trans ?_ horth
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun r ↦ ξ ᵥ* backwardMatrixSeq A ζ η (r + 1) ⬝ᵥ u_ext ((j : ℕ) + r)) L]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hijT : (j : ℕ) + (i : ℕ) < T := by have := j.isLt; omega
    simp only [u_ext, hijT, ↓reduceDIte, v, Matrix.vecMul, dotProduct, Fin.sum_univ_one]
    congr 2
    exact Fin.ext (by dsimp; omega)
  refine ⟨x, hx_beh, ?_⟩
  have hcomb_ne : Sum.elim v (fun q : Fin 1 × Fin n ↦ ξ q.2) ≠ 0 := by
    intro h0
    apply hξ_ne
    ext r
    exact congrFun h0 (Sum.inr (0, r))
  have hlt := rank_lt_card_of_vecMul_eq_zero hcomb_ne hvec_zero
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one] at hlt
  omega

end MainTheorems

end Papers.arxiv_2503_12489

