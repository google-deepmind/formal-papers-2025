module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.DeepHomogeneous
public import Papers.arxiv_2502_15952.FeedForwardZeroPreserving
public import Papers.arxiv_2502_15952.TwoHomogeneous

/-!
# Balanced KKT Conditions and Post-Escape Sparsity Preservation (`bal_r1_kkt`, `main_thm_sp`)

Formalization of Lemma `\label{bal_r1_kkt}` (adapted from Lyu et al., Lemma 5 of `early_dc`) and
Theorem `\label{main_thm_sp}` from Section 4 and Appendix D of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `ffNeuronRescale`: positive scaling of hidden-neuron incoming row `W_{l₀}[j, :]` by `c` and
  outgoing column `W_{l₀+1}[:, j]` by `(c ^ p)⁻¹`, leaving `ffNet` invariant.
* `bal_r1_kkt_of_differentiableAt`, `bal_r1_kkt`: row-column balanced norm identity
  `‖W_{l}[j, :]‖_2^2 = p * ‖W_{l+1}[:, j]‖_2^2` at every positive first-order KKT point of the
  constrained NCF, proved both at any differentiable KKT point (`1 ≤ p`,
  arbitrary `α : ℝ`) and under standing `Assumption 1` smoothness (`2 ≤ p ∨ (p = 1 ∧ α = 1)`).
* `ffKKTZeroSubset`, `ffKKTZeroSubset_isZeroPreserving`: the union of zero rows and zero columns
  of a positive KKT point `w_*`, shown to equal `ffZeroPreservingSet` and therefore be
  zero-preserving under gradient flow.
* `main_thm_sp_twoHomog`, `main_thm_sp_deepHomog`, `main_thm_sp`: pre-escape directional sparsity
  emergence and post-escape sparsity
  preservation (`\label{err_bd_2hm_ff}`, Theorem `\label{main_thm_sp}`).

## Source correspondence

* `sample.tex`:
  - Eq. `\label{ncf_const_ff}`, Lem. `\label{bal_r1_kkt}`: `bal_r1_kkt_of_differentiableAt`,
    `bal_r1_kkt`.
  - Thm. `\label{main_thm_sp}`, Eq. `\label{init_algn_2hm_ff}`, `\label{err_bd_Lhm_ff}`:
    `main_thm_sp_twoHomog`,
    `main_thm_sp_deepHomog`, `main_thm_sp`.

## Formalization Notes

* In `\label{main_thm_sp}`, the `L > 2` post-escape estimate inherits the bounded-below loss
  condition (`hbdd`) from Theorem `\label{main_thm_Lhm}`, and line 2562 in the proof omits the `+`
  sign between `2 L^2 \overline{\mathcal{N}}` and `\Delta` (`bal_r1_kkt` includes the standing
  smoothness condition `2 ≤ p ∨ (p = 1 ∧ α = 1)` from `Assumption 1`).
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Neuron Rescaling Symmetry and Balanced KKT Condition (`bal_r1_kkt`) -/

section NeuronRescaleKKT

/-- Positive rescaling of incoming row `j` of `W_{m}` by `c` and outgoing column `j` of
`W_{m+1}` by `(c ^ p)⁻¹`. -/
noncomputable def ffNeuronRescale {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    EuclideanSpace ℝ (Fin (ffTotalDim dims)) :=
  let l₀ : Fin M := ⟨m.val, by omega⟩
  let l₁ : Fin M := ⟨m.val + 1, by omega⟩
  WithLp.toLp 2 fun idx ↦
    if idx ∈ ffLayerRowSet dims l₀ j then c * w idx
    else if idx ∈ ffLayerColSet dims l₁ j then (c ^ p)⁻¹ * w idx
    else w idx

theorem ffNeuronRescale_def {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ffNeuronRescale dims p m j c w =
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      WithLp.toLp 2 fun idx ↦
        if idx ∈ ffLayerRowSet dims l₀ j then c * w idx
        else if idx ∈ ffLayerColSet dims l₁ j then (c ^ p)⁻¹ * w idx
        else w idx := rfl

@[simp, grind =]
theorem ffNeuronRescale_apply {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (idx : Fin (ffTotalDim dims)) :
    ffNeuronRescale dims p m j c w idx =
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      if idx ∈ ffLayerRowSet dims l₀ j then c * w idx
      else if idx ∈ ffLayerColSet dims l₁ j then (c ^ p)⁻¹ * w idx
      else w idx := rfl

@[simp]
theorem ffNeuronRescale_one {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ffNeuronRescale dims p m j 1 w = w := by
  ext idx
  simp only [ffNeuronRescale_apply, one_mul, one_pow, inv_one, ite_self]

private lemma disjoint_ffLayerRowSet_colSet {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) :
    Disjoint (ffLayerRowSet dims ⟨m.val, by omega⟩ j)
      (ffLayerColSet dims ⟨m.val + 1, by omega⟩ j) := by
  rw [Finset.disjoint_left]
  intro idx hrow hcol
  obtain ⟨r, hr⟩ := mem_ffLayerRowSet_iff.mp hrow
  obtain ⟨q, hq⟩ := mem_ffLayerColSet_iff.mp hcol
  have hinj := (ffIdxEquiv dims).injective (hr.trans hq.symm)
  have hl : (⟨m.val, by omega⟩ : Fin M) = ⟨m.val + 1, by omega⟩ := (Sigma.mk.inj_iff.mp hinj).1
  have hval := congrArg Fin.val hl
  dsimp only at hval
  omega

private lemma ffUnpack_ffNeuronRescale_le {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) {l : Fin M} (hl : l.val < m.val)
    (i : Fin (dims l.succ)) (r : Fin (dims l.castSucc)) :
    ffUnpack dims (ffNeuronRescale dims p m j c w) l i r = ffUnpack dims w l i r := by
  rw [ffUnpack_apply, ffNeuronRescale_apply, ffUnpack_apply]
  dsimp only
  have hnr : ffIdxEquiv dims ⟨l, (i, r)⟩ ∉ ffLayerRowSet dims ⟨m.val, by omega⟩ j := by
    intro hm
    obtain ⟨r', hr'⟩ := mem_ffLayerRowSet_iff.mp hm
    have hinj := (ffIdxEquiv dims).injective hr'
    have hval := congrArg Fin.val (Sigma.mk.inj_iff.mp hinj).1
    dsimp only at hval; omega
  have hnc : ffIdxEquiv dims ⟨l, (i, r)⟩ ∉ ffLayerColSet dims ⟨m.val + 1, by omega⟩ j := by
    intro hm
    obtain ⟨q', hq'⟩ := mem_ffLayerColSet_iff.mp hm
    have hinj := (ffIdxEquiv dims).injective hq'
    have hval := congrArg Fin.val (Sigma.mk.inj_iff.mp hinj).1
    dsimp only at hval; omega
  simp only [hnr, hnc, ↓reduceIte]

private lemma ffUnpack_ffNeuronRescale_row {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims)))
    (i : Fin (dims ⟨m.val + 1, by omega⟩)) (r : Fin (dims ⟨m.val, by omega⟩)) :
    ffUnpack dims (ffNeuronRescale dims p m j c w) ⟨m.val, by omega⟩ i r =
      (if i = j then c else 1) * ffUnpack dims w ⟨m.val, by omega⟩ i r := by
  rw [ffUnpack_apply, ffNeuronRescale_apply, ffUnpack_apply]
  dsimp only
  by_cases hij : i = j
  · subst hij
    have hmem : ffIdxEquiv dims ⟨⟨m.val, by omega⟩, (i, r)⟩ ∈
        ffLayerRowSet dims ⟨m.val, by omega⟩ i :=
      mem_ffLayerRowSet_iff.mpr ⟨r, rfl⟩
    simp only [hmem, ↓reduceIte]
  · have hnr : ffIdxEquiv dims ⟨⟨m.val, by omega⟩, (i, r)⟩ ∉
        ffLayerRowSet dims ⟨m.val, by omega⟩ j := by
      intro hm
      obtain ⟨r', hr'⟩ := mem_ffLayerRowSet_iff.mp hm
      have hinj := (ffIdxEquiv dims).injective hr'
      have hpair : (j, r') = (i, r) := eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
      exact hij (Prod.mk.inj hpair).1.symm
    have hnc : ffIdxEquiv dims ⟨⟨m.val, by omega⟩, (i, r)⟩ ∉
        ffLayerColSet dims ⟨m.val + 1, by omega⟩ j := by
      intro hm
      obtain ⟨q', hq'⟩ := mem_ffLayerColSet_iff.mp hm
      have hinj := (ffIdxEquiv dims).injective hq'
      have hval := congrArg Fin.val (Sigma.mk.inj_iff.mp hinj).1
      dsimp only at hval; omega
    simp only [hnr, hnc, hij, ↓reduceIte, one_mul]

private lemma ffUnpack_ffNeuronRescale_col {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims)))
    (i : Fin (dims ⟨m.val + 2, by omega⟩)) (r : Fin (dims ⟨m.val + 1, by omega⟩)) :
    ffUnpack dims (ffNeuronRescale dims p m j c w) ⟨m.val + 1, by omega⟩ i r =
      (if r = j then (c ^ p)⁻¹ else 1) * ffUnpack dims w ⟨m.val + 1, by omega⟩ i r := by
  rw [ffUnpack_apply, ffNeuronRescale_apply, ffUnpack_apply]
  dsimp only
  have hnr : ffIdxEquiv dims ⟨⟨m.val + 1, by omega⟩, (i, r)⟩ ∉
      ffLayerRowSet dims ⟨m.val, by omega⟩ j := by
    intro hm
    obtain ⟨r', hr'⟩ := mem_ffLayerRowSet_iff.mp hm
    have hinj := (ffIdxEquiv dims).injective hr'
    have hval := congrArg Fin.val (Sigma.mk.inj_iff.mp hinj).1
    dsimp only at hval; omega
  by_cases hrj : r = j
  · subst hrj
    have hmem : ffIdxEquiv dims ⟨⟨m.val + 1, by omega⟩, (i, r)⟩ ∈
        ffLayerColSet dims ⟨m.val + 1, by omega⟩ r :=
      mem_ffLayerColSet_iff.mpr ⟨i, rfl⟩
    simp only [hnr, hmem, ↓reduceIte]
  · have hnc : ffIdxEquiv dims ⟨⟨m.val + 1, by omega⟩, (i, r)⟩ ∉
        ffLayerColSet dims ⟨m.val + 1, by omega⟩ j := by
      intro hm
      obtain ⟨q', hq'⟩ := mem_ffLayerColSet_iff.mp hm
      have hinj := (ffIdxEquiv dims).injective hq'
      have hpair : (q', j) = (i, r) := eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
      exact hrj (Prod.mk.inj hpair).2.symm
    simp only [hnr, hnc, hrj, ↓reduceIte, one_mul]

private lemma ffUnpack_ffNeuronRescale_ge {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) {l : Fin M} (hl : m.val + 2 ≤ l.val)
    (i : Fin (dims l.succ)) (r : Fin (dims l.castSucc)) :
    ffUnpack dims (ffNeuronRescale dims p m j c w) l i r = ffUnpack dims w l i r := by
  rw [ffUnpack_apply, ffNeuronRescale_apply, ffUnpack_apply]
  dsimp only
  have hnr : ffIdxEquiv dims ⟨l, (i, r)⟩ ∉ ffLayerRowSet dims ⟨m.val, by omega⟩ j := by
    intro hm
    obtain ⟨r', hr'⟩ := mem_ffLayerRowSet_iff.mp hm
    have hinj := (ffIdxEquiv dims).injective hr'
    have hval := congrArg Fin.val (Sigma.mk.inj_iff.mp hinj).1
    dsimp only at hval; omega
  have hnc : ffIdxEquiv dims ⟨l, (i, r)⟩ ∉ ffLayerColSet dims ⟨m.val + 1, by omega⟩ j := by
    intro hm
    obtain ⟨q', hq'⟩ := mem_ffLayerColSet_iff.mp hm
    have hinj := (ffIdxEquiv dims).injective hq'
    have hval := congrArg Fin.val (Sigma.mk.inj_iff.mp hinj).1
    dsimp only at hval; omega
  simp only [hnr, hnc, ↓reduceIte]

private lemma ffLayerAct_ffNeuronRescale_le {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (α : ℝ) (p : ℕ) (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ (l : ℕ) (hl : l ≤ M), l ≤ m.val →
      ∀ i, ffLayerAct (polyLeakyReLU α p)
          (ffUnpack dims (ffNeuronRescale dims p m j c w)) x l hl i =
        ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x l hl i
  | 0, _, _, _ => rfl
  | l' + 1, hl, hle, i => by
      have ih := ffLayerAct_ffNeuronRescale_le α p m j c w x l' (Nat.le_of_succ_le hl)
        (by omega)
      have hpre : (∑ r : Fin (dims ⟨l', by omega⟩),
          ffUnpack dims (ffNeuronRescale dims p m j c w) ⟨l', by omega⟩ i r *
            ffLayerAct (polyLeakyReLU α p)
              (ffUnpack dims (ffNeuronRescale dims p m j c w)) x l'
              (Nat.le_of_succ_le hl) r) =
          ∑ r : Fin (dims ⟨l', by omega⟩), ffUnpack dims w ⟨l', by omega⟩ i r *
            ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x l'
              (Nat.le_of_succ_le hl) r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ffUnpack_ffNeuronRescale_le dims p m j c w (l := ⟨l', by omega⟩)
          (by dsimp only; omega) i r, ih r]
      rw [ffLayerAct_succ, ffLayerAct_succ]
      dsimp only
      rw [hpre]

private lemma ffLayerAct_ffNeuronRescale_mid {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (α : ℝ) (p : ℕ) (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) {c : ℝ}
    (hc : 0 ≤ c) (w : EuclideanSpace ℝ (Fin (ffTotalDim dims)))
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (hm1 : m.val + 1 ≤ M) (i : Fin (dims ⟨m.val + 1, Nat.lt_succ_of_le hm1⟩)) :
    ffLayerAct (polyLeakyReLU α p) (ffUnpack dims (ffNeuronRescale dims p m j c w)) x
        (m.val + 1) hm1 i =
      (if i = j then c ^ p else 1) *
        ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x (m.val + 1) hm1 i := by
  have hltM : m.val + 1 < M := by omega
  have hpre : (∑ r : Fin (dims ⟨m.val, by omega⟩),
      ffUnpack dims (ffNeuronRescale dims p m j c w) ⟨m.val, by omega⟩ i r *
        ffLayerAct (polyLeakyReLU α p)
          (ffUnpack dims (ffNeuronRescale dims p m j c w)) x m.val
          (Nat.le_of_succ_le hm1) r) =
      (if i = j then c else 1) *
        ∑ r : Fin (dims ⟨m.val, by omega⟩), ffUnpack dims w ⟨m.val, by omega⟩ i r *
          ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x m.val (Nat.le_of_succ_le hm1) r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ffUnpack_ffNeuronRescale_row dims p m j c w i r,
      ffLayerAct_ffNeuronRescale_le α p m j c w x m.val (Nat.le_of_succ_le hm1) le_rfl r]
    ring
  rw [ffLayerAct_succ, ffLayerAct_succ]
  dsimp only
  simp only [hltM, ↓reduceIte, hpre]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, polyLeakyReLU_smul_nonneg α p hc]
  · simp only [hij, ↓reduceIte, one_mul]

private lemma ffLayerAct_ffNeuronRescale_ge {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (α : ℝ) (p : ℕ) (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)) {c : ℝ}
    (hc : 0 < c) (w : EuclideanSpace ℝ (Fin (ffTotalDim dims)))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ (k l : ℕ) (hl : l ≤ M), l = (m.val + 2) + k →
      ∀ i, ffLayerAct (polyLeakyReLU α p)
          (ffUnpack dims (ffNeuronRescale dims p m j c w)) x l hl i =
        ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x l hl i
  | 0, l, hl, h_eq, i => by
      have hl_eq : l = m.val + 2 := by omega
      subst hl_eq
      have hpre : (∑ r : Fin (dims ⟨m.val + 1, by omega⟩),
          ffUnpack dims (ffNeuronRescale dims p m j c w) ⟨m.val + 1, by omega⟩ i r *
            ffLayerAct (polyLeakyReLU α p)
              (ffUnpack dims (ffNeuronRescale dims p m j c w)) x (m.val + 1)
              (Nat.le_of_succ_le hl) r) =
          ∑ r : Fin (dims ⟨m.val + 1, by omega⟩),
            ffUnpack dims w ⟨m.val + 1, by omega⟩ i r *
              ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x (m.val + 1)
                (Nat.le_of_succ_le hl) r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ffUnpack_ffNeuronRescale_col dims p m j c w i r,
          ffLayerAct_ffNeuronRescale_mid α p m j hc.le w x (Nat.le_of_succ_le hl) r]
        by_cases hrj : r = j
        · simp only [hrj, ↓reduceIte]
          have hcp : c ^ p ≠ 0 := (pow_pos hc p).ne'
          calc ((c ^ p)⁻¹ * ffUnpack dims w ⟨m.val + 1, by omega⟩ i j) *
                (c ^ p * ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x (m.val + 1)
                  (Nat.le_of_succ_le hl) j)
              = ((c ^ p)⁻¹ * c ^ p) * (ffUnpack dims w ⟨m.val + 1, by omega⟩ i j *
                  ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x (m.val + 1)
                    (Nat.le_of_succ_le hl) j) := by ring
            _ = ffUnpack dims w ⟨m.val + 1, by omega⟩ i j *
                  ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x (m.val + 1)
                    (Nat.le_of_succ_le hl) j := by rw [inv_mul_cancel₀ hcp, one_mul]
        · simp only [hrj, ↓reduceIte, one_mul]
      rw [ffLayerAct_succ, ffLayerAct_succ]
      dsimp only
      rw [hpre]
  | k + 1, l, hl, h_eq, i => by
      let lp : ℕ := (m.val + 2) + k
      have hl_eq : l = lp + 1 := by omega
      subst hl_eq
      have hlp_le : lp ≤ M := Nat.le_of_succ_le hl
      have ih := ffLayerAct_ffNeuronRescale_ge α p m j hc w x k lp hlp_le rfl
      have hpre : (∑ r : Fin (dims ⟨lp, by omega⟩),
          ffUnpack dims (ffNeuronRescale dims p m j c w) ⟨lp, by omega⟩ i r *
            ffLayerAct (polyLeakyReLU α p)
              (ffUnpack dims (ffNeuronRescale dims p m j c w)) x lp hlp_le r) =
          ∑ r : Fin (dims ⟨lp, by omega⟩), ffUnpack dims w ⟨lp, by omega⟩ i r *
            ffLayerAct (polyLeakyReLU α p) (ffUnpack dims w) x lp hlp_le r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ffUnpack_ffNeuronRescale_ge dims p m j c w (l := ⟨lp, by omega⟩)
          (by dsimp only [lp]; omega) i r, ih r]
      rw [ffLayerAct_succ, ffLayerAct_succ]
      dsimp only
      rw [hpre]

/-- Positive rescaling `ffNeuronRescale` leaves `ffNet` invariant for every `c > 0`. -/
theorem ffNet_ffNeuronRescale {M : ℕ} (hM : 2 ≤ M) {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) (α : ℝ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩))
    (x : EuclideanSpace ℝ (Fin (dims 0))) {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ffNet hlast (polyLeakyReLU α p) x (ffNeuronRescale dims p m j c w) =
      ffNet hlast (polyLeakyReLU α p) x w := by
  rw [ffNet_apply, ffNet_apply]
  exact ffLayerAct_ffNeuronRescale_ge α p m j hc w x (M - (m.val + 2)) M le_rfl (by omega) _

private lemma ffNeuronRescale_hasDerivAt_one {M : ℕ} (dims : Fin (M + 1) → ℕ) (p : ℕ)
    (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    let l₀ : Fin M := ⟨m.val, by omega⟩
    let l₁ : Fin M := ⟨m.val + 1, by omega⟩
    let d : EuclideanSpace ℝ (Fin (ffTotalDim dims)) := WithLp.toLp 2 fun idx ↦
      if idx ∈ ffLayerRowSet dims l₀ j then w idx
      else if idx ∈ ffLayerColSet dims l₁ j then -(p : ℝ) * w idx
      else 0
    HasDerivAt (fun c : ℝ ↦ ffNeuronRescale dims p m j c w) d 1 := by
  intro l₀ l₁ d
  let N := ffTotalDim dims
  let basis : Fin N → EuclideanSpace ℝ (Fin N) := fun idx ↦ WithLp.toLp 2 (Pi.single idx (1 : ℝ))
  have hcoord : ∀ idx : Fin N, HasDerivAt
      (fun c : ℝ ↦ ffNeuronRescale dims p m j c w idx) (d idx) 1 := fun idx ↦ by
    by_cases hrow : idx ∈ ffLayerRowSet dims l₀ j
    · have heq : (fun c : ℝ ↦ ffNeuronRescale dims p m j c w idx) = fun c ↦ c * w idx := by
        funext c
        rw [ffNeuronRescale_apply]
        dsimp only
        have hrow' : idx ∈ ffLayerRowSet dims ⟨m.val, by omega⟩ j := hrow
        simp only [hrow', ↓reduceIte]
      have hd_val : d idx = w idx := by dsimp only [d]; simp only [hrow, ↓reduceIte]
      rw [heq, hd_val]
      have h1 : HasDerivAt (fun c : ℝ ↦ c * w idx) (1 * w idx) 1 :=
        (hasDerivAt_id' (1 : ℝ)).mul_const (w idx)
      rw [one_mul] at h1
      exact h1
    · by_cases hcol : idx ∈ ffLayerColSet dims l₁ j
      · have heq : (fun c : ℝ ↦ ffNeuronRescale dims p m j c w idx) =
            fun c ↦ (c ^ p)⁻¹ * w idx := by
          funext c
          rw [ffNeuronRescale_apply]
          dsimp only
          have hrow' : idx ∉ ffLayerRowSet dims ⟨m.val, by omega⟩ j := hrow
          have hcol' : idx ∈ ffLayerColSet dims ⟨m.val + 1, by omega⟩ j := hcol
          simp only [hrow', hcol', ↓reduceIte]
        have hd_val : d idx = -(p : ℝ) * w idx := by
          dsimp only [d]; simp only [hrow, hcol, ↓reduceIte]
        rw [heq, hd_val]
        have hinv : HasDerivAt (fun c : ℝ ↦ (c ^ p)⁻¹)
            (-((p : ℝ) * (1 : ℝ) ^ (p - 1)) / ((1 : ℝ) ^ p) ^ 2) 1 :=
          (hasDerivAt_pow p (1 : ℝ)).inv (by simp)
        refine (hinv.mul_const (w idx)).congr_deriv ?_
        simp only [one_pow, mul_one, div_one]
      · have heq : (fun c : ℝ ↦ ffNeuronRescale dims p m j c w idx) = fun _ ↦ w idx := by
          funext c
          rw [ffNeuronRescale_apply]
          dsimp only
          have hrow' : idx ∉ ffLayerRowSet dims ⟨m.val, by omega⟩ j := hrow
          have hcol' : idx ∉ ffLayerColSet dims ⟨m.val + 1, by omega⟩ j := hcol
          simp only [hrow', hcol', ↓reduceIte]
        have hd_val : d idx = 0 := by dsimp only [d]; simp only [hrow, hcol, ↓reduceIte]
        rw [heq, hd_val]
        exact hasDerivAt_const 1 (w idx)
  have hsum_deriv : HasDerivAt
      (fun c : ℝ ↦ ∑ idx : Fin N, ffNeuronRescale dims p m j c w idx • basis idx)
      (∑ idx : Fin N, d idx • basis idx) 1 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun idx _ ↦ (hcoord idx).smul_const (basis idx)
  have hvec_eq : ∀ v : EuclideanSpace ℝ (Fin N),
      (∑ idx : Fin N, v idx • basis idx) = v := fun v ↦ by
    ext i
    have hm := map_sum (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (fun idx : Fin N ↦ v idx • basis idx) Finset.univ
    change (∑ idx : Fin N, v idx • basis idx) i =
      ∑ idx : Fin N, (v idx • basis idx) i at hm
    rw [hm]
    have hterm : ∀ idx : Fin N, (v idx • basis idx) i = if idx = i then v i else 0 := fun idx ↦ by
      rw [PiLp.smul_apply, smul_eq_mul]
      dsimp [basis]
      by_cases hi : idx = i
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  convert hsum_deriv using 1
  · funext c; exact (hvec_eq (ffNeuronRescale dims p m j c w)).symm
  · exact (hvec_eq d).symm

/-- Row-column balanced norm identity `‖W_*[l][j, :]‖_2^2 = p * ‖W_*[l+1][:, j]‖_2^2` for every
hidden layer `l` and neuron `j` at any positive first-order KKT point `w_*` of the constrained NCF
for a feed-forward network with polynomial Leaky ReLU activation (`1 ≤ p`, arbitrary `α : ℝ`),
assuming the constrained NCF is Fréchet differentiable at `w_*`. -/
theorem bal_r1_kkt_of_differentiableAt {M n : ℕ} (hM : 2 ≤ M) {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {α : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hdiff : DifferentiableAt ℝ
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) wstar)
    (hkkt : IsFirstOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar) :
    ∀ (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)),
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      ∑ r : Fin (dims l₀.castSucc), (ffUnpack dims wstar l₀ j r) ^ 2 =
        (p : ℝ) * ∑ q : Fin (dims l₁.succ), (ffUnpack dims wstar l₁ q j) ^ 2 := by
  intro m j l₀ l₁
  let H : EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (ffTotalDim dims)) → ℝ :=
    fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w
  let N := neuralCorrelation H x y ℓ
  have hN_hom : IsPositivelyHomogeneous (ffHomogDeg M p : ℝ) N := fun t ht u ↦ by
    simp only [N, neuralCorrelation_apply]
    have hterm : ∀ i : Fin n, (-deriv (fun q ↦ ℓ q (y i)) 0) * H (x i) (t • u) =
        t ^ (ffHomogDeg M p : ℝ) * ((-deriv (fun q ↦ ℓ q (y i)) 0) * H (x i) u) := fun i ↦ by
      dsimp only [H]
      rw [ffNet_posHomog (by omega : 1 ≤ M) hlast α p (x i) ht u]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  let d : EuclideanSpace ℝ (Fin (ffTotalDim dims)) := WithLp.toLp 2 fun idx ↦
    if idx ∈ ffLayerRowSet dims l₀ j then wstar idx
    else if idx ∈ ffLayerColSet dims l₁ j then -(p : ℝ) * wstar idx
    else 0
  have hd_path : HasDerivAt (fun c : ℝ ↦ ffNeuronRescale dims p m j c wstar) d 1 :=
    ffNeuronRescale_hasDerivAt_one dims p m j wstar
  have hcomp : HasDerivAt (fun c : ℝ ↦ N (ffNeuronRescale dims p m j c wstar))
      ⟪∇ N wstar, d⟫_ℝ 1 := by
    have hg : HasFDerivAt N (innerSL ℝ (∇ N wstar)) (ffNeuronRescale dims p m j 1 wstar) := by
      rw [ffNeuronRescale_one]
      exact hdiff.hasGradientAt.hasFDerivAt
    simpa only [Function.comp_def, innerSL_apply_apply] using hg.comp_hasDerivAt 1 hd_path
  have hconst_ev : (fun c : ℝ ↦ N (ffNeuronRescale dims p m j c wstar)) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ N wstar := by
    refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds zero_lt_one) fun c hc ↦ ?_
    simp only [N, neuralCorrelation_apply, H]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ffNet_ffNeuronRescale hM hlast α p m j (x i) hc wstar]
  have hconst_d : HasDerivAt (fun c : ℝ ↦ N (ffNeuronRescale dims p m j c wstar)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (N wstar)).congr_of_eventuallyEq hconst_ev
  have hgrad_zero : ⟪∇ N wstar, d⟫_ℝ = 0 := hcomp.unique hconst_d
  have hgrad_eq : ∇ N wstar = ((ffHomogDeg M p : ℝ) * N wstar) • wstar :=
    secondOrderKKT_gradient_eq hN_hom hdiff hkkt
  rw [hgrad_eq, real_inner_smul_left] at hgrad_zero
  have hdeg_pos : 0 < (ffHomogDeg M p : ℝ) := by
    have h2 := two_le_ffHomogDeg hM hp
    exact_mod_cast (by omega : 0 < ffHomogDeg M p)
  have hcoef_ne : (ffHomogDeg M p : ℝ) * N wstar ≠ 0 := (mul_pos hdeg_pos hNpos).ne'
  have hinner_zero : ⟪wstar, d⟫_ℝ = 0 := (mul_eq_zero.mp hgrad_zero).resolve_left hcoef_ne
  have hsum_inner : ⟪wstar, d⟫_ℝ =
      ‖projZeroSub (ffLayerRowSet dims l₀ j) wstar‖ ^ 2 -
        (p : ℝ) * ‖projZeroSub (ffLayerColSet dims l₁ j) wstar‖ ^ 2 := by
    rw [PiLp.inner_apply, norm_projZeroSub_sq, norm_projZeroSub_sq]
    have hterm : ∀ idx : Fin (ffTotalDim dims),
        d idx * wstar idx =
          (if idx ∈ ffLayerRowSet dims l₀ j then (wstar idx) ^ 2 else 0) -
            (if idx ∈ ffLayerColSet dims l₁ j then (p : ℝ) * (wstar idx) ^ 2 else 0) :=
      fun idx ↦ by
        have hdisj := disjoint_ffLayerRowSet_colSet dims m j
        by_cases hrow : idx ∈ ffLayerRowSet dims l₀ j
        · have hncol : idx ∉ ffLayerColSet dims l₁ j := Finset.disjoint_left.mp hdisj hrow
          dsimp only [d]; simp only [hrow, hncol, ↓reduceIte]; ring
        · by_cases hcol : idx ∈ ffLayerColSet dims l₁ j
          · dsimp only [d]; simp only [hrow, hcol, ↓reduceIte]; ring
          · dsimp only [d]; simp only [hrow, hcol, ↓reduceIte]; ring
    simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  rw [hsum_inner, norm_proj_ffLayerRowSet_sq, norm_proj_ffLayerColSet_sq] at hinner_zero
  linarith

/-- **Lemma `bal_r1_kkt`** (`sample.tex` `\label{bal_r1_kkt}`): at any positive first-order KKT
point `w_*` of the constrained NCF for a feed-forward network with differentiable polynomial Leaky
ReLU activation (`2 ≤ p ∨ (p = 1 ∧ α = 1)`), incoming row and outgoing column norms satisfy
`‖W_*[l][j, :]‖_2^2 = p * ‖W_*[l+1][:, j]‖_2^2` for every hidden layer `l` and neuron `j`. -/
theorem bal_r1_kkt {M n : ℕ} (hM : 2 ≤ M) {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {α : ℝ} {p : ℕ} (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1))
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hkkt : IsFirstOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar) :
    ∀ (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)),
      let l₀ : Fin M := ⟨m.val, by omega⟩
      let l₁ : Fin M := ⟨m.val + 1, by omega⟩
      ∑ r : Fin (dims l₀.castSucc), (ffUnpack dims wstar l₀ j r) ^ 2 =
        (p : ℝ) * ∑ q : Fin (dims l₁.succ), (ffUnpack dims wstar l₁ q j) ^ 2 := by
  have hp1 : 1 ≤ p := by rcases hp with h2 | ⟨rfl, _⟩ <;> omega
  have hH : IsPosHomogNetwork (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) (ffHomogDeg M p) :=
    ffNet_isPosHomogNetwork hM hlast α hp
  exact bal_r1_kkt_of_differentiableAt hM hlast hp1 x y ℓ
    (neuralCorrelation_differentiable hH x y ℓ wstar) hkkt hNpos

end NeuronRescaleKKT

/-! ### 2. Post-Escape Sparsity Theorem (`main_thm_sp`) -/

section FeedForwardSparsity

/-- Zero-row subset selector induced by positive KKT point `wstar`: selects hidden neurons `j` in
layer `m + 1` whose incoming row `W_m[j, :]` in `wstar` vanishes. -/
noncomputable def ffKKTZeroRowSubsets {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ∀ l : Fin (M - 1), Finset (Fin (dims ⟨l.val + 1, by omega⟩)) :=
  fun l ↦ Finset.univ.filter fun j ↦
    ‖projZeroSub (ffLayerRowSet dims ⟨l.val, by omega⟩ j) wstar‖ = 0

/-- Combined subset `w_z` of zero incoming rows `W_l[j, :]` and zero outgoing columns
`W_{l+1}[:, j]` of `wstar`. -/
noncomputable def ffKKTZeroSubset {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    Finset (Fin (ffTotalDim dims)) :=
  Finset.univ.biUnion fun l : Fin (M - 1) ↦
    let l₀ : Fin M := ⟨l.val, by omega⟩
    let l₁ : Fin M := ⟨l.val + 1, by omega⟩
    (Finset.univ.filter fun j : Fin (dims ⟨l.val + 1, by omega⟩) ↦
        ‖projZeroSub (ffLayerRowSet dims l₀ j) wstar‖ = 0).biUnion
      (fun j ↦ ffLayerRowSet dims l₀ j) ∪
    (Finset.univ.filter fun j : Fin (dims ⟨l.val + 1, by omega⟩) ↦
        ‖projZeroSub (ffLayerColSet dims l₁ j) wstar‖ = 0).biUnion
      (fun j ↦ ffLayerColSet dims l₁ j)

theorem mem_ffKKTZeroSubset_iff {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))} {idx : Fin (ffTotalDim dims)} :
    idx ∈ ffKKTZeroSubset dims wstar ↔
      ∃ m : Fin (M - 1), ∃ j : Fin (dims ⟨m.val + 1, by omega⟩),
        (‖projZeroSub (ffLayerRowSet dims ⟨m.val, by omega⟩ j) wstar‖ = 0 ∧
          idx ∈ ffLayerRowSet dims ⟨m.val, by omega⟩ j) ∨
        (‖projZeroSub (ffLayerColSet dims ⟨m.val + 1, by omega⟩ j) wstar‖ = 0 ∧
          idx ∈ ffLayerColSet dims ⟨m.val + 1, by omega⟩ j) := by
  simp only [ffKKTZeroSubset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_filter]
  constructor
  · rintro ⟨m, ⟨j, hj, hmem⟩ | ⟨j, hj, hmem⟩⟩
    · exact ⟨m, j, Or.inl ⟨hj, hmem⟩⟩
    · exact ⟨m, j, Or.inr ⟨hj, hmem⟩⟩
  · rintro ⟨m, j, ⟨hj, hmem⟩ | ⟨hj, hmem⟩⟩
    · exact ⟨m, Or.inl ⟨j, hj, hmem⟩⟩
    · exact ⟨m, Or.inr ⟨j, hj, hmem⟩⟩

theorem projZeroSub_ffKKTZeroSubset_self {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    projZeroSub (ffKKTZeroSubset dims wstar) wstar = 0 := by
  rw [projZeroSub_eq_zero_iff]
  intro idx hidx
  obtain ⟨m, j, ⟨hz, hr⟩ | ⟨hz, hc⟩⟩ := mem_ffKKTZeroSubset_iff.mp hidx
  · exact (norm_projZeroSub_eq_zero_iff.mp hz) idx hr
  · exact (norm_projZeroSub_eq_zero_iff.mp hz) idx hc

private lemma projZeroSub_ffKKTZeroSubset_eq_zero {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ‖projZeroSub (ffKKTZeroSubset dims wstar) wstar‖ = 0 := by
  rw [projZeroSub_ffKKTZeroSubset_self dims wstar, norm_zero]

theorem ffKKTZeroSubset_eq_ffZeroPreservingSet {M n : ℕ} (hM : 2 ≤ M)
    {dims : Fin (M + 1) → ℕ} (hlast : dims (Fin.last M) = 1) {α : ℝ} {p : ℕ}
    (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1)) (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hkkt : IsFirstOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar) :
    ffKKTZeroSubset dims wstar = ffZeroPreservingSet dims (ffKKTZeroRowSubsets dims wstar) := by
  have hbal := bal_r1_kkt hM hlast hp x y ℓ hkkt hNpos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 1 ≤ p := by rcases hp with h2 | ⟨rfl, _⟩ <;> omega
    exact Nat.cast_pos.mpr this
  have hiff : ∀ (m : Fin (M - 1)) (j : Fin (dims ⟨m.val + 1, by omega⟩)),
      ‖projZeroSub (ffLayerRowSet dims ⟨m.val, by omega⟩ j) wstar‖ = 0 ↔
        ‖projZeroSub (ffLayerColSet dims ⟨m.val + 1, by omega⟩ j) wstar‖ = 0 := fun m j ↦ by
    have hsq := hbal m j
    dsimp only at hsq
    rw [← norm_proj_ffLayerRowSet_sq dims ⟨m.val, by omega⟩ j wstar,
      ← norm_proj_ffLayerColSet_sq dims ⟨m.val + 1, by omega⟩ j wstar] at hsq
    constructor
    · intro hr
      rw [hr, zero_pow two_ne_zero] at hsq
      have hcz : ‖projZeroSub (ffLayerColSet dims ⟨m.val + 1, by omega⟩ j) wstar‖ ^ 2 = 0 := by
        nlinarith [hp_pos]
      exact sq_eq_zero_iff.mp hcz
    · intro hc
      rw [hc, zero_pow two_ne_zero, mul_zero] at hsq
      exact sq_eq_zero_iff.mp hsq
  ext idx
  rw [mem_ffKKTZeroSubset_iff, mem_ffZeroPreservingSet_iff]
  simp only [ffKKTZeroRowSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, j, ⟨hr, hidx⟩ | ⟨hc, hidx⟩⟩
    · exact ⟨m, j, hr, Or.inl hidx⟩
    · exact ⟨m, j, (hiff m j).mpr hc, Or.inr hidx⟩
  · rintro ⟨m, j, hr, hrow | hcol⟩
    · exact ⟨m, j, Or.inl ⟨hr, hrow⟩⟩
    · exact ⟨m, j, Or.inr ⟨(hiff m j).mp hr, hcol⟩⟩

theorem ffKKTZeroSubset_isZeroPreserving {M n : ℕ} (hM : 2 ≤ M)
    {dims : Fin (M + 1) → ℕ} (hlast : dims (Fin.last M) = 1) {α : ℝ} {p : ℕ}
    (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1)) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hkkt : IsFirstOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar) :
    IsZeroPreservingSubset (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ
      (ffKKTZeroSubset dims wstar) := by
  rw [ffKKTZeroSubset_eq_ffZeroPreservingSet hM hlast hp x y ℓ hkkt hNpos]
  exact zp_subs_ff hM hlast (polyLeakyReLU_contDiff_one hp)
    (polyLeakyReLU_zero (by rcases hp with h2 | ⟨rfl, _⟩ <;> omega)) hℓ x
    (ffKKTZeroRowSubsets dims wstar)

/-- Two-homogeneous (`M = 2, p = 1, α = 1`) case of **Theorem `main_thm_sp`**
(`sample.tex` `\label{main_thm_sp}`, eqs. `\label{init_algn_2hm_ff}` and `\label{err_bd_2hm_ff}`).
-/
theorem main_thm_sp_twoHomog {n : ℕ} {dims : Fin 3 → ℕ} (hlast : dims (Fin.last 2) = 1)
    {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ} (hℓ : IsSmoothConvexLoss ℓ y)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU 1 1) z w) x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU 1 1) z w) x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hw₀ : w₀ ∈ stableSet (fun z w ↦ ffNet hlast (polyLeakyReLU 1 1) z w) x y ℓ wstar) :
    let H : EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (ffTotalDim dims)) → ℝ :=
      fun z w ↦ ffNet hlast (polyLeakyReLU 1 1) z w
    let Nbar := neuralCorrelation H x y ℓ wstar
    let wz := ffKKTZeroSubset dims wstar
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ, ∃ δ_pre > (0 : ℝ),
        (∀ δ ∈ Ioo (0 : ℝ) δ_pre,
          let T₁_tilde := T₁ + 4 * Real.log (1 / δtilde δ) / (Δ + 8 * Nbar)
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
          0 < δtilde δ ∧ b δ ∈ Icc κ₁ κ₂ ∧
          0 < ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ∧
          ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤ b₁ * δ ^ (Δ / (Δ + 8 * Nbar)) ∧
          ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) T₁_tilde)‖ /
              ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤
            b₂ * δ ^ (2 * Δ / (Δ + 8 * Nbar))) ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          let T₂_tilde := T₁ + Real.log (1 / b δ) / (2 * Nbar) +
            Real.log (1 / δtilde δ) / (2 * Nbar)
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
          0 < δtilde δ ∧ b δ ∈ Icc κ₁ κ₂ ∧
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) (t + T₂_tilde))‖ ≤
              Ctilde * δ ^ (Δ / (Δ + 8 * Nbar))) := by
  intro H Nbar wz
  have hH_base : IsPosHomogNetwork H (ffHomogDeg 2 1) :=
    ffNet_isPosHomogNetwork le_rfl hlast 1 (Or.inr ⟨rfl, rfl⟩)
  have hdeg2 : (ffHomogDeg 2 1 : ℝ) = 2 := by
    rw [ffHomogDeg_eq_two_of_two_one]; norm_num
  have hH : IsPosHomogNetwork H 2 := hdeg2 ▸ hH_base
  have hzp : IsZeroPreservingSubset H x y ℓ wz :=
    ffKKTZeroSubset_isZeroPreserving le_rfl hlast (Or.inr ⟨rfl, rfl⟩) hℓ x hkkt.toFirstOrderKKT
      hNpos
  have hwz_star : projZeroSub wz wstar = 0 := projZeroSub_ffKKTZeroSubset_self dims wstar
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  obtain ⟨T₁, hT₁, a₁, ha₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, δ_al, hδ_al, δtilde, b, halign⟩ :=
    init_align_twoHomog hH hℓ x hkkt hNpos hw₀
  have hmain := main_thm_twoHomog_with_init hH hℓ x hkkt hNpos hT₁ ha₁ hA₁ hA₂ hκ₁ hκ₁₂
    hδ_al halign
  let q_exp : ℝ := Δ / (Δ + 8 * Nbar)
  have hq_pos : 0 < q_exp := by positivity
  let thresh_dt : ℝ := min 1 ((κ₁ / (2 * a₁)) ^ ((2 * q_exp)⁻¹))
  have hthresh_pos : 0 < thresh_dt := by positivity
  let δ_pre : ℝ :=
    min δ_al (min (Real.sqrt (A₂ / (2 * A₁))) (min (thresh_dt / (2 * A₂)) 1))
  have hδ_pre_pos : 0 < δ_pre := by positivity
  let b₁ : ℝ := (κ₂ + a₁) * (2 * A₂) ^ q_exp
  let b₂ : ℝ := (2 * a₁ / κ₁) * (2 * A₂) ^ (2 * q_exp)
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le hκ₁₂
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, κ₁, hκ₁, κ₂, hκ₁₂, b₁, by positivity, b₂, by positivity,
    δtilde, b, δ_pre, hδ_pre_pos, fun δ hδ ↦ ?_, fun Ttilde ↦ ?_⟩
  · have hδ_al_mem : δ ∈ Ioo 0 δ_al := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hdt_mem, hdt_pos, hb_mem, hbd_init⟩ := halign δ hδ_al_mem
    have hA₁_lt : A₁ * δ ^ 3 < (A₂ / 2) * δ := by
      have hlt_sq : δ < Real.sqrt (A₂ / (2 * A₁)) :=
        hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hsq : δ ^ 2 < A₂ / (2 * A₁) := by
        calc δ ^ 2 < (Real.sqrt (A₂ / (2 * A₁))) ^ 2 := pow_lt_pow_left₀ hlt_sq hδ.1.le two_ne_zero
          _ = A₂ / (2 * A₁) := Real.sq_sqrt (by positivity)
      have h1 : A₁ * δ ^ 2 < A₂ / 2 := by
        calc A₁ * δ ^ 2 < A₁ * (A₂ / (2 * A₁)) := mul_lt_mul_of_pos_left hsq hA₁
          _ = A₂ / 2 := by field_simp [hA₁.ne']
      nlinarith [hδ.1]
    have hdt_lt : δtilde δ < 2 * A₂ * δ := by linarith [hdt_mem.2, hA₁_lt, hA₂]
    have hdt_le_th : δtilde δ ≤ thresh_dt := by
      have hlt : δ < thresh_dt / (2 * A₂) :=
        hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h1 : 2 * A₂ * δ < thresh_dt := by
        calc 2 * A₂ * δ < 2 * A₂ * (thresh_dt / (2 * A₂)) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = thresh_dt := by field_simp [hA₂.ne']
      linarith
    have hdt_le1 : δtilde δ ≤ 1 := hdt_le_th.trans (min_le_left _ _)
    let T₁_tilde := T₁ + 4 * Real.log (1 / δtilde δ) / (Δ + 8 * Nbar)
    let u := gfSol H x y ℓ (δ • w₀) T₁_tilde
    have herr_ex : ‖u - (b δ * (δtilde δ) ^ q_exp) • wstar‖ ≤ a₁ * (δtilde δ) ^ (3 * q_exp) := by
      have hexp : 3 * q_exp = 3 * Δ / (Δ + 8 * Nbar) := by dsimp [q_exp]; ring
      dsimp only [u, T₁_tilde, Nbar]
      rw [hexp]
      exact hbd_init
    have hpow3_split : (δtilde δ) ^ (3 * q_exp) =
        (δtilde δ) ^ (2 * q_exp) * (δtilde δ) ^ q_exp := by
      rw [← Real.rpow_add hdt_pos]; congr 1; ring
    have hpow2_le : a₁ * (δtilde δ) ^ (2 * q_exp) ≤ κ₁ / 2 := by
      have h1 : δtilde δ ≤ (κ₁ / (2 * a₁)) ^ ((2 * q_exp)⁻¹) := hdt_le_th.trans (min_le_right _ _)
      have hpow := Real.rpow_le_rpow hdt_pos.le h1 (by positivity : 0 ≤ 2 * q_exp)
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one] at hpow
      calc a₁ * (δtilde δ) ^ (2 * q_exp) ≤ a₁ * (κ₁ / (2 * a₁)) :=
            mul_le_mul_of_nonneg_left hpow ha₁.le
        _ = κ₁ / 2 := by field_simp [ha₁.ne']
    have hpow_le_one : (δtilde δ) ^ (3 * q_exp) ≤ (δtilde δ) ^ q_exp := by
      rw [hpow3_split]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hdt_pos.le _)
        (Real.rpow_le_one hdt_pos.le hdt_le1 (by positivity))
    have hnorm_ref : ‖(b δ * (δtilde δ) ^ q_exp) • wstar‖ = b δ * (δtilde δ) ^ q_exp := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hκ₁.trans_le hb_mem.1).le
        (Real.rpow_nonneg hdt_pos.le _)), hwstar, mul_one]
    have hu_low : (κ₁ / 2) * (δtilde δ) ^ q_exp ≤ ‖u‖ := by
      have h1 : ‖(b δ * (δtilde δ) ^ q_exp) • wstar‖ - ‖u‖ ≤
          ‖u - (b δ * (δtilde δ) ^ q_exp) • wstar‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h2 : a₁ * (δtilde δ) ^ (3 * q_exp) ≤ (κ₁ / 2) * (δtilde δ) ^ q_exp := by
        rw [hpow3_split, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow2_le (Real.rpow_nonneg hdt_pos.le _)
      have h3 : κ₁ * (δtilde δ) ^ q_exp ≤ b δ * (δtilde δ) ^ q_exp :=
        mul_le_mul_of_nonneg_right hb_mem.1 (Real.rpow_nonneg hdt_pos.le _)
      linarith
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu_low
    have hu_high : ‖u‖ ≤ b₁ * δ ^ q_exp := by
      have h1 : ‖u‖ ≤ ‖u - (b δ * (δtilde δ) ^ q_exp) • wstar‖ +
          ‖(b δ * (δtilde δ) ^ q_exp) • wstar‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (u - (b δ * (δtilde δ) ^ q_exp) • wstar) ((b δ * (δtilde δ) ^ q_exp) • wstar)
      have h2 : ‖u‖ ≤ (κ₂ + a₁) * (δtilde δ) ^ q_exp := by
        have hb_up : b δ * (δtilde δ) ^ q_exp ≤ κ₂ * (δtilde δ) ^ q_exp :=
          mul_le_mul_of_nonneg_right hb_mem.2 (Real.rpow_nonneg hdt_pos.le _)
        have h3 : a₁ * (δtilde δ) ^ (3 * q_exp) ≤ a₁ * (δtilde δ) ^ q_exp :=
          mul_le_mul_of_nonneg_left hpow_le_one ha₁.le
        linarith
      have hpow_dt : (δtilde δ) ^ q_exp ≤ (2 * A₂) ^ q_exp * δ ^ q_exp := by
        calc (δtilde δ) ^ q_exp ≤ (2 * A₂ * δ) ^ q_exp :=
              Real.rpow_le_rpow hdt_pos.le hdt_lt.le hq_pos.le
          _ = (2 * A₂) ^ q_exp * δ ^ q_exp := Real.mul_rpow (by positivity) hδ.1.le
      calc ‖u‖ ≤ (κ₂ + a₁) * (δtilde δ) ^ q_exp := h2
        _ ≤ (κ₂ + a₁) * ((2 * A₂) ^ q_exp * δ ^ q_exp) :=
            mul_le_mul_of_nonneg_left hpow_dt (by positivity)
        _ = b₁ * δ ^ q_exp := by dsimp [b₁]; ring
    have hwz_u : ‖projZeroSub wz u‖ ≤ a₁ * (δtilde δ) ^ (3 * q_exp) := by
      have hz0 : ‖projZeroSub wz ((b δ * (δtilde δ) ^ q_exp) • wstar)‖ = 0 := by
        rw [projZeroSub_smul, hwz_star, smul_zero, norm_zero]
      exact (norm_projZeroSub_le_sub_of_vanish hz0).trans herr_ex
    have hratio : ‖projZeroSub wz u‖ / ‖u‖ ≤ b₂ * δ ^ (2 * q_exp) := by
      have hpow_dt : (δtilde δ) ^ (2 * q_exp) ≤ (2 * A₂) ^ (2 * q_exp) * δ ^ (2 * q_exp) := by
        calc (δtilde δ) ^ (2 * q_exp) ≤ (2 * A₂ * δ) ^ (2 * q_exp) :=
              Real.rpow_le_rpow hdt_pos.le hdt_lt.le (by positivity)
          _ = (2 * A₂) ^ (2 * q_exp) * δ ^ (2 * q_exp) := Real.mul_rpow (by positivity) hδ.1.le
      have hnum : ‖projZeroSub wz u‖ ≤ (a₁ * (δtilde δ) ^ (2 * q_exp)) * (δtilde δ) ^ q_exp := by
        rw [hpow3_split, ← mul_assoc] at hwz_u; exact hwz_u
      calc ‖projZeroSub wz u‖ / ‖u‖
          ≤ ((a₁ * (δtilde δ) ^ (2 * q_exp)) * (δtilde δ) ^ q_exp) /
              ((κ₁ / 2) * (δtilde δ) ^ q_exp) := by
            exact div_le_div₀ (by positivity) hnum (by positivity) hu_low
        _ = (2 * a₁ / κ₁) * (δtilde δ) ^ (2 * q_exp) := by
            have hqne : (δtilde δ) ^ q_exp ≠ 0 := (Real.rpow_pos_of_pos hdt_pos _).ne'
            field_simp [hqne, hκ₁.ne']
        _ ≤ (2 * a₁ / κ₁) * ((2 * A₂) ^ (2 * q_exp) * δ ^ (2 * q_exp)) :=
            mul_le_mul_of_nonneg_left hpow_dt (by positivity)
        _ = b₂ * δ ^ (2 * q_exp) := by dsimp [b₂]; ring
    have h3eq : 3 * q_exp = 3 * Δ / (Δ + 8 * Nbar) := by dsimp [q_exp]; ring
    have h2eq : 2 * q_exp = 2 * Δ / (Δ + 8 * Nbar) := by dsimp [q_exp]; ring
    exact ⟨hdt_mem, hdt_pos, hb_mem, hu_pos, hu_high, h2eq ▸ hratio⟩
  · obtain ⟨Ctilde, hCtilde, δ₀, hδ₀, hbd⟩ := hmain Ttilde
    refine ⟨Ctilde, hCtilde, δ₀, hδ₀.1, fun δ hδ ↦ ?_⟩
    obtain ⟨hdt_mem, hdt_pos, hb_mem, _⟩ := halign δ ⟨hδ.1, hδ.2.trans hδ₀.2⟩
    refine ⟨hdt_mem, hdt_pos, hb_mem, fun t ht ↦ ?_⟩
    have hp_wz : ‖projZeroSub wz (escapeLimitTwoHomog H x y ℓ wstar t)‖ = 0 := by
      have htend : Tendsto (fun δ' : ℝ ↦
          projZeroSubCLM wz (gfSol H x y ℓ (δ' • wstar)
            (t + Real.log (1 / δ') / (2 * Nbar))))
          (𝓝[>] (0 : ℝ)) (𝓝 (projZeroSub wz (escapeLimitTwoHomog H x y ℓ wstar t))) := by
        obtain ⟨_, _, _, _, _, _, _, htend_p, _, _⟩ :=
          lim_exists_twoHomog_on hH hℓ x hkkt hNpos 0
        exact ((projZeroSubCLM wz).continuous.continuousAt.tendsto.comp (htend_p t))
      have hev : ∀ᶠ δ' : ℝ in 𝓝[>] (0 : ℝ),
          projZeroSubCLM wz (gfSol H x y ℓ (δ' • wstar)
            (t + Real.log (1 / δ') / (2 * Nbar))) = 0 := by
        let δ_time : ℝ := Real.exp (-2 * Nbar * max (-t) 0)
        refine mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-2 * Nbar * max (-t) 0))) ?_
        intro δ' hδ'
        have ht_nn : 0 ≤ t + Real.log (1 / δ') / (2 * Nbar) := by
          have hlog : Real.log δ' < -2 * Nbar * max (-t) 0 := by
            simpa only [Real.log_exp] using Real.log_lt_log hδ'.1 hδ'.2
          have h1 : max (-t) 0 ≤ -Real.log δ' / (2 * Nbar) :=
            (le_div_iff₀ (by positivity : 0 < 2 * Nbar)).mpr (by linarith)
          rw [one_div, Real.log_inv]
          linarith [le_max_left (-t) (0 : ℝ)]
        have hmax : gfMaxTime H x y ℓ (δ' • wstar) = ⊤ :=
          gfMaxTime_eq_top_of_two hH hℓ x (δ' • wstar)
        have hzs : ‖projZeroSub wz (δ' • wstar)‖ = 0 := by
          rw [projZeroSub_smul, hwz_star, smul_zero, norm_zero]
        have h0 := hzp.apply_gfSol hH hℓ x hzs ht_nn (hmax ▸ WithTop.coe_lt_top _)
        change projZeroSubCLM wz
          (gfSol H x y ℓ (δ' • wstar) (t + Real.log (1 / δ') / (2 * Nbar))) = 0
        rw [projZeroSubCLM_apply]
        exact norm_eq_zero.mp h0
      rw [tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)),
        norm_zero]
    have hdiff := hbd δ hδ t ht
    calc ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀)
            (t + (T₁ + Real.log (1 / b δ) / (2 * Nbar) +
              Real.log (1 / δtilde δ) / (2 * Nbar))))‖
        ≤ ‖gfSol H x y ℓ (δ • w₀)
            (t + T₁ + Real.log (1 / b δ) / (2 * Nbar) +
              Real.log (1 / δtilde δ) / (2 * Nbar)) -
            escapeLimitTwoHomog H x y ℓ wstar t‖ := by
          simpa only [add_assoc] using norm_projZeroSub_le_sub_of_vanish hp_wz
      _ ≤ Ctilde * δ ^ (Δ / (Δ + 8 * Nbar)) := hdiff

/-- Deep homogeneous (`2 < M ∨ 2 ≤ p`, i.e. `L > 2`) case of **Theorem `main_thm_sp`**
(`sample.tex` `\label{main_thm_sp}`, eqs. `\label{init_algn_Lhm_ff}` and `\label{err_bd_Lhm_ff}`).
-/
theorem main_thm_sp_deepHomog {M n : ℕ} (hM : 2 ≤ M) {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {α : ℝ} {p : ℕ} (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1))
    (hgt : 2 < M ∨ 2 ≤ p) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ} (hℓ : IsSmoothConvexLoss ℓ y)
    (hbdd : ∀ i : Fin n, BddBelow (Set.range fun q ↦ ℓ q (y i)))
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hw₀ : w₀ ∈ stableSet (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar) :
    let H : EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (ffTotalDim dims)) → ℝ :=
      fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w
    let L : ℝ := (ffHomogDeg M p : ℝ)
    let Nbar := neuralCorrelation H x y ℓ wstar
    let wz := ffKKTZeroSubset dims wstar
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ, ∃ δ_pre > (0 : ℝ),
        1 / (L * (L - 2) * Nbar) ≤ T ∧
        (∀ δ ∈ Ioo (0 : ℝ) δ_pre,
          let T₁_tilde := T₁ / δ ^ (L - 2) +
            (T / δtilde δ ^ (L - 2)) *
              (1 - δtilde δ ^ (2 * (L - 2) * L ^ 2 * Nbar / (2 * L ^ 2 * Nbar + Δ)))
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
          0 < δtilde δ ∧ δtilde δ < 1 ∧
          0 < b δ ∧
          b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nbar)) 1 ∧
          0 < ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ∧
          ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤ b₁ * δ ^ (Δ / (Δ + 2 * L ^ 2 * Nbar)) ∧
          ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) T₁_tilde)‖ /
              ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤
            b₂ * δ ^ (L * Δ / (Δ + 2 * L ^ 2 * Nbar))) ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          let T₂_tilde := T₁ / δ ^ (L - 2) +
            ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nbar) - T) *
              δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nbar + Δ)) +
            T / δtilde δ ^ (L - 2)
          δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
          0 < δtilde δ ∧ δtilde δ < 1 ∧
          0 < b δ ∧
          b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nbar)) 1 ∧
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) (t + T₂_tilde))‖ ≤
              Ctilde * δ ^ (Δ / (2 * L ^ 2 * Nbar + Δ))) := by
  intro H L Nbar wz
  have hp1 : 1 ≤ p := by rcases hp with h2 | ⟨rfl, _⟩ <;> omega
  have hH : IsPosHomogNetwork H L := ffNet_isPosHomogNetwork hM hlast α hp
  have hL : 2 < L := by
    dsimp only [L]
    exact_mod_cast two_lt_ffHomogDeg_of_gt hM hp1 hgt
  have hzp : IsZeroPreservingSubset H x y ℓ wz :=
    ffKKTZeroSubset_isZeroPreserving hM hlast hp hℓ x hkkt.toFirstOrderKKT hNpos
  have hwz_star : projZeroSub wz wstar = 0 := projZeroSub_ffKKTZeroSubset_self dims wstar
  have hΔ : 0 < Δ := hkkt.2.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  obtain ⟨T₁, hT₁, a₁, ha₁, A₁, hA₁, A₂, hA₂, T, δ_al, hδ_al,
    δtilde, b, hT_ge, halign⟩ :=
    init_align_deepHomog hH hL hℓ x hkkt hNpos hw₀
  have hmain := main_thm_deepHomog_with_init hH hL hℓ hbdd x hkkt hNpos hT₁ ha₁ hA₁ hA₂
    hT_ge hδ_al halign
  have hT_pos : 0 < T := (one_div_pos.mpr (by positivity)).trans_le hT_ge
  let κ₁ : ℝ := (1 / (T * L * (L - 2) * Nbar)) ^ (1 / (L - 2))
  have hκ₁ : 0 < κ₁ := Real.rpow_pos_of_pos (by positivity) _
  let q_exp : ℝ := Δ / (2 * L ^ 2 * Nbar + Δ)
  have hq_pos : 0 < q_exp := by positivity
  let thresh_dt : ℝ := min 1 ((κ₁ / (2 * a₁)) ^ ((L * q_exp)⁻¹))
  have hthresh_pos : 0 < thresh_dt := by positivity
  let δ_pre : ℝ :=
    min δ_al (min ((A₂ / (2 * A₁)) ^ L⁻¹) (min (thresh_dt / (2 * A₂)) 1))
  have hδ_pre_pos : 0 < δ_pre := by positivity
  let b₁ : ℝ := (1 + a₁) * (2 * A₂) ^ q_exp
  let b₂ : ℝ := (2 * a₁ / κ₁) * (2 * A₂) ^ (L * q_exp)
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, b₁, by positivity, b₂, by positivity,
    δtilde, b, δ_pre, hδ_pre_pos, hT_ge, fun δ hδ ↦ ?_, fun Ttilde ↦ ?_⟩
  · have hδ_al_mem : δ ∈ Ioo 0 δ_al := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, _, hbd_init⟩ := halign δ hδ_al_mem
    have hb_mem : b δ ∈ Icc κ₁ 1 := by
      have hlow := Real.rpow_le_rpow (by positivity) hbp_mem.1 (one_div_pos.mpr hLm2_pos).le
      rw [← Real.rpow_mul hb_pos.le, mul_one_div_cancel hLm2_pos.ne', Real.rpow_one] at hlow
      have hup := Real.rpow_le_rpow (Real.rpow_nonneg hb_pos.le _) hbp_mem.2
        (one_div_pos.mpr hLm2_pos).le
      rw [Real.one_rpow, ← Real.rpow_mul hb_pos.le, mul_one_div_cancel hLm2_pos.ne',
        Real.rpow_one] at hup
      exact ⟨hlow, hup⟩
    have hA₁_lt : A₁ * δ ^ (L + 1) < (A₂ / 2) * δ := by
      have hlt_A : δ < (A₂ / (2 * A₁)) ^ L⁻¹ :=
        hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hpow := Real.rpow_lt_rpow hδ.1.le hlt_A hL_pos
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hL_pos.ne', Real.rpow_one] at hpow
      have h1 : A₁ * δ ^ L < A₂ / 2 := by
        calc A₁ * δ ^ L < A₁ * (A₂ / (2 * A₁)) := mul_lt_mul_of_pos_left hpow hA₁
          _ = A₂ / 2 := by field_simp [hA₁.ne']
      have hpow1 : δ ^ (L + 1) = δ ^ L * δ := by rw [Real.rpow_add hδ.1, Real.rpow_one]
      rw [hpow1]
      calc A₁ * (δ ^ L * δ) = (A₁ * δ ^ L) * δ := by ring
        _ < (A₂ / 2) * δ := mul_lt_mul_of_pos_right h1 hδ.1
    have hdt_lt : δtilde δ < 2 * A₂ * δ := by linarith [hdt_mem.2, hA₁_lt, hA₂]
    have hdt_le_th : δtilde δ ≤ thresh_dt := by
      have hlt : δ < thresh_dt / (2 * A₂) :=
        hδ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h1 : 2 * A₂ * δ < thresh_dt := by
        calc 2 * A₂ * δ < 2 * A₂ * (thresh_dt / (2 * A₂)) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = thresh_dt := by field_simp [hA₂.ne']
      linarith
    let T₁_tilde := T₁ / δ ^ (L - 2) +
      (T / δtilde δ ^ (L - 2)) *
        (1 - δtilde δ ^ (2 * (L - 2) * L ^ 2 * Nbar / (2 * L ^ 2 * Nbar + Δ)))
    let u := gfSol H x y ℓ (δ • w₀) T₁_tilde
    have herr_ex : ‖u - (b δ * δtilde δ ^ q_exp) • wstar‖ ≤
        a₁ * δtilde δ ^ ((L + 1) * q_exp) := by
      have hexp : (L + 1) * q_exp = (L + 1) * Δ / (2 * L ^ 2 * Nbar + Δ) := by
        dsimp [q_exp]; ring
      dsimp only [u, T₁_tilde, Nbar]
      rw [hexp]
      exact hbd_init
    have hpow_split : δtilde δ ^ ((L + 1) * q_exp) =
        δtilde δ ^ (L * q_exp) * δtilde δ ^ q_exp := by
      rw [← Real.rpow_add hdt_pos]; congr 1; ring
    have hpowL_le : a₁ * δtilde δ ^ (L * q_exp) ≤ κ₁ / 2 := by
      have h1 : δtilde δ ≤ (κ₁ / (2 * a₁)) ^ ((L * q_exp)⁻¹) :=
        hdt_le_th.trans (min_le_right _ _)
      have hpow := Real.rpow_le_rpow hdt_pos.le h1 (by positivity : 0 ≤ L * q_exp)
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one] at hpow
      calc a₁ * δtilde δ ^ (L * q_exp) ≤ a₁ * (κ₁ / (2 * a₁)) :=
            mul_le_mul_of_nonneg_left hpow ha₁.le
        _ = κ₁ / 2 := by field_simp [ha₁.ne']
    have hpow_le_one : δtilde δ ^ ((L + 1) * q_exp) ≤ δtilde δ ^ q_exp := by
      rw [hpow_split]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hdt_pos.le _)
        (Real.rpow_le_one hdt_pos.le hdt_lt1.le (by positivity))
    have hnorm_ref : ‖(b δ * δtilde δ ^ q_exp) • wstar‖ = b δ * δtilde δ ^ q_exp := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hb_pos.le (Real.rpow_nonneg hdt_pos.le _)),
        hwstar, mul_one]
    have hu_low : (κ₁ / 2) * δtilde δ ^ q_exp ≤ ‖u‖ := by
      have h1 : ‖(b δ * δtilde δ ^ q_exp) • wstar‖ - ‖u‖ ≤
          ‖u - (b δ * δtilde δ ^ q_exp) • wstar‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h2 : a₁ * δtilde δ ^ ((L + 1) * q_exp) ≤ (κ₁ / 2) * δtilde δ ^ q_exp := by
        rw [hpow_split, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpowL_le (Real.rpow_nonneg hdt_pos.le _)
      have h3 : κ₁ * δtilde δ ^ q_exp ≤ b δ * δtilde δ ^ q_exp :=
        mul_le_mul_of_nonneg_right hb_mem.1 (Real.rpow_nonneg hdt_pos.le _)
      linarith
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu_low
    have hu_high : ‖u‖ ≤ b₁ * δ ^ (Δ / (Δ + 2 * L ^ 2 * Nbar)) := by
      have h1 : ‖u‖ ≤ ‖u - (b δ * δtilde δ ^ q_exp) • wstar‖ +
          ‖(b δ * δtilde δ ^ q_exp) • wstar‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (u - (b δ * δtilde δ ^ q_exp) • wstar) ((b δ * δtilde δ ^ q_exp) • wstar)
      have h2 : ‖u‖ ≤ (1 + a₁) * δtilde δ ^ q_exp := by
        have hb_up : b δ * δtilde δ ^ q_exp ≤ 1 * δtilde δ ^ q_exp :=
          mul_le_mul_of_nonneg_right hb_mem.2 (Real.rpow_nonneg hdt_pos.le _)
        have h3 : a₁ * δtilde δ ^ ((L + 1) * q_exp) ≤ a₁ * δtilde δ ^ q_exp :=
          mul_le_mul_of_nonneg_left hpow_le_one ha₁.le
        linarith
      have hpow_dt : δtilde δ ^ q_exp ≤ (2 * A₂) ^ q_exp * δ ^ q_exp := by
        calc δtilde δ ^ q_exp ≤ (2 * A₂ * δ) ^ q_exp :=
              Real.rpow_le_rpow hdt_pos.le hdt_lt.le hq_pos.le
          _ = (2 * A₂) ^ q_exp * δ ^ q_exp := Real.mul_rpow (by positivity) hδ.1.le
      have hq_comm : q_exp = Δ / (Δ + 2 * L ^ 2 * Nbar) := by dsimp [q_exp]; ring
      calc ‖u‖ ≤ (1 + a₁) * δtilde δ ^ q_exp := h2
        _ ≤ (1 + a₁) * ((2 * A₂) ^ q_exp * δ ^ q_exp) :=
            mul_le_mul_of_nonneg_left hpow_dt (by positivity)
        _ = b₁ * δ ^ (Δ / (Δ + 2 * L ^ 2 * Nbar)) := by dsimp [b₁]; rw [hq_comm]; ring
    have hwz_u : ‖projZeroSub wz u‖ ≤ a₁ * δtilde δ ^ ((L + 1) * q_exp) := by
      have hz0 : ‖projZeroSub wz ((b δ * δtilde δ ^ q_exp) • wstar)‖ = 0 := by
        rw [projZeroSub_smul, hwz_star, smul_zero, norm_zero]
      exact (norm_projZeroSub_le_sub_of_vanish hz0).trans herr_ex
    have hratio : ‖projZeroSub wz u‖ / ‖u‖ ≤ b₂ * δ ^ (L * Δ / (Δ + 2 * L ^ 2 * Nbar)) := by
      have hpow_dt : δtilde δ ^ (L * q_exp) ≤ (2 * A₂) ^ (L * q_exp) * δ ^ (L * q_exp) := by
        calc δtilde δ ^ (L * q_exp) ≤ (2 * A₂ * δ) ^ (L * q_exp) :=
              Real.rpow_le_rpow hdt_pos.le hdt_lt.le (by positivity)
          _ = (2 * A₂) ^ (L * q_exp) * δ ^ (L * q_exp) := Real.mul_rpow (by positivity) hδ.1.le
      have hnum : ‖projZeroSub wz u‖ ≤ (a₁ * δtilde δ ^ (L * q_exp)) * δtilde δ ^ q_exp := by
        rw [hpow_split, ← mul_assoc] at hwz_u; exact hwz_u
      have hLq_comm : L * q_exp = L * Δ / (Δ + 2 * L ^ 2 * Nbar) := by dsimp [q_exp]; ring
      calc ‖projZeroSub wz u‖ / ‖u‖
          ≤ ((a₁ * δtilde δ ^ (L * q_exp)) * δtilde δ ^ q_exp) /
              ((κ₁ / 2) * δtilde δ ^ q_exp) :=
            div_le_div₀ (by positivity) hnum (by positivity) hu_low
        _ = (2 * a₁ / κ₁) * δtilde δ ^ (L * q_exp) := by
            have hqne : δtilde δ ^ q_exp ≠ 0 := (Real.rpow_pos_of_pos hdt_pos _).ne'
            field_simp [hqne, hκ₁.ne']
        _ ≤ (2 * a₁ / κ₁) * ((2 * A₂) ^ (L * q_exp) * δ ^ (L * q_exp)) :=
            mul_le_mul_of_nonneg_left hpow_dt (by positivity)
        _ = b₂ * δ ^ (L * Δ / (Δ + 2 * L ^ 2 * Nbar)) := by dsimp [b₂]; rw [hLq_comm]; ring
    exact ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, hu_pos, hu_high, hratio⟩
  · obtain ⟨Ctilde, hCtilde, δ₀, hδ₀, hbd⟩ := hmain Ttilde
    refine ⟨Ctilde, hCtilde, δ₀, hδ₀.1, fun δ hδ ↦ ?_⟩
    obtain ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, _, _⟩ :=
      halign δ ⟨hδ.1, hδ.2.trans hδ₀.2⟩
    refine ⟨hdt_mem, hdt_pos, hdt_lt1, hb_pos, hbp_mem, fun t ht ↦ ?_⟩
    have hp_wz : ‖projZeroSub wz (escapeLimitDeepHomog H L x y ℓ wstar t)‖ = 0 := by
      have htend : Tendsto (fun δ' : ℝ ↦
          projZeroSubCLM wz (gfSol H x y ℓ (δ' • wstar)
            (t + (1 / δ' ^ (L - 2)) / (L * (L - 2) * Nbar))))
          (𝓝[>] (0 : ℝ)) (𝓝 (projZeroSub wz (escapeLimitDeepHomog H L x y ℓ wstar t))) := by
        obtain ⟨_, _, _, _, _, _, _, htend_p, _, _⟩ :=
          lim_exists_deepHomog_on hH hL hℓ hbdd x hkkt hNpos 0
        exact ((projZeroSubCLM wz).continuous.continuousAt.tendsto.comp (htend_p t))
      have hev : ∀ᶠ δ' : ℝ in 𝓝[>] (0 : ℝ),
          projZeroSubCLM wz (gfSol H x y ℓ (δ' • wstar)
            (t + (1 / δ' ^ (L - 2)) / (L * (L - 2) * Nbar))) = 0 := by
        let rstar : ℝ := L * (L - 2) * Nbar
        have hrstar : 0 < rstar := by positivity
        let δ_time : ℝ := (1 / (max (-t) 0 * rstar + 1)) ^ (1 / (L - 2))
        refine mem_of_superset (Ioo_mem_nhdsGT (by positivity : 0 < δ_time)) ?_
        intro δ' hδ'
        have ht_nn : 0 ≤ t + (1 / δ' ^ (L - 2)) / rstar := by
          have hpow := Real.rpow_lt_rpow hδ'.1.le hδ'.2 hLm2_pos
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hLm2_pos.ne',
            Real.rpow_one] at hpow
          have hinv : max (-t) 0 * rstar + 1 < 1 / δ' ^ (L - 2) := by
            rw [lt_div_iff₀ (Real.rpow_pos_of_pos hδ'.1 _)]
            rw [lt_div_iff₀ (by positivity)] at hpow
            linarith
          have h1 : max (-t) 0 < (1 / δ' ^ (L - 2)) / rstar := by
            rw [lt_div_iff₀ hrstar]; linarith
          linarith [le_max_left (-t) (0 : ℝ)]
        have hmax : gfMaxTime H x y ℓ (δ' • wstar) = ⊤ :=
          gfMaxTime_eq_top_of_bddBelow hH hℓ hbdd x (δ' • wstar)
        have hzs : ‖projZeroSub wz (δ' • wstar)‖ = 0 := by
          rw [projZeroSub_smul, hwz_star, smul_zero, norm_zero]
        have h0 := hzp.apply_gfSol hH hℓ x hzs ht_nn (hmax ▸ WithTop.coe_lt_top _)
        change projZeroSubCLM wz
          (gfSol H x y ℓ (δ' • wstar) (t + (1 / δ' ^ (L - 2)) / rstar)) = 0
        rw [projZeroSubCLM_apply]
        exact norm_eq_zero.mp h0
      rw [tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)),
        norm_zero]
    have hdiff := hbd δ hδ t ht
    calc ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀)
            (t + (T₁ / δ ^ (L - 2) +
              ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nbar) - T) *
                δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nbar + Δ)) +
              T / δtilde δ ^ (L - 2))))‖
        ≤ ‖gfSol H x y ℓ (δ • w₀)
            (t + T₁ / δ ^ (L - 2) +
              ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nbar) - T) *
                δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nbar + Δ)) +
              T / δtilde δ ^ (L - 2)) -
            escapeLimitDeepHomog H L x y ℓ wstar t‖ := by
          simpa only [add_assoc] using norm_projZeroSub_le_sub_of_vanish hp_wz
      _ ≤ Ctilde * δ ^ (Δ / (2 * L ^ 2 * Nbar + Δ)) := hdiff

/-- **Theorem `main_thm_sp`** (`sample.tex` `\label{main_thm_sp}`): unified statement covering both
the 2-homogeneous case (`M = 2, p = 1, α = 1`) and the deep homogeneous case (`2 < M ∨ 2 ≤ p` under
`hbdd`). -/
theorem main_thm_sp {M n : ℕ} (hM : 2 ≤ M) {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {α : ℝ} {p : ℕ} (hp : 2 ≤ p ∨ (p = 1 ∧ α = 1))
    {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ} (hℓ : IsSmoothConvexLoss ℓ y)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    {wstar : EuclideanSpace ℝ (Fin (ffTotalDim dims))} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT
      (neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar)
    {w₀ : EuclideanSpace ℝ (Fin (ffTotalDim dims))}
    (hw₀ : w₀ ∈ stableSet (fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w) x y ℓ wstar) :
    let H : EuclideanSpace ℝ (Fin (dims 0)) → EuclideanSpace ℝ (Fin (ffTotalDim dims)) → ℝ :=
      fun z w ↦ ffNet hlast (polyLeakyReLU α p) z w
    let Nbar := neuralCorrelation H x y ℓ wstar
    let wz := ffKKTZeroSubset dims wstar
    ((hM2 : M = 2) → p = 1 → α = 1 →
      ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∃ κ₂ ≥ κ₁,
        ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ, ∃ δ_pre > (0 : ℝ),
          (∀ δ ∈ Ioo (0 : ℝ) δ_pre,
            let T₁_tilde := T₁ + 4 * Real.log (1 / δtilde δ) / (Δ + 8 * Nbar)
            δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
            0 < δtilde δ ∧ b δ ∈ Icc κ₁ κ₂ ∧
            0 < ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ∧
            ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤ b₁ * δ ^ (Δ / (Δ + 8 * Nbar)) ∧
            ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) T₁_tilde)‖ /
                ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤
              b₂ * δ ^ (2 * Δ / (Δ + 8 * Nbar))) ∧
          (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
            let T₂_tilde := T₁ + Real.log (1 / b δ) / (2 * Nbar) +
              Real.log (1 / δtilde δ) / (2 * Nbar)
            δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ 3) (A₂ * δ + A₁ * δ ^ 3) ∧
            0 < δtilde δ ∧ b δ ∈ Icc κ₁ κ₂ ∧
            ∀ t ∈ Icc (-Ttilde) Ttilde,
              ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) (t + T₂_tilde))‖ ≤
                Ctilde * δ ^ (Δ / (Δ + 8 * Nbar)))) ∧
    ((2 < M ∨ 2 ≤ p) → (∀ i : Fin n, BddBelow (Set.range fun q ↦ ℓ q (y i))) →
      let L : ℝ := (ffHomogDeg M p : ℝ)
      ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
        ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ δtilde b : ℝ → ℝ, ∃ δ_pre > (0 : ℝ),
          1 / (L * (L - 2) * Nbar) ≤ T ∧
          (∀ δ ∈ Ioo (0 : ℝ) δ_pre,
            let T₁_tilde := T₁ / δ ^ (L - 2) +
              (T / δtilde δ ^ (L - 2)) *
                (1 - δtilde δ ^ (2 * (L - 2) * L ^ 2 * Nbar / (2 * L ^ 2 * Nbar + Δ)))
            δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
            0 < δtilde δ ∧ δtilde δ < 1 ∧
            0 < b δ ∧
            b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nbar)) 1 ∧
            0 < ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ∧
            ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤ b₁ * δ ^ (Δ / (Δ + 2 * L ^ 2 * Nbar)) ∧
            ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) T₁_tilde)‖ /
                ‖gfSol H x y ℓ (δ • w₀) T₁_tilde‖ ≤
              b₂ * δ ^ (L * Δ / (Δ + 2 * L ^ 2 * Nbar))) ∧
          (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
            let T₂_tilde := T₁ / δ ^ (L - 2) +
              ((1 / b δ ^ (L - 2)) / (L * (L - 2) * Nbar) - T) *
                δtilde δ ^ (-((L - 2) * Δ) / (2 * L ^ 2 * Nbar + Δ)) +
              T / δtilde δ ^ (L - 2)
            δtilde δ ∈ Ioo (A₂ * δ - A₁ * δ ^ (L + 1)) (A₂ * δ + A₁ * δ ^ (L + 1)) ∧
            0 < δtilde δ ∧ δtilde δ < 1 ∧
            0 < b δ ∧
            b δ ^ (L - 2) ∈ Icc (1 / (T * L * (L - 2) * Nbar)) 1 ∧
            ∀ t ∈ Icc (-Ttilde) Ttilde,
              ‖projZeroSub wz (gfSol H x y ℓ (δ • w₀) (t + T₂_tilde))‖ ≤
                Ctilde * δ ^ (Δ / (2 * L ^ 2 * Nbar + Δ)))) := by
  refine ⟨?_, ?_⟩
  · rintro rfl rfl rfl
    exact main_thm_sp_twoHomog hlast hℓ x hkkt hNpos hw₀
  · intro hgt hbdd
    exact main_thm_sp_deepHomog hM hlast hp hgt hℓ hbdd x hkkt hNpos hw₀

end FeedForwardSparsity

end Papers.arxiv_2502_15952
