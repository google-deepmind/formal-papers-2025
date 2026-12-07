module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.TelegraphProcess

import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Piecewise-Linear Time-Change Coupling and Classical Skorokhod Scaling Limits

This file constructs piecewise-linear homeomorphic time changes on `ℝ≥0` matching rounded grid
arrival times to continuous-time exponential renewal jump times, couples i.i.d. `Poisson(ε λ)`
increments directly to `canPoissonCount` increments of length `ε`, and proves weak convergence in
`ProbabilityTheory.SkorokhodSpace ℝ` (`D([0, ∞), ℝ)`) as `ε → 0⁺` for the rescaled cumulative
counts, chiralities, and telegraph positions.

## Main declarations

* `Papers.«arxiv-2510.12038».tendstoInDistribution_rescaledSumPath`: weak convergence of
  `(S_{⌊t / ε⌋}^ε)_{t ≥ 0}` to `(N_t)_{t ≥ 0}` in `ProbabilityTheory.SkorokhodSpace ℝ`.
* `Papers.«arxiv-2510.12038».tendstoInDistribution_rescaledDirPath`: weak convergence of
  `(Z_{⌊t / ε⌋}^ε)_{t ≥ 0}` to `((-1)^(N_t) z)_{t ≥ 0}` in `ProbabilityTheory.SkorokhodSpace ℝ`.
* `Papers.«arxiv-2510.12038».tendstoInDistribution_rescaledPosPath`: weak convergence of
  `(ε X_{⌊t / ε⌋}^ε)_{t ≥ 0}` to `(y - z T_t)_{t ≥ 0}` in `ProbabilityTheory.SkorokhodSpace ℝ`.

## Source correspondence

Formalizes the weak-convergence proofs in Section 4 of `arXiv:2510.12038v2`:
* Section 4, Lemma (`\label{lemma: classical_scaling_limit}`, `\label{cvgD1}`, `\label{cvgD2}`,
  `\label{cvgD3}`, `Section4.tex`, lines 7–34): `tendstoInDistribution_rescaledSumPath`,
  `tendstoInDistribution_rescaledDirPath`, `tendstoInDistribution_rescaledPosPath`.

## Formalization notes

See `Papers.«arxiv-2510.12038».TelegraphProcess` for the chirality-parameter note on
`\label{cvgD3}`.
-/

public section

open scoped NNReal ENNReal Nat Topology
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Piecewise-linear half-line time changes -/

private lemma fin_sum_succ_sub_castSucc_real {k : ℕ} (F : Fin (k + 2) → ℝ) :
    ∑ j : Fin (k + 1), (F j.succ - F j.castSucc) = F (Fin.last (k + 1)) - F 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ F i.castSucc)]; simp [Fin.last]

private lemma exists_mem_Ico_of_lt_last {k : ℕ} {a : Fin (k + 2) → ℝ} (ha0 : a 0 = 0)
    {x : ℝ} (hx0 : 0 ≤ x) (hx_lt : x < a (Fin.last (k + 1))) :
    ∃ j : Fin (k + 1), a j.castSucc ≤ x ∧ x < a j.succ := by
  classical
  let S : Finset (Fin (k + 2)) := Finset.univ.filter fun i ↦ a i ≤ x
  have h0S : (0 : Fin (k + 2)) ∈ S := by simp [S, ha0, hx0]
  let m : Fin (k + 2) := S.max' ⟨0, h0S⟩
  have hm_le : a m ≤ x := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hm_lt : m < Fin.last (k + 1) := by
    by_contra! hge; rw [le_antisymm (Fin.le_last m) hge] at hm_le; linarith
  let j : Fin (k + 1) := ⟨m.1, hm_lt⟩
  have hj_cast : j.castSucc = m := Fin.ext rfl
  refine ⟨j, hj_cast.symm ▸ hm_le, ?_⟩
  by_contra! hle
  have hlt_m : m < j.succ := by rw [← hj_cast]; exact j.castSucc_lt_succ
  exact not_lt_of_ge (S.le_max' j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)) hlt_m

private noncomputable def pwLinearHalfLine (k : ℕ) (a b : Fin (k + 2) → ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin (k + 1),
    (b j.succ - b j.castSucc) / (a j.succ - a j.castSucc) *
      (max (a j.castSucc) (min (a j.succ) x) - a j.castSucc)) +
    max 0 (x - a (Fin.last (k + 1)))

private lemma monotone_pwLinearHalfLine (k : ℕ) {a b : Fin (k + 2) → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) : Monotone (pwLinearHalfLine k a b) := fun _ _ hxy ↦
  add_le_add
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (max_le_max le_rfl (min_le_min le_rfl hxy)) _)
      (div_nonneg (sub_nonneg.mpr (hb.monotone (Fin.castSucc_le_succ j)))
        (sub_nonneg.mpr (ha.monotone (Fin.castSucc_le_succ j)))))
    (max_le_max le_rfl (sub_le_sub_right hxy _))

private lemma pwLinearHalfLine_eq_on_Icc {k : ℕ} {a b : Fin (k + 2) → ℝ}
    (ha : StrictMono a) (hb0 : b 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : a m.castSucc ≤ x) (hx_le : x ≤ a m.succ) :
    pwLinearHalfLine k a b x =
      b m.castSucc +
        (b m.succ - b m.castSucc) / (a m.succ - a m.castSucc) * (x - a m.castSucc) := by
  let val : ℝ :=
    b m.castSucc + (b m.succ - b m.castSucc) / (a m.succ - a m.castSucc) * (x - a m.castSucc)
  let F : Fin (k + 2) → ℝ := fun i ↦ if i ≤ m.castSucc then b i else val
  have hx_last : x ≤ a (Fin.last (k + 1)) := hx_le.trans (ha.monotone (Fin.le_last m.succ))
  have hsum : ∀ j : Fin (k + 1),
      (b j.succ - b j.castSucc) / (a j.succ - a j.castSucc) *
        (max (a j.castSucc) (min (a j.succ) x) - a j.castSucc) = F j.succ - F j.castSucc := by
    intro j; dsimp only [F]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · have hj_succ : j.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      simp only [hj_succ, (Fin.castSucc_le_succ j).trans hj_succ, ↓reduceIte,
        min_eq_left ((ha.monotone hj_succ).trans hx_ge),
        max_eq_right (ha.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ha j.castSucc_lt_succ).ne')]
    · simp only [not_le.mpr j.castSucc_lt_succ, le_rfl, ↓reduceIte, min_eq_right hx_le,
        max_eq_right hx_ge, val]; ring
    · have hx_cs : x ≤ a j.castSucc := hx_le.trans (ha.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
      simp only [not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hgt),
        not_le.mpr ((Fin.castSucc_lt_castSucc_iff.mpr hgt).trans j.castSucc_lt_succ), ↓reduceIte,
        min_eq_right (hx_cs.trans (ha.monotone (Fin.castSucc_le_succ j))),
        max_eq_left hx_cs, sub_self, mul_zero]
  rw [pwLinearHalfLine, max_eq_left (sub_nonpos.mpr hx_last), add_zero,
    Finset.sum_congr rfl fun j _ ↦ hsum j, fin_sum_succ_sub_castSucc_real F]
  simp [F, val, hb0, not_le.mpr (Fin.castSucc_lt_last m)]

private lemma pwLinearHalfLine_eq_of_ge_last {k : ℕ} {a b : Fin (k + 2) → ℝ}
    (ha : StrictMono a) (hb0 : b 0 = 0) {x : ℝ} (hx : a (Fin.last (k + 1)) ≤ x) :
    pwLinearHalfLine k a b x = b (Fin.last (k + 1)) + (x - a (Fin.last (k + 1))) := by
  have hsum : ∀ j : Fin (k + 1),
      (b j.succ - b j.castSucc) / (a j.succ - a j.castSucc) *
        (max (a j.castSucc) (min (a j.succ) x) - a j.castSucc) = b j.succ - b j.castSucc :=
    fun j ↦ by
      rw [min_eq_left ((ha.monotone (Fin.le_last j.succ)).trans hx),
        max_eq_right (ha.monotone (Fin.castSucc_le_succ j)),
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ha j.castSucc_lt_succ).ne')]
  rw [pwLinearHalfLine, max_eq_right (sub_nonneg.mpr hx),
    Finset.sum_congr rfl fun j _ ↦ hsum j, fin_sum_succ_sub_castSucc_real b, hb0, sub_zero]

private lemma pwLinearHalfLine_maps_Ico {k : ℕ} {a b : Fin (k + 2) → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) (hb0 : b 0 = 0) (m : Fin (k + 1)) {x : ℝ}
    (hx_ge : a m.castSucc ≤ x) (hx_lt : x < a m.succ) :
    b m.castSucc ≤ pwLinearHalfLine k a b x ∧ pwLinearHalfLine k a b x < b m.succ := by
  rw [pwLinearHalfLine_eq_on_Icc ha hb0 m hx_ge hx_lt.le]
  have hden : 0 < a m.succ - a m.castSucc := sub_pos.mpr (ha m.castSucc_lt_succ)
  have hnum : 0 < b m.succ - b m.castSucc := sub_pos.mpr (hb m.castSucc_lt_succ)
  refine ⟨le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hnum.le hden.le) (sub_nonneg.mpr hx_ge)), ?_⟩
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hx_lt (a m.castSucc)) (div_pos hnum hden)
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

private lemma pwLinearHalfLine_left_inv {k : ℕ} {a b : Fin (k + 2) → ℝ}
    (ha0 : a 0 = 0) (ha : StrictMono a) (hb0 : b 0 = 0) (hb : StrictMono b)
    {x : ℝ} (hx0 : 0 ≤ x) : pwLinearHalfLine k b a (pwLinearHalfLine k a b x) = x := by
  rcases le_or_gt (a (Fin.last (k + 1))) x with hx_ge | hx_lt
  · have hy_eq := pwLinearHalfLine_eq_of_ge_last ha hb0 hx_ge
    rw [pwLinearHalfLine_eq_of_ge_last hb ha0 (by linarith), hy_eq]; ring
  · obtain ⟨m, hm_ge, hm_lt⟩ := exists_mem_Ico_of_lt_last ha0 hx0 hx_lt
    have hm_maps := pwLinearHalfLine_maps_Ico ha hb hb0 m hm_ge hm_lt
    rw [pwLinearHalfLine_eq_on_Icc hb ha0 m hm_maps.1 hm_maps.2.le,
      pwLinearHalfLine_eq_on_Icc ha hb0 m hm_ge hm_lt.le]
    field_simp [sub_ne_zero.mpr (ha m.castSucc_lt_succ).ne',
      sub_ne_zero.mpr (hb m.castSucc_lt_succ).ne']; ring

private lemma pwLinearHalfLine_sub_self_abs_le {k : ℕ} {a b : Fin (k + 2) → ℝ}
    (ha0 : a 0 = 0) (ha : StrictMono a) (hb0 : b 0 = 0) {c : ℝ}
    (h_close : ∀ i : Fin (k + 2), |b i - a i| ≤ c) {x : ℝ} (hx0 : 0 ≤ x) :
    |pwLinearHalfLine k a b x - x| ≤ c := by
  rcases le_or_gt (a (Fin.last (k + 1))) x with hx_ge | hx_lt
  · rw [pwLinearHalfLine_eq_of_ge_last ha hb0 hx_ge,
      show b (Fin.last (k + 1)) + (x - a (Fin.last (k + 1))) - x =
        b (Fin.last (k + 1)) - a (Fin.last (k + 1)) by ring]
    exact h_close (Fin.last (k + 1))
  · obtain ⟨m, hm_ge, hm_lt⟩ := exists_mem_Ico_of_lt_last ha0 hx0 hx_lt
    rw [pwLinearHalfLine_eq_on_Icc ha hb0 m hm_ge hm_lt.le]
    let α : ℝ := (x - a m.castSucc) / (a m.succ - a m.castSucc)
    have hden : 0 < a m.succ - a m.castSucc := sub_pos.mpr (ha m.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm_ge) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hm_lt.le _)
    have hid : b m.castSucc +
        (b m.succ - b m.castSucc) / (a m.succ - a m.castSucc) * (x - a m.castSucc) - x =
        (1 - α) * (b m.castSucc - a m.castSucc) + α * (b m.succ - a m.succ) := by
      dsimp only [α]; field_simp [hden.ne']; ring
    rw [hid]
    calc |(1 - α) * (b m.castSucc - a m.castSucc) + α * (b m.succ - a m.succ)|
      _ ≤ (1 - α) * |b m.castSucc - a m.castSucc| + α * |b m.succ - a m.succ| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * c + α * c := add_le_add
        (mul_le_mul_of_nonneg_left (h_close m.castSucc) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (h_close m.succ) hα0)
      _ = c := by ring

private noncomputable def pwLinearTimeChange {k : ℕ} {a b : Fin (k + 2) → ℝ}
    (ha0 : a 0 = 0) (ha : StrictMono a) (hb0 : b 0 = 0) (hb : StrictMono b) :
    SkorokhodSpace.TimeChange := by
  have hnn : ∀ {u v : Fin (k + 2) → ℝ}, u 0 = 0 → StrictMono u → v 0 = 0 → StrictMono v →
      ∀ t : ℝ≥0, 0 ≤ pwLinearHalfLine k u v (t : ℝ) := fun {u v} hu0 hu hv0 hv t ↦ by
    have h0 : pwLinearHalfLine k u v 0 = 0 := by
      have hge : u ((0 : Fin (k + 1)).castSucc) ≤ 0 := by rw [Fin.castSucc_zero, hu0]
      have hle : 0 ≤ u ((0 : Fin (k + 1)).succ) := by
        rw [← hu0]; exact hu.monotone (Fin.zero_le _)
      simpa [Fin.castSucc_zero, hu0, hv0] using pwLinearHalfLine_eq_on_Icc hu hv0 0 hge hle
    exact h0.symm.trans_le (monotone_pwLinearHalfLine k hu hv (NNReal.coe_nonneg t))
  let f : ℝ≥0 → ℝ≥0 := fun t ↦ Real.toNNReal (pwLinearHalfLine k a b (t : ℝ))
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ Real.toNNReal (pwLinearHalfLine k b a (t : ℝ))
  have hf_mono : Monotone f := fun _ _ hst ↦
    Real.toNNReal_mono (monotone_pwLinearHalfLine k ha hb (NNReal.coe_le_coe.mpr hst))
  have hg_mono : Monotone g := fun _ _ hst ↦
    Real.toNNReal_mono (monotone_pwLinearHalfLine k hb ha (NNReal.coe_le_coe.mpr hst))
  have hfg : ∀ t, g (f t) = t := fun t ↦ NNReal.coe_injective <| by
    dsimp only [f, g]
    rw [Real.coe_toNNReal _ (hnn hb0 hb ha0 ha _), Real.coe_toNNReal _ (hnn ha0 ha hb0 hb t),
      pwLinearHalfLine_left_inv ha0 ha hb0 hb (NNReal.coe_nonneg t)]
  have hgf : ∀ t, f (g t) = t := fun t ↦ NNReal.coe_injective <| by
    dsimp only [f, g]
    rw [Real.coe_toNNReal _ (hnn ha0 ha hb0 hb _), Real.coe_toNNReal _ (hnn hb0 hb ha0 ha t),
      pwLinearHalfLine_left_inv hb0 hb ha0 ha (NNReal.coe_nonneg t)]
  exact { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf
          map_rel_iff' := fun {s t} ↦
            ⟨fun h ↦ by simpa [hfg s, hfg t] using hg_mono h, fun h ↦ hf_mono h⟩ }

/-! ### Coupled discrete increments and Skorokhod weak convergence -/

private lemma ceil_mul_le_iff_le_floor_mul {τ t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (⌈τ / ε⌉₊ : ℝ) * ε ≤ t ↔ τ ≤ (⌊t / ε⌋₊ : ℝ) * ε := by
  have h1 : (⌈τ / ε⌉₊ : ℝ) * ε ≤ t ↔ (⌈τ / ε⌉₊ : ℝ) ≤ t / ε := (le_div_iff₀ hε).symm
  have h2 : (⌈τ / ε⌉₊ : ℝ) ≤ t / ε ↔ ⌈τ / ε⌉₊ ≤ ⌊t / ε⌋₊ :=
    (Nat.le_floor_iff (div_nonneg ht hε.le)).symm
  rw [h1, h2, Nat.ceil_le, div_le_iff₀ hε]

private noncomputable def coupledDiscIncrements (ε : ℝ) (j : ℕ) (ω : ℕ → ℝ≥0) : ℕ :=
  if 0 < ε then
    canPoissonCount (Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε)) ω -
      canPoissonCount (Real.toNNReal ((j : ℝ) * ε)) ω
  else 0

private lemma sum_coupledDiscIncrements {ε : ℝ} (hε : 0 < ε) (n : ℕ) (ω : ℕ → ℝ≥0) :
    ∑ j ∈ Finset.range n, coupledDiscIncrements ε j ω =
      canPoissonCount (Real.toNNReal ((n : ℝ) * ε)) ω := by
  induction n with
  | zero => simp [(isCadlagPoissonProcess_canPoissonCount one_pos).zero_at_zero ω]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; simp only [coupledDiscIncrements, hε, ↓reduceIte]
    exact Nat.add_sub_of_le <| (isCadlagPoissonProcess_canPoissonCount one_pos).monotone ω <|
      Real.toNNReal_mono (by push_cast; linarith)

private lemma iIndepFun_coupledDiscIncrements {lam : ℝ≥0} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε) :
    iIndepFun (coupledDiscIncrements ε) (canPoissonMeasure lam) := by
  have hgrid : Monotone (fun j : ℕ ↦ Real.toNNReal ((j : ℝ) * ε)) := fun _ _ hij ↦
    Real.toNNReal_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hε.le)
  exact ((isCadlagPoissonProcess_canPoissonCount hlam).hasIndepIncrements.nat hgrid).congr
    fun _ ↦ Eventually.of_forall fun _ ↦ by simp [coupledDiscIncrements, hε]

private lemma hasLaw_coupledDiscIncrements {lam : ℝ≥0} (hlam : 0 < lam) {ε : ℝ} (hε : 0 < ε)
    (j : ℕ) :
    HasLaw (coupledDiscIncrements ε j) (poissonMeasure (Real.toNNReal (ε * (lam : ℝ))))
      (canPoissonMeasure lam) := by
  have hle : Real.toNNReal ((j : ℝ) * ε) ≤ Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε) :=
    Real.toNNReal_mono (by push_cast; linarith)
  have hrate : lam * (Real.toNNReal (((j + 1 : ℕ) : ℝ) * ε) - Real.toNNReal ((j : ℝ) * ε)) =
      Real.toNNReal (ε * (lam : ℝ)) := NNReal.coe_injective <| by
    rw [NNReal.coe_mul, NNReal.coe_sub hle, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    push_cast; ring
  have hsub := (isCadlagPoissonProcess_canPoissonCount hlam).hasLaw_sub hle
  rw [hrate] at hsub
  exact hsub.congr (Eventually.of_forall fun _ ↦ by simp [coupledDiscIncrements, hε])

private lemma exists_timeChange_coupled_lt {ω : ℕ → ℝ≥0}
    (hω : Tendsto (fun n ↦ arrival canInterarrival n ω) atTop atTop)
    (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ γ : SkorokhodSpace.TimeChange,
      SkorokhodSpace.timeDistortion γ T < δ ∧
      ∀ t ≤ T, canPoissonCount (γ t) ω =
        ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, coupledDiscIncrements ε j ω := by
  let m : ℕ := canPoissonCount T ω
  let τ : Fin (m + 2) → ℝ := fun i ↦ (arrival canInterarrival i.1 ω : ℝ)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_mono : StrictMono τ := fun _ _ hij ↦
    NNReal.coe_lt_coe.mpr (strictMono_arrival_canInterarrival ω hij)
  have hT_lt : (T : ℝ) < τ (Fin.last (m + 1)) := by
    change (T : ℝ) < (arrival canInterarrival (m + 1) ω : ℝ)
    dsimp only [m]; rw [canPoissonCount_def]
    exact NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hω T)
  let gap : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (m + 1) ↦ τ j.succ - τ j.castSucc
  have hgap_pos : 0 < gap :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      fun j _ ↦ sub_pos.mpr (hτ_mono j.castSucc_lt_succ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (half_pos hgap_pos))] with ε ⟨hε_pos, hε_lt⟩
  let s : Fin (m + 2) → ℝ := fun i ↦ (⌈τ i / ε⌉₊ : ℝ) * ε
  have hs0 : s 0 = 0 := by simp [s, hτ0]
  have hs_ge : ∀ i : Fin (m + 2), τ i ≤ s i := fun i ↦
    (div_le_iff₀ hε_pos).mp (Nat.le_ceil (τ i / ε))
  have hs_lt : ∀ i : Fin (m + 2), s i < τ i + ε := fun i ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ τ i from hτ0 ▸ hτ_mono.monotone (Fin.zero_le i)) with h0 | hpos
    · simp [s, ← h0, hε_pos]
    · have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hpos hε_pos).le) hε_pos
      rwa [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hmul
  have hs_mono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have hgap_j : gap ≤ τ j.succ - τ j.castSucc :=
      Finset.inf'_le (fun j : Fin (m + 1) ↦ τ j.succ - τ j.castSucc) (Finset.mem_univ j)
    linarith [hs_lt j.castSucc, hs_ge j.succ, hε_lt.trans_le (min_le_right _ _)]
  have h_close : ∀ i : Fin (m + 2), |τ i - s i| ≤ ε := fun i ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs_ge i))]; linarith [hs_lt i]
  let γ : SkorokhodSpace.TimeChange := pwLinearTimeChange hs0 hs_mono hτ0 hτ_mono
  refine ⟨γ, ?_, fun t ht ↦ ?_⟩
  · refine (SkorokhodSpace.timeDistortion_le fun t _ ↦ ?_).trans_lt
      (hε_lt.trans_le (min_le_left _ _))
    have h0 : pwLinearHalfLine m s τ 0 = 0 := by
      have hge : s ((0 : Fin (m + 1)).castSucc) ≤ 0 := by rw [Fin.castSucc_zero, hs0]
      have hle : 0 ≤ s ((0 : Fin (m + 1)).succ) := by
        rw [← hs0]; exact hs_mono.monotone (Fin.zero_le _)
      simpa [Fin.castSucc_zero, hs0, hτ0] using pwLinearHalfLine_eq_on_Icc hs_mono hτ0 0 hge hle
    have hγ_coe : (γ t : ℝ) = pwLinearHalfLine m s τ (t : ℝ) :=
      Real.coe_toNNReal _
        (h0.symm.trans_le (monotone_pwLinearHalfLine m hs_mono hτ_mono (NNReal.coe_nonneg t)))
    rw [hγ_coe]
    exact pwLinearHalfLine_sub_self_abs_le hs0 hs_mono hτ0 h_close (NNReal.coe_nonneg t)
  · rw [sum_coupledDiscIncrements hε_pos]
    obtain ⟨j, hj_ge, hj_lt⟩ := exists_mem_Ico_of_lt_last hs0 (NNReal.coe_nonneg t)
      ((NNReal.coe_le_coe.mpr ht).trans_lt (hT_lt.trans_le (hs_ge (Fin.last (m + 1)))))
    have hmaps := pwLinearHalfLine_maps_Ico hs_mono hτ_mono hτ0 j hj_ge hj_lt
    have hγt_coe : (γ t : ℝ) = pwLinearHalfLine m s τ (t : ℝ) :=
      Real.coe_toNNReal _
        ((show 0 ≤ τ j.castSucc from hτ0 ▸ hτ_mono.monotone (Fin.zero_le _)).trans hmaps.1)
    have h1 : canPoissonCount (γ t) ω = j.1 := by
      rw [canPoissonCount_def]
      exact (renewalCountNat_eq_iff hω).mpr
        ⟨NNReal.coe_le_coe.mp (hγt_coe ▸ hmaps.1), NNReal.coe_lt_coe.mp (hγt_coe ▸ hmaps.2)⟩
    have hfl_ge : τ j.castSucc ≤ (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε :=
      (ceil_mul_le_iff_le_floor_mul (NNReal.coe_nonneg t) hε_pos).mp hj_ge
    have hfl_lt : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε < τ j.succ := by
      by_contra! hge
      exact not_le_of_gt hj_lt
        ((ceil_mul_le_iff_le_floor_mul (NNReal.coe_nonneg t) hε_pos).mpr hge)
    let u : ℝ≥0 := Real.toNNReal ((⌊(t : ℝ) / ε⌋₊ : ℝ) * ε)
    have hu_coe : (u : ℝ) = (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε := Real.coe_toNNReal _ (by positivity)
    have hu_ge : arrival canInterarrival j.1 ω ≤ u := by
      rw [← NNReal.coe_le_coe, hu_coe]; exact hfl_ge
    have hu_lt : u < arrival canInterarrival (j.1 + 1) ω := by
      rw [← NNReal.coe_lt_coe, hu_coe]; exact hfl_lt
    have h2 : canPoissonCount u ω = j.1 := by
      rw [canPoissonCount_def]; exact (renewalCountNat_eq_iff hω).mpr ⟨hu_ge, hu_lt⟩
    exact h1.trans h2.symm

private lemma ae_tendsto_coupled_rescaledSumPath {lam : ℝ≥0} (hlam : 0 < lam) :
    ∀ᵐ ω ∂canPoissonMeasure lam,
      Tendsto (fun ε : ℝ ↦ rescaledSumPath (coupledDiscIncrements ε) ε ω) (𝓝[>] 0)
        (𝓝 (poissonSkorokhodPath canPoissonCount
          (isCadlagPoissonProcess_canPoissonCount hlam).isCadlag ω)) := by
  filter_upwards [ae_tendsto_arrival_canInterarrival hlam] with ω hω
  rw [SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]; intro T δ hδ
  filter_upwards [self_mem_nhdsWithin, exists_timeChange_coupled_lt hω T hδ]
    with ε hε ⟨γ, htd, heq⟩
  exact ⟨γ, max_lt htd ((SkorokhodSpace.distSupAt_le (c := 0) fun t ht ↦ by
    simp [rescaledSumPath_apply_of_pos _ hε, heq t ht]).trans_lt hδ)⟩

private lemma ae_tendsto_coupled_rescaledDirPath {lam : ℝ≥0} (hlam : 0 < lam) (z : ℤˣ) :
    ∀ᵐ ω ∂canPoissonMeasure lam,
      Tendsto (fun ε : ℝ ↦ rescaledDirPath (coupledDiscIncrements ε) z ε ω) (𝓝[>] 0)
        (𝓝 (telegraphDirPath canPoissonCount
          (isCadlagPoissonProcess_canPoissonCount hlam).isCadlag z ω)) := by
  filter_upwards [ae_tendsto_arrival_canInterarrival hlam] with ω hω
  rw [SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]; intro T δ hδ
  filter_upwards [self_mem_nhdsWithin, exists_timeChange_coupled_lt hω T hδ]
    with ε hε ⟨γ, htd, heq⟩
  exact ⟨γ, max_lt htd ((SkorokhodSpace.distSupAt_le (c := 0) fun t ht ↦ by
    simp [rescaledDirPath_apply_of_pos _ _ hε, maDir_eq_neg_one_pow_sum,
      maDirContinuous_def, heq t ht]).trans_lt hδ)⟩

private lemma tendsto_coupled_rescaledPosPath {lam : ℝ≥0} (hlam : 0 < lam) (y : ℝ) (z : ℤˣ)
    (ω : ℕ → ℝ≥0) :
    Tendsto (fun ε : ℝ ↦ rescaledPosPath (coupledDiscIncrements ε) y z ε ω) (𝓝[>] 0)
      (𝓝 (telegraphPosPath canPoissonCount
        (isCadlagPoissonProcess_canPoissonCount hlam).isCadlag y z ω)) := by
  have hproc := isCadlagPoissonProcess_canPoissonCount hlam
  refine SkorokhodSpace.tendsto_of_uniformOn_Iic fun T δ hδ ↦ ?_
  let C : ℝ := 2 * (canPoissonCount T ω : ℝ) + 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hC_pos)] with ε ⟨hε_pos, hε_lt⟩ t ht
  simp only [rescaledPosPath_apply_of_pos _ _ _ hε_pos, telegraphPosPath_apply, telegraphPos_def,
    maPos_eq_sub_mul_maAdditive, Real.dist_eq]
  let n : ℕ := ⌊(t : ℝ) / ε⌋₊
  have hn_le : (n : ℝ) * ε ≤ (t : ℝ) :=
    (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hε_pos.le))
  have ht_lt : (t : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := by
    have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t : ℝ) / ε)) hε_pos
    rw [div_mul_cancel₀ _ hε_pos.ne'] at hmul; exact_mod_cast hmul
  have hsum_add : (maAdditive (coupledDiscIncrements ε) n ω : ℝ) =
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (canPoissonCount (Real.toNNReal ((j : ℝ) * ε)) ω) := by
    simp only [maAdditive_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : (-1 : ℤ) ^ (maState (coupledDiscIncrements ε) j ω).val =
        (-1 : ℤ) ^ (∑ i ∈ Finset.range j, coupledDiscIncrements ε i ω) := by
      have h := congr_arg Units.val
        (neg_one_unitsInt_pow_zmod4 (∑ i ∈ Finset.range j, coupledDiscIncrements ε i ω))
      simpa only [maState_def, neg_one_pow_unitsInt] using h
    rw [hm, sum_coupledDiscIncrements hε_pos]; push_cast; rfl
  have hint_step := abs_sum_mul_sub_integral_neg_one_pow_le (hproc.monotone ω) (hproc.isCadlag ω)
    hε_pos n
  have hint1 := intervalIntegrable_neg_one_pow (hproc.isCadlag ω) 0 ((n : ℝ) * ε)
  have hint2 := intervalIntegrable_neg_one_pow (hproc.isCadlag ω) ((n : ℝ) * ε) (t : ℝ)
  have htail :
      |∫ s in ((n : ℝ) * ε)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)| ≤ ε := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun _ _ ↦ by simp).trans ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hn_le)]; push_cast at ht_lt; linarith
  have hy_err : |ε * (⌊y / ε⌋ : ℝ) - y| < ε := by
    have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / ε)) hε_pos.le
    have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / ε)) hε_pos
    rw [mul_div_cancel₀ _ hε_pos.ne'] at hm1 hm2
    rw [abs_of_nonpos (by linarith)]; linarith
  have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
  have htele_split : telegraphProcess canPoissonCount t ω =
      (∫ s in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)) +
        ∫ s in ((n : ℝ) * ε)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω) :=
    (telegraphProcess_def canPoissonCount t ω).trans
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hcount_le : ((canPoissonCount (Real.toNNReal ((n : ℝ) * ε)) ω -
      canPoissonCount 0 ω : ℕ) : ℝ) ≤ (canPoissonCount T ω : ℝ) := by
    exact_mod_cast (Nat.sub_le _ _).trans
      (hproc.monotone ω ((Real.toNNReal_le_iff_le_coe.mpr hn_le).trans ht))
  have hmain_err : |ε * (maAdditive (coupledDiscIncrements ε) n ω : ℝ) -
      ∫ s in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)| ≤
      2 * ε * (canPoissonCount T ω : ℝ) := by rw [hsum_add]; exact hint_step.trans (by gcongr)
  change |ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (coupledDiscIncrements ε) n ω : ℤ) : ℝ) -
    (y - ((z : ℤ) : ℝ) * telegraphProcess canPoissonCount t ω)| < δ
  rw [show ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (coupledDiscIncrements ε) n ω : ℤ) : ℝ) -
      (y - ((z : ℤ) : ℝ) * telegraphProcess canPoissonCount t ω) =
      (ε * (⌊y / ε⌋ : ℝ) - y) - ((z : ℤ) : ℝ) *
        ((ε * (maAdditive (coupledDiscIncrements ε) n ω : ℝ) -
          ∫ s in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)) -
          ∫ s in ((n : ℝ) * ε)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)) by
    rw [htele_split]; push_cast; ring]
  calc |(ε * (⌊y / ε⌋ : ℝ) - y) - ((z : ℤ) : ℝ) *
        ((ε * (maAdditive (coupledDiscIncrements ε) n ω : ℝ) -
          ∫ s in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)) -
          ∫ s in ((n : ℝ) * ε)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω))|
    _ ≤ |ε * (⌊y / ε⌋ : ℝ) - y| + |((z : ℤ) : ℝ)| *
        (|ε * (maAdditive (coupledDiscIncrements ε) n ω : ℝ) -
          ∫ s in (0 : ℝ)..((n : ℝ) * ε), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)| +
          |∫ s in ((n : ℝ) * ε)..(t : ℝ), (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)|) := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ < ε + 1 * (2 * ε * (canPoissonCount T ω : ℝ) + ε) := by rw [hz_abs]; linarith
    _ = C * ε := by dsimp only [C]; ring
    _ < δ := by rwa [mul_comm, ← lt_div_iff₀ hC_pos]

private lemma map_skorokhod_eq_of_identDistrib_path {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ} {lam : ℝ≥0}
    (h₁ : IsCadlagPoissonProcess P₁ N₁ lam) (h₂ : IsCadlagPoissonProcess P₂ N₂ lam)
    {Φ₁ : Ω₁ → SkorokhodSpace ℝ} {Φ₂ : Ω₂ → SkorokhodSpace ℝ}
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) {ψ : ℝ≥0 → (ℝ≥0 → ℕ) → ℝ}
    (hψ : ∀ t, Measurable (ψ t))
    (heq₁ : ∀ ω t, Φ₁ ω t = ψ t (fun s ↦ N₁ s ω))
    (heq₂ : ∀ ω t, Φ₂ ω t = ψ t (fun s ↦ N₂ s ω)) :
    P₁.map Φ₁ = P₂.map Φ₂ := by
  have _ := h₁.isProbabilityMeasure; have _ := h₂.isProbabilityMeasure
  refine SkorokhodSpace.measure_eq_of_map_eval fun n t ↦ ?_
  have hev : Measurable (fun x : SkorokhodSpace ℝ ↦ fun i : Fin n ↦ x (t i)) :=
    measurable_pi_iff.mpr fun i ↦ SkorokhodSpace.measurable_eval (t i)
  rw [Measure.map_map hev hΦ₁, Measure.map_map hev hΦ₂]
  have hc := ((h₁.identDistrib_path h₂).comp
    (measurable_pi_iff.mpr fun i : Fin n ↦ hψ (t i))).map_eq
  simpa only [Function.comp_def, heq₁, heq₂] using hc

section ClassicalScalingLimits

variable {Ω' : Type*} {Ω : ℝ → Type*} [∀ ε, MeasurableSpace (Ω ε)]
  {P : (ε : ℝ) → Measure (Ω ε)} [∀ ε, IsProbabilityMeasure (P ε)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N_disc : (ε : ℝ) → ℕ → Ω ε → ℕ} {N : ℝ≥0 → Ω' → ℕ} {lam : ℝ≥0}

private lemma map_seq_eq_infinitePi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : ℕ → α → ℕ} {θ : ℝ≥0}
    (hInd : iIndepFun M μ) (hLaw : ∀ j, HasLaw (M j) (poissonMeasure θ) μ) :
    μ.map (fun ω j ↦ M j ω) = Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure θ) := by
  have _ : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  rw [hInd.map_fun_eq_infinitePi_map₀' fun j ↦ (hLaw j).aemeasurable]
  exact congr_arg Measure.infinitePi (funext fun j ↦ (hLaw j).map_eq)

private lemma tendstoInDistribution_transfer_poisson (hlam : 0 < lam)
    (hInd : ∀ ε, 0 < ε → iIndepFun (N_disc ε) (P ε))
    (hLaw : ∀ ε, 0 < ε → ∀ j,
      HasLaw (N_disc ε j) (poissonMeasure (Real.toNNReal (ε * (lam : ℝ)))) (P ε))
    {G : ℝ → (ℕ → ℕ) → SkorokhodSpace ℝ} {F : (ε : ℝ) → Ω ε → SkorokhodSpace ℝ}
    (hF_eq : ∀ ε ω, F ε ω = G ε (fun j ↦ N_disc ε j ω))
    (hG_pos : ∀ ε, 0 < ε → Measurable (G ε))
    (hG_nonpos : ∀ ε, ¬ 0 < ε → G ε = fun _ ↦ 0)
    {Z_can : (ℕ → ℝ≥0) → SkorokhodSpace ℝ} {Z : Ω' → SkorokhodSpace ℝ}
    (hZ : Measurable Z) (hZ_can : Measurable Z_can)
    (hmap_Z : (canPoissonMeasure lam).map Z_can = P'.map Z)
    (h_can : ∀ᵐ ω ∂canPoissonMeasure lam,
      Tendsto (fun ε : ℝ ↦ G ε (fun j ↦ coupledDiscIncrements ε j ω)) (𝓝[>] 0) (𝓝 (Z_can ω))) :
    TendstoInDistribution F (𝓝[>] 0) Z P P' := by
  have _ := isProbabilityMeasure_canPoissonMeasure hlam
  have haem_seq : ∀ ε, 0 < ε → AEMeasurable (fun ω j ↦ N_disc ε j ω) (P ε) :=
    fun ε hε ↦ aemeasurable_pi_iff.mpr fun j ↦ (hLaw ε hε j).aemeasurable
  have haem_can : ∀ ε, 0 < ε →
      AEMeasurable (fun ω j ↦ coupledDiscIncrements ε j ω) (canPoissonMeasure lam) :=
    fun ε hε ↦
      aemeasurable_pi_iff.mpr fun j ↦ (hasLaw_coupledDiscIncrements hlam hε j).aemeasurable
  have hF_aem : ∀ ε : ℝ, AEMeasurable (F ε) (P ε) := fun ε ↦ by
    rw [show F ε = fun ω ↦ G ε (fun j ↦ N_disc ε j ω) from funext (hF_eq ε)]
    by_cases hε : 0 < ε
    · exact (hG_pos ε hε).comp_aemeasurable (haem_seq ε hε)
    · simp [hG_nonpos ε hε]
  have hcan_aem : ∀ ε : ℝ,
      AEMeasurable (fun ω ↦ G ε (fun j ↦ coupledDiscIncrements ε j ω)) (canPoissonMeasure lam) :=
    fun ε ↦ by
      by_cases hε : 0 < ε
      · exact (hG_pos ε hε).comp_aemeasurable (haem_can ε hε)
      · simp [hG_nonpos ε hε]
  have hcan_dist := tendstoInDistribution_of_ae_tendsto hcan_aem hZ_can.aemeasurable h_can
  refine ⟨hF_aem, hZ.aemeasurable, ?_⟩
  have hlim_eq : (⟨(canPoissonMeasure lam).map Z_can, inferInstance⟩ :
      ProbabilityMeasure (SkorokhodSpace ℝ)) = ⟨P'.map Z, inferInstance⟩ := Subtype.ext hmap_Z
  rw [← hlim_eq]
  refine hcan_dist.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine Subtype.ext ?_
  change ((canPoissonMeasure lam).map ((G ε) ∘ fun ω j ↦ coupledDiscIncrements ε j ω)) =
    (P ε).map (F ε)
  rw [show F ε = (G ε) ∘ fun ω j ↦ N_disc ε j ω from funext (hF_eq ε),
    ← AEMeasurable.map_map_of_aemeasurable (hG_pos ε hε).aemeasurable (haem_can ε hε),
    ← AEMeasurable.map_map_of_aemeasurable (hG_pos ε hε).aemeasurable (haem_seq ε hε),
    map_seq_eq_infinitePi (iIndepFun_coupledDiscIncrements hlam hε)
      (hasLaw_coupledDiscIncrements hlam hε),
    map_seq_eq_infinitePi (hInd ε hε) (hLaw ε hε)]

/-- Classical scaling limit: as `ε → 0⁺`, the rescaled cumulative Poisson count paths
`t ↦ S_{⌊t / ε⌋}^ε` converge in distribution in `ProbabilityTheory.SkorokhodSpace ℝ` to a
rate-`lam` Poisson counting process `N`. -/
theorem tendstoInDistribution_rescaledSumPath (hlam : 0 < lam)
    (hInd : ∀ ε, 0 < ε → iIndepFun (N_disc ε) (P ε))
    (hLaw : ∀ ε, 0 < ε → ∀ j,
      HasLaw (N_disc ε j) (poissonMeasure (Real.toNNReal (ε * (lam : ℝ)))) (P ε))
    (hN : IsCadlagPoissonProcess P' N lam) :
    TendstoInDistribution (fun ε ↦ rescaledSumPath (N_disc ε) ε) (𝓝[>] 0)
      (poissonSkorokhodPath N hN.isCadlag) P P' := by
  have hcan := isCadlagPoissonProcess_canPoissonCount hlam
  refine tendstoInDistribution_transfer_poisson hlam hInd hLaw
    (G := fun ε seq ↦ rescaledSumPath (fun j w ↦ w j) ε seq)
    (fun ε ω ↦ by
      by_cases hε : 0 < ε
      · ext t; simp [rescaledSumPath_apply_of_pos _ hε]
      · simp [rescaledSumPath_of_not_pos _ hε])
    (fun ε _ ↦ measurable_rescaledSumPath (fun j ↦ measurable_pi_apply j) ε)
    (fun ε hε ↦ funext fun _ ↦ by simp [rescaledSumPath_of_not_pos _ hε])
    (measurable_poissonSkorokhodPath hN.measurable_eval hN.isCadlag)
    (measurable_poissonSkorokhodPath hcan.measurable_eval hcan.isCadlag)
    (map_skorokhod_eq_of_identDistrib_path hcan hN
      (measurable_poissonSkorokhodPath hcan.measurable_eval hcan.isCadlag)
      (measurable_poissonSkorokhodPath hN.measurable_eval hN.isCadlag)
      (ψ := fun t p ↦ (p t : ℝ))
      (fun t ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp (measurable_pi_apply t))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp))
    ?_
  filter_upwards [ae_tendsto_coupled_rescaledSumPath hlam] with ω hω
  refine hω.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  ext t; simp [rescaledSumPath_apply_of_pos _ hε]

/-- Classical scaling limit: as `ε → 0⁺`, the rescaled chirality paths `t ↦ Z_{⌊t / ε⌋}^ε`
converge in distribution in `ProbabilityTheory.SkorokhodSpace ℝ` to `t ↦ (-1)^(N_t) * z`. -/
theorem tendstoInDistribution_rescaledDirPath (hlam : 0 < lam)
    (hInd : ∀ ε, 0 < ε → iIndepFun (N_disc ε) (P ε))
    (hLaw : ∀ ε, 0 < ε → ∀ j,
      HasLaw (N_disc ε j) (poissonMeasure (Real.toNNReal (ε * (lam : ℝ)))) (P ε))
    (hN : IsCadlagPoissonProcess P' N lam) (z : ℤˣ) :
    TendstoInDistribution (fun ε ↦ rescaledDirPath (N_disc ε) z ε) (𝓝[>] 0)
      (telegraphDirPath N hN.isCadlag z) P P' := by
  have hcan := isCadlagPoissonProcess_canPoissonCount hlam
  refine tendstoInDistribution_transfer_poisson hlam hInd hLaw
    (G := fun ε seq ↦ rescaledDirPath (fun j w ↦ w j) z ε seq)
    (fun ε ω ↦ by
      by_cases hε : 0 < ε
      · ext t; simp [rescaledDirPath_apply_of_pos _ _ hε, maDir_eq_neg_one_pow_sum]
      · simp [rescaledDirPath_of_not_pos _ _ hε])
    (fun ε _ ↦ measurable_rescaledDirPath (fun j ↦ measurable_pi_apply j) z ε)
    (fun ε hε ↦ funext fun _ ↦ by simp [rescaledDirPath_of_not_pos _ _ hε])
    (measurable_telegraphDirPath hN.measurable_eval hN.isCadlag z)
    (measurable_telegraphDirPath hcan.measurable_eval hcan.isCadlag z)
    (map_skorokhod_eq_of_identDistrib_path hcan hN
      (measurable_telegraphDirPath hcan.measurable_eval hcan.isCadlag z)
      (measurable_telegraphDirPath hN.measurable_eval hN.isCadlag z)
      (ψ := fun t p ↦ ((((-1 : ℤˣ) ^ (p t) * z : ℤˣ) : ℤ) : ℝ))
      (fun t ↦ (Measurable.of_discrete
        (f := fun k : ℕ ↦ ((((-1 : ℤˣ) ^ k * z : ℤˣ) : ℤ) : ℝ))).comp (measurable_pi_apply t))
      (fun _ _ ↦ by simp [maDirContinuous_def]) (fun _ _ ↦ by simp [maDirContinuous_def]))
    ?_
  filter_upwards [ae_tendsto_coupled_rescaledDirPath hlam z] with ω hω
  refine hω.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  ext t; simp [rescaledDirPath_apply_of_pos _ _ hε, maDir_eq_neg_one_pow_sum]

/-- Classical scaling limit: as `ε → 0⁺`, the rescaled telegraph position paths
`t ↦ ε * X_{⌊t / ε⌋}^ε` converge in distribution in `ProbabilityTheory.SkorokhodSpace ℝ` to
`t ↦ y - z * ∫_0^t (-1)^(N_s) ds`. -/
theorem tendstoInDistribution_rescaledPosPath (hlam : 0 < lam)
    (hInd : ∀ ε, 0 < ε → iIndepFun (N_disc ε) (P ε))
    (hLaw : ∀ ε, 0 < ε → ∀ j,
      HasLaw (N_disc ε j) (poissonMeasure (Real.toNNReal (ε * (lam : ℝ)))) (P ε))
    (hN : IsCadlagPoissonProcess P' N lam) (y : ℝ) (z : ℤˣ) :
    TendstoInDistribution (fun ε ↦ rescaledPosPath (N_disc ε) y z ε) (𝓝[>] 0)
      (telegraphPosPath N hN.isCadlag y z) P P' := by
  have hcan := isCadlagPoissonProcess_canPoissonCount hlam
  refine tendstoInDistribution_transfer_poisson hlam hInd hLaw
    (G := fun ε seq ↦ rescaledPosPath (fun j w ↦ w j) y z ε seq)
    (fun ε ω ↦ by
      by_cases hε : 0 < ε
      · ext t
        simp [rescaledPosPath_apply_of_pos _ _ _ hε, maPos_def, maDir_eq_neg_one_pow_sum]
      · simp [rescaledPosPath_of_not_pos _ _ _ hε])
    (fun ε _ ↦ measurable_rescaledPosPath (fun j ↦ measurable_pi_apply j) y z ε)
    (fun ε hε ↦ funext fun _ ↦ by simp [rescaledPosPath_of_not_pos _ _ _ hε])
    (measurable_telegraphPosPath hN y z)
    (measurable_telegraphPosPath hcan y z)
    (map_skorokhod_eq_of_identDistrib_path hcan hN
      (measurable_telegraphPosPath hcan y z) (measurable_telegraphPosPath hN y z)
      (ψ := fun t p ↦ y - ((z : ℤ) : ℝ) * pathTelegraph t p)
      (fun t ↦ measurable_const.sub (measurable_const.mul (measurable_pathTelegraph t)))
      (fun ω t ↦ by simp [telegraphPosPath_apply, telegraphPos_def,
        telegraphProcess_eq_pathTelegraph hcan t ω])
      (fun ω t ↦ by simp [telegraphPosPath_apply, telegraphPos_def,
        telegraphProcess_eq_pathTelegraph hN t ω]))
    ?_
  refine Eventually.of_forall fun ω ↦ (tendsto_coupled_rescaledPosPath hlam y z ω).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  ext t; simp [rescaledPosPath_apply_of_pos _ _ _ hε, maPos_def, maDir_eq_neg_one_pow_sum]

end ClassicalScalingLimits

end Papers.arxiv_2510_12038
