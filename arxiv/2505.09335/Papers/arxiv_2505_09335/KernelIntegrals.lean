module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Huabing Li, "Boundedness and
   norm of certain p-adic Hardy-Littlewood-Pólya-type operators", arXiv:2505.09335 (v7),
   https://arxiv.org/abs/2505.09335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09335.Defs

/-!
# p-adic Ball/Sphere Volumes, Power Integrals, and Kernel Bounds

This module develops the $p$-adic ball and sphere measure infrastructure, multiplicative scaling
laws for `padicHaar`, convergence criteria and closed-form evaluations for $p$-adic power
integrals and slices of the Hardy--Littlewood--Pólya kernel, and the uniform supremum estimate
used throughout the boundedness and norm characterization of $H_{\lambda, \mu, \nu}$.

## Main declarations

* `padicBall`, `padicSphere`: $p$-adic balls $\{x \in \mathbb{Q}_p \mid \lvert x \rvert_p \le p^k\}$
  and spheres $\{x \in \mathbb{Q}_p \mid \lvert x \rvert_p = p^k\}$, identified with
  `TauCeti.valuationBall` and `TauCeti.valuationSphere` and equipped with Haar measure formulas
  and shell decompositions.
* `padicHaar_map_mulLeft`, `lintegral_comp_mul_left_padicHaar`,
  `integral_comp_mul_left_padicHaar`: multiplicative scaling $x \mapsto ax$ ($a \ne 0$) for
  `padicHaar`.
* `lintegral_norm_rpow_ball`, `integrableOn_norm_rpow_ball_iff`, `setIntegral_norm_rpow_ball`,
  `lintegral_norm_rpow_ge`, `integrableOn_norm_rpow_ge_iff`, `setIntegral_norm_rpow_ge`: exact
  criteria and values for $\int \lvert x \rvert_p^s\,dx$ on balls and exterior regions, together
  with `weightedPadicMeasure` norms of power-cutoff test functions and universal non-integrability
  of global power laws $\lvert x \rvert_p^s$ on $\mathbb{Q}_p^*$.
* `hlpKernelConst`, `integrable_hlpKernel_left_iff`, `integral_hlpKernel_left`,
  `lintegral_hlpKernel_left`: convergence criterion, scaling identity, and exact evaluation for
  slices of `hlpKernel`.
* `hlpKernel_le_one_of_nonneg`, `hlpKernel_le_rpow`, `lemma_sup_hlpKernel`: pointwise and supremum
  bounds for `hlpKernel`.

## Source correspondence

* `HLP-p-adic.tex`, Section 1 (`HLP-p-adic.tex:152-162`: definitions and Haar measures of
  $B_\gamma$ and $S_\gamma$).
* `HLP-p-adic.tex`, Section 2 (Lemma 2.5 and Remark 2.6 at `HLP-p-adic.tex:314-340`:
  `integrable_hlpKernel_left_iff`, `integral_hlpKernel_left`, `integral_hlpKernel_left_scaling`;
  Lemma 2.7 at `HLP-p-adic.tex:342-359`: `lemma_sup_hlpKernel`).
-/

public section

open Filter MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2505_09335

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans prime_one_lt_real

private lemma prime_ne_zero_ennreal : (p : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private lemma one_sub_prime_inv_pos : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ prime_one_lt_real)

private lemma ennreal_one_sub_prime_inv :
    (1 - (p : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - (p : ℝ)⁻¹) := by
  have hinv_le : (p : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [ENNReal.ofReal_sub _ (inv_nonneg.mpr prime_pos_real.le), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos prime_pos_real, ENNReal.ofReal_natCast]

private lemma ennreal_nat_zpow_eq_ofReal (k : ℤ) :
    (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
  have hp_pos : (0 : ℝ) < p := prime_pos_real
  cases k with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, ENNReal.ofReal_pow hp_pos.le,
        ENNReal.ofReal_natCast]
  | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc,
        ENNReal.ofReal_inv_of_pos (pow_pos hp_pos _), ENNReal.ofReal_pow hp_pos.le,
        ENNReal.ofReal_natCast]

private lemma rpow_intCast_mul (k : ℤ) (s : ℝ) :
    ((p : ℝ) ^ k) ^ s = (p : ℝ) ^ ((k : ℝ) * s) := by
  rw [← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_mul prime_pos_real.le]

end Helpers

/-! ### p-adic Valuation Balls, Valuation Spheres, and Haar Volumes -/

section ValuationBallsAndSpheres

variable (p : ℕ) [Fact p.Prime]

/-- The $p$-adic ball $\{x \in \mathbb{Q}_p \mid \lvert x \rvert_p \le p^k\}$ of radius $p^k$. -/
@[expose] def padicBall (k : ℤ) : Set ℚ_[p] := {x : ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ k}

/-- Defining formula for `padicBall`. -/
theorem padicBall_def (k : ℤ) :
    padicBall p k = {x : ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ k} :=
  rfl

/-- The $p$-adic sphere $\{x \in \mathbb{Q}_p \mid \lvert x \rvert_p = p^k\}$ of radius $p^k$. -/
@[expose] def padicSphere (k : ℤ) : Set ℚ_[p] := {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ k}

/-- Defining formula for `padicSphere`. -/
theorem padicSphere_def (k : ℤ) :
    padicSphere p k = {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ k} :=
  rfl

variable {p}

/-- Membership characterization of `padicBall p k`. -/
@[simp, grind =]
theorem mem_padicBall_iff {k : ℤ} {x : ℚ_[p]} :
    x ∈ padicBall p k ↔ ‖x‖ ≤ (p : ℝ) ^ k :=
  Iff.rfl

/-- Membership characterization of `padicSphere p k`. -/
@[simp, grind =]
theorem mem_padicSphere_iff {k : ℤ} {x : ℚ_[p]} :
    x ∈ padicSphere p k ↔ ‖x‖ = (p : ℝ) ^ k :=
  Iff.rfl

private lemma coe_normalizedAbsoluteValue (x : ℚ_[p]) :
    ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ) = ‖x‖ := by
  rw [show ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ) =
      ((TauCeti.normalizedAbsoluteValue ℚ_[p] x : ℝ≥0) : ℝ) from rfl,
    _root_.Padic.normalizedAbsoluteValue_eq_nnnorm p x, coe_nnNorm]

/-- Identification of `padicBall p k` with `TauCeti.valuationBall ℚ_[p] (-k)`. -/
theorem padicBall_eq_valuationBall (k : ℤ) :
    padicBall p k = TauCeti.valuationBall ℚ_[p] (-k) := by
  ext x
  rw [mem_padicBall_iff, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg,
    _root_.Padic.natCard_residueField p, ← NNRat.cast_le (K := ℝ),
    coe_normalizedAbsoluteValue, NNRat.cast_zpow, NNRat.cast_natCast]

/-- Identification of `padicSphere p k` with `TauCeti.valuationSphere ℚ_[p] (-k)`. -/
theorem padicSphere_eq_valuationSphere (k : ℤ) :
    padicSphere p k = TauCeti.valuationSphere ℚ_[p] (-k) := by
  ext x
  rw [mem_padicSphere_iff, TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, neg_neg,
    _root_.Padic.natCard_residueField p, ← NNRat.cast_inj (α := ℝ),
    coe_normalizedAbsoluteValue, NNRat.cast_zpow, NNRat.cast_natCast]

/-- Zero belongs to every `padicBall p k`. -/
theorem zero_mem_padicBall (k : ℤ) : (0 : ℚ_[p]) ∈ padicBall p k := by
  rw [mem_padicBall_iff, norm_zero]
  exact (zpow_pos prime_pos_real k).le

/-- Zero does not belong to any `padicSphere p k`. -/
theorem zero_notMem_padicSphere (k : ℤ) : (0 : ℚ_[p]) ∉ padicSphere p k := by
  rw [mem_padicSphere_iff, norm_zero]
  exact (zpow_pos prime_pos_real k).ne

/-- Every element of `padicSphere p k` is nonzero. -/
theorem ne_zero_of_mem_padicSphere {k : ℤ} {x : ℚ_[p]} (hx : x ∈ padicSphere p k) : x ≠ 0 := by
  rintro rfl
  exact zero_notMem_padicSphere k hx

/-- `padicBall p` is monotone in the exponent $k \in \mathbb{Z}$. -/
theorem padicBall_mono : Monotone (padicBall p) := by
  intro m n hmn x hx
  rw [mem_padicBall_iff] at hx ⊢
  exact hx.trans ((zpow_le_zpow_iff_right₀ prime_one_lt_real).mpr hmn)

/-- Every $p$-adic sphere `padicSphere p k` is contained in `padicBall p k`. -/
theorem padicSphere_subset_padicBall (k : ℤ) : padicSphere p k ⊆ padicBall p k := by
  intro x hx
  rw [mem_padicBall_iff, mem_padicSphere_iff.mp hx]

/-- Decomposition of a $p$-adic sphere as a difference of balls:
$S_k = B_k \setminus B_{k - 1}$. -/
theorem padicSphere_eq_sdiff (k : ℤ) :
    padicSphere p k = padicBall p k \ padicBall p (k - 1) := by
  rw [padicSphere_eq_valuationSphere, padicBall_eq_valuationBall, padicBall_eq_valuationBall,
    TauCeti.valuationSphere_eq_sdiff, show -k + 1 = -(k - 1) by ring]

/-- Distinct $p$-adic spheres `padicSphere p m` and `padicSphere p n` are disjoint. -/
theorem pairwiseDisjoint_padicSphere : Pairwise (Function.onFun Disjoint (padicSphere p)) := by
  intro m n hmn
  refine disjoint_left.mpr fun x hm hn ↦ hmn ?_
  rw [mem_padicSphere_iff] at hm hn
  exact (zpow_right_strictMono₀ prime_one_lt_real).injective (hm.symm.trans hn)

/-- The canonical element $p^{-k} \in \mathbb{Q}_p$ lies in `padicSphere p k`. -/
theorem zpow_mem_padicSphere (k : ℤ) : ((p : ℚ_[p]) ^ (-k)) ∈ padicSphere p k := by
  rw [mem_padicSphere_iff, Padic.norm_p_zpow, neg_neg]

/-- Every $p$-adic sphere `padicSphere p k` is nonempty. -/
theorem padicSphere_nonempty (k : ℤ) : (padicSphere p k).Nonempty :=
  ⟨(p : ℚ_[p]) ^ (-k), zpow_mem_padicSphere k⟩

/-- Every nonzero $x \in \mathbb{Q}_p^*$ has norm $\lvert x \rvert_p = p^k$ for some
$k \in \mathbb{Z}$. -/
theorem exists_eq_zpow_norm_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = (p : ℝ) ^ k :=
  ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩

/-- Every nonzero $x \in \mathbb{Q}_p^*$ lies in `padicSphere p (-x.valuation)`. -/
theorem mem_padicSphere_neg_valuation {x : ℚ_[p]} (hx : x ≠ 0) :
    x ∈ padicSphere p (-x.valuation) :=
  Padic.norm_eq_zpow_neg_valuation hx

/-- Discreteness of $p$-adic norms:
$p^m < \lvert x \rvert_p \iff p^{m+1} \le \lvert x \rvert_p$. -/
theorem zpow_lt_norm_iff_succ_le (x : ℚ_[p]) (m : ℤ) :
    (p : ℝ) ^ m < ‖x‖ ↔ (p : ℝ) ^ (m + 1) ≤ ‖x‖ := by
  have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x m).not
  rwa [not_le, not_lt] at h

/-- Partition of $\mathbb{Q}_p^* = \{0\}^c$ into all valuation spheres $S_k$
($k \in \mathbb{Z}$). -/
theorem compl_zero_eq_iUnion_padicSphere :
    ({(0 : ℚ_[p])}ᶜ) = ⋃ k : ℤ, padicSphere p k := by
  ext x
  simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, mem_padicSphere_iff]
  refine ⟨exists_eq_zpow_norm_of_ne_zero, ?_⟩
  rintro ⟨k, hk⟩ rfl
  rw [norm_zero] at hk
  exact (zpow_pos prime_pos_real k).ne hk

/-- Partition of $B_m \setminus \{0\}$ into spheres $S_{m - n}$ ($n \in \mathbb{N}$). -/
theorem ball_sdiff_zero_eq_iUnion (m : ℤ) :
    (padicBall p m \ {0}) = ⋃ n : ℕ, padicSphere p (m - n) := by
  ext x
  simp only [Set.mem_sdiff, mem_iUnion, mem_padicSphere_iff]
  constructor
  · rintro ⟨hxle, hx0⟩
    rw [mem_padicBall_iff] at hxle
    obtain ⟨k, hk⟩ := exists_eq_zpow_norm_of_ne_zero hx0
    rw [hk, zpow_le_zpow_iff_right₀ prime_one_lt_real] at hxle
    refine ⟨(m - k).toNat, ?_⟩
    rw [hk, show m - ((m - k).toNat : ℤ) = k by omega]
  · rintro ⟨n, hn⟩
    refine ⟨?_, ?_⟩
    · rw [mem_padicBall_iff, hn, zpow_le_zpow_iff_right₀ prime_one_lt_real]
      omega
    · intro hx0
      rw [mem_singleton_iff.mp hx0, norm_zero] at hn
      exact (zpow_pos prime_pos_real _).ne hn

/-- Equality between $\{x \in \mathbb{Q}_p \mid p^m < \lvert x \rvert_p\}$ and
$\{x \in \mathbb{Q}_p \mid p^{m+1} \le \lvert x \rvert_p\}$. -/
theorem setOf_zpow_lt_norm_eq_ge_succ (m : ℤ) :
    {x : ℚ_[p] | (p : ℝ) ^ m < ‖x‖} = {x : ℚ_[p] | (p : ℝ) ^ (m + 1) ≤ ‖x‖} := by
  ext x
  exact zpow_lt_norm_iff_succ_le x m

/-- Partition of $\{x \in \mathbb{Q}_p \mid p^m < \lvert x \rvert_p\}$ into spheres
$S_{m + 1 + n}$ ($n \in \mathbb{N}$). -/
theorem compl_ball_eq_iUnion (m : ℤ) :
    {x : ℚ_[p] | (p : ℝ) ^ m < ‖x‖} = ⋃ n : ℕ, padicSphere p (m + 1 + n) := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_padicSphere_iff]
  constructor
  · intro hxlt
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hxlt
      exact not_lt_of_ge (zpow_pos prime_pos_real m).le hxlt
    obtain ⟨k, hk⟩ := exists_eq_zpow_norm_of_ne_zero hx0
    rw [hk, zpow_lt_zpow_iff_right₀ prime_one_lt_real] at hxlt
    refine ⟨(k - (m + 1)).toNat, ?_⟩
    rw [hk, show m + 1 + ((k - (m + 1)).toNat : ℤ) = k by omega]
  · rintro ⟨n, hn⟩
    rw [hn, zpow_lt_zpow_iff_right₀ prime_one_lt_real]
    omega

/-- Partition of $\{x \in \mathbb{Q}_p \mid p^m \le \lvert x \rvert_p\}$ into spheres
$S_{m + n}$ ($n \in \mathbb{N}$). -/
theorem ge_zpow_eq_iUnion (m : ℤ) :
    {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖} = ⋃ n : ℕ, padicSphere p (m + n) := by
  have hsub : {x : ℚ_[p] | (p : ℝ) ^ (m - 1) < ‖x‖} = {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖} := by
    simpa [sub_add_cancel] using setOf_zpow_lt_norm_eq_ge_succ (p := p) (m - 1)
  rw [← hsub, compl_ball_eq_iUnion (m - 1)]
  simp only [sub_add_cancel]

/-- Characterization of $B_0 \setminus \{0\}$ as
$\{x \in \mathbb{Q}_p \mid x \ne 0 \land \lvert x \rvert_p \le 1\}$. -/
theorem padicBall_zero_sdiff_zero_eq :
    padicBall p 0 \ {0} = {x : ℚ_[p] | x ≠ 0 ∧ ‖x‖ ≤ 1} := by
  ext x
  simp [and_comm]

/-- Partition of $\{x \in \mathbb{Q}_p \mid 1 \le \lvert x \rvert_p\}$ into spheres
$S_n$ ($n \in \mathbb{N}$). -/
theorem ge_one_eq_iUnion :
    {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} = ⋃ n : ℕ, padicSphere p n := by
  simpa using ge_zpow_eq_iUnion (p := p) 0

/-- Scaling a ball membership condition by $a \in \mathbb{Q}_p^*$ shifts the radius exponent. -/
theorem mul_mem_padicBall_iff {a x : ℚ_[p]} {k m : ℤ} (ha : ‖a‖ = (p : ℝ) ^ k) :
    a * x ∈ padicBall p m ↔ x ∈ padicBall p (m - k) := by
  rw [mem_padicBall_iff, mem_padicBall_iff, norm_mul, ha,
    ← le_div_iff₀' (zpow_pos prime_pos_real k), zpow_sub₀ prime_pos_real.ne']

section Measures

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Every $p$-adic ball `padicBall p k` is Borel measurable. -/
theorem measurableSet_padicBall (k : ℤ) : MeasurableSet (padicBall p k) :=
  continuous_norm.measurable measurableSet_Iic

/-- Every $p$-adic sphere `padicSphere p k` is Borel measurable. -/
theorem measurableSet_padicSphere (k : ℤ) : MeasurableSet (padicSphere p k) :=
  continuous_norm.measurable (measurableSet_singleton _)

/-- Every punctured $p$-adic ball `padicBall p m \ {0}` is Borel measurable. -/
theorem measurableSet_padicBall_sdiff_zero (m : ℤ) :
    MeasurableSet (padicBall p m \ {0}) :=
  MeasurableSet.diff (measurableSet_padicBall m) (measurableSet_singleton _)

/-- Every exterior set $\{x \in \mathbb{Q}_p \mid p^m \le \lvert x \rvert_p\}$ is Borel
measurable. -/
theorem measurableSet_ge_zpow (m : ℤ) :
    MeasurableSet {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖} :=
  continuous_norm.measurable measurableSet_Ici

/-- Exact Haar volume of a $p$-adic ball: $\mu(B_k) = p^k$. -/
theorem padicHaar_padicBall (k : ℤ) :
    padicHaar p (padicBall p k) = (p : ℝ≥0∞) ^ k := by
  rw [padicHaar_def, padicBall_eq_valuationBall, TauCeti.localAddHaar_valuationBall,
    _root_.Padic.natCard_residueField p, neg_neg]

/-- Real-valued Haar volume of a $p$-adic ball: $\mu(B_k) = p^k$. -/
theorem padicHaar_real_padicBall (k : ℤ) :
    (padicHaar p).real (padicBall p k) = (p : ℝ) ^ k := by
  rw [Measure.real, padicHaar_padicBall, ennreal_nat_zpow_eq_ofReal,
    ENNReal.toReal_ofReal (zpow_pos prime_pos_real k).le]

/-- Every $p$-adic ball `padicBall p k` has finite Haar measure. -/
theorem padicHaar_padicBall_ne_top (k : ℤ) :
    padicHaar p (padicBall p k) ≠ ∞ := by
  rw [padicHaar_padicBall]
  exact ENNReal.zpow_ne_top prime_ne_zero_ennreal (ENNReal.natCast_ne_top p) k

/-- Exact Haar volume of a $p$-adic sphere: $\mu(S_k) = (1 - p^{-1})\, p^k$. -/
theorem padicHaar_padicSphere (k : ℤ) :
    padicHaar p (padicSphere p k) = (1 - (p : ℝ≥0∞)⁻¹) * (p : ℝ≥0∞) ^ k := by
  rw [padicHaar_def, padicSphere_eq_valuationSphere, TauCeti.localAddHaar_valuationSphere,
    _root_.Padic.natCard_residueField p, neg_neg]

/-- Real-valued Haar volume of a $p$-adic sphere: $\mu(S_k) = (1 - p^{-1})\, p^k$. -/
theorem padicHaar_real_padicSphere (k : ℤ) :
    (padicHaar p).real (padicSphere p k) = (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ k := by
  have hinv_le : (p : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  rw [Measure.real, padicHaar_padicSphere, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ennreal_nat_zpow_eq_ofReal,
    ENNReal.toReal_ofReal (zpow_pos prime_pos_real k).le]

/-- Every $p$-adic sphere `padicSphere p k` has strictly positive Haar measure. -/
theorem padicHaar_padicSphere_pos (k : ℤ) :
    0 < padicHaar p (padicSphere p k) := by
  rw [padicHaar_padicSphere]
  have h1 : (p : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact ENNReal.mul_pos (tsub_pos_of_lt h1).ne'
    (ENNReal.zpow_pos prime_ne_zero_ennreal (ENNReal.natCast_ne_top p) k).ne'

/-- Every $p$-adic sphere `padicSphere p k` has finite Haar measure. -/
theorem padicHaar_padicSphere_ne_top (k : ℤ) :
    padicHaar p (padicSphere p k) ≠ ∞ := by
  rw [padicHaar_padicSphere]
  exact ENNReal.mul_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
    (ENNReal.zpow_ne_top prime_ne_zero_ennreal (ENNReal.natCast_ne_top p) k)

/-- Removing $\{0\}$ from a set does not change the restriction of `padicHaar p`. -/
theorem padicHaar_restrict_sdiff_zero (E : Set ℚ_[p]) :
    (padicHaar p).restrict (E \ {0}) = (padicHaar p).restrict E := by
  have h_ae : ∀ᵐ x ∂((padicHaar p).restrict E), x ∈ ({(0 : ℚ_[p])}ᶜ : Set ℚ_[p]) := by
    rw [ae_iff]
    simp
  rw [Set.sdiff_eq, inter_comm,
    ← Measure.restrict_restrict (MeasurableSet.compl (measurableSet_singleton (0 : ℚ_[p])))]
  exact Measure.restrict_eq_self_of_ae_mem h_ae

end Measures

end ValuationBallsAndSpheres

/-! ### Multiplicative Scaling for `padicHaar` -/

section MultiplicativeScaling

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Scaling `padicHaar p` under pushforward by $x \mapsto a x$ ($a \ne 0$):
$\mu((x \mapsto a x)^{-1}(\cdot)) = \lvert a \rvert_p^{-1}\,\mu$. -/
theorem padicHaar_map_mulLeft {a : ℚ_[p]} (ha : a ≠ 0) :
    (padicHaar p).map (fun x ↦ a * x) = ENNReal.ofReal ‖a‖⁻¹ • padicHaar p := by
  refine Measure.ext fun s hs ↦ ?_
  have hmeas : Measurable (fun x : ℚ_[p] ↦ a * x) := measurable_const_mul a
  have hpre : (fun x : ℚ_[p] ↦ a * x) ⁻¹' s = a⁻¹ • s := by
    ext x
    simp only [mem_preimage, mem_smul_set, smul_eq_mul]
    refine ⟨fun hx ↦ ⟨a * x, hx, ?_⟩, ?_⟩
    · rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · rintro ⟨y, hy, rfl⟩
      rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hnorm : (TauCeti.normalizedAbsoluteValue ℚ_[p] a⁻¹ : ℝ≥0∞) = ENNReal.ofReal ‖a‖⁻¹ := by
    have h := _root_.Padic.normalizedAbsoluteValue_eq_nnnorm p a⁻¹
    change ((TauCeti.normalizedAbsoluteValue ℚ_[p] a⁻¹ : ℝ≥0) : ℝ≥0∞) = _
    rw [h, nnNorm_inv, ENNReal.coe_inv (nnNorm_ne_zero_iff.mpr ha),
      ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr ha), ← eNorm_eq_nnNorm, ← ofReal_norm]
  rw [Measure.map_apply hmeas hs, hpre, padicHaar_def,
    TauCeti.addHaar_smul_of_isNonarchimedeanLocalField, ← padicHaar_def, hnorm, smul_apply,
    smul_eq_mul]

/-- Change of variables in `lintegral` under $x \mapsto a x$ ($a \ne 0$). -/
theorem lintegral_comp_mul_left_padicHaar {a : ℚ_[p]} (ha : a ≠ 0) (g : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x, g (a * x) ∂(padicHaar p) = ENNReal.ofReal ‖a‖⁻¹ * ∫⁻ x, g x ∂(padicHaar p) := by
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := MeasurableEquiv.mulLeft₀ a ha
  change ∫⁻ x, g (e x) ∂(padicHaar p) = _
  rw [← lintegral_map_equiv g e, show (e : ℚ_[p] → ℚ_[p]) = fun x ↦ a * x from rfl,
    padicHaar_map_mulLeft ha, lintegral_smul_measure, smul_eq_mul]

/-- Change of variables in `lintegral` by substituting $x = a t$ ($a \ne 0$). -/
theorem lintegral_padicHaar_eq_norm_mul_comp_mul_left {a : ℚ_[p]} (ha : a ≠ 0)
    (g : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x, g x ∂(padicHaar p) = ENNReal.ofReal ‖a‖ * ∫⁻ t, g (a * t) ∂(padicHaar p) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [lintegral_comp_mul_left_padicHaar ha g, ← mul_assoc, ENNReal.ofReal_inv_of_pos ha0,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Change of variables in Bochner integration under $x \mapsto a x$ ($a \ne 0$). -/
theorem integral_comp_mul_left_padicHaar {a : ℚ_[p]} (ha : a ≠ 0) (f : ℚ_[p] → ℝ) :
    ∫ x, f (a * x) ∂(padicHaar p) = ‖a‖⁻¹ * ∫ x, f x ∂(padicHaar p) := by
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := MeasurableEquiv.mulLeft₀ a ha
  change ∫ x, f (e x) ∂(padicHaar p) = _
  rw [← integral_map_equiv e f, show (e : ℚ_[p] → ℚ_[p]) = fun x ↦ a * x from rfl,
    padicHaar_map_mulLeft ha, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg a)), smul_eq_mul]

/-- Change of variables in Bochner integration by substituting $x = a t$ ($a \ne 0$). -/
theorem integral_padicHaar_eq_norm_mul_comp_mul_left {a : ℚ_[p]} (ha : a ≠ 0) (f : ℚ_[p] → ℝ) :
    ∫ x, f x ∂(padicHaar p) = ‖a‖ * ∫ t, f (a * t) ∂(padicHaar p) := by
  have ha0 : ‖a‖ ≠ 0 := (norm_pos_iff.mpr ha).ne'
  rw [integral_comp_mul_left_padicHaar ha f, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]

/-- Equivalence of `padicHaar p`-integrability under $x \mapsto a x$ ($a \ne 0$). -/
theorem integrable_comp_mul_left_padicHaar_iff {a : ℚ_[p]} (ha : a ≠ 0) (f : ℚ_[p] → ℝ) :
    Integrable (fun x ↦ f (a * x)) (padicHaar p) ↔ Integrable f (padicHaar p) := by
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := MeasurableEquiv.mulLeft₀ a ha
  change Integrable (f ∘ e) (padicHaar p) ↔ Integrable f (padicHaar p)
  rw [← e.measurableEmbedding.integrable_map_iff,
    show (e : ℚ_[p] → ℚ_[p]) = fun x ↦ a * x from rfl, padicHaar_map_mulLeft ha]
  have hc0 : ENNReal.ofReal ‖a‖⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr ha))).ne'
  exact integrable_smul_measure hc0 ENNReal.ofReal_ne_top

/-- Change of variables for set Lebesgue integrals under $x = a t$ ($a \ne 0$). -/
theorem setLIntegral_comp_mul_left_padicHaar {a : ℚ_[p]} (ha : a ≠ 0)
    {S : Set ℚ_[p]} (hS : MeasurableSet S) (g : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x in S, g x ∂(padicHaar p) =
      ENNReal.ofReal ‖a‖ * ∫⁻ t in {t : ℚ_[p] | a * t ∈ S}, g (a * t) ∂(padicHaar p) := by
  have hS_pre : MeasurableSet {t : ℚ_[p] | a * t ∈ S} :=
    hS.preimage (measurable_const_mul a)
  rw [← lintegral_indicator hS, lintegral_padicHaar_eq_norm_mul_comp_mul_left ha,
    ← lintegral_indicator hS_pre]
  rfl

/-- Change of variables for set Bochner integrals under $x = a t$ ($a \ne 0$). -/
theorem setIntegral_comp_mul_left_padicHaar {a : ℚ_[p]} (ha : a ≠ 0)
    {S : Set ℚ_[p]} (hS : MeasurableSet S) (f : ℚ_[p] → ℝ) :
    ∫ x in S, f x ∂(padicHaar p) =
      ‖a‖ * ∫ t in {t : ℚ_[p] | a * t ∈ S}, f (a * t) ∂(padicHaar p) := by
  have hS_pre : MeasurableSet {t : ℚ_[p] | a * t ∈ S} :=
    hS.preimage (measurable_const_mul a)
  rw [← integral_indicator hS, integral_padicHaar_eq_norm_mul_comp_mul_left ha,
    ← integral_indicator hS_pre]
  rfl

end MultiplicativeScaling

/-! ### Power Integrals on Balls, Exterior Regions, and Weighted Test Functions -/

section PowerIntegrals

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma lintegral_norm_rpow_sphere (s : ℝ) (k : ℤ) :
    ∫⁻ x in padicSphere p k, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((k : ℝ) * (s + 1))) := by
  have hconst : ∀ x ∈ padicSphere p k,
      ENNReal.ofReal (‖x‖ ^ s) = ENNReal.ofReal (((p : ℝ) ^ k) ^ s) := fun x hx ↦ by
    rw [mem_padicSphere_iff.mp hx]
  rw [setLIntegral_congr_fun (measurableSet_padicSphere (p := p) k) hconst, setLIntegral_const,
    padicHaar_padicSphere, ennreal_one_sub_prime_inv, ennreal_nat_zpow_eq_ofReal,
    ← ENNReal.ofReal_mul one_sub_prime_inv_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_pos prime_pos_real k).le s)]
  congr 1
  rw [rpow_intCast_mul, ← Real.rpow_intCast (p : ℝ) k, ← mul_assoc,
    mul_comm (((p : ℝ) ^ ((k : ℝ) * s))) (1 - (p : ℝ)⁻¹), mul_assoc,
    ← Real.rpow_add prime_pos_real]
  congr 2
  ring

private lemma lintegral_norm_rpow_ball_tsum (s : ℝ) (m : ℤ) :
    ∫⁻ x in padicBall p m \ {0}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ∑' n : ℕ, ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) *
        ((p : ℝ) ^ (-(s + 1))) ^ n) := by
  let S : ℕ → Set ℚ_[p] := fun n ↦ padicSphere p (m - n)
  have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_padicSphere (p := p) (m - n)
  have hdisj : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ hab ↦ pairwiseDisjoint_padicSphere (by omega)
  rw [ball_sdiff_zero_eq_iUnion, lintegral_iUnion hS_meas hdisj]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_norm_rpow_sphere]
  congr 1
  have hrpow : (p : ℝ) ^ (((m - n : ℤ) : ℝ) * (s + 1)) =
      (p : ℝ) ^ ((m : ℝ) * (s + 1)) * ((p : ℝ) ^ (-(s + 1))) ^ n := by
    push_cast
    rw [sub_mul, sub_eq_add_neg, Real.rpow_add prime_pos_real, ← mul_neg,
      ← Real.rpow_natCast ((p : ℝ) ^ (-(s + 1))) n, ← Real.rpow_mul prime_pos_real.le,
      mul_comm (n : ℝ) (-(s + 1))]
  rw [hrpow, mul_assoc]

private lemma lintegral_norm_rpow_ge_tsum (s : ℝ) (m : ℤ) :
    ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ∑' n : ℕ, ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) *
        ((p : ℝ) ^ (s + 1)) ^ n) := by
  let S : ℕ → Set ℚ_[p] := fun n ↦ padicSphere p (m + n)
  have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_padicSphere (p := p) (m + n)
  have hdisj : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ hab ↦ pairwiseDisjoint_padicSphere (by omega)
  rw [ge_zpow_eq_iUnion, lintegral_iUnion hS_meas hdisj]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_norm_rpow_sphere]
  congr 1
  have hrpow : (p : ℝ) ^ (((m + n : ℤ) : ℝ) * (s + 1)) =
      (p : ℝ) ^ ((m : ℝ) * (s + 1)) * ((p : ℝ) ^ (s + 1)) ^ n := by
    push_cast
    rw [add_mul, Real.rpow_add prime_pos_real,
      ← Real.rpow_natCast ((p : ℝ) ^ (s + 1)) n, ← Real.rpow_mul prime_pos_real.le,
      mul_comm (n : ℝ)]
  rw [hrpow, mul_assoc]

/-- Exact Lebesgue integral of $\lvert x \rvert_p^s$ over $B_m \setminus \{0\}$ when
$s > -1$. -/
theorem lintegral_norm_rpow_ball {s : ℝ} (hs : -1 < s) (m : ℤ) :
    ∫⁻ x in padicBall p m \ {0}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) /
        (1 - (p : ℝ) ^ (-(s + 1)))) := by
  have hr_nn : 0 ≤ (p : ℝ) ^ (-(s + 1)) := Real.rpow_nonneg prime_pos_real.le _
  have hr_lt : (p : ℝ) ^ (-(s + 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith)
  have hsum : Summable (fun n : ℕ ↦ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) *
      ((p : ℝ) ^ (-(s + 1))) ^ n) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  rw [lintegral_norm_rpow_ball_tsum,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦
      mul_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _))
        (pow_nonneg hr_nn n)) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]

/-- Divergence of $\int_{B_m \setminus \{0\}} \lvert x \rvert_p^s\,dx = \infty$ when
$s \le -1$. -/
theorem lintegral_norm_rpow_ball_eq_top {s : ℝ} (hs : s ≤ -1) (m : ℤ) :
    ∫⁻ x in padicBall p m \ {0}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) = ∞ := by
  let c : ℝ := (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1))
  have hc_pos : 0 < c := mul_pos one_sub_prime_inv_pos (Real.rpow_pos_of_pos prime_pos_real _)
  have hr_ge : 1 ≤ (p : ℝ) ^ (-(s + 1)) := Real.one_le_rpow prime_one_lt_real.le (by linarith)
  rw [lintegral_norm_rpow_ball_tsum]
  have htop : (∑' _ : ℕ, ENNReal.ofReal c) ≤
      ∑' n : ℕ, ENNReal.ofReal (c * ((p : ℝ) ^ (-(s + 1))) ^ n) :=
    tsum_le_tsum fun n ↦
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hr_ge))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc_pos).ne', top_le_iff] at htop
  exact htop

/-- Integrability criterion for $\lvert x \rvert_p^s$ on $B_m \setminus \{0\}$: integrable iff
$s > -1$. -/
theorem integrableOn_norm_rpow_ball_iff (s : ℝ) (m : ℤ) :
    IntegrableOn (fun x : ℚ_[p] ↦ ‖x‖ ^ s) (padicBall p m \ {0}) (padicHaar p) ↔ -1 < s := by
  have hmeas : AEStronglyMeasurable (fun x : ℚ_[p] ↦ ‖x‖ ^ s)
      ((padicHaar p).restrict (padicBall p m \ {0})) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  have heq : ∫⁻ x in padicBall p m \ {0}, ‖‖x‖ ^ s‖ₑ ∂(padicHaar p) =
      ∫⁻ x in padicBall p m \ {0}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) := by
    refine setLIntegral_congr_fun (measurableSet_padicBall_sdiff_zero (p := p) m) fun x _ ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]
  refine ⟨fun hint ↦ ?_, fun hs ↦ ⟨hmeas, ?_⟩⟩
  · by_contra! hs
    have hlt := hint.hasFiniteIntegral
    rw [HasFiniteIntegral, heq, lintegral_norm_rpow_ball_eq_top hs m] at hlt
    exact hlt.ne rfl
  · rw [HasFiniteIntegral, heq, lintegral_norm_rpow_ball hs m]
    exact ENNReal.ofReal_lt_top

/-- Exact Bochner integral of $\lvert x \rvert_p^s$ over $B_m \setminus \{0\}$ when
$s > -1$. -/
theorem setIntegral_norm_rpow_ball {s : ℝ} (hs : -1 < s) (m : ℤ) :
    ∫ x in padicBall p m \ {0}, ‖x‖ ^ s ∂(padicHaar p) =
      (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) / (1 - (p : ℝ) ^ (-(s + 1))) := by
  have hnn : 0 ≤ᵐ[(padicHaar p).restrict (padicBall p m \ {0})] fun x : ℚ_[p] ↦ ‖x‖ ^ s :=
    .of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) s
  have hmeas : AEStronglyMeasurable (fun x : ℚ_[p] ↦ ‖x‖ ^ s)
      ((padicHaar p).restrict (padicBall p m \ {0})) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  have hden : 0 < 1 - (p : ℝ) ^ (-(s + 1)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  have hrhs_nn : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) /
      (1 - (p : ℝ) ^ (-(s + 1))) :=
    div_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _)) hden.le
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_norm_rpow_ball hs m,
    ENNReal.toReal_ofReal hrhs_nn]

/-- Exact Lebesgue integral of $\lvert x \rvert_p^s$ over $\{x \in \mathbb{Q}_p \mid p^m \le
\lvert x \rvert_p\}$ when $s < -1$. -/
theorem lintegral_norm_rpow_ge {s : ℝ} (hs : s < -1) (m : ℤ) :
    ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) /
        (1 - (p : ℝ) ^ (s + 1))) := by
  have hr_nn : 0 ≤ (p : ℝ) ^ (s + 1) := Real.rpow_nonneg prime_pos_real.le _
  have hr_lt : (p : ℝ) ^ (s + 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith)
  have hsum : Summable (fun n : ℕ ↦ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) *
      ((p : ℝ) ^ (s + 1)) ^ n) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left _
  rw [lintegral_norm_rpow_ge_tsum,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦
      mul_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _))
        (pow_nonneg hr_nn n)) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt, div_eq_mul_inv]

/-- Divergence of $\int_{\lvert x \rvert_p \ge p^m} \lvert x \rvert_p^s\,dx = \infty$ when
$s \ge -1$. -/
theorem lintegral_norm_rpow_ge_eq_top {s : ℝ} (hs : -1 ≤ s) (m : ℤ) :
    ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) = ∞ := by
  let c : ℝ := (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1))
  have hc_pos : 0 < c := mul_pos one_sub_prime_inv_pos (Real.rpow_pos_of_pos prime_pos_real _)
  have hr_ge : 1 ≤ (p : ℝ) ^ (s + 1) := Real.one_le_rpow prime_one_lt_real.le (by linarith)
  rw [lintegral_norm_rpow_ge_tsum]
  have htop : (∑' _ : ℕ, ENNReal.ofReal c) ≤
      ∑' n : ℕ, ENNReal.ofReal (c * ((p : ℝ) ^ (s + 1)) ^ n) :=
    tsum_le_tsum fun n ↦
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hr_ge))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc_pos).ne', top_le_iff] at htop
  exact htop

/-- Integrability criterion for $\lvert x \rvert_p^s$ on
$\{x \in \mathbb{Q}_p \mid p^m \le \lvert x \rvert_p\}$: integrable iff $s < -1$. -/
theorem integrableOn_norm_rpow_ge_iff (s : ℝ) (m : ℤ) :
    IntegrableOn (fun x : ℚ_[p] ↦ ‖x‖ ^ s)
      {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖} (padicHaar p) ↔ s < -1 := by
  have hmeas : AEStronglyMeasurable (fun x : ℚ_[p] ↦ ‖x‖ ^ s)
      ((padicHaar p).restrict {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  have heq : ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}, ‖‖x‖ ^ s‖ₑ ∂(padicHaar p) =
      ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) := by
    refine setLIntegral_congr_fun (measurableSet_ge_zpow (p := p) m) fun x _ ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]
  refine ⟨fun hint ↦ ?_, fun hs ↦ ⟨hmeas, ?_⟩⟩
  · by_contra! hs
    have hlt := hint.hasFiniteIntegral
    rw [HasFiniteIntegral, heq, lintegral_norm_rpow_ge_eq_top hs m] at hlt
    exact hlt.ne rfl
  · rw [HasFiniteIntegral, heq, lintegral_norm_rpow_ge hs m]
    exact ENNReal.ofReal_lt_top

/-- Exact Bochner integral of $\lvert x \rvert_p^s$ over
$\{x \in \mathbb{Q}_p \mid p^m \le \lvert x \rvert_p\}$ when $s < -1$. -/
theorem setIntegral_norm_rpow_ge {s : ℝ} (hs : s < -1) (m : ℤ) :
    ∫ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}, ‖x‖ ^ s ∂(padicHaar p) =
      (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) / (1 - (p : ℝ) ^ (s + 1)) := by
  have hnn : 0 ≤ᵐ[(padicHaar p).restrict {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}]
      fun x : ℚ_[p] ↦ ‖x‖ ^ s :=
    .of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) s
  have hmeas : AEStronglyMeasurable (fun x : ℚ_[p] ↦ ‖x‖ ^ s)
      ((padicHaar p).restrict {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  have hden : 0 < 1 - (p : ℝ) ^ (s + 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  have hrhs_nn : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (s + 1)) /
      (1 - (p : ℝ) ^ (s + 1)) :=
    div_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _)) hden.le
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_norm_rpow_ge hs m,
    ENNReal.toReal_ofReal hrhs_nn]

/-- Specialization of `lintegral_norm_rpow_ball` at $m = 0$ ($B_0 \setminus \{0\}$). -/
theorem lintegral_norm_rpow_unitBall {s : ℝ} (hs : -1 < s) :
    ∫⁻ x in padicBall p 0 \ {0}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(s + 1)))) := by
  simpa using lintegral_norm_rpow_ball (p := p) hs 0

/-- Specialization of `setIntegral_norm_rpow_ball` at $m = 0$ ($B_0 \setminus \{0\}$). -/
theorem setIntegral_norm_rpow_unitBall {s : ℝ} (hs : -1 < s) :
    ∫ x in padicBall p 0 \ {0}, ‖x‖ ^ s ∂(padicHaar p) =
      (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(s + 1))) := by
  simpa using setIntegral_norm_rpow_ball (p := p) hs 0

/-- Specialization of `lintegral_norm_rpow_ge` at $m = 0$ ($\{x \mid 1 \le \lvert x \rvert_p\}$). -/
theorem lintegral_norm_rpow_ge_one {s : ℝ} (hs : s < -1) :
    ∫⁻ x in {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}, ENNReal.ofReal (‖x‖ ^ s) ∂(padicHaar p) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (s + 1))) := by
  simpa using lintegral_norm_rpow_ge (p := p) hs 0

/-- Specialization of `setIntegral_norm_rpow_ge` at $m = 0$ ($\{x \mid 1 \le \lvert x \rvert_p\}$).
-/
theorem setIntegral_norm_rpow_ge_one {s : ℝ} (hs : s < -1) :
    ∫ x in {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}, ‖x‖ ^ s ∂(padicHaar p) =
      (1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (s + 1)) := by
  simpa using setIntegral_norm_rpow_ge (p := p) hs 0

private lemma lintegral_weighted_indicator_ball (α q θ : ℝ) (hq : 0 < q) (m : ℤ) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α) *
        ‖(padicBall p m \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ) x‖ₑ ^ q ∂(padicHaar p) =
      ∫⁻ x in padicBall p m \ {0}, ENNReal.ofReal (‖x‖ ^ (α + q * θ)) ∂(padicHaar p) := by
  rw [← lintegral_indicator (measurableSet_padicBall_sdiff_zero (p := p) m)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ padicBall p m \ {0}
  · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ofReal_norm,
      Real.norm_of_nonneg (Real.rpow_nonneg hxnorm.le θ),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxnorm θ),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hxnorm.le α),
      ← Real.rpow_mul hxnorm.le, ← Real.rpow_add hxnorm, mul_comm θ q]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]

private lemma lintegral_weighted_indicator_ge (α q θ : ℝ) (hq : 0 < q) (m : ℤ) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ α) *
        ‖({x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}).indicator
          (fun x : ℚ_[p] ↦ ‖x‖ ^ θ) x‖ₑ ^ q ∂(padicHaar p) =
      ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖},
        ENNReal.ofReal (‖x‖ ^ (α + q * θ)) ∂(padicHaar p) := by
  rw [← lintegral_indicator (measurableSet_ge_zpow (p := p) m)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ {x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}
  · have hxnorm : 0 < ‖x‖ := lt_of_lt_of_le (zpow_pos prime_pos_real m) hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← ofReal_norm,
      Real.norm_of_nonneg (Real.rpow_nonneg hxnorm.le θ),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxnorm θ),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hxnorm.le α),
      ← Real.rpow_mul hxnorm.le, ← Real.rpow_add hxnorm, mul_comm θ q]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hq]

/-- $L^q_\alpha$ membership criterion for a power cutoff on $B_m \setminus \{0\}$
($0 < q < \infty$):
$1_{B_m \setminus \{0\}} \lvert x \rvert_p^\theta \in L^q_\alpha \iff \alpha + q\theta > -1$. -/
theorem memLp_indicator_padicBall_norm_rpow_iff {α q θ : ℝ} (hq : 0 < q) (m : ℤ) :
    MemLp ((padicBall p m \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) ↔ -1 < α + q * θ := by
  have hmeas : AEStronglyMeasurable
      ((padicBall p m \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ)) (padicHaar p) :=
    ((continuous_norm.measurable.pow_const θ).indicator
      (measurableSet_padicBall_sdiff_zero (p := p) m)).aestronglyMeasurable
  rw [memLp_weightedPadicMeasure_iff p α (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, lintegral_weighted_indicator_ball α q θ hq m]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hgt ↦ ⟨hmeas, ?_⟩⟩
  · by_contra! hle
    rw [lintegral_norm_rpow_ball_eq_top hle m] at hlt
    exact hlt.ne rfl
  · rw [lintegral_norm_rpow_ball hgt m]
    exact ENNReal.ofReal_lt_top

/-- Exact $L^q_\alpha$ norm of $1_{B_m \setminus \{0\}} \lvert x \rvert_p^\theta$ when $q > 0$
and $\alpha + q\theta > -1$. -/
theorem eLpNorm_indicator_padicBall_norm_rpow {α q θ : ℝ} (hq : 0 < q)
    (h : -1 < α + q * θ) (m : ℤ) :
    eLpNorm ((padicBall p m \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ))
        (ENNReal.ofReal q) (weightedPadicMeasure p α) =
      ENNReal.ofReal (((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (α + q * θ + 1)) /
        (1 - (p : ℝ) ^ (-(α + q * θ + 1)))) ^ (1 / q)) := by
  have hmeas : AEStronglyMeasurable
      ((padicBall p m \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ)) (padicHaar p) :=
    ((continuous_norm.measurable.pow_const θ).indicator
      (measurableSet_padicBall_sdiff_zero (p := p) m)).aestronglyMeasurable
  have hden : 0 < 1 - (p : ℝ) ^ (-(α + q * θ + 1)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  have hval_nn : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (α + q * θ + 1)) /
      (1 - (p : ℝ) ^ (-(α + q * θ + 1))) :=
    div_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _)) hden.le
  rw [eLpNorm_weightedPadicMeasure_eq p α (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hmeas, ENNReal.toReal_ofReal hq.le, lintegral_weighted_indicator_ball α q θ hq m,
    lintegral_norm_rpow_ball h m,
    ENNReal.ofReal_rpow_of_nonneg hval_nn (one_div_nonneg.mpr hq.le)]

/-- $L^q_\alpha$ membership criterion for a power cutoff on
$\{x \mid p^m \le \lvert x \rvert_p\}$ ($0 < q < \infty$):
$1_{\{\lvert x \rvert_p \ge p^m\}} \lvert x \rvert_p^\theta \in L^q_\alpha \iff
\alpha + q\theta < -1$. -/
theorem memLp_indicator_ge_zpow_norm_rpow_iff {α q θ : ℝ} (hq : 0 < q) (m : ℤ) :
    MemLp (({x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) ↔ α + q * θ < -1 := by
  have hmeas : AEStronglyMeasurable
      (({x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ)) (padicHaar p) :=
    ((continuous_norm.measurable.pow_const θ).indicator
      (measurableSet_ge_zpow (p := p) m)).aestronglyMeasurable
  rw [memLp_weightedPadicMeasure_iff p α (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, lintegral_weighted_indicator_ge α q θ hq m]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hlt ↦ ⟨hmeas, ?_⟩⟩
  · by_contra! hge
    rw [lintegral_norm_rpow_ge_eq_top hge m] at hlt
    exact hlt.ne rfl
  · rw [lintegral_norm_rpow_ge hlt m]
    exact ENNReal.ofReal_lt_top

/-- Exact $L^q_\alpha$ norm of $1_{\{\lvert x \rvert_p \ge p^m\}} \lvert x \rvert_p^\theta$ when
$q > 0$ and $\alpha + q\theta < -1$. -/
theorem eLpNorm_indicator_ge_zpow_norm_rpow {α q θ : ℝ} (hq : 0 < q)
    (h : α + q * θ < -1) (m : ℤ) :
    eLpNorm (({x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ))
        (ENNReal.ofReal q) (weightedPadicMeasure p α) =
      ENNReal.ofReal (((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (α + q * θ + 1)) /
        (1 - (p : ℝ) ^ (α + q * θ + 1))) ^ (1 / q)) := by
  have hmeas : AEStronglyMeasurable
      (({x : ℚ_[p] | (p : ℝ) ^ m ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ θ)) (padicHaar p) :=
    ((continuous_norm.measurable.pow_const θ).indicator
      (measurableSet_ge_zpow (p := p) m)).aestronglyMeasurable
  have hden : 0 < 1 - (p : ℝ) ^ (α + q * θ + 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  have hval_nn : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (α + q * θ + 1)) /
      (1 - (p : ℝ) ^ (α + q * θ + 1)) :=
    div_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _)) hden.le
  rw [eLpNorm_weightedPadicMeasure_eq p α (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hmeas, ENNReal.toReal_ofReal hq.le, lintegral_weighted_indicator_ge α q θ hq m,
    lintegral_norm_rpow_ge h m,
    ENNReal.ofReal_rpow_of_nonneg hval_nn (one_div_nonneg.mpr hq.le)]

/-- $L^q_\alpha$ membership of the unit-ball test function
$f_\varepsilon^{[1]}(x) = 1_{0 < \lvert x \rvert_p \le 1}
\lvert x \rvert_p^{-(\alpha + 1)/q + \varepsilon/q}$ for $q > 0, \varepsilon > 0$. -/
theorem memLp_testFn1 {α q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    MemLp ((padicBall p 0 \ {0}).indicator
        (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q + ε / q)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
  rw [memLp_indicator_padicBall_norm_rpow_iff hq 0]
  have hcalc : α + q * (-(α + 1) / q + ε / q) = -1 + ε := by field_simp [hq.ne']; ring
  linarith

/-- Exact $L^q_\alpha$ norm of $f_\varepsilon^{[1]}$:
$\|f_\varepsilon^{[1]}\|_{q,\alpha} = ((1 - p^{-1}) / (1 - p^{-\varepsilon}))^{1/q}$. -/
theorem eLpNorm_testFn1 {α q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    eLpNorm ((padicBall p 0 \ {0}).indicator
        (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q + ε / q)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) =
      ENNReal.ofReal (((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q)) := by
  have hcalc : α + q * (-(α + 1) / q + ε / q) = -1 + ε := by field_simp [hq.ne']; ring
  rw [eLpNorm_indicator_padicBall_norm_rpow hq (by linarith) 0, hcalc,
    show -(-1 + ε + 1) = -ε by ring]
  simp

/-- Non-vanishing of $\|f_\varepsilon^{[1]}\|_{q,\alpha}$ for $q > 0, \varepsilon > 0$. -/
theorem eLpNorm_testFn1_ne_zero {α q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    eLpNorm ((padicBall p 0 \ {0}).indicator
        (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q + ε / q)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) ≠ 0 := by
  rw [eLpNorm_testFn1 hq hε]
  have hden : 0 < 1 - (p : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  exact (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (div_pos one_sub_prime_inv_pos hden) _)).ne'

/-- $L^q_\alpha$ membership of the exterior test function
$f_\varepsilon^{[2]}(x) = 1_{\lvert x \rvert_p \ge 1}
\lvert x \rvert_p^{-(\alpha + 1)/q - \varepsilon/q}$ for $q > 0, \varepsilon > 0$. -/
theorem memLp_testFn2 {α q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    MemLp (({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator
        (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q - ε / q)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) := by
  have hS : {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} = {x : ℚ_[p] | (p : ℝ) ^ (0 : ℤ) ≤ ‖x‖} := by simp
  have hcalc : α + q * (-(α + 1) / q - ε / q) = -1 - ε := by field_simp [hq.ne']; ring
  rw [hS, memLp_indicator_ge_zpow_norm_rpow_iff hq 0]
  linarith

/-- Exact $L^q_\alpha$ norm of $f_\varepsilon^{[2]}$:
$\|f_\varepsilon^{[2]}\|_{q,\alpha} = ((1 - p^{-1}) / (1 - p^{-\varepsilon}))^{1/q}$. -/
theorem eLpNorm_testFn2 {α q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    eLpNorm (({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator
        (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q - ε / q)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) =
      ENNReal.ofReal (((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-ε))) ^ (1 / q)) := by
  have hS : {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} = {x : ℚ_[p] | (p : ℝ) ^ (0 : ℤ) ≤ ‖x‖} := by simp
  have hcalc : α + q * (-(α + 1) / q - ε / q) = -1 - ε := by field_simp [hq.ne']; ring
  rw [hS, eLpNorm_indicator_ge_zpow_norm_rpow hq (by linarith) 0, hcalc,
    show -1 - ε + 1 = -ε by ring]
  simp

/-- Non-vanishing of $\|f_\varepsilon^{[2]}\|_{q,\alpha}$ for $q > 0, \varepsilon > 0$. -/
theorem eLpNorm_testFn2_ne_zero {α q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    eLpNorm (({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator
        (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / q - ε / q)))
      (ENNReal.ofReal q) (weightedPadicMeasure p α) ≠ 0 := by
  rw [eLpNorm_testFn2 hq hε]
  have hden : 0 < 1 - (p : ℝ) ^ (-ε) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  exact (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (div_pos one_sub_prime_inv_pos hden) _)).ne'

/-- No global power law $\lvert x \rvert_p^\theta$ belongs to $L^q(\mathbb{Q}_p^*)$ for
$0 < q < \infty$: any function agreeing Haar-a.e. with $\lvert x \rvert_p^\theta$ has infinite
$L^q$ seminorm. -/
theorem eLpNorm_eq_top_of_ae_norm_rpow {θ : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {f : ℚ_[p] → ℝ} (hf : ∀ᵐ x ∂(padicHaar p), f x = ‖x‖ ^ θ) :
    eLpNorm f q (padicHaar p) = ∞ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hmeas_norm : AEStronglyMeasurable (fun x : ℚ_[p] ↦ ‖x‖ ^ θ) (padicHaar p) :=
    (continuous_norm.measurable.pow_const θ).aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable f (padicHaar p) :=
    hmeas_norm.congr (hf.mono fun _ hx ↦ hx.symm)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas_f]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂(padicHaar p) =
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (q.toReal * θ)) ∂(padicHaar p) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hf, ae_ne_zero_padicHaar p] with x hfx hx0
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [hfx, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hxnorm.le θ),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hxnorm θ),
      ← Real.rpow_mul hxnorm.le, mul_comm θ q.toReal]
  have htop_int : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (q.toReal * θ)) ∂(padicHaar p) = ∞ := by
    rw [← top_le_iff]
    by_cases hs : q.toReal * θ ≤ -1
    · rw [← lintegral_norm_rpow_ball_eq_top (p := p) hs 0]
      exact setLIntegral_le_lintegral _ _
    · rw [← lintegral_norm_rpow_ge_eq_top (p := p) (le_of_not_ge hs) 0]
      exact setLIntegral_le_lintegral _ _
  rw [hlint, htop_int, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq_pos)]

/-- No pure power law $\lvert x \rvert_p^\theta$ has finite $L^q(\mathbb{Q}_p^*)$ seminorm
($0 < q < \infty$). -/
theorem eLpNorm_norm_rpow_eq_top (θ : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) :
    eLpNorm (fun x : ℚ_[p] ↦ ‖x‖ ^ θ) q (padicHaar p) = ∞ :=
  eLpNorm_eq_top_of_ae_norm_rpow hq0 hq_top (.of_forall fun _ ↦ rfl)

/-- No function agreeing Haar-a.e. with $\lvert x \rvert_p^\theta$ belongs to
$L^q(\mathbb{Q}_p^*)$ ($0 < q < \infty$). -/
theorem not_memLp_of_ae_norm_rpow {θ : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    {f : ℚ_[p] → ℝ} (hf : ∀ᵐ x ∂(padicHaar p), f x = ‖x‖ ^ θ) :
    ¬ MemLp f q (padicHaar p) :=
  fun hmem ↦ hmem.eLpNorm_lt_top.ne (eLpNorm_eq_top_of_ae_norm_rpow hq0 hq_top hf)

/-- No pure power law $\lvert x \rvert_p^\theta$ belongs to $L^q(\mathbb{Q}_p^*)$
($0 < q < \infty$). -/
theorem not_memLp_norm_rpow (θ : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞) :
    ¬ MemLp (fun x : ℚ_[p] ↦ ‖x‖ ^ θ) q (padicHaar p) :=
  not_memLp_of_ae_norm_rpow hq0 hq_top (.of_forall fun _ ↦ rfl)

/-- No global power law $\lvert x \rvert_p^s$ (guarded by $0$ at $x = 0$) is integrable on
$\mathbb{Q}_p$ with respect to `padicHaar p`. -/
theorem not_integrable_norm_rpow_padicHaar (s : ℝ) :
    ¬ Integrable
      (fun x : ℚ_[p] ↦ (by classical exact if x = 0 then 0 else ‖x‖ ^ s : ℝ))
      (padicHaar p) := by
  rw [← memLp_one_iff_integrable]
  refine not_memLp_of_ae_norm_rpow (θ := s) (q := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top ?_
  filter_upwards [ae_ne_zero_padicHaar p] with x hx
  classical
  simp [hx]

/-- No pure power law $\lvert x \rvert_p^s$ is integrable on $\mathbb{Q}_p$ with respect to
`padicHaar p`. -/
theorem not_integrable_norm_rpow_padicHaar' (s : ℝ) :
    ¬ Integrable (fun x : ℚ_[p] ↦ ‖x‖ ^ s) (padicHaar p) := by
  rw [← memLp_one_iff_integrable]
  exact not_memLp_norm_rpow s (q := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top

end PowerIntegrals

/-! ### Kernel Slice Integrals -/

section KernelSlices

variable {p : ℕ} [Fact p.Prime]

/-- The $p$-adic Hardy--Littlewood--Pólya slice constant
$C_p(a, \lambda) = (1 - p^{-1})\bigl(1 + (p^{a+1} - 1)^{-1} + (p^{\lambda - a - 1} - 1)^{-1}\bigr)$.
-/
@[expose] noncomputable def hlpKernelConst (p : ℕ) (a lam : ℝ) : ℝ :=
  (1 - (p : ℝ)⁻¹) * (1 + 1 / ((p : ℝ) ^ (a + 1) - 1) + 1 / ((p : ℝ) ^ (lam - a - 1) - 1))

/-- Defining formula for `hlpKernelConst`. -/
theorem hlpKernelConst_def (p : ℕ) (a lam : ℝ) :
    hlpKernelConst p a lam =
      (1 - (p : ℝ)⁻¹) * (1 + 1 / ((p : ℝ) ^ (a + 1) - 1) + 1 / ((p : ℝ) ^ (lam - a - 1) - 1)) :=
  rfl

/-- Strict positivity of `hlpKernelConst p a lam` when $a > -1$ and $\lambda - a - 1 > 0$. -/
theorem hlpKernelConst_pos {a lam : ℝ} (ha : -1 < a) (hlam : 0 < lam - a - 1) :
    0 < hlpKernelConst p a lam := by
  rw [hlpKernelConst_def]
  have h1 : 1 < (p : ℝ) ^ (a + 1) := Real.one_lt_rpow prime_one_lt_real (by linarith)
  have h2 : 1 < (p : ℝ) ^ (lam - a - 1) := Real.one_lt_rpow prime_one_lt_real hlam
  have hsum : 0 < 1 + 1 / ((p : ℝ) ^ (a + 1) - 1) + 1 / ((p : ℝ) ^ (lam - a - 1) - 1) := by
    positivity
  exact mul_pos one_sub_prime_inv_pos hsum

/-- Reflection symmetry of `hlpKernelConst`: replacing $a$ by $\lambda - a - 2$ exchanges the two
denominator terms and leaves `hlpKernelConst` invariant. -/
theorem hlpKernelConst_symm (p : ℕ) (a lam : ℝ) :
    hlpKernelConst p (lam - a - 2) lam = hlpKernelConst p a lam := by
  rw [hlpKernelConst_def, hlpKernelConst_def]
  have h1 : lam - a - 2 + 1 = lam - a - 1 := by ring
  have h2 : lam - (lam - a - 2) - 1 = a + 1 := by ring
  rw [h1, h2, add_assoc 1, add_comm (1 / ((p : ℝ) ^ (lam - a - 1) - 1)), ← add_assoc 1]

/-- Factoring out $\lvert y \rvert_p^b$ from `hlpKernel lam a b x y`. -/
theorem hlpKernel_eq_rpow_mul_zero_right (lam a b : ℝ) (x y : ℚ_[p]) :
    hlpKernel (p := p) lam a b x y = ‖y‖ ^ b * hlpKernel (p := p) lam a 0 x y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy, Real.rpow_zero, mul_one]
  ring

/-- Factoring out $\lvert x \rvert_p^a$ from `hlpKernel lam a b x y`. -/
theorem hlpKernel_eq_rpow_mul_zero_left (lam a b : ℝ) (x y : ℚ_[p]) :
    hlpKernel (p := p) lam a b x y = ‖x‖ ^ a * hlpKernel (p := p) lam 0 b x y := by
  rw [hlpKernel_swap, hlpKernel_eq_rpow_mul_zero_right, hlpKernel_swap]

private lemma partition_compl_zero (m : ℤ) :
    Disjoint (padicBall p m \ {0}) {x : ℚ_[p] | (p : ℝ) ^ (m + 1) ≤ ‖x‖} ∧
      (padicBall p m \ {0}) ∪ {x : ℚ_[p] | (p : ℝ) ^ (m + 1) ≤ ‖x‖} = {(0 : ℚ_[p])}ᶜ := by
  refine ⟨disjoint_left.mpr fun x hxB hxG ↦ ?_, ?_⟩
  · rw [Set.mem_sdiff, mem_padicBall_iff] at hxB
    rw [mem_ofPred_eq] at hxG
    have hlt : (p : ℝ) ^ m < (p : ℝ) ^ (m + 1) :=
      zpow_right_strictMono₀ prime_one_lt_real (by omega)
    exact not_lt_of_ge hxB.1 (lt_of_lt_of_le hlt hxG)
  · ext x
    simp only [mem_union, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro (⟨_, hx0⟩ | hxG)
      · exact hx0
      · rintro rfl
        rw [norm_zero] at hxG
        exact not_le_of_gt (zpow_pos prime_pos_real (m + 1)) hxG
    · intro hx0
      by_cases hle : ‖x‖ ≤ (p : ℝ) ^ m
      · exact Or.inl ⟨hle, hx0⟩
      · exact Or.inr ((zpow_lt_norm_iff_succ_le x m).mp (lt_of_not_ge hle))

section Measures

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma lintegral_hlpKernel_left_split (a lam : ℝ) {y : ℚ_[p]} (hy : y ≠ 0) :
    let m : ℤ := -y.valuation
    ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) =
      ENNReal.ofReal (‖y‖ ^ (-lam)) *
          (∫⁻ x in padicBall p m \ {0}, ENNReal.ofReal (‖x‖ ^ a) ∂(padicHaar p)) +
        ∫⁻ x in {x : ℚ_[p] | (p : ℝ) ^ (m + 1) ≤ ‖x‖},
          ENNReal.ofReal (‖x‖ ^ (a - lam)) ∂(padicHaar p) := by
  intro m
  have hym : ‖y‖ = (p : ℝ) ^ m := Padic.norm_eq_zpow_neg_valuation hy
  have ⟨hdisj, hunion⟩ := partition_compl_zero (p := p) m
  let B := padicBall p m \ {0}
  let G := {x : ℚ_[p] | (p : ℝ) ^ (m + 1) ≤ ‖x‖}
  have hB_meas : MeasurableSet B := measurableSet_padicBall_sdiff_zero (p := p) m
  have hG_meas : MeasurableSet G := measurableSet_ge_zpow (p := p) (m + 1)
  have hrestrict : ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) =
      ∫⁻ x in {(0 : ℚ_[p])}ᶜ, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) := by
    rw [padicHaar_restrict_compl_zero]
  rw [hrestrict, ← hunion, lintegral_union hG_meas hdisj]
  congr 1
  · have hmul : ∫⁻ x in B, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) =
        ∫⁻ x in B, ENNReal.ofReal (‖y‖ ^ (-lam)) * ENNReal.ofReal (‖x‖ ^ a) ∂(padicHaar p) := by
      refine setLIntegral_congr_fun hB_meas fun x hx ↦ ?_
      have hxy : ‖x‖ ≤ ‖y‖ := hym ▸ hx.1
      rw [hlpKernel_of_norm_le hx.2 hy hxy, zero_sub, mul_comm (‖x‖ ^ a),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg y) (-lam))]
    rw [hmul, lintegral_const_mul _ (continuous_norm.measurable.pow_const a).ennreal_ofReal]
  · refine setLIntegral_congr_fun hG_meas fun x hx ↦ ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [mem_ofPred_eq, norm_zero] at hx
      exact not_le_of_gt (zpow_pos prime_pos_real (m + 1)) hx
    have hlt : (p : ℝ) ^ m < (p : ℝ) ^ (m + 1) :=
      zpow_right_strictMono₀ prime_one_lt_real (by omega)
    have hyx : ‖y‖ ≤ ‖x‖ := hym ▸ (lt_of_lt_of_le hlt hx).le
    rw [hlpKernel_of_norm_ge hx0 hy hyx, Real.rpow_zero, mul_one]

/-- Exact Lebesgue integral of the kernel slice $x \mapsto k_{\lambda, a, 0}(x, y)$ when
$a > -1$, $\lambda - a - 1 > 0$, and $y \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_left {a lam : ℝ} (ha : -1 < a) (hlam : 0 < lam - a - 1)
    {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) =
      ENNReal.ofReal (hlpKernelConst p a lam * ‖y‖ ^ (a + 1 - lam)) := by
  let m : ℤ := -y.valuation
  have hym : ‖y‖ = (p : ℝ) ^ m := Padic.norm_eq_zpow_neg_valuation hy
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [lintegral_hlpKernel_left_split a lam hy,
    lintegral_norm_rpow_ball ha m, lintegral_norm_rpow_ge (by linarith : a - lam < -1) (m + 1)]
  have hu : 1 < (p : ℝ) ^ (a + 1) := Real.one_lt_rpow prime_one_lt_real (by linarith)
  have hv : 1 < (p : ℝ) ^ (lam - a - 1) := Real.one_lt_rpow prime_one_lt_real hlam
  have hden1 : 0 < 1 - (p : ℝ) ^ (-(a + 1)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  have hden2 : 0 < 1 - (p : ℝ) ^ (a - lam + 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg prime_one_lt_real (by linarith))
  have hrhs1_nn : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (a + 1)) /
      (1 - (p : ℝ) ^ (-(a + 1))) :=
    div_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _))
      hden1.le
  have hrhs2_nn : 0 ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (((m + 1 : ℤ) : ℝ) * (a - lam + 1)) /
      (1 - (p : ℝ) ^ (a - lam + 1)) :=
    div_nonneg (mul_nonneg one_sub_prime_inv_pos.le (Real.rpow_nonneg prime_pos_real.le _))
      hden2.le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le (-lam)),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hy_pos.le (-lam)) hrhs1_nn) hrhs2_nn]
  congr 1
  have hp_r1 : ‖y‖ ^ (-lam) * ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (a + 1)) /
      (1 - (p : ℝ) ^ (-(a + 1)))) =
      (1 - (p : ℝ)⁻¹) * ‖y‖ ^ (a + 1 - lam) * (1 + 1 / ((p : ℝ) ^ (a + 1) - 1)) := by
    have hrpow_y : ‖y‖ ^ (-lam) * (p : ℝ) ^ ((m : ℝ) * (a + 1)) = ‖y‖ ^ (a + 1 - lam) := by
      rw [hym, rpow_intCast_mul, rpow_intCast_mul, ← Real.rpow_add prime_pos_real]
      congr 1; ring
    have hfrac : 1 / (1 - (p : ℝ) ^ (-(a + 1))) = 1 + 1 / ((p : ℝ) ^ (a + 1) - 1) := by
      rw [Real.rpow_neg prime_pos_real.le]
      have hu0 : (p : ℝ) ^ (a + 1) ≠ 0 := (zero_lt_one.trans hu).ne'
      have hu1 : (p : ℝ) ^ (a + 1) - 1 ≠ 0 := sub_ne_zero.mpr hu.ne'
      field_simp; ring
    calc ‖y‖ ^ (-lam) * ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((m : ℝ) * (a + 1)) /
          (1 - (p : ℝ) ^ (-(a + 1))))
        = (1 - (p : ℝ)⁻¹) * (‖y‖ ^ (-lam) * (p : ℝ) ^ ((m : ℝ) * (a + 1))) *
            (1 / (1 - (p : ℝ) ^ (-(a + 1)))) := by ring
      _ = (1 - (p : ℝ)⁻¹) * ‖y‖ ^ (a + 1 - lam) * (1 + 1 / ((p : ℝ) ^ (a + 1) - 1)) := by
          rw [hrpow_y, hfrac]
  have hp_r2 : (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (((m + 1 : ℤ) : ℝ) * (a - lam + 1)) /
      (1 - (p : ℝ) ^ (a - lam + 1)) =
      (1 - (p : ℝ)⁻¹) * ‖y‖ ^ (a + 1 - lam) * (1 / ((p : ℝ) ^ (lam - a - 1) - 1)) := by
    have hexp : (((m + 1 : ℤ) : ℝ) * (a - lam + 1)) =
        (m : ℝ) * (a + 1 - lam) + -(lam - a - 1) := by push_cast; ring
    have hrpow_y : (p : ℝ) ^ (((m + 1 : ℤ) : ℝ) * (a - lam + 1)) =
        ‖y‖ ^ (a + 1 - lam) * ((p : ℝ) ^ (lam - a - 1))⁻¹ := by
      rw [hexp, Real.rpow_add prime_pos_real, Real.rpow_neg prime_pos_real.le, hym,
        rpow_intCast_mul]
    have hpow_eq : (p : ℝ) ^ (a - lam + 1) = ((p : ℝ) ^ (lam - a - 1))⁻¹ := by
      rw [← Real.rpow_neg prime_pos_real.le]; congr 1; ring
    have hfrac : ((p : ℝ) ^ (lam - a - 1))⁻¹ / (1 - ((p : ℝ) ^ (lam - a - 1))⁻¹) =
        1 / ((p : ℝ) ^ (lam - a - 1) - 1) := by
      have hv0 : (p : ℝ) ^ (lam - a - 1) ≠ 0 := (zero_lt_one.trans hv).ne'
      have hv1 : (p : ℝ) ^ (lam - a - 1) - 1 ≠ 0 := sub_ne_zero.mpr hv.ne'
      field_simp
    calc (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (((m + 1 : ℤ) : ℝ) * (a - lam + 1)) /
          (1 - (p : ℝ) ^ (a - lam + 1))
        = (1 - (p : ℝ)⁻¹) * ‖y‖ ^ (a + 1 - lam) *
            (((p : ℝ) ^ (lam - a - 1))⁻¹ / (1 - ((p : ℝ) ^ (lam - a - 1))⁻¹)) := by
          rw [hrpow_y, hpow_eq]; ring
      _ = (1 - (p : ℝ)⁻¹) * ‖y‖ ^ (a + 1 - lam) * (1 / ((p : ℝ) ^ (lam - a - 1) - 1)) := by
          rw [hfrac]
  rw [hp_r1, hp_r2, hlpKernelConst_def]
  ring

/-- Divergence of the Lebesgue integral of $x \mapsto k_{\lambda, a, 0}(x, y)$ when
$\neg (-1 < a \land 0 < \lambda - a - 1)$ and $y \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_left_eq_top {a lam : ℝ} (h : ¬ (-1 < a ∧ 0 < lam - a - 1))
    {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) = ∞ := by
  rw [lintegral_hlpKernel_left_split a lam hy]
  have hy_pos : ENNReal.ofReal (‖y‖ ^ (-lam)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) (-lam))).ne'
  by_cases ha : -1 < a
  · have hlam : -1 ≤ a - lam := by
      have : ¬ (0 < lam - a - 1) := fun h' ↦ h ⟨ha, h'⟩
      linarith
    rw [lintegral_norm_rpow_ge_eq_top hlam (-y.valuation + 1), add_top]
  · rw [lintegral_norm_rpow_ball_eq_top (le_of_not_gt ha) (-y.valuation),
      ENNReal.mul_top hy_pos, top_add]

/-- Convergence criterion for $I(y) = \int_{\mathbb{Q}_p^*} \lvert x \rvert_p^a /
\max\{\lvert x \rvert_p, \lvert y \rvert_p\}^\lambda\,dx$: integrable iff
$a > -1$ and $\lambda - a - 1 > 0$. -/
theorem integrable_hlpKernel_left_iff {a lam : ℝ} {y : ℚ_[p]} (hy : y ≠ 0) :
    Integrable (fun x ↦ hlpKernel (p := p) lam a 0 x y) (padicHaar p) ↔
      -1 < a ∧ 0 < lam - a - 1 := by
  have hmeas : AEStronglyMeasurable (fun x ↦ hlpKernel (p := p) lam a 0 x y) (padicHaar p) :=
    (measurable_hlpKernel_left lam a 0 y).aestronglyMeasurable
  have heq : ∫⁻ x, ‖hlpKernel (p := p) lam a 0 x y‖ₑ ∂(padicHaar p) =
      ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (hlpKernel_nonneg lam a 0 x y)]
  refine ⟨fun hint ↦ ?_, fun ⟨ha, hlam⟩ ↦ ⟨hmeas, ?_⟩⟩
  · by_contra hneg
    have hlt := hint.hasFiniteIntegral
    rw [HasFiniteIntegral, heq, lintegral_hlpKernel_left_eq_top hneg hy] at hlt
    exact hlt.ne rfl
  · rw [HasFiniteIntegral, heq, lintegral_hlpKernel_left ha hlam hy]
    exact ENNReal.ofReal_lt_top

/-- Exact evaluation of $I(y) = \int_{\mathbb{Q}_p^*} \lvert x \rvert_p^a /
\max\{\lvert x \rvert_p, \lvert y \rvert_p\}^\lambda\,dx$ when $a > -1$ and
$\lambda - a - 1 > 0$. -/
theorem integral_hlpKernel_left {a lam : ℝ} (ha : -1 < a) (hlam : 0 < lam - a - 1)
    {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫ x, hlpKernel (p := p) lam a 0 x y ∂(padicHaar p) =
      hlpKernelConst p a lam * ‖y‖ ^ (a + 1 - lam) := by
  have hnn : 0 ≤ᵐ[padicHaar p] fun x ↦ hlpKernel (p := p) lam a 0 x y :=
    .of_forall fun x ↦ hlpKernel_nonneg lam a 0 x y
  have hmeas : AEStronglyMeasurable (fun x ↦ hlpKernel (p := p) lam a 0 x y) (padicHaar p) :=
    (measurable_hlpKernel_left lam a 0 y).aestronglyMeasurable
  have hc_nn : 0 ≤ hlpKernelConst p a lam * ‖y‖ ^ (a + 1 - lam) :=
    mul_nonneg (hlpKernelConst_pos ha hlam).le (Real.rpow_nonneg (norm_nonneg y) _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_hlpKernel_left ha hlam hy,
    ENNReal.toReal_ofReal hc_nn]

/-- Scaling identity for the kernel slice integral ($y \ne 0$):
$\int k_{\lambda, a, 0}(x, y)\,dx = \lvert y \rvert_p^{a + 1 - \lambda}
\int k_{\lambda, a, 0}(t, 1)\,dt$. -/
theorem integral_hlpKernel_left_scaling {a lam : ℝ} {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫ x, hlpKernel (p := p) lam a 0 x y ∂(padicHaar p) =
      ‖y‖ ^ (a + 1 - lam) * ∫ t, hlpKernel (p := p) lam a 0 t 1 ∂(padicHaar p) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [integral_padicHaar_eq_norm_mul_comp_mul_left hy]
  have heq : (fun t ↦ hlpKernel (p := p) lam a 0 (y * t) y) =
      fun t ↦ ‖y‖ ^ (a - lam) * hlpKernel (p := p) lam a 0 t 1 := by
    ext t
    simpa [mul_one, add_zero] using
      hlpKernel_mul_left (p := p) (lam := lam) (mu := a) (nu := 0) (a := y) (x := t) (y := 1) hy
  rw [heq, integral_const_mul, ← mul_assoc]
  nth_rw 1 [← Real.rpow_one ‖y‖]
  rw [← Real.rpow_add hy0]
  congr 2
  ring

private lemma lintegral_hlpKernel_left_mul_eq (lam a b : ℝ) (y : ℚ_[p]) :
    ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a b x y) ∂(padicHaar p) =
      ENNReal.ofReal (‖y‖ ^ b) *
        ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) ∂(padicHaar p) := by
  have heq : (fun x ↦ ENNReal.ofReal (hlpKernel (p := p) lam a b x y)) =
      fun x ↦ ENNReal.ofReal (‖y‖ ^ b) * ENNReal.ofReal (hlpKernel (p := p) lam a 0 x y) := by
    ext x
    rw [hlpKernel_eq_rpow_mul_zero_right, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg y) b)]
  rw [heq, lintegral_const_mul _ (measurable_hlpKernel_left lam a 0 y).ennreal_ofReal]

/-- Exact Lebesgue integral of $x \mapsto k_{\lambda, a, b}(x, y)$ when $a > -1$,
$\lambda - a - 1 > 0$, and $y \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_left_general {lam a b : ℝ} (ha : -1 < a) (hlam : 0 < lam - a - 1)
    {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a b x y) ∂(padicHaar p) =
      ENNReal.ofReal (hlpKernelConst p a lam * ‖y‖ ^ (a + b + 1 - lam)) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [lintegral_hlpKernel_left_mul_eq, lintegral_hlpKernel_left ha hlam hy,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le b)]
  congr 1
  have hrpow : ‖y‖ ^ b * ‖y‖ ^ (a + 1 - lam) = ‖y‖ ^ (a + b + 1 - lam) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  calc ‖y‖ ^ b * (hlpKernelConst p a lam * ‖y‖ ^ (a + 1 - lam))
      = hlpKernelConst p a lam * (‖y‖ ^ b * ‖y‖ ^ (a + 1 - lam)) := by ring
    _ = hlpKernelConst p a lam * ‖y‖ ^ (a + b + 1 - lam) := by rw [hrpow]

/-- Divergence of the Lebesgue integral of $x \mapsto k_{\lambda, a, b}(x, y)$ when
$\neg (-1 < a \land 0 < \lambda - a - 1)$ and $y \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_left_general_eq_top {lam a b : ℝ}
    (h : ¬ (-1 < a ∧ 0 < lam - a - 1)) {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (hlpKernel (p := p) lam a b x y) ∂(padicHaar p) = ∞ := by
  have hyb_pos : 0 < ‖y‖ ^ b := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) b
  rw [lintegral_hlpKernel_left_mul_eq, lintegral_hlpKernel_left_eq_top h hy,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hyb_pos).ne']

/-- Integrability criterion for the general slice $x \mapsto k_{\lambda, a, b}(x, y)$
($y \in \mathbb{Q}_p^*$): integrable iff $a > -1$ and $\lambda - a - 1 > 0$. -/
theorem integrable_hlpKernel_left_general_iff {lam a b : ℝ} {y : ℚ_[p]} (hy : y ≠ 0) :
    Integrable (fun x ↦ hlpKernel (p := p) lam a b x y) (padicHaar p) ↔
      -1 < a ∧ 0 < lam - a - 1 := by
  have hyb_ne : ‖y‖ ^ b ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) b).ne'
  have heq : (fun x ↦ hlpKernel (p := p) lam a b x y) =
      fun x ↦ ‖y‖ ^ b * hlpKernel (p := p) lam a 0 x y :=
    funext fun x ↦ hlpKernel_eq_rpow_mul_zero_right lam a b x y
  rw [heq, integrable_const_mul_iff hyb_ne.isUnit, integrable_hlpKernel_left_iff hy]

/-- Exact evaluation of $\int_{\mathbb{Q}_p^*} k_{\lambda, a, b}(x, y)\,dx$ when
$a > -1$, $\lambda - a - 1 > 0$, and $y \in \mathbb{Q}_p^*$. -/
theorem integral_hlpKernel_left_general {lam a b : ℝ} (ha : -1 < a) (hlam : 0 < lam - a - 1)
    {y : ℚ_[p]} (hy : y ≠ 0) :
    ∫ x, hlpKernel (p := p) lam a b x y ∂(padicHaar p) =
      hlpKernelConst p a lam * ‖y‖ ^ (a + b + 1 - lam) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have heq : (fun x ↦ hlpKernel (p := p) lam a b x y) =
      fun x ↦ ‖y‖ ^ b * hlpKernel (p := p) lam a 0 x y :=
    funext fun x ↦ hlpKernel_eq_rpow_mul_zero_right lam a b x y
  rw [heq, integral_const_mul, integral_hlpKernel_left ha hlam hy]
  have hrpow : ‖y‖ ^ b * ‖y‖ ^ (a + 1 - lam) = ‖y‖ ^ (a + b + 1 - lam) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  calc ‖y‖ ^ b * (hlpKernelConst p a lam * ‖y‖ ^ (a + 1 - lam))
      = hlpKernelConst p a lam * (‖y‖ ^ b * ‖y‖ ^ (a + 1 - lam)) := by ring
    _ = hlpKernelConst p a lam * ‖y‖ ^ (a + b + 1 - lam) := by rw [hrpow]

/-- Exact Lebesgue integral of $y \mapsto k_{\lambda, 0, b}(x, y)$ when $b > -1$,
$\lambda - b - 1 > 0$, and $x \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_right {b lam : ℝ} (hb : -1 < b) (hlam : 0 < lam - b - 1)
    {x : ℚ_[p]} (hx : x ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam 0 b x y) ∂(padicHaar p) =
      ENNReal.ofReal (hlpKernelConst p b lam * ‖x‖ ^ (b + 1 - lam)) := by
  simp_rw [hlpKernel_swap lam 0 b x]
  exact lintegral_hlpKernel_left hb hlam hx

/-- Divergence of the Lebesgue integral of $y \mapsto k_{\lambda, 0, b}(x, y)$ when
$\neg (-1 < b \land 0 < \lambda - b - 1)$ and $x \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_right_eq_top {b lam : ℝ} (h : ¬ (-1 < b ∧ 0 < lam - b - 1))
    {x : ℚ_[p]} (hx : x ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam 0 b x y) ∂(padicHaar p) = ∞ := by
  simp_rw [hlpKernel_swap lam 0 b x]
  exact lintegral_hlpKernel_left_eq_top h hx

/-- Integrability criterion for $y \mapsto k_{\lambda, 0, b}(x, y)$ ($x \in \mathbb{Q}_p^*$):
integrable iff $b > -1$ and $\lambda - b - 1 > 0$. -/
theorem integrable_hlpKernel_right_iff {b lam : ℝ} {x : ℚ_[p]} (hx : x ≠ 0) :
    Integrable (fun y ↦ hlpKernel (p := p) lam 0 b x y) (padicHaar p) ↔
      -1 < b ∧ 0 < lam - b - 1 := by
  simp_rw [hlpKernel_swap lam 0 b x]
  exact integrable_hlpKernel_left_iff hx

/-- Exact evaluation of $\int_{\mathbb{Q}_p^*} k_{\lambda, 0, b}(x, y)\,dy$ when
$b > -1$, $\lambda - b - 1 > 0$, and $x \in \mathbb{Q}_p^*$. -/
theorem integral_hlpKernel_right {b lam : ℝ} (hb : -1 < b) (hlam : 0 < lam - b - 1)
    {x : ℚ_[p]} (hx : x ≠ 0) :
    ∫ y, hlpKernel (p := p) lam 0 b x y ∂(padicHaar p) =
      hlpKernelConst p b lam * ‖x‖ ^ (b + 1 - lam) := by
  simp_rw [hlpKernel_swap lam 0 b x]
  exact integral_hlpKernel_left hb hlam hx

/-- Exact Lebesgue integral of $y \mapsto k_{\lambda, a, b}(x, y)$ when $b > -1$,
$\lambda - b - 1 > 0$, and $x \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_right_general {lam a b : ℝ} (hb : -1 < b) (hlam : 0 < lam - b - 1)
    {x : ℚ_[p]} (hx : x ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam a b x y) ∂(padicHaar p) =
      ENNReal.ofReal (hlpKernelConst p b lam * ‖x‖ ^ (a + b + 1 - lam)) := by
  simp_rw [hlpKernel_swap lam a b x]
  rw [add_comm a b]
  exact lintegral_hlpKernel_left_general hb hlam hx

/-- Divergence of the Lebesgue integral of $y \mapsto k_{\lambda, a, b}(x, y)$ when
$\neg (-1 < b \land 0 < \lambda - b - 1)$ and $x \in \mathbb{Q}_p^*$. -/
theorem lintegral_hlpKernel_right_general_eq_top {lam a b : ℝ}
    (h : ¬ (-1 < b ∧ 0 < lam - b - 1)) {x : ℚ_[p]} (hx : x ≠ 0) :
    ∫⁻ y, ENNReal.ofReal (hlpKernel (p := p) lam a b x y) ∂(padicHaar p) = ∞ := by
  simp_rw [hlpKernel_swap lam a b x]
  exact lintegral_hlpKernel_left_general_eq_top h hx

/-- Integrability criterion for $y \mapsto k_{\lambda, a, b}(x, y)$ ($x \in \mathbb{Q}_p^*$):
integrable iff $b > -1$ and $\lambda - b - 1 > 0$. -/
theorem integrable_hlpKernel_right_general_iff {lam a b : ℝ} {x : ℚ_[p]} (hx : x ≠ 0) :
    Integrable (fun y ↦ hlpKernel (p := p) lam a b x y) (padicHaar p) ↔
      -1 < b ∧ 0 < lam - b - 1 := by
  simp_rw [hlpKernel_swap lam a b x]
  exact integrable_hlpKernel_left_general_iff hx

/-- Exact evaluation of $\int_{\mathbb{Q}_p^*} k_{\lambda, a, b}(x, y)\,dy$ when
$b > -1$, $\lambda - b - 1 > 0$, and $x \in \mathbb{Q}_p^*$. -/
theorem integral_hlpKernel_right_general {lam a b : ℝ} (hb : -1 < b) (hlam : 0 < lam - b - 1)
    {x : ℚ_[p]} (hx : x ≠ 0) :
    ∫ y, hlpKernel (p := p) lam a b x y ∂(padicHaar p) =
      hlpKernelConst p b lam * ‖x‖ ^ (a + b + 1 - lam) := by
  simp_rw [hlpKernel_swap lam a b x]
  rw [add_comm a b]
  exact integral_hlpKernel_left_general hb hlam hx

end Measures

end KernelSlices

/-! ### Uniform Pointwise and Supremum Bounds for `hlpKernel` -/

section KernelBounds

variable {p : ℕ} [Fact p.Prime]

/-- For $a \ge 0$ and $b \ge 0$, the homogeneous degree-$0$ kernel satisfies
$k_{a + b, a, b}(x, y) \le 1$ everywhere on $\mathbb{Q}_p \times \mathbb{Q}_p$. -/
theorem hlpKernel_le_one_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℚ_[p]) :
    hlpKernel (p := p) (a + b) a b x y ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmax : 0 < max ‖x‖ ‖y‖ := lt_sup_iff.mpr (Or.inl hx0)
  have hxa : ‖x‖ ^ a ≤ (max ‖x‖ ‖y‖) ^ a := Real.rpow_le_rpow hx0.le (le_max_left _ _) ha
  have hyb : ‖y‖ ^ b ≤ (max ‖x‖ ‖y‖) ^ b := Real.rpow_le_rpow hy0.le (le_max_right _ _) hb
  have hmul : ‖x‖ ^ a * ‖y‖ ^ b ≤ (max ‖x‖ ‖y‖) ^ (a + b) := by
    rw [Real.rpow_add hmax]
    exact mul_le_mul hxa hyb (Real.rpow_nonneg hy0.le b) (Real.rpow_nonneg hmax.le a)
  rw [hlpKernel_of_ne_zero hx hy]
  exact (div_le_one (Real.rpow_pos_of_pos hmax (a + b))).mpr hmul

/-- Pointwise kernel estimate: if $\lambda = a - b$ with $a \ge 0$ and $b \le 0$, then
$k_{\lambda, a, 0}(x, y) \le \lvert y \rvert_p^b$ for all $x, y \in \mathbb{Q}_p$. -/
theorem hlpKernel_le_rpow {lam a b : ℝ} (heq : lam = a - b) (ha : 0 ≤ a) (hb : b ≤ 0)
    (x y : ℚ_[p]) :
    hlpKernel (p := p) lam a 0 x y ≤ ‖y‖ ^ b := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.rpow_nonneg]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : hlpKernel (p := p) (a + (-b)) a (-b) x y ≤ 1 :=
    hlpKernel_le_one_of_nonneg ha (neg_nonneg.mpr hb) x y
  rw [← sub_eq_add_neg, ← heq, hlpKernel_eq_rpow_mul_zero_right] at h1
  have hyb_pos : 0 < ‖y‖ ^ (-b) := Real.rpow_pos_of_pos hy0 (-b)
  have hle : hlpKernel (p := p) lam a 0 x y ≤ (‖y‖ ^ (-b))⁻¹ :=
    (le_div_iff₀' hyb_pos).mpr (by simpa [one_div] using h1) |>.trans_eq (one_div _)
  rwa [← Real.rpow_neg hy0.le, neg_neg] at hle

/-- Supremum bound for $k_{\lambda, a, 0}$: when $\lambda > 0$, $\lambda = a - b$, $a \ge 0$,
and $b \le 0$, there exists $C > 0$ such that
$\sup_{x \in \mathbb{Q}_p^*} k_{\lambda, a, 0}(x, y) \le C \lvert y \rvert_p^b$ for all
$y \in \mathbb{Q}_p^*$. -/
theorem lemma_sup_hlpKernel {lam a b : ℝ} (hlam : 0 < lam) (heq : lam = a - b)
    (ha : 0 ≤ a) (hb : b ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℚ_[p], y ≠ 0 →
      BddAbove (Set.range fun x : {x : ℚ_[p] // x ≠ 0} ↦ hlpKernel (p := p) lam a 0 x.1 y) ∧
      sSup (Set.range fun x : {x : ℚ_[p] // x ≠ 0} ↦ hlpKernel (p := p) lam a 0 x.1 y) ≤
        C * ‖y‖ ^ b := by
  refine ⟨1, one_pos, fun y hy ↦ ?_⟩
  have hpt : ∀ x : {x : ℚ_[p] // x ≠ 0}, hlpKernel (p := p) lam a 0 x.1 y ≤ 1 * ‖y‖ ^ b := by
    intro x
    have hx0 : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hmax : 0 < max ‖x.1‖ ‖y‖ := lt_sup_iff.mpr (Or.inl hx0)
    have hθ1 : 0 ≤ a / lam := div_nonneg ha hlam.le
    have hθ2 : 0 ≤ (-b) / lam := div_nonneg (neg_nonneg.mpr hb) hlam.le
    have hsum : a / lam + (-b) / lam = 1 := by
      field_simp [hlam.ne']
      linarith
    have hprod_le : ‖x.1‖ ^ (a / lam) * ‖y‖ ^ ((-b) / lam) ≤ max ‖x.1‖ ‖y‖ := by
      have h1 : ‖x.1‖ ^ (a / lam) ≤ (max ‖x.1‖ ‖y‖) ^ (a / lam) :=
        Real.rpow_le_rpow hx0.le (le_max_left _ _) hθ1
      have h2 : ‖y‖ ^ ((-b) / lam) ≤ (max ‖x.1‖ ‖y‖) ^ ((-b) / lam) :=
        Real.rpow_le_rpow hy0.le (le_max_right _ _) hθ2
      calc ‖x.1‖ ^ (a / lam) * ‖y‖ ^ ((-b) / lam)
          ≤ (max ‖x.1‖ ‖y‖) ^ (a / lam) * (max ‖x.1‖ ‖y‖) ^ ((-b) / lam) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg hmax.le _)
        _ = (max ‖x.1‖ ‖y‖) ^ (a / lam + (-b) / lam) := (Real.rpow_add hmax _ _).symm
        _ = max ‖x.1‖ ‖y‖ := by rw [hsum, Real.rpow_one]
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hy0.le _)) hprod_le hlam.le
    rw [Real.mul_rpow (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hy0.le _),
      ← Real.rpow_mul hx0.le, ← Real.rpow_mul hy0.le, div_mul_cancel₀ _ hlam.ne',
      div_mul_cancel₀ _ hlam.ne'] at hpow
    rw [one_mul, hlpKernel_of_ne_zero x.2 hy, Real.rpow_zero, mul_one]
    have hden : 0 < (max ‖x.1‖ ‖y‖) ^ lam := Real.rpow_pos_of_pos hmax lam
    have hyb : 0 < ‖y‖ ^ (-b) := Real.rpow_pos_of_pos hy0 (-b)
    have hdiv : ‖x.1‖ ^ a / (max ‖x.1‖ ‖y‖) ^ lam ≤ (‖y‖ ^ (-b))⁻¹ := by
      rw [div_le_iff₀ hden, ← div_eq_inv_mul, le_div_iff₀' hyb, mul_comm (‖y‖ ^ (-b))]
      exact hpow
    calc ‖x.1‖ ^ a / (max ‖x.1‖ ‖y‖) ^ lam
        ≤ (‖y‖ ^ (-b))⁻¹ := hdiv
      _ = ‖y‖ ^ b := by rw [← Real.rpow_neg hy0.le, neg_neg]
  have hbdd : BddAbove
      (Set.range fun x : {x : ℚ_[p] // x ≠ 0} ↦ hlpKernel (p := p) lam a 0 x.1 y) := by
    refine ⟨1 * ‖y‖ ^ b, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hpt x
  have hne : (Set.range fun x : {x : ℚ_[p] // x ≠ 0} ↦
      hlpKernel (p := p) lam a 0 x.1 y).Nonempty :=
    ⟨_, ⟨⟨1, one_ne_zero⟩, rfl⟩⟩
  refine ⟨hbdd, csSup_le hne ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hpt x

end KernelBounds

end Papers.arxiv_2505_09335
