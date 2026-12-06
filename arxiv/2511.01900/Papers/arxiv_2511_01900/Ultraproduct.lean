module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Boris Zilber (B. Zilber), "Dirac - von Neumann axioms in the setting of Continuous
Model Theory", arXiv:2511.01900, https://arxiv.org/abs/2511.01900. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2511_01900.WeylOperators

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Metric Ultraproduct and Operator Convergence (`arXiv:2511.01900`)

Pointed metric ultraproduct $\mathbb{U}^* \simeq_{\mathrm{iso}} \mathbb{R}$ of $\mathbb{U}(n)$,
quantitative Riemann-sum bounds and uniform multidimensional quantifier convergence, preservation
of inner products, integral kernels, and Weyl operators, and source scaling disproofs under
standard Lean axioms (`afterDaxioms.tex`, Section 4.7).

## Source correspondence (`afterDaxioms.tex`, lines 634–658, 711–783)

* Metric ultraproduct (lines 756–761): `BoundedLatticeSeq`, `MetricUltraproduct`, `stdCoord`,
  `metricUltraproductIsometryEquiv`, `image_metricUltraproduct_closedBall_eq_Icc`.
* Quantifier convergence (lines 720–745, 768–776): `tendsto_discWindowQuantifier_one`,
  `norm_discWindowQuantifier_sub_contWindowQuantifier_le`, `tendsto_discWindowQuantifier_uniform`,
  `continuous_contWindowQuantifier`.
* Inner products, kernels, Weyl operators (lines 777–780): `tendsto_discInner_restrictToDisc`,
  `tendsto_discKernelOp_contTestSubmodule`, `tendsto_discCoordWeylU`, `tendsto_discWeylV`,
  `exists_shiftSeq_tendsto_planck`.

## Formalization Notes

* Line 641 defines discrete $\mathrm{U}$ with $\nu = 2\pi / n$ (`discWeylU`), under which
  `discWeylU` converges along converging lattice coordinates to the identity operator rather than
  `contWeylUFun` (`tendsto_discWeylU_eq_id`, `exists_tendsto_discWeylU_ne_contWeylU`), and its
  commutation phase `exp(2π i h_n / n)` tends to `1` rather than `exp(i ħ)`
  (`tendsto_discWeyl_comm_phase_one`); `discCoordWeylU` (`\nu = \mathrm{dx}_n`) repairs
  `Theorem 1` (`tendsto_discCoordWeylU`).
* Line 646 writes $\lim_{n \to \infty} h_n / \sqrt{n} = \hbar$ rather than
  $\mathrm{dx}_n \cdot h_n = \sqrt{2\pi / n}\,h_n \to \hbar$; under $h_n / \sqrt{n} \to \hbar$,
  `discWeylV` converges to `contWeylVFun (√(2π) * ħ)` rather than `contWeylVFun ħ`
  (`tendsto_discWeylV_of_div_sqrt_tendsto`, `exists_tendsto_div_sqrt_discWeylV_ne_contWeylV`).
* Line 749 writes $\lim_{n/\mathcal{D}} h_n / n = \hbar(\infty)$ instead of
  $\lim_{n/\mathcal{D}} \mathrm{dx}_n \cdot h_n = \hbar$; for
  $h_n / (n + 1) \to \hbar \in (0, 1/2)$, the cyclic shift of $0$ diverges to $+\infty$
  (`tendsto_dist_shift_atTop_of_div_tendsto_pos`, `eventually_discWeylV_zero_of_div_tendsto_pos`).
-/

public section

namespace Papers.arxiv_2511_01900

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Pointed Metric Ultraproduct and Isometric Identification with `ℝ` -/

/-- Origin `0` in `FiniteLattice n` for `n ≠ 0`. -/
def finiteLatticeZero (n : ℕ) [NeZero n] : FiniteLattice n :=
  ⟨0, by omega, by have := NeZero.pos n; omega⟩
/-- Defining coordinate constructor for `finiteLatticeZero`. -/
theorem finiteLatticeZero_def (n : ℕ) [NeZero n] :
    finiteLatticeZero n = ⟨0, by omega, by have := NeZero.pos n; omega⟩ := by rfl
/-- Integer coordinate of `finiteLatticeZero n`. -/
@[simp] theorem finiteLatticeZero_val (n : ℕ) [NeZero n] : (finiteLatticeZero n).val = 0 := by rfl
/-- Real coordinate of `finiteLatticeZero n`. -/
@[simp] theorem latticeCoord_finiteLatticeZero (n : ℕ) [NeZero n] :
    latticeCoord n (finiteLatticeZero n) = 0 := by simp [latticeCoord_def]
/-- Distance from `finiteLatticeZero n` in `FiniteLattice n` equals `|latticeCoord n a|`. -/
theorem dist_finiteLatticeZero_eq_abs_latticeCoord (n : ℕ) [NeZero n] (a : FiniteLattice n) :
    dist a (finiteLatticeZero n) = |latticeCoord n a| := by
  have hle : |a.val - (finiteLatticeZero n).val| ≤ (n : ℤ) / 2 := by
    rw [finiteLatticeZero_val, sub_zero, abs_le]; have := a.lower_le; have := a.lt_upper; omega
  rw [finiteLattice_dist_eq_abs hle, finiteLatticeZero_val, Int.cast_zero, sub_zero,
    latticeCoord_def, abs_mul, abs_of_nonneg (latticeStep_nonneg n)]

/-- For any real bound `M`, eventually `6 ≤ n` and `M < latticeStep n * (⌊n/2⌋ - 1)`. -/
theorem eventually_lt_latticeStep_mul_half (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, 6 ≤ n ∧ M < latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ) := by
  let M' : ℝ := max M 0
  filter_upwards [eventually_ge_atTop 6, eventually_ge_atTop (⌈4 * M' ^ 2⌉₊ + 1)] with n hn6 hnM
  have hq : (n : ℝ) ≤ 4 * (((n : ℤ) / 2 - 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (n : ℤ) ≤ 4 * ((n : ℤ) / 2 - 1))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hceil : 4 * M' ^ 2 < (n : ℝ) := by
    linarith [Nat.le_ceil (4 * M' ^ 2), (by exact_mod_cast hnM : (⌈4 * M' ^ 2⌉₊ + 1 : ℝ) ≤ n)]
  have h1 : (n : ℝ) / 4 ≤ (((n : ℤ) / 2 - 1 : ℤ) : ℝ) := by linarith
  have hsq : M' ^ 2 < (latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ)) ^ 2 := calc
    M' ^ 2 < (n : ℝ) / 4 := by linarith
    _ ≤ (2 * Real.pi / (n : ℝ)) * ((n : ℝ) / 4) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; nlinarith [Real.two_le_pi]
    _ ≤ (2 * Real.pi / (n : ℝ)) * (((n : ℤ) / 2 - 1 : ℤ) : ℝ) ^ 2 := by gcongr
    _ = (latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ)) ^ 2 := by rw [mul_pow, latticeStep_sq]
  have hrhs : 0 < latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ) :=
    mul_pos (latticeStep_pos (by omega)) (by linarith)
  exact ⟨hn6, (le_max_left M 0).trans_lt (by nlinarith [le_max_right M 0])⟩

private lemma mem_lattice_bounds_of_mul_lt {n : ℕ} (hn : 0 < n) {m : ℤ}
    (hlt : latticeStep n * |(m : ℝ)| < latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ)) :
    |(m : ℤ)| ≤ (n : ℤ) / 2 ∧ -((n : ℤ) / 2) ≤ m ∧ m < ((n : ℤ) + 1) / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (lt_of_mul_lt_mul_left hlt (latticeStep_pos hn).le)
  have h1' : -((n : ℤ) / 2 - 1) < m := Int.cast_lt.1 (by simpa using h1)
  have h2' : m < (n : ℤ) / 2 - 1 := Int.cast_lt.1 h2
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, by omega, by omega⟩

/-- The lattice mesh spacing `latticeStep n` converges to `0` as `n → ∞`. -/
theorem tendsto_latticeStep_atTop : Tendsto latticeStep atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ 2 * Real.pi / (n : ℝ)) atTop (𝓝 0))
  rw [Real.sqrt_zero] at h; exact h.congr fun n ↦ (latticeStep_def n).symm

private lemma floor_div_mul_bounds {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    x - dx < dx * (⌊x / dx⌋ : ℝ) ∧ dx * (⌊x / dx⌋ : ℝ) ≤ x := by
  refine ⟨?_, (le_div_iff₀' hdx).1 (Int.floor_le _)⟩
  have h := mul_lt_mul_of_pos_left (Int.sub_one_lt_floor (x / dx)) hdx
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ hdx.ne'] at h

/-- Along a nonprincipal ultrafilter `(𝒟 : Filter ℕ) ≤ Filter.cofinite`, `n ↦ n + 1` diverges. -/
theorem tendsto_add_one_of_le_cofinite {𝒟 : Ultrafilter ℕ}
    (h𝒟 : (𝒟 : Filter ℕ) ≤ Filter.cofinite) : Tendsto (fun n : ℕ ↦ n + 1) (𝒟 : Filter ℕ) atTop :=
  (tendsto_add_atTop_nat 1).mono_left (by simpa [Nat.cofinite_eq_atTop] using h𝒟)

/-- Lattice point sequence in `FiniteLattice (nSeq j)` bounded on a member of `𝒟`. -/
structure BoundedLatticeSeq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) : Type where
  /-- Lattice point selected at index `j`. -/
  seq : (j : ℕ) → FiniteLattice (nSeq j)
  /-- Ultrafilter-eventual coordinate bound. -/
  bdd : ∃ M : ℝ, { j : ℕ | |latticeCoord (nSeq j) (seq j)| ≤ M } ∈ (𝒟 : Filter ℕ)

/-- Zero bounded lattice sequence selecting `finiteLatticeZero (nSeq j)` at every index. -/
def zeroBoundedSeq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)] :
    BoundedLatticeSeq 𝒟 nSeq :=
  ⟨fun j ↦ finiteLatticeZero (nSeq j), 0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
/-- Coordinatewise evaluation of `zeroBoundedSeq`. -/
@[simp] theorem zeroBoundedSeq_seq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (j : ℕ) : (zeroBoundedSeq 𝒟 nSeq).seq j = finiteLatticeZero (nSeq j) := by rfl

private lemma exists_tendsto_ultrafilter_of_bdd {𝒟 : Ultrafilter ℕ} {f : ℕ → ℝ}
    (hbdd : ∃ M : ℝ, { j : ℕ | |f j| ≤ M } ∈ (𝒟 : Filter ℕ)) :
    ∃ x : ℝ, Tendsto f (𝒟 : Filter ℕ) (𝓝 x) := by
  rcases hbdd with ⟨M, hM⟩
  have hmem : Set.Icc (-max M 0) (max M 0) ∈ 𝒟.map f := by
    change { j : ℕ | f j ∈ Set.Icc (-max M 0) (max M 0) } ∈ (𝒟 : Filter ℕ)
    filter_upwards [hM] with j hj using abs_le.1 (hj.trans (le_max_left M 0))
  obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.1 isCompact_Icc (𝒟.map f) hmem
  exact ⟨x, hx⟩

/-- Standard-part real coordinate of a bounded lattice sequence along `𝒟`. -/
noncomputable def stdCoordSeq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    (u : BoundedLatticeSeq 𝒟 nSeq) : ℝ := (exists_tendsto_ultrafilter_of_bdd u.bdd).choose
/-- `latticeCoord (nSeq j) (u.seq j)` converges along `𝒟` to `stdCoordSeq 𝒟 nSeq u`. -/
theorem tendsto_latticeCoord_stdCoordSeq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    (u : BoundedLatticeSeq 𝒟 nSeq) :
    Tendsto (fun j ↦ latticeCoord (nSeq j) (u.seq j)) (𝒟 : Filter ℕ) (𝓝 (stdCoordSeq 𝒟 nSeq u)) :=
  (exists_tendsto_ultrafilter_of_bdd u.bdd).choose_spec
/-- Uniqueness characterization of `stdCoordSeq`. -/
theorem stdCoordSeq_eq_of_tendsto {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ}
    {u : BoundedLatticeSeq 𝒟 nSeq} {x : ℝ}
    (hx : Tendsto (fun j ↦ latticeCoord (nSeq j) (u.seq j)) (𝒟 : Filter ℕ) (𝓝 x)) :
    stdCoordSeq 𝒟 nSeq u = x := tendsto_nhds_unique (tendsto_latticeCoord_stdCoordSeq 𝒟 nSeq u) hx
/-- Standard coordinate of `zeroBoundedSeq` is `0`. -/
@[simp] theorem stdCoordSeq_zeroBoundedSeq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] : stdCoordSeq 𝒟 nSeq (zeroBoundedSeq 𝒟 nSeq) = 0 :=
  stdCoordSeq_eq_of_tendsto (by simp)

private lemma bdd_dist_seq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (u v : BoundedLatticeSeq 𝒟 nSeq) :
    ∃ M : ℝ, { j : ℕ | |dist (u.seq j) (v.seq j)| ≤ M } ∈ (𝒟 : Filter ℕ) := by
  rcases u.bdd with ⟨Mu, hMu⟩; rcases v.bdd with ⟨Mv, hMv⟩; refine ⟨Mu + Mv, ?_⟩
  filter_upwards [hMu, hMv] with j hju hjv
  have htri := dist_triangle (u.seq j) (finiteLatticeZero (nSeq j)) (v.seq j)
  rw [dist_comm (finiteLatticeZero (nSeq j)), dist_finiteLatticeZero_eq_abs_latticeCoord,
    dist_finiteLatticeZero_eq_abs_latticeCoord] at htri
  rw [abs_of_nonneg dist_nonneg]; linarith

/-- Ultrafilter limit of cyclic lattice distances between two bounded lattice sequences. -/
noncomputable def ultraSeqDist (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (u v : BoundedLatticeSeq 𝒟 nSeq) : ℝ :=
  (exists_tendsto_ultrafilter_of_bdd (bdd_dist_seq 𝒟 nSeq u v)).choose
/-- `dist (u.seq j) (v.seq j)` converges along `𝒟` to `ultraSeqDist 𝒟 nSeq u v`. -/
theorem tendsto_ultraSeqDist (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    (u v : BoundedLatticeSeq 𝒟 nSeq) :
    Tendsto (fun j ↦ dist (u.seq j) (v.seq j)) (𝒟 : Filter ℕ) (𝓝 (ultraSeqDist 𝒟 nSeq u v)) :=
  (exists_tendsto_ultrafilter_of_bdd (bdd_dist_seq 𝒟 nSeq u v)).choose_spec

/-- Metric ultraproduct equivalence identifying sequences at zero ultrafilter distance. -/
def metricUltraproductSetoid (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)] :
    Setoid (BoundedLatticeSeq 𝒟 nSeq) where
  r u v := Tendsto (fun j ↦ dist (u.seq j) (v.seq j)) (𝒟 : Filter ℕ) (𝓝 0)
  iseqv := { refl := fun _ ↦ by simp
             symm := fun huv ↦ by simpa [dist_comm] using huv
             trans := fun {u v w} huv hvw ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
               tendsto_const_nhds (by simpa using huv.add hvw) (fun _ ↦ dist_nonneg)
               (fun j ↦ dist_triangle (u.seq j) (v.seq j) (w.seq j)) }
/-- Equivalence in `metricUltraproductSetoid` iff `dist (u.seq j) (v.seq j) → 0` along `𝒟`. -/
theorem metricUltraproductSetoid_rel_iff (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] (u v : BoundedLatticeSeq 𝒟 nSeq) :
    (metricUltraproductSetoid 𝒟 nSeq).r u v ↔
      Tendsto (fun j ↦ dist (u.seq j) (v.seq j)) (𝒟 : Filter ℕ) (𝓝 0) := by rfl
/-- Pointed metric ultraproduct of `FiniteLattice (nSeq j)` along the ultrafilter `𝒟`. -/
abbrev MetricUltraproduct (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)] : Type :=
  Quotient (metricUltraproductSetoid 𝒟 nSeq)

private lemma ultraSeqDist_congr (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)]
    {u u' v v' : BoundedLatticeSeq 𝒟 nSeq} (hu : (metricUltraproductSetoid 𝒟 nSeq).r u u')
    (hv : (metricUltraproductSetoid 𝒟 nSeq).r v v') :
    ultraSeqDist 𝒟 nSeq u v = ultraSeqDist 𝒟 nSeq u' v' := by
  have hdiff : Tendsto (fun j ↦ |dist (u.seq j) (v.seq j) - dist (u'.seq j) (v'.seq j)|)
      (𝒟 : Filter ℕ) (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hu.add hv) (fun _ ↦ abs_nonneg _) fun j ↦ abs_sub_le_iff.2
      ⟨by linarith [dist_triangle4 (u.seq j) (u'.seq j) (v'.seq j) (v.seq j),
            dist_comm (v'.seq j) (v.seq j)],
       by linarith [dist_triangle4 (u'.seq j) (u.seq j) (v.seq j) (v'.seq j),
            dist_comm (u'.seq j) (u.seq j)]⟩
  exact sub_eq_zero.1 (abs_eq_zero.1 (tendsto_nhds_unique
    (((tendsto_ultraSeqDist 𝒟 nSeq u v).sub (tendsto_ultraSeqDist 𝒟 nSeq u' v')).abs) hdiff))

/-- Metric space structure on `MetricUltraproduct 𝒟 nSeq` via ultrafilter distance limits. -/
noncomputable instance (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ) [∀ j, NeZero (nSeq j)] :
    MetricSpace (MetricUltraproduct 𝒟 nSeq) where
  dist := Quotient.lift₂ (ultraSeqDist 𝒟 nSeq) (by
    intro _ _ _ _ hu hv; exact ultraSeqDist_congr 𝒟 nSeq hu hv)
  dist_self := Quotient.ind fun u ↦
    tendsto_nhds_unique (tendsto_ultraSeqDist 𝒟 nSeq u u) (by simp)
  dist_comm := Quotient.ind₂ fun u v ↦ tendsto_nhds_unique (tendsto_ultraSeqDist 𝒟 nSeq u v)
    (by simpa [dist_comm] using tendsto_ultraSeqDist 𝒟 nSeq v u)
  dist_triangle p q r := Quotient.inductionOn₃ p q r fun u v w ↦
    le_of_tendsto_of_tendsto (tendsto_ultraSeqDist 𝒟 nSeq u w)
      ((tendsto_ultraSeqDist 𝒟 nSeq u v).add (tendsto_ultraSeqDist 𝒟 nSeq v w))
      (Filter.Eventually.of_forall fun j ↦ dist_triangle (u.seq j) (v.seq j) (w.seq j))
  eq_of_dist_eq_zero {p q} := Quotient.inductionOn₂ p q fun u v h0 ↦
    Quotient.sound ((metricUltraproductSetoid_rel_iff 𝒟 nSeq u v).2 (by
      have heq : ultraSeqDist 𝒟 nSeq u v = 0 := h0
      simpa [heq] using tendsto_ultraSeqDist 𝒟 nSeq u v))
/-- Distance on quotient classes in `MetricUltraproduct 𝒟 nSeq` equals `ultraSeqDist`. -/
@[simp] theorem dist_metricUltraproduct_mk (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] (u v : BoundedLatticeSeq 𝒟 nSeq) :
    dist (⟦u⟧ : MetricUltraproduct 𝒟 nSeq) ⟦v⟧ = ultraSeqDist 𝒟 nSeq u v := by rfl

/-- On bounded lattice sequences, cyclic lattice distance eventually agrees with Euclidean
coordinate distance when `nSeq` diverges along `𝒟`. -/
theorem eventually_dist_eq_abs_latticeCoord (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop)
    (u v : BoundedLatticeSeq 𝒟 nSeq) :
    { j : ℕ | dist (u.seq j) (v.seq j) =
      |latticeCoord (nSeq j) (u.seq j) - latticeCoord (nSeq j) (v.seq j)| } ∈
      (𝒟 : Filter ℕ) := by
  rcases u.bdd with ⟨Mu, hMu⟩; rcases v.bdd with ⟨Mv, hMv⟩
  filter_upwards [hMu, hMv, hn.eventually (eventually_lt_latticeStep_mul_half (Mu + Mv))] with
    j hju hjv ⟨_, hjM⟩
  have hdx : 0 < latticeStep (nSeq j) := latticeStep_pos (NeZero.pos (nSeq j))
  have heq : latticeStep (nSeq j) * |((u.seq j - v.seq j : ℤ) : ℝ)| =
      |latticeCoord (nSeq j) (u.seq j) - latticeCoord (nSeq j) (v.seq j)| := by
    rw [Int.cast_sub, latticeCoord_sub, abs_mul, abs_of_nonneg hdx.le]
  have hle := heq.trans_le ((abs_sub _ _).trans (add_le_add hju hjv))
  have habs := (mem_lattice_bounds_of_mul_lt (NeZero.pos _) (hle.trans_lt hjM)).1
  rw [finiteLattice_dist_eq_abs habs, latticeCoord_sub, abs_mul, abs_of_nonneg hdx.le]

private lemma ultraSeqDist_eq_abs_stdCoordSeq {𝒟 : Ultrafilter ℕ} {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop)
    (u v : BoundedLatticeSeq 𝒟 nSeq) :
    ultraSeqDist 𝒟 nSeq u v = |stdCoordSeq 𝒟 nSeq u - stdCoordSeq 𝒟 nSeq v| := by
  refine tendsto_nhds_unique (tendsto_ultraSeqDist 𝒟 nSeq u v)
    ((((tendsto_latticeCoord_stdCoordSeq 𝒟 nSeq u).sub
      (tendsto_latticeCoord_stdCoordSeq 𝒟 nSeq v)).abs).congr' ?_)
  filter_upwards [eventually_dist_eq_abs_latticeCoord 𝒟 hn u v] with _ hj using hj.symm

/-- Standard-part map descending from `MetricUltraproduct 𝒟 nSeq` to `ℝ`. -/
noncomputable def stdCoord (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) : MetricUltraproduct 𝒟 nSeq → ℝ :=
  Quotient.lift (stdCoordSeq 𝒟 nSeq) fun u v huv ↦ sub_eq_zero.1 <| abs_eq_zero.1 <| by
    rw [← ultraSeqDist_eq_abs_stdCoordSeq hn u v]
    exact tendsto_nhds_unique (tendsto_ultraSeqDist 𝒟 nSeq u v) huv
/-- Evaluation of `stdCoord` on a quotient class `⟦u⟧`. -/
@[simp] theorem stdCoord_mk (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) (u : BoundedLatticeSeq 𝒟 nSeq) :
    stdCoord 𝒟 hn ⟦u⟧ = stdCoordSeq 𝒟 nSeq u := by rfl
/-- Distance in `MetricUltraproduct 𝒟 nSeq` equals Euclidean distance of `stdCoord` images. -/
theorem dist_metricUltraproduct_eq (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) (p q : MetricUltraproduct 𝒟 nSeq) :
    dist p q = dist (stdCoord 𝒟 hn p) (stdCoord 𝒟 hn q) :=
  Quotient.inductionOn₂ p q fun u v ↦ by rw [dist_metricUltraproduct_mk, stdCoord_mk, stdCoord_mk,
    Real.dist_eq, ultraSeqDist_eq_abs_stdCoordSeq hn u v]

private noncomputable def approxBoundedSeq (𝒟 : Ultrafilter ℕ) (nSeq : ℕ → ℕ)
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) (x : ℝ) :
    BoundedLatticeSeq 𝒟 nSeq where
  seq j := let m : ℤ := ⌊x / latticeStep (nSeq j)⌋
    if h : -((nSeq j : ℤ) / 2) ≤ m ∧ m < ((nSeq j : ℤ) + 1) / 2 then ⟨m, h.1, h.2⟩
    else finiteLatticeZero (nSeq j)
  bdd := by
    refine ⟨|x| + 1, ?_⟩; filter_upwards [(tendsto_latticeStep_atTop.comp hn).eventually
      (eventually_le_nhds zero_lt_one)] with j hj1
    have hj1' : latticeStep (nSeq j) ≤ 1 := hj1; dsimp; split_ifs with h
    · obtain ⟨hgt, hle⟩ := floor_div_mul_bounds (latticeStep_pos (NeZero.pos (nSeq j))) x
      rw [latticeCoord_def]; dsimp
      exact abs_le.2 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · rw [latticeCoord_finiteLatticeZero, abs_zero]; positivity

private lemma stdCoordSeq_approxBoundedSeq (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) (x : ℝ) :
    stdCoordSeq 𝒟 nSeq (approxBoundedSeq 𝒟 nSeq hn x) = x := by
  apply stdCoordSeq_eq_of_tendsto; rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hn.eventually (eventually_lt_latticeStep_mul_half (|x| + 1)),
    (tendsto_latticeStep_atTop.comp hn).eventually
      (eventually_lt_nhds (lt_min hε zero_lt_one))] with j ⟨_, hjM⟩ hjstep
  have hjε : latticeStep (nSeq j) < ε := lt_of_lt_of_le hjstep (min_le_left _ _)
  have hj1 : latticeStep (nSeq j) < 1 := lt_of_lt_of_le hjstep (min_le_right _ _)
  have hdx : 0 < latticeStep (nSeq j) := latticeStep_pos (NeZero.pos (nSeq j))
  let m : ℤ := ⌊x / latticeStep (nSeq j)⌋; obtain ⟨hgt, hle⟩ := floor_div_mul_bounds hdx x
  have hm_abs : latticeStep (nSeq j) * |(m : ℝ)| ≤ |x| + 1 := by
    rw [← abs_of_pos hdx, ← abs_mul, abs_le]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hm_b := (mem_lattice_bounds_of_mul_lt (NeZero.pos (nSeq j)) (hm_abs.trans_lt hjM)).2
  have hcoord : latticeCoord (nSeq j) ((approxBoundedSeq 𝒟 nSeq hn x).seq j) =
      latticeStep (nSeq j) * (m : ℝ) := by simp [approxBoundedSeq, hm_b, m, latticeCoord_def]
  rw [hcoord, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Isometric equivalence between `MetricUltraproduct 𝒟 nSeq` and `ℝ` induced by `stdCoord`. -/
noncomputable def metricUltraproductIsometryEquiv (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) :
    MetricUltraproduct 𝒟 nSeq ≃ᵢ ℝ where
  toFun := stdCoord 𝒟 hn
  invFun x := ⟦approxBoundedSeq 𝒟 nSeq hn x⟧
  left_inv p :=
    (Isometry.of_dist_eq fun a b ↦ (dist_metricUltraproduct_eq 𝒟 hn a b).symm).injective
      (stdCoordSeq_approxBoundedSeq 𝒟 hn (stdCoord 𝒟 hn p))
  right_inv x := stdCoordSeq_approxBoundedSeq 𝒟 hn x
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ (dist_metricUltraproduct_eq 𝒟 hn a b).symm
/-- `metricUltraproductIsometryEquiv` acts by `stdCoord`. -/
@[simp] theorem metricUltraproductIsometryEquiv_apply (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop)
    (p : MetricUltraproduct 𝒟 nSeq) :
    metricUltraproductIsometryEquiv 𝒟 hn p = stdCoord 𝒟 hn p := by rfl
/-- `metricUltraproductIsometryEquiv` sends the origin class `⟦zeroBoundedSeq 𝒟 nSeq⟧` to `0`. -/
theorem metricUltraproductIsometryEquiv_zero (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) :
    metricUltraproductIsometryEquiv 𝒟 hn ⟦zeroBoundedSeq 𝒟 nSeq⟧ = 0 := by simp
/-- Under `metricUltraproductIsometryEquiv`, the closed ball of radius `m` around the origin in
`MetricUltraproduct 𝒟 nSeq` maps onto `Set.Icc (-m) m` in `ℝ`. -/
theorem image_metricUltraproduct_closedBall_eq_Icc (𝒟 : Ultrafilter ℕ) {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] (hn : Tendsto nSeq (𝒟 : Filter ℕ) atTop) (m : ℝ) :
    metricUltraproductIsometryEquiv 𝒟 hn ''
      Metric.closedBall ⟦zeroBoundedSeq 𝒟 nSeq⟧ m = Set.Icc (-m) m := by
  rw [(metricUltraproductIsometryEquiv 𝒟 hn).image_closedBall,
    metricUltraproductIsometryEquiv_zero, Real.closedBall_eq_Icc, zero_sub, zero_add]

/-! ### 2. Quantitative Riemann-Sum Error Bounds and Uniform Local Quantifier Convergence -/

private lemma mem_Icc_ceil_floor_iff {dx m₁ m₂ : ℝ} (hdx : 0 < dx) (m : ℤ) :
    (m₁ ≤ dx * (m : ℝ) ∧ dx * (m : ℝ) ≤ m₂) ↔ m ∈ Finset.Icc ⌈m₁ / dx⌉ ⌊m₂ / dx⌋ := by
  rw [Finset.mem_Icc, ← div_le_iff₀' hdx, ← le_div_iff₀' hdx, Int.ceil_le, Int.le_floor]

private lemma mem_Icc_of_uIoc {u v x : ℝ} (huv : u ≤ v) (hx : x ∈ Set.uIoc u v) :
    x ∈ Set.Icc u v := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le huv] at hx)

private lemma norm_discRiemannSum_sub_setIntegral_le {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℝ}
    (hm : m₁ ≤ m₂) (hfit : max |m₁| |m₂| < latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ))
    {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Set.Icc m₁ m₂)) {B δ : ℝ} (hB0 : 0 ≤ B) (hδ0 : 0 ≤ δ)
    (hB : ∀ x ∈ Set.Icc m₁ m₂, ‖f x‖ ≤ B)
    (hδ : ∀ x ∈ Set.Icc m₁ m₂, ∀ y ∈ Set.Icc m₁ m₂, |x - y| ≤ latticeStep n → ‖f x - f y‖ ≤ δ) :
    ‖(latticeStep n : ℂ) *
        (∑ k : FiniteLattice n with m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂,
          f (latticeCoord n k)) -
      ∫ x in Set.Icc m₁ m₂, f x‖ ≤ δ * (m₂ - m₁) + 3 * B * latticeStep n := by
  set dx := latticeStep n; have hdx : 0 < dx := latticeStep_pos hn
  let a : ℤ := ⌈m₁ / dx⌉; let b : ℤ := ⌊m₂ / dx⌋
  have hmem_lat : ∀ m ∈ Finset.Icc a b, -((n : ℤ) / 2) ≤ m ∧ m < ((n : ℤ) + 1) / 2 :=
    fun m hm_ab ↦ by
      rcases (mem_Icc_ceil_floor_iff hdx m).2 hm_ab with ⟨hm1, hm2⟩
      have habs : dx * |(m : ℝ)| ≤ max |m₁| |m₂| := by
        rw [← abs_of_pos hdx, ← abs_mul, abs_le]
        exact ⟨by linarith [neg_abs_le m₁, le_max_left |m₁| |m₂|],
          by linarith [le_abs_self m₂, le_max_right |m₁| |m₂|]⟩
      exact (mem_lattice_bounds_of_mul_lt hn (habs.trans_lt hfit)).2
  have hsum_eq : (∑ k : FiniteLattice n with m₁ ≤ latticeCoord n k ∧ latticeCoord n k ≤ m₂,
      f (latticeCoord n k)) = ∑ m ∈ Finset.Icc a b, f (dx * (m : ℝ)) :=
    Finset.sum_bij (fun k _ ↦ k.val)
      (fun k hk ↦ (mem_Icc_ceil_floor_iff hdx k.val).1 (Finset.mem_filter.1 hk).2)
      (fun _ _ _ _ h ↦ FiniteLattice.ext h)
      (fun m hm_ab ↦ ⟨⟨m, (hmem_lat m hm_ab).1, (hmem_lat m hm_ab).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_Icc_ceil_floor_iff hdx m).2 hm_ab⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm]
  have hint : ∀ u v : ℝ, m₁ ≤ u → u ≤ v → v ≤ m₂ → IntervalIntegrable f volume u v :=
    fun u v hu huv hv ↦ (hf_cont.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have hbnd : ∀ u v : ℝ, m₁ ≤ u → u ≤ v → v ≤ m₂ → v - u ≤ dx → ‖∫ x in u..v, f x‖ ≤ B * dx :=
    fun u v hu huv hv hvu ↦
      (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
        hB x ⟨hu.trans (mem_Icc_of_uIoc huv hx).1, (mem_Icc_of_uIoc huv hx).2.trans hv⟩).trans
        (by rw [abs_of_nonneg (sub_nonneg.2 huv)]; exact mul_le_mul_of_nonneg_left hvu hB0)
  by_cases hab : a ≤ b
  · let N : ℕ := (b - a).toNat; have hb_eq : a + (N : ℤ) = b := by omega
    let g : ℕ → ℝ := fun j ↦ dx * ((a + j : ℤ) : ℝ)
    have hg0_ge : m₁ ≤ g 0 := by
      dsimp [g]; simp only [add_zero]; exact (div_le_iff₀' hdx).1 (Int.le_ceil _)
    have hg0_lt : g 0 - m₁ ≤ dx := by
      have hm1 := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (m₁ / dx)) hdx
      rw [mul_add, mul_div_cancel₀ _ hdx.ne', mul_one] at hm1
      dsimp [g, a]; simp only [add_zero]; linarith
    have hgN_eq : g N = dx * (b : ℝ) := by dsimp [g]; rw [hb_eq]
    have hgN_le : g N ≤ m₂ := hgN_eq ▸ (le_div_iff₀' hdx).1 (Int.floor_le _)
    have hgN_gt : m₂ - g N ≤ dx := by linarith [(floor_div_mul_bounds hdx m₂).1, hgN_eq]
    have hg_mono : ∀ {i j : ℕ}, i ≤ j → g i ≤ g j := fun {i j} hij ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : a + (i : ℤ) ≤ a + j)) hdx.le
    have hg_step : ∀ j : ℕ, g (j + 1) - g j = dx := fun j ↦ by dsimp [g]; push_cast; ring
    have hsum_split : (∑ m ∈ Finset.Icc a b, f (dx * (m : ℝ))) =
        (∑ j ∈ Finset.range N, f (g j)) + f (g N) := by
      rw [← Finset.sum_range_succ]; exact (Finset.sum_bij (fun (j : ℕ) _ ↦ a + j)
        (fun j hj ↦ Finset.mem_Icc.2 ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm_i ↦ ⟨(m - a).toNat, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hm_i; omega),
          by rw [Finset.mem_Icc] at hm_i; omega⟩) (fun _ _ ↦ rfl)).symm
    have h0N : g 0 ≤ g N := hg_mono (Nat.zero_le N)
    rw [hsum_split, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
        (hint m₁ (g 0) le_rfl hg0_ge (h0N.trans hgN_le))
        (hint (g 0) m₂ hg0_ge (h0N.trans hgN_le) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint (g 0) (g N) hg0_ge h0N hgN_le) (hint (g N) m₂ (hg0_ge.trans h0N) hgN_le le_rfl),
      ← intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
        hint (g j) (g (j + 1)) (hg0_ge.trans (hg_mono (Nat.zero_le j)))
          (hg_mono (Nat.le_succ j)) ((hg_mono (Nat.succ_le_of_lt hj)).trans hgN_le)]
    have hcell : ‖(dx : ℂ) * (∑ j ∈ Finset.range N, f (g j)) -
        ∑ j ∈ Finset.range N, ∫ x in (g j)..(g (j + 1)), f x‖ ≤ δ * (m₂ - m₁) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (((Finset.sum_le_sum (g := fun _ ↦ δ * dx) fun j hj ↦
        ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans ?_)
      · have hlo : m₁ ≤ g j := hg0_ge.trans (hg_mono (Nat.zero_le j))
        have hhi : g (j + 1) ≤ m₂ :=
          (hg_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans hgN_le
        have hle : g j ≤ g (j + 1) := hg_mono (Nat.le_succ j)
        rw [show (dx : ℂ) * f (g j) = ∫ _x in (g j)..(g (j + 1)), f (g j) by
            rw [intervalIntegral.integral_const, hg_step j, Complex.real_smul],
          ← intervalIntegral.integral_sub intervalIntegrable_const (hint _ _ hlo hle hhi)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_).trans_eq
          (by rw [hg_step j, abs_of_pos hdx])
        have hx_m := mem_Icc_of_uIoc hle hx
        refine hδ (g j) ⟨hlo, hle.trans hhi⟩ x ⟨hlo.trans hx_m.1, hx_m.2.trans hhi⟩ ?_
        rw [abs_of_nonpos (by linarith [hx_m.1]), neg_sub]; linarith [hx_m.2, hg_step j]
      · have hNdx : (N : ℝ) * dx = g N - g 0 := by dsimp [g]; push_cast; ring
        nlinarith
    have hend : ‖(dx : ℂ) * f (g N)‖ ≤ B * dx := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdx.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB (g N) ⟨hg0_ge.trans h0N, hgN_le⟩) hdx.le
    rw [show ((dx : ℂ) * ∑ j ∈ Finset.range N, f (g j) + (dx : ℂ) * f (g N)) -
        ((∫ x in m₁..(g 0), f x) + ((∑ j ∈ Finset.range N, ∫ x in (g j)..(g (j + 1)), f x) +
          ∫ x in (g N)..m₂, f x)) =
        ((dx : ℂ) * (∑ j ∈ Finset.range N, f (g j)) -
          ∑ j ∈ Finset.range N, ∫ x in (g j)..(g (j + 1)), f x) +
        ((dx : ℂ) * f (g N) - (∫ x in m₁..(g 0), f x) - ∫ x in (g N)..m₂, f x) by ring]
    have h3 : ‖(dx : ℂ) * f (g N) - (∫ x in m₁..(g 0), f x) - ∫ x in (g N)..m₂, f x‖ ≤
        3 * B * dx := by
      linarith [(norm_sub_le ((dx : ℂ) * f (g N) - ∫ x in m₁..(g 0), f x)
        (∫ x in (g N)..m₂, f x)).trans (add_le_add (norm_sub_le _ _) le_rfl), hend,
        hbnd m₁ (g 0) le_rfl hg0_ge (h0N.trans hgN_le) hg0_lt,
        hbnd (g N) m₂ (hg0_ge.trans h0N) hgN_le le_rfl hgN_gt]
    exact (norm_add_le _ _).trans (add_le_add hcell h3)
  · rw [Finset.Icc_eq_empty_of_lt (not_le.1 hab), Finset.sum_empty, mul_zero, zero_sub, norm_neg]
    have hba1 : (b : ℝ) + 1 ≤ a := by exact_mod_cast (by omega : b + 1 ≤ a)
    have hdiv : m₂ / dx - m₁ / dx < 1 := by
      linarith [Int.lt_floor_add_one (m₂ / dx), Int.ceil_lt_add_one (m₁ / dx)]
    rw [← sub_div, div_lt_iff₀ hdx] at hdiv
    nlinarith [hbnd m₁ m₂ le_rfl hm le_rfl (by linarith),
      mul_nonneg hδ0 (sub_nonneg.2 hm), mul_nonneg hB0 hdx.le]

/-- Quantitative `O(latticeStep n)` Riemann-sum error bound for unary bounded-window quantifiers
on functions Lipschitz and bounded on `Set.Icc m₁ m₂`. -/
theorem norm_discWindowQuantifier_sub_contWindowQuantifier_le {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℝ}
    (hm : m₁ ≤ m₂) (hfit : max |m₁| |m₂| < latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ))
    {f : ℝ → ℂ} {K : ℝ≥0} (hf_lip : LipschitzOnWith K f (Set.Icc m₁ m₂))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ Set.Icc m₁ m₂, ‖f x‖ ≤ B) :
    ‖discWindowQuantifier 0 n m₁ m₂ (fun q ↦ f (latticeCoord n (q 0))) Fin.elim0 -
        contWindowQuantifier 0 m₁ m₂ (fun z ↦ f (z 0)) Fin.elim0‖ ≤
      ((K : ℝ) * (m₂ - m₁) + 3 * B) * latticeStep n := by
  rw [discWindowQuantifier_apply, contWindowQuantifier_apply]
  refine (norm_discRiemannSum_sub_setIntegral_le hn hm hfit hf_lip.continuousOn hB0
    (mul_nonneg K.coe_nonneg (latticeStep_nonneg n)) hB fun x hx y hy hxy ↦ ?_).trans_eq (by ring)
  have hd := hf_lip.dist_le_mul x hx y hy; rw [Complex.dist_eq, Real.dist_eq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)

/-- Uniform multidimensional Riemann-sum convergence of `discWindowQuantifier` to
`contWindowQuantifier` on bounded parameter boxes `[-R, R]^r` for any continuous `ψ`. -/
theorem tendsto_discWindowQuantifier_uniform (r : ℕ) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    {ψ : (Fin (r + 1) → ℝ) → ℂ} (hψ : Continuous ψ) {R : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : Fin r → FiniteLattice n, (∀ i, |latticeCoord n (p i)| ≤ R) →
      ‖discWindowQuantifier r n m₁ m₂ (fun q ↦ ψ (fun i ↦ latticeCoord n (q i))) p -
        contWindowQuantifier r m₁ m₂ ψ (fun i ↦ latticeCoord n (p i))‖ < ε := by
  let M : ℝ := max R (max |m₁| |m₂|)
  let Kbox : Set (Fin (r + 1) → ℝ) := boxSet (fun _ ↦ -M) (fun _ ↦ M)
  obtain ⟨B₀, hB₀⟩ := (isCompact_boxSet _ _).bddAbove_image hψ.norm.continuousOn
  let B : ℝ := max B₀ 0; have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ w ∈ Kbox, ‖ψ w‖ ≤ B := fun w hw ↦
    (mem_upperBounds.1 hB₀ _ (Set.mem_image_of_mem _ hw)).trans (le_max_left _ _)
  let δ : ℝ := (ε / 2) / (m₂ - m₁ + 1); have hδ0 : 0 < δ := div_pos (half_pos hε) (by linarith)
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_boxSet _ _).uniformContinuousOn_of_continuous hψ.continuousOn) δ hδ0
  filter_upwards [eventually_lt_latticeStep_mul_half (max |m₁| |m₂|),
    tendsto_latticeStep_atTop.eventually (eventually_lt_nhds hη),
    tendsto_latticeStep_atTop.eventually
      (eventually_lt_nhds (div_pos (half_pos hε) (by positivity : 0 < 3 * B + 1)))] with
    n ⟨hn6, hfit⟩ hη_n hB_n p hp
  let yp : Fin r → ℝ := fun i ↦ latticeCoord n (p i)
  have hcons_mem : ∀ x ∈ Set.Icc m₁ m₂, (Fin.cons x yp : Fin (r + 1) → ℝ) ∈ Kbox :=
    fun x hx j _ ↦ Fin.cases (by
      simp only [Fin.cons_zero]; dsimp [M]; have := le_max_right R (max |m₁| |m₂|)
      exact ⟨by linarith [hx.1, neg_abs_le m₁, le_max_left |m₁| |m₂|],
        by linarith [hx.2, le_abs_self m₂, le_max_right |m₁| |m₂|]⟩)
      (fun i ↦ abs_le.1 ((hp i).trans (le_max_left _ _))) j
  have hfun_eq : ∀ k : FiniteLattice n,
      (fun i : Fin (r + 1) ↦ latticeCoord n ((Fin.cons k p : Fin (r + 1) → FiniteLattice n) i)) =
        Fin.cons (latticeCoord n k) yp := fun k ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  rw [discWindowQuantifier_apply, contWindowQuantifier_apply]; simp only [hfun_eq]
  have hc_x : Continuous (fun x : ℝ ↦ ψ (Fin.cons x yp)) :=
    hψ.comp (continuous_pi fun j ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) j)
  have hbound := norm_discRiemannSum_sub_setIntegral_le (by omega) hm hfit hc_x.continuousOn
    hB0 hδ0.le (fun x hx ↦ hB _ (hcons_mem x hx)) fun x hx y hy hxy ↦ by
      have hd : dist (Fin.cons x yp : Fin (r + 1) → ℝ) (Fin.cons y yp) < η :=
        ((dist_pi_le_iff (abs_nonneg _)).2 fun j ↦
          Fin.cases (by simp [Real.dist_eq]) (fun _ ↦ by simp) j).trans_lt (hxy.trans_lt hη_n)
      exact (Complex.dist_eq _ _ ▸ hosc _ (hcons_mem x hx) _ (hcons_mem y hy) hd).le
  have hterm1 : δ * (m₂ - m₁) < ε / 2 := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
  have h1 := mul_lt_mul_of_pos_left hB_n (by positivity : 0 < 3 * B + 1)
  rw [mul_div_cancel₀ _ (by positivity)] at h1
  have hterm2 : 3 * B * latticeStep n < ε / 2 := by nlinarith [latticeStep_nonneg n]
  dsimp [yp] at hbound ⊢; linarith

/-- Unary Riemann-sum convergence of `discWindowQuantifier` to `contWindowQuantifier`. -/
theorem tendsto_discWindowQuantifier_one {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) {f : ℝ → ℂ}
    (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ discWindowQuantifier 0 n m₁ m₂
      (fun q ↦ f (latticeCoord n (q 0))) Fin.elim0) atTop
      (𝓝 (contWindowQuantifier 0 m₁ m₂ (fun z ↦ f (z 0)) Fin.elim0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [tendsto_discWindowQuantifier_uniform 0 hm (hf.comp (continuous_apply 0))
    (R := 0) hε] with n hn
  simpa [Complex.dist_eq] using hn Fin.elim0 (fun i ↦ Fin.elim0 i)

/-- Continuity of `contWindowQuantifier r m₁ m₂ Φ` in the parameter tuple for continuous `Φ`. -/
theorem continuous_contWindowQuantifier (r : ℕ) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    {Φ : (Fin (r + 1) → ℝ) → ℂ} (hΦ : Continuous Φ) :
    Continuous (contWindowQuantifier r m₁ m₂ Φ) := by
  rw [show contWindowQuantifier r m₁ m₂ Φ = fun y ↦ ∫ x in m₁..m₂, Φ (Fin.cons x y) from
    funext (contWindowQuantifier_eq_intervalIntegral r hm Φ)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x ↦ Φ (Fin.cons x y)) (hΦ.comp (continuous_pi fun j ↦
      Fin.cases continuous_snd (fun i ↦ (continuous_apply i).comp continuous_fst) j)) m₁ m₂

/-! ### 3. Preservation of Inner Products, Kernel Operators, and Weyl Operators -/

private lemma exists_radius_contTestSubmodule_one (φ : contTestSubmodule 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Fin 1 → ℝ, R < |x 0| → φ.1 x = 0 := by
  obtain ⟨R₀, hR₀⟩ := (φ.2.1.isBounded.subset (subset_tsupport φ.1)).subset_closedBall 0
  refine ⟨max R₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩; by_contra hne
  have hle := (mem_closedBall.1 (hR₀ (Function.mem_support.2 hne))).trans (le_max_left R₀ 0)
  linarith [show |x 0| ≤ max R₀ 0 by simpa [Real.dist_eq] using (dist_le_pi_dist x 0 0).trans hle]

private lemma sum_univ_eq_filter_window (n : ℕ) {R : ℝ} {f : FiniteLattice n → ℂ}
    (hsupp : ∀ k : FiniteLattice n, R < |latticeCoord n k| → f k = 0) :
    (∑ k : FiniteLattice n, f k) =
      ∑ k : FiniteLattice n with -R ≤ latticeCoord n k ∧ latticeCoord n k ≤ R, f k :=
  (Finset.sum_filter_of_ne fun k _ hne ↦ abs_le.1 <| by
    by_contra hgt; exact hne (hsupp k (not_le.1 hgt))).symm

/-- Discrete inner products of restricted test functions in `contTestSubmodule 1` converge to the
continuous `L²(ℝ)` inner product as `n → ∞`. -/
theorem tendsto_discInner_restrictToDisc (φ ψ : contTestSubmodule 1) :
    Tendsto (fun n : ℕ ↦ inner ℂ
      (restrictToDisc n ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
      (restrictToDisc n ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩))
      atTop (𝓝 (inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩))) := by
  obtain ⟨R, _, hR⟩ := exists_radius_contTestSubmodule_one φ
  let g : (Fin 1 → ℝ) → ℂ := fun x ↦ ψ.1 x * conj (φ.1 x)
  have hg : Continuous g :=
    ψ.2.2.choose_spec.continuous.mul (Complex.continuous_conj.comp φ.2.2.choose_spec.continuous)
  have hcont_eq : inner ℂ (testToLp 1 ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
      (testToLp 1 ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) =
      contWindowQuantifier 0 (-R) R (fun z ↦ g (fun _ ↦ z 0)) Fin.elim0 := by
    rw [← contQuantifierFun_mul_conj_eq_inner φ ψ,
      contQuantifier_eq_contWindowQuantifier_of_support 0
        (R := R) (fun x y hx ↦ by simp [hR (Fin.cons x y) hx]),
      Subsingleton.elim (0 : Fin 0 → ℝ) Fin.elim0]
    exact congrArg (fun f : (Fin 1 → ℝ) → ℂ ↦ contWindowQuantifier 0 (-R) R f Fin.elim0)
      (funext fun z ↦ congrArg g (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]))
  have hdisc_eq : ∀ n : ℕ,
      inner ℂ (restrictToDisc n ⟨φ.1, contTestSubmodule_le_testSubmodule 1 φ.2⟩)
        (restrictToDisc n ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) =
        discWindowQuantifier 0 n (-R) R (fun q ↦ g (fun _ ↦ latticeCoord n (q 0))) Fin.elim0 :=
    fun n ↦ by
      rw [← discFullQuantifier_mul_conj_eq_inner, discFullQuantifier_apply,
        discWindowQuantifier_apply]; congr 1
      exact sum_univ_eq_filter_window n fun k hk ↦ by
        simp [restrictToDisc_apply, hR (fun _ ↦ latticeCoord n k) hk]
  rw [hcont_eq]; simp_rw [hdisc_eq]
  exact tendsto_discWindowQuantifier_one (by linarith)
    (hg.comp (continuous_pi fun _ ↦ continuous_id))

/-- Discrete integral kernel operators `discKernelOp` on restricted test functions converge to
`contKernelApply` along any sequence of lattice points converging to `z₀`. -/
theorem tendsto_discKernelOp_contTestSubmodule (κ : C(ℝ × ℝ, ℂ)) (ψ : contTestSubmodule 1)
    {l : Filter ℕ} {nSeq : ℕ → ℕ} (hn : Tendsto nSeq l atTop)
    {zSeq : (j : ℕ) → FiniteLattice (nSeq j)} {z₀ : ℝ}
    (hz : Tendsto (fun j ↦ latticeCoord (nSeq j) (zSeq j)) l (𝓝 z₀)) :
    Tendsto (fun j ↦ discKernelOp (nSeq j)
      (fun a b ↦ κ (latticeCoord (nSeq j) a, latticeCoord (nSeq j) b))
      (restrictToDisc (nSeq j) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (zSeq j))
      l (𝓝 (contKernelApply 0 (fun a b ↦ κ (a, b)) ψ.1 (fun _ ↦ z₀))) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_contTestSubmodule_one ψ
  let Φ : (Fin 2 → ℝ) → ℂ := fun w ↦ κ (w 1, w 0) * ψ.1 (fun _ ↦ w 0)
  have hΦ : Continuous Φ :=
    (κ.continuous.comp ((continuous_apply 1).prodMk (continuous_apply 0))).mul
      (ψ.2.2.choose_spec.continuous.comp (continuous_pi fun _ ↦ continuous_apply 0))
  have hcont_eq : contKernelApply 0 (fun a b ↦ κ (a, b)) ψ.1 (fun _ ↦ z₀) =
      contWindowQuantifier 1 (-R) R Φ (fun _ ↦ z₀) := by
    rw [contKernelApply_apply, contWindowQuantifier_apply,
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-R) R)
        (fun x hx ↦ by
          have hgt : R < |(Fin.cons x (Fin.tail (fun _ : Fin 1 ↦ z₀))) 0| :=
            not_le.1 fun hle ↦ hx (abs_le.1 (by simpa using hle))
          simp [hR _ hgt])]
    refine congrArg (fun f : ℝ → ℂ ↦ ∫ x in Set.Icc (-R) R, f x) (funext fun x ↦ ?_)
    simp only [Φ, Fin.cons_zero, Fin.cons_one]
    exact congrArg (κ (z₀, x) * ψ.1 ·) (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)
  have hdisc_eq : ∀ j : ℕ, discKernelOp (nSeq j)
      (fun a b ↦ κ (latticeCoord (nSeq j) a, latticeCoord (nSeq j) b))
      (restrictToDisc (nSeq j) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (zSeq j) =
      discWindowQuantifier 1 (nSeq j) (-R) R
        (fun q ↦ Φ (fun i ↦ latticeCoord (nSeq j) (q i))) (fun _ ↦ zSeq j) := fun j ↦ by
    rw [discKernelOp_apply, discWindowQuantifier_apply]; congr 1
    exact sum_univ_eq_filter_window (nSeq j) fun k hk ↦ by
      simp [restrictToDisc_apply, hR (fun _ ↦ latticeCoord (nSeq j) k) hk]
  rw [hcont_eq, Metric.tendsto_nhds]; simp_rw [hdisc_eq]; intro ε hε
  have hcont_z := ((continuous_contWindowQuantifier 1 (m₁ := -R) (m₂ := R)
    (by linarith) hΦ).tendsto (fun _ ↦ z₀)).comp (tendsto_pi_nhds.2 fun _ : Fin 1 ↦ hz)
  have hzbdd : ∀ᶠ j in l, |latticeCoord (nSeq j) (zSeq j)| ≤ |z₀| + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 hz 1 zero_lt_one] with j hj
    rw [Real.dist_eq, abs_lt] at hj
    exact abs_le.2 ⟨by linarith [neg_abs_le z₀], by linarith [le_abs_self z₀]⟩
  filter_upwards [hn.eventually (tendsto_discWindowQuantifier_uniform 1 (m₁ := -R) (m₂ := R)
    (by linarith) hΦ (R := |z₀| + 1) (half_pos hε)),
    Metric.tendsto_nhds.1 hcont_z (ε / 2) (half_pos hε), hzbdd] with j hunif hcz hzb
  have h1 := hunif (fun _ ↦ zSeq j) (fun _ ↦ hzb); dsimp at hcz; rw [Complex.dist_eq] at hcz ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (contWindowQuantifier 1 (-R) R Φ (fun _ ↦ latticeCoord (nSeq j) (zSeq j))) _).trans_lt
    (by linarith)

private lemma latticeCoord_symm_sub_eq {n : ℕ} [NeZero n] (h : ℤ) (k : FiniteLattice n)
    (hlt : latticeStep n * |((k.val - h : ℤ) : ℝ)| <
      latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ)) :
    latticeCoord n ((finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n))) =
      latticeCoord n k - latticeStep n * (h : ℝ) := by
  have hb := (mem_lattice_bounds_of_mul_lt (NeZero.pos n) hlt).2
  let k₀ : FiniteLattice n := ⟨k.val - h, hb.1, hb.2⟩
  have hk₀ : (finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n)) = k₀ :=
    (finiteLatticeEquivZMod n).injective (by
      rw [(finiteLatticeEquivZMod n).apply_symm_apply]
      change _ = ((k.val - h : ℤ) : ZMod n); push_cast; rfl)
  rw [hk₀, latticeCoord_def, latticeCoord_def]; dsimp [k₀]; push_cast; ring

/-- Interior shift coordinate identity when `|latticeCoord n k| ≤ R`, `|dx h - ħ| < 1`, and
`R + |ħ| + 1 < dx * (⌊n/2⌋ - 1)`. -/
theorem latticeCoord_symm_sub_of_bounds {n : ℕ} [NeZero n] {h : ℤ} {k : FiniteLattice n}
    {R ħ : ℝ} (hk : |latticeCoord n k| ≤ R) (hh : |latticeStep n * (h : ℝ) - ħ| < 1)
    (hjM : R + |ħ| + 1 < latticeStep n * (((n : ℤ) / 2 - 1 : ℤ) : ℝ)) :
    latticeCoord n ((finiteLatticeEquivZMod n).symm ((k.val : ZMod n) - (h : ZMod n))) =
      latticeCoord n k - latticeStep n * (h : ℝ) := by
  refine latticeCoord_symm_sub_eq h k ?_
  have heq : latticeStep n * |((k.val - h : ℤ) : ℝ)| =
      |latticeCoord n k - latticeStep n * (h : ℝ)| := by
    rw [latticeCoord_def, Int.cast_sub, ← mul_sub, abs_mul, abs_of_nonneg (latticeStep_nonneg n)]
  refine (le_of_eq heq).trans_lt ((abs_le.2 ⟨?_, ?_⟩).trans_lt hjM)
  · linarith [(abs_le.1 hk).1, (abs_lt.1 hh).2, le_abs_self ħ]
  · linarith [(abs_le.1 hk).2, (abs_lt.1 hh).1, neg_abs_le ħ]

/-- Coordinate-scaled discrete Weyl modulation `discCoordWeylU` converges along converging lattice
coordinates to `contWeylUFun`. -/
theorem tendsto_discCoordWeylU (ψ : contTestSubmodule 1) {l : Filter ℕ} {nSeq : ℕ → ℕ}
    {kSeq : (j : ℕ) → FiniteLattice (nSeq j)} {x₀ : ℝ}
    (hk : Tendsto (fun j ↦ latticeCoord (nSeq j) (kSeq j)) l (𝓝 x₀)) :
    Tendsto (fun j ↦ discCoordWeylU (nSeq j)
      (restrictToDisc (nSeq j) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (kSeq j))
      l (𝓝 (contWeylUFun ψ.1 (fun _ ↦ x₀))) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) * ψ.1 (fun _ ↦ x)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (ψ.2.2.choose_spec.continuous.comp (continuous_pi fun _ ↦ continuous_id))
  rw [contWeylUFun_apply]
  exact ((hcont.tendsto x₀).comp hk).congr fun _ ↦ by
    simp [discCoordWeylU_apply, restrictToDisc_apply]

/-- Along converging lattice coordinates `latticeCoord (nSeq j) (kSeq j) → x₀` with
`nSeq j → ∞`, the compiled line-641 operator `discWeylU` (`ν = 2π / n`) converges to the identity
`ψ(x₀)` rather than `contWeylUFun ψ x₀ = exp(i x₀) ψ(x₀)`. -/
theorem tendsto_discWeylU_eq_id (ψ : contTestSubmodule 1) {l : Filter ℕ} {nSeq : ℕ → ℕ}
    (hn : Tendsto nSeq l atTop) {kSeq : (j : ℕ) → FiniteLattice (nSeq j)} {x₀ : ℝ}
    (hk : Tendsto (fun j ↦ latticeCoord (nSeq j) (kSeq j)) l (𝓝 x₀)) :
    Tendsto (fun j ↦ discWeylU (nSeq j)
      (restrictToDisc (nSeq j) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (kSeq j))
      l (𝓝 (ψ.1 (fun _ ↦ x₀))) := by
  have hψ_cont : Continuous (fun u : ℝ ↦ ψ.1 (fun _ ↦ u)) :=
    ψ.2.2.choose_spec.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hphase_real : Tendsto
      (fun j ↦ (2 * Real.pi / (nSeq j : ℝ)) * ((kSeq j).val : ℝ)) l (𝓝 0) := by
    have hmul : Tendsto
        (fun j ↦ latticeStep (nSeq j) * latticeCoord (nSeq j) (kSeq j)) l (𝓝 (0 * x₀)) :=
      (tendsto_latticeStep_atTop.comp hn).mul hk
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj_pos
    rw [latticeCoord_def, ← mul_assoc, ← sq, latticeStep_sq]
  have hphase : Tendsto
      (fun j ↦ Complex.exp (Complex.I *
        ((2 * Real.pi / (nSeq j : ℝ) : ℝ) : ℂ) * ((kSeq j).val : ℂ)))
      l (𝓝 1) := by
    have hcont_exp : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hlim := (hcont_exp.tendsto 0).comp hphase_real
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hlim
    refine hlim.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; push_cast; ring
  have hres := hphase.mul ((hψ_cont.tendsto x₀).comp hk)
  rw [one_mul] at hres
  exact hres.congr fun j ↦ by simp [discWeylU_apply, restrictToDisc_apply]

/-- Under `nSeq → ∞` and `latticeStep (nSeq j) * hSeq j → ħ`, the cyclic commutation factor
`exp(I * (2π / nSeq j) * hSeq j)` of `discWeyl_comm` converges to `1` (differing from
`exp(I * ħ)` whenever `exp(I * ħ) ≠ 1`). -/
theorem tendsto_discWeyl_comm_phase_one {l : Filter ℕ} {nSeq : ℕ → ℕ} {hSeq : ℕ → ℤ} {ħ : ℝ}
    (hn : Tendsto nSeq l atTop)
    (hħ : Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) l (𝓝 ħ)) :
    Tendsto
      (fun j ↦ Complex.exp (Complex.I * ((2 * Real.pi / (nSeq j : ℝ) : ℝ) : ℂ) * (hSeq j : ℂ)))
      l (𝓝 1) := by
  have hreal : Tendsto (fun j ↦ (2 * Real.pi / (nSeq j : ℝ)) * (hSeq j : ℝ)) l (𝓝 0) := by
    have hmul : Tendsto
        (fun j ↦ latticeStep (nSeq j) * (latticeStep (nSeq j) * (hSeq j : ℝ))) l (𝓝 (0 * ħ)) :=
      (tendsto_latticeStep_atTop.comp hn).mul hħ
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j _
    rw [← mul_assoc, ← sq, latticeStep_sq]
  have hcont_exp : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hlim := (hcont_exp.tendsto 0).comp hreal
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hlim
  refine hlim.congr fun j ↦ ?_
  dsimp only [Function.comp_apply]; congr 1; push_cast; ring

/-- Counterexample refuting line 641 in Theorem 1: for `nSeq n = n + 1`, a
lattice sequence `kSeq n` with `latticeCoord (n + 1) (kSeq n) → 1`, and a compactly supported
Lipschitz tent function `ψ` with `ψ(1) = 1`, `discWeylU (n + 1)` converges to `1 ≠ exp(I)`
(`contWeylUFun ψ 1`). -/
theorem exists_tendsto_discWeylU_ne_contWeylU :
    ∃ (ψ : contTestSubmodule 1) (kSeq : (n : ℕ) → FiniteLattice (n + 1)),
      Tendsto (fun n ↦ latticeCoord (n + 1) (kSeq n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ discWeylU (n + 1)
        (restrictToDisc (n + 1) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (kSeq n))
        atTop (𝓝 (ψ.1 (fun _ ↦ 1))) ∧
      ψ.1 (fun _ ↦ 1) ≠ contWeylUFun ψ.1 (fun _ ↦ 1) := by
  let ψFun : (Fin 1 → ℝ) → ℂ := fun x ↦ ((max (0 : ℝ) (1 - |x 0 - 1|) : ℝ) : ℂ)
  have hsupp : HasCompactSupport ψFun := by
    refine HasCompactSupport.intro (isCompact_boxSet (fun _ ↦ (0 : ℝ)) (fun _ ↦ 2)) fun x hx ↦ ?_
    by_contra hne
    have hgt : 0 < 1 - |x 0 - 1| := by
      by_contra hle; push Not at hle
      exact hne (by simp [ψFun, max_eq_left hle])
    rcases abs_le.1 (by linarith : |x 0 - 1| ≤ 1) with ⟨hl, hr⟩
    refine hx fun i _ ↦ ?_
    rw [Fin.fin_one_eq_zero i]
    exact ⟨by linarith, by linarith⟩
  have hlip : LipschitzWith 1 ψFun := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Complex.dist_eq]
    have hsub : ψFun x - ψFun y =
        ((max (0 : ℝ) (1 - |x 0 - 1|) - max (0 : ℝ) (1 - |y 0 - 1|) : ℝ) : ℂ) := by
      dsimp [ψFun]; push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (1 - |x 0 - 1|) (1 - |y 0 - 1|)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    have h2 : |(1 - |x 0 - 1|) - (1 - |y 0 - 1|)| ≤ |x 0 - y 0| := by
      rw [show (1 - |x 0 - 1|) - (1 - |y 0 - 1|) = |y 0 - 1| - |x 0 - 1| by ring, abs_sub_comm]
      exact (abs_abs_sub_abs_le (x 0 - 1) (y 0 - 1)).trans_eq (by ring_nf)
    exact h1.trans (h2.trans (by simpa [Real.dist_eq] using dist_le_pi_dist x y 0))
  let ψ : contTestSubmodule 1 := ⟨ψFun, hsupp, 1, hlip⟩
  let kSeq : (n : ℕ) → FiniteLattice (n + 1) := fun n ↦
    let m : ℤ := ⌊1 / latticeStep (n + 1)⌋
    if h : -(((n + 1 : ℕ) : ℤ) / 2) ≤ m ∧ m < (((n + 1 : ℕ) : ℤ) + 1) / 2 then ⟨m, h.1, h.2⟩
    else finiteLatticeZero (n + 1)
  have hn : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hk : Tendsto (fun n ↦ latticeCoord (n + 1) (kSeq n)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hn.eventually (eventually_lt_latticeStep_mul_half 2),
      (tendsto_latticeStep_atTop.comp hn).eventually
        (eventually_lt_nhds (lt_min hε zero_lt_one))] with n ⟨_, hjM⟩ hjstep
    have hjε : latticeStep (n + 1) < ε := lt_of_lt_of_le hjstep (min_le_left _ _)
    have hj1 : latticeStep (n + 1) < 1 := lt_of_lt_of_le hjstep (min_le_right _ _)
    have hdx : 0 < latticeStep (n + 1) := latticeStep_pos (Nat.succ_pos n)
    let m : ℤ := ⌊1 / latticeStep (n + 1)⌋
    obtain ⟨hgt, hle⟩ := floor_div_mul_bounds hdx 1
    have hm_abs : latticeStep (n + 1) * |(m : ℝ)| <
        latticeStep (n + 1) * (((n + 1 : ℤ) / 2 - 1 : ℤ) : ℝ) := by
      have hm_le : latticeStep (n + 1) * |(m : ℝ)| ≤ 2 := by
        rw [← abs_of_pos hdx, ← abs_mul, abs_le]; exact ⟨by linarith, by linarith⟩
      exact hm_le.trans_lt (by simpa using hjM)
    have hm_b : -(((n + 1 : ℕ) : ℤ) / 2) ≤ m ∧ m < (((n + 1 : ℕ) : ℤ) + 1) / 2 :=
      (mem_lattice_bounds_of_mul_lt (Nat.succ_pos n) hm_abs).2
    have hcoord : latticeCoord (n + 1) (kSeq n) = latticeStep (n + 1) * (m : ℝ) := by
      dsimp [kSeq]; split_ifs with h
      · rw [latticeCoord_def]
      · exact absurd hm_b h
    rw [hcoord, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  refine ⟨ψ, kSeq, hk, tendsto_discWeylU_eq_id ψ hn hk, fun heq ↦ ?_⟩
  rw [contWeylUFun_apply] at heq
  have h1 : ψ.1 (fun _ ↦ 1) = 1 := by simp [ψ, ψFun]
  rw [h1, Complex.ofReal_one, mul_one, mul_one] at heq
  have hre := congrArg Complex.re heq
  rw [Complex.one_re, show Complex.I = ((1 : ℝ) : ℂ) * Complex.I by simp,
    Complex.exp_ofReal_mul_I_re] at hre
  have hcos_lt : Real.cos 1 < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ zero_lt_one
  rw [Real.cos_zero] at hcos_lt; linarith

/-- Cyclic discrete Weyl shift `discWeylV (nSeq j) (hSeq j)` converges along converging lattice
coordinates to `contWeylVFun ħ` when `latticeStep (nSeq j) * hSeq j → ħ`. -/
theorem tendsto_discWeylV (ψ : contTestSubmodule 1) {l : Filter ℕ} {nSeq : ℕ → ℕ}
    [∀ j, NeZero (nSeq j)] {hSeq : ℕ → ℤ} {ħ : ℝ} (hn : Tendsto nSeq l atTop)
    (hħ : Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) l (𝓝 ħ))
    {kSeq : (j : ℕ) → FiniteLattice (nSeq j)} {x₀ : ℝ}
    (hk : Tendsto (fun j ↦ latticeCoord (nSeq j) (kSeq j)) l (𝓝 x₀)) :
    Tendsto (fun j ↦ discWeylV (nSeq j) (hSeq j)
      (restrictToDisc (nSeq j) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (kSeq j))
      l (𝓝 (contWeylVFun ħ ψ.1 (fun _ ↦ x₀))) := by
  have hcont : Continuous (fun u : ℝ ↦ ψ.1 (fun _ ↦ u)) :=
    ψ.2.2.choose_spec.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  rw [contWeylVFun_apply]; refine ((hcont.tendsto (x₀ - ħ)).comp (hk.sub hħ)).congr' ?_
  filter_upwards [hn.eventually (eventually_lt_latticeStep_mul_half ((|x₀| + 1) + |ħ| + 1)),
    Metric.tendsto_nhds.1 hk 1 zero_lt_one, Metric.tendsto_nhds.1 hħ 1 zero_lt_one] with
    j ⟨_, hjM⟩ hkj hħj
  rw [Real.dist_eq] at hkj hħj
  have hkb : |latticeCoord (nSeq j) (kSeq j)| ≤ |x₀| + 1 := abs_le.2
    ⟨by linarith [(abs_lt.1 hkj).1, neg_abs_le x₀],
      by linarith [(abs_lt.1 hkj).2, le_abs_self x₀]⟩
  simp [discWeylV_apply, restrictToDisc_apply, latticeCoord_symm_sub_of_bounds hkb hħj hjM]

/-- Under line 646's unscaled assumption `(hSeq j : ℝ) / √(nSeq j) → ħ`, `discWeylV` converges
along converging lattice coordinates to `contWeylVFun (√(2π) * ħ)` rather than `contWeylVFun ħ`.
-/
theorem tendsto_discWeylV_of_div_sqrt_tendsto (ψ : contTestSubmodule 1) {l : Filter ℕ}
    {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)] {hSeq : ℕ → ℤ} {ħ : ℝ} (hn : Tendsto nSeq l atTop)
    (hdiv : Tendsto (fun j ↦ (hSeq j : ℝ) / Real.sqrt (nSeq j : ℝ)) l (𝓝 ħ))
    {kSeq : (j : ℕ) → FiniteLattice (nSeq j)} {x₀ : ℝ}
    (hk : Tendsto (fun j ↦ latticeCoord (nSeq j) (kSeq j)) l (𝓝 x₀)) :
    Tendsto (fun j ↦ discWeylV (nSeq j) (hSeq j)
      (restrictToDisc (nSeq j) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩) (kSeq j))
      l (𝓝 (contWeylVFun (Real.sqrt (2 * Real.pi) * ħ) ψ.1 (fun _ ↦ x₀))) := by
  have hħ : Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) l
      (𝓝 (Real.sqrt (2 * Real.pi) * ħ)) :=
    (hdiv.const_mul (Real.sqrt (2 * Real.pi))).congr fun j ↦ by
      rw [latticeStep_def, Real.sqrt_div Real.two_pi_pos.le]; ring
  exact tendsto_discWeylV ψ hn hħ hk

/-- Counterexample refuting line 646 (`lim h_n / √n = ħ`): taking `hSeq n = ⌊√(n + 1)⌋` so
`hSeq n / √(n + 1) → 1`, `discWeylV (n + 1) (hSeq n)` evaluated at the origin converges to
`0 = contWeylVFun (√(2π)) ψ 0` rather than `1/2 = contWeylVFun 1 ψ 0` on the Lipschitz tent `ψ`. -/
theorem exists_tendsto_div_sqrt_discWeylV_ne_contWeylV :
    ∃ (ψ : contTestSubmodule 1) (hSeq : ℕ → ℤ),
      Tendsto (fun n : ℕ ↦ (hSeq n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ discWeylV (n + 1) (hSeq n)
        (restrictToDisc (n + 1) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩)
        (finiteLatticeZero (n + 1)))
        atTop (𝓝 (contWeylVFun (Real.sqrt (2 * Real.pi) * 1) ψ.1 (fun _ ↦ 0))) ∧
      contWeylVFun (Real.sqrt (2 * Real.pi) * 1) ψ.1 (fun _ ↦ 0) ≠
        contWeylVFun 1 ψ.1 (fun _ ↦ 0) := by
  let ψFun : (Fin 1 → ℝ) → ℂ := fun x ↦ ((max (0 : ℝ) (1 - |x 0| / 2) : ℝ) : ℂ)
  have hsupp : HasCompactSupport ψFun := by
    refine HasCompactSupport.intro (isCompact_boxSet (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 2)) fun x hx ↦ ?_
    by_contra hne
    have hgt : 0 < 1 - |x 0| / 2 := by
      by_contra hle; push Not at hle
      exact hne (by simp [ψFun, max_eq_left hle])
    have habs : |x 0| ≤ 2 := by linarith
    refine hx fun i _ ↦ ?_
    rw [Fin.fin_one_eq_zero i]
    exact abs_le.1 habs
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) ψFun := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Complex.dist_eq]
    have hsub : ψFun x - ψFun y =
        ((max (0 : ℝ) (1 - |x 0| / 2) - max (0 : ℝ) (1 - |y 0| / 2) : ℝ) : ℂ) := by
      dsimp [ψFun]; push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (1 - |x 0| / 2) (1 - |y 0| / 2)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    have h2 : |(1 - |x 0| / 2) - (1 - |y 0| / 2)| ≤ (1 / 2 : ℝ) * |x 0 - y 0| := by
      rw [show (1 - |x 0| / 2) - (1 - |y 0| / 2) = (|y 0| - |x 0|) / 2 by ring,
        abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_sub_comm]
      have htri := abs_abs_sub_abs_le (x 0) (y 0)
      linarith
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hcoe]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using dist_le_pi_dist x y 0) (by positivity)))
  let ψ : contTestSubmodule 1 := ⟨ψFun, hsupp, (1 / 2 : ℝ≥0), hlip⟩
  let hSeq : ℕ → ℤ := fun n ↦ ⌊Real.sqrt ((n + 1 : ℕ) : ℝ)⌋
  have hdiv : Tendsto (fun n : ℕ ↦ (hSeq n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv_tend) tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      rw [sub_le_iff_le_add, inv_eq_one_div]; push_cast
      rw [← add_div, le_div_iff₀ hs, one_mul]
      have hfl := Int.sub_one_lt_floor (Real.sqrt ((n + 1 : ℕ) : ℝ))
      dsimp [hSeq]; push_cast at hfl ⊢; linarith
    · have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      exact (div_le_one hs).2 (Int.floor_le _)
  have hk0 : Tendsto (fun n : ℕ ↦ latticeCoord (n + 1) (finiteLatticeZero (n + 1))) atTop (𝓝 0) :=
    by simp
  refine ⟨ψ, hSeq, hdiv,
    tendsto_discWeylV_of_div_sqrt_tendsto ψ (tendsto_add_atTop_nat 1) hdiv hk0, fun heq ↦ ?_⟩
  rw [contWeylVFun_apply, contWeylVFun_apply] at heq
  have hgt2 : 2 < Real.sqrt (2 * Real.pi) := by
    have hsq : (2 : ℝ) ^ 2 < (Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [Real.sq_sqrt Real.two_pi_pos.le]; nlinarith [Real.pi_gt_three]
    exact (sq_lt_sq₀ zero_le_two (Real.sqrt_nonneg _)).1 hsq
  have hlhs : ψ.1 (fun _ ↦ 0 - Real.sqrt (2 * Real.pi) * 1) = 0 := by
    change ψFun (fun _ ↦ 0 - Real.sqrt (2 * Real.pi) * 1) = 0
    simp only [ψFun, zero_sub, mul_one, abs_neg, abs_of_pos (lt_trans two_pos hgt2)]
    rw [max_eq_left (by linarith)]; norm_num
  have hrhs : ψ.1 (fun _ ↦ (0 : ℝ) - 1) = ((1 / 2 : ℝ) : ℂ) := by
    change ψFun (fun _ ↦ (0 : ℝ) - 1) = ((1 / 2 : ℝ) : ℂ)
    simp only [ψFun, zero_sub, abs_neg, abs_one]
    rw [max_eq_right (by norm_num)]; norm_num
  rw [hlhs, hrhs] at heq
  norm_num at heq

/-- For every real `ħ` and diverging lattice-size sequence `nSeq`, there exists an integer shift
sequence `hSeq` satisfying `latticeStep (nSeq j) * hSeq j → ħ`. -/
theorem exists_shiftSeq_tendsto_planck {l : Filter ℕ} {nSeq : ℕ → ℕ} [∀ j, NeZero (nSeq j)]
    (hn : Tendsto nSeq l atTop) (ħ : ℝ) :
    ∃ hSeq : ℕ → ℤ, Tendsto (fun j ↦ latticeStep (nSeq j) * (hSeq j : ℝ)) l (𝓝 ħ) :=
  ⟨fun j ↦ ⌊ħ / latticeStep (nSeq j)⌋, tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_latticeStep_atTop.comp hn)) tendsto_const_nhds
    (fun j ↦ (floor_div_mul_bounds (latticeStep_pos (NeZero.pos (nSeq j))) ħ).1.le)
    (fun j ↦ (floor_div_mul_bounds (latticeStep_pos (NeZero.pos (nSeq j))) ħ).2)⟩

/-- Under `hSeq n / (n + 1) → ħ` with `0 < ħ < 1 / 2`, the cyclic metric displacement of the
origin by `hSeq n` in `FiniteLattice (n + 1)` diverges to `atTop`. -/
theorem tendsto_dist_shift_atTop_of_div_tendsto_pos {hSeq : ℕ → ℤ} {ħ : ℝ} (hħ0 : 0 < ħ)
    (hħ2 : ħ < 1 / 2) (hdiv : Tendsto (fun n : ℕ ↦ (hSeq n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 ħ)) :
    Tendsto (fun n : ℕ ↦ dist ((finiteLatticeEquivZMod (n + 1)).symm (hSeq n : ZMod (n + 1)))
      (finiteLatticeZero (n + 1))) atTop atTop := by
  let c₁ : ℝ := ħ / 2; let c₂ : ℝ := (ħ + 1 / 2) / 2
  have hc₁ : 0 < c₁ := half_pos hħ0; have hc₂_lt : 0 < 1 / 2 - c₂ := by dsimp [c₂]; linarith
  rw [Filter.tendsto_atTop]; intro B; let B' : ℝ := max B 0
  filter_upwards [hdiv.eventually (eventually_gt_nhds (half_lt_self hħ0)),
    hdiv.eventually (eventually_lt_nhds (b := c₂) (by dsimp [c₂]; linarith)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 / (1 / 2 - c₂))),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (B' ^ 2 / (2 * Real.pi * c₁ ^ 2)))] with n hlo hhi hwrap hB
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hh_lo : c₁ * (n + 1 : ℝ) < (hSeq n : ℝ) := (lt_div_iff₀ hn1).1 hlo
  have hh_hi : (hSeq n : ℝ) < c₂ * (n + 1 : ℝ) := (div_lt_iff₀ hn1).1 hhi
  have hh_pos : 0 < (hSeq n : ℝ) := lt_trans (by positivity) hh_lo
  have hcast : (n + 1 : ℝ) - 4 ≤ 2 * (((n + 1 : ℤ) / 2 - 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (n : ℤ) + 1 - 4 ≤ 2 * (((n + 1 : ℤ) / 2) - 1))
  have hmul := mul_lt_mul_of_pos_right (hwrap.trans (lt_add_one (n : ℝ))) hc₂_lt
  rw [div_mul_cancel₀ _ hc₂_lt.ne'] at hmul
  have hdx : 0 < latticeStep (n + 1) := latticeStep_pos (Nat.succ_pos n)
  have hlt : latticeStep (n + 1) * |(((0 : ℤ) - (-hSeq n) : ℤ) : ℝ)| <
      latticeStep (n + 1) * (((n + 1 : ℤ) / 2 - 1 : ℤ) : ℝ) := by
    refine mul_lt_mul_of_pos_left ?_ hdx
    simp only [sub_neg_eq_add, zero_add]; rw [abs_of_pos hh_pos]; linarith
  have hcoord := latticeCoord_symm_sub_eq (-hSeq n) (finiteLatticeZero (n + 1)) hlt
  simp only [finiteLatticeZero_val, Int.cast_zero, Int.cast_neg, sub_neg_eq_add, zero_add,
    latticeCoord_finiteLatticeZero, mul_neg] at hcoord
  rw [dist_finiteLatticeZero_eq_abs_latticeCoord, hcoord, abs_of_pos (mul_pos hdx hh_pos)]
  have h1 := mul_lt_mul_of_pos_right (hB.trans (lt_add_one (n : ℝ)))
    (mul_pos Real.two_pi_pos (sq_pos_of_pos hc₁))
  rw [div_mul_cancel₀ _ (mul_pos Real.two_pi_pos (sq_pos_of_pos hc₁)).ne'] at h1
  have h2 : (n + 1 : ℝ) * (2 * Real.pi * c₁ ^ 2) =
      latticeStep (n + 1) ^ 2 * (c₁ * (n + 1 : ℝ)) ^ 2 := by
    rw [latticeStep_sq]; push_cast; field_simp
  have h3 : latticeStep (n + 1) ^ 2 * (c₁ * (n + 1 : ℝ)) ^ 2 ≤
      (latticeStep (n + 1) * (hSeq n : ℝ)) ^ 2 := by rw [← mul_pow]; gcongr
  have hB_sq : B' ^ 2 < (latticeStep (n + 1) * (hSeq n : ℝ)) ^ 2 := by linarith
  exact (le_max_left B 0).trans (by nlinarith [le_max_right B 0, mul_pos hdx hh_pos])

/-- Under `hSeq n / (n + 1) → ħ ∈ (0, 1 / 2)`, for every `ψ : contTestSubmodule 1`, evaluating
`discWeylV (n + 1) (hSeq n)` at the lattice origin is eventually `0`. -/
theorem eventually_discWeylV_zero_of_div_tendsto_pos {hSeq : ℕ → ℤ} {ħ : ℝ} (hħ0 : 0 < ħ)
    (hħ2 : ħ < 1 / 2) (hdiv : Tendsto (fun n : ℕ ↦ (hSeq n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 ħ))
    (ψ : contTestSubmodule 1) :
    ∀ᶠ n : ℕ in atTop, discWeylV (n + 1) (hSeq n)
      (restrictToDisc (n + 1) ⟨ψ.1, contTestSubmodule_le_testSubmodule 1 ψ.2⟩)
      (finiteLatticeZero (n + 1)) = 0 := by
  obtain ⟨R, _, hR⟩ := exists_radius_contTestSubmodule_one ψ
  filter_upwards [(tendsto_dist_shift_atTop_of_div_tendsto_pos hħ0 hħ2 hdiv).eventually
    (eventually_gt_atTop R)] with n hnR
  rw [discWeylV_apply, restrictToDisc_apply, finiteLatticeZero_val, Int.cast_zero, zero_sub]
  refine hR _ ?_
  have hsymm_neg : |latticeCoord (n + 1)
      ((finiteLatticeEquivZMod (n + 1)).symm (-(hSeq n : ZMod (n + 1))))| =
      dist ((finiteLatticeEquivZMod (n + 1)).symm (hSeq n : ZMod (n + 1)))
        (finiteLatticeZero (n + 1)) := by
    rw [← dist_finiteLatticeZero_eq_abs_latticeCoord, finiteLattice_dist_def,
      finiteLattice_dist_def, finiteLatticeZero_val, Int.cast_zero]; congr 2
    change ProbabilityTheory.torusCoordDist (n + 1) (finiteLatticeEquivZMod (n + 1)
        ((finiteLatticeEquivZMod (n + 1)).symm (-(hSeq n : ZMod (n + 1))))) 0 =
      ProbabilityTheory.torusCoordDist (n + 1) (finiteLatticeEquivZMod (n + 1)
        ((finiteLatticeEquivZMod (n + 1)).symm (hSeq n : ZMod (n + 1)))) 0
    rw [(finiteLatticeEquivZMod (n + 1)).apply_symm_apply,
      (finiteLatticeEquivZMod (n + 1)).apply_symm_apply, ProbabilityTheory.torusCoordDist_def,
      ProbabilityTheory.torusCoordDist_def]
    simp [min_comm]
  rwa [hsymm_neg]

end Papers.arxiv_2511_01900
