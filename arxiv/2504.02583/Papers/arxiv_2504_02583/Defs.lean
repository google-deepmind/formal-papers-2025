module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Li, Bo Wang, "Ramírez's problems and
   fibers on well approximable set of systems of affine forms", arXiv:2504.02583 (v1),
   https://arxiv.org/abs/2504.02583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Baire.CompleteMetrizable

import Mathlib.Data.PNat.Equiv

/-!
# Definitions: Universal Sets, Convergent Rate Space, and Shell Minimum Series

This module formalizes the core inhomogeneous Diophantine approximation sets, the complete metric
(and Baire) space of convergent approximation functions, and the shell minimum distance and series
under standard Lean axioms for systems of $m$ real affine forms in $n$ integer variables from
`arXiv:2504.02583v1`.

## Main declarations

- `Papers.arxiv_2504_02583.omegaPairs`, `Papers.arxiv_2504_02583.omegaMat`,
  `Papers.arxiv_2504_02583.omegaVec`: the universal divergent-rate intersection set
  $\Omega(m, n) = \bigcap_{\psi \in \mathcal{D}_{m,n}} W_{m,n}(\psi)$ and its matrix and shift
  fibers $\Omega^{\bm{\gamma}}(m, n)$ and $\Omega_A(m, n)$.
- `Papers.arxiv_2504_02583.isDivergentApproxRate_const_one`,
  `Papers.arxiv_2504_02583.isDivergentApproxRate_pos`: basic existence and strict positivity
  properties of divergent approximation rates $\psi \in \mathcal{D}_{m,n}$.
- `Papers.arxiv_2504_02583.lambdaPairs`, `Papers.arxiv_2504_02583.lambdaMat`,
  `Papers.arxiv_2504_02583.lambdaVec`: the dual convergent-rate union set
  $\Lambda(m, n) = \bigcup_{\psi \in \mathcal{C}_{m,n}} W_{m,n}(\psi)$ and its fibers
  $\Lambda^{\bm{\gamma}}(m, n)$ and $\Lambda_A(m, n)$.
- `Papers.arxiv_2504_02583.ConvergentApproxFun`, `Papers.arxiv_2504_02583.approxFunSet`: the
  complete metric and Baire space $(\mathcal{C}_{m,n}, d)$ with metric
  $d(\psi_1, \psi_2) = \sum_{q=1}^\infty q^{n-1} |\psi_1(q)^m - \psi_2(q)^m|$, isometric $\ell^1$
  embedding `ConvergentApproxFun.toLpOne`, and fiber $\mathcal{C}(A, \bm{\gamma})$.
- `Papers.arxiv_2504_02583.intVecShellIcc`, `Papers.arxiv_2504_02583.shellMinDist`,
  `Papers.arxiv_2504_02583.shellMinSeries`: finite supremum-norm shells, minimum torus residuals
  $\min_{l \le \|\bm{q}\| \le t} \langle A\bm{q} - \bm{\gamma} \rangle$, and the
  $[0, \infty]$-valued shell minimum series $S_l(A, \bm{\gamma})$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 1.1 (`main.tex` lines 110–133): `omegaPairs`, `omegaMat`, `omegaVec`, `lambdaPairs`,
  `lambdaMat`, `lambdaVec`.
- Section 1.4, Equation (1.1) (`main.tex` lines 315–325): `ConvergentApproxFun`,
  `ConvergentApproxFun.toLpOne`, `ConvergentApproxFun.dist_eq_tsum`,
  `ConvergentApproxFun.instCompleteSpace`, `baireSpace_convergentApproxFun`, `approxFunSet`.
- Section 2 (`main.tex` lines 365–369): `intVecShellIcc`, `shellMinDist`, `shellMinSeries`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Universal Divergent-Rate Intersection Set $\Omega(m, n)$ and Its Fibers -/

/-- The universal divergent-rate intersection set
$\Omega(m, n) = \bigcap_{\psi \in \mathcal{D}_{m,n}} W_{m,n}(\psi)$ in
$[0, 1)^{m \times n} \times [0, 1)^m$. -/
def omegaPairs (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  ⋂ (ψ : ℕ → ℝ) (_ : IsDivergentApproxRate m n ψ), inhomWellApproxPairs m n ψ

theorem omegaPairs_def (m n : ℕ) :
    omegaPairs m n =
      ⋂ (ψ : ℕ → ℝ) (_ : IsDivergentApproxRate m n ψ), inhomWellApproxPairs m n ψ := by rfl

@[simp, grind =] theorem mem_omegaPairs {m n : ℕ} {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)} :
    p ∈ omegaPairs m n ↔ ∀ ψ : ℕ → ℝ, IsDivergentApproxRate m n ψ →
      p ∈ inhomWellApproxPairs m n ψ := by simp [omegaPairs]

/-- The constant rate $\psi \equiv 1$ belongs to $\mathcal{D}_{m,n}$ for all $m, n \in \mathbb{N}$.
-/
theorem isDivergentApproxRate_const_one (m n : ℕ) :
    IsDivergentApproxRate m n (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ zero_le_one, fun _ _ _ _ ↦ le_rfl, fun hsum ↦ ?_⟩
  rw [summable_approxRate_iff_succ] at hsum
  have hge1 : ∀ q : ℕ, (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (1 : ℝ) ^ m := fun q ↦ by
    rw [one_pow, mul_one]; exact one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (1 / 2) (by positivity)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans (hge1 N))] at hlt
  linarith [hge1 N]

/-- Every divergent approximation rate $\psi \in \mathcal{D}_{m,n}$ with $m \ge 1$ is strictly
positive on all positive integers $q \ge 1$. -/
theorem isDivergentApproxRate_pos {m n : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    (hψ : IsDivergentApproxRate m n ψ) {q : ℕ} (hq : 1 ≤ q) : 0 < ψ q := by
  by_contra hle
  have hψq : ψ q = 0 := le_antisymm (not_lt.mp hle) (hψ.1 q hq)
  apply hψ.2.2
  rw [← summable_nat_add_iff q]
  have hzero : ∀ k : ℕ,
      (if 1 ≤ k + q then ((k + q : ℕ) : ℝ) ^ (n - 1) * (ψ (k + q)) ^ m else 0) = 0 := fun k ↦ by
    have hk1 : 1 ≤ k + q := by omega
    have hψk : ψ (k + q) = 0 :=
      le_antisymm ((hψ.2.1 hq (Nat.le_add_left q k)).trans hψq.le) (hψ.1 (k + q) hk1)
    simp [hk1, hψk, zero_pow (by omega : m ≠ 0)]
  exact summable_zero.congr fun k ↦ (hzero k).symm

/-- Every pair in `omegaPairs m n` lies in $[0, 1)^{m \times n} \times [0, 1)^m$. -/
theorem omegaPairs_subset_prod (m n : ℕ) :
    omegaPairs m n ⊆ unitCubeMat m n ×ˢ unitCubeVec m := fun _ hp ↦ by
  have h1 := mem_omegaPairs.mp hp (fun _ ↦ 1) (isDivergentApproxRate_const_one m n)
  exact ⟨h1.1, h1.2.1⟩

/-- Matrix fiber $\Omega^{\bm{\gamma}}(m, n) = \{A \in [0, 1)^{m \times n} :
(A, \bm{\gamma}) \in \Omega(m, n)\}$. -/
@[expose] def omegaMat (m n : ℕ) (γ : Fin m → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | (A, γ) ∈ omegaPairs m n}

theorem omegaMat_def (m n : ℕ) (γ : Fin m → ℝ) :
    omegaMat m n γ = {A | (A, γ) ∈ omegaPairs m n} := by rfl

@[simp, grind =] theorem mem_omegaMat {m n : ℕ} {γ : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ omegaMat m n γ ↔ (A, γ) ∈ omegaPairs m n := by rfl

/-- Representation of `omegaMat` as the intersection of `inhomWellApproxMat` over all divergent
approximation rates $\psi \in \mathcal{D}_{m,n}$. -/
theorem omegaMat_eq_iInter (m n : ℕ) (γ : Fin m → ℝ) :
    omegaMat m n γ = ⋂ (ψ : ℕ → ℝ) (_ : IsDivergentApproxRate m n ψ),
      inhomWellApproxMat m n γ ψ := by
  ext A; simp only [mem_omegaMat, mem_omegaPairs, mem_iInter, mem_inhomWellApproxMat]

/-- Every matrix in `omegaMat m n γ` lies in the unit matrix cube $[0, 1)^{m \times n}$. -/
theorem omegaMat_subset_unitCubeMat (m n : ℕ) (γ : Fin m → ℝ) :
    omegaMat m n γ ⊆ unitCubeMat m n := fun _ hA ↦ (omegaPairs_subset_prod m n hA).1

/-- Outside $[0, 1)^m$, the matrix fiber `omegaMat m n γ` is empty. -/
theorem omegaMat_eq_empty_of_notMem {m n : ℕ} {γ : Fin m → ℝ}
    (hγ : γ ∉ unitCubeVec m) : omegaMat m n γ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hA ↦ hγ (omegaPairs_subset_prod m n hA).2

/-- Shift fiber $\Omega_A(m, n) = \{\bm{\gamma} \in [0, 1)^m :
(A, \bm{\gamma}) \in \Omega(m, n)\}$. -/
@[expose] def omegaVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {γ | (A, γ) ∈ omegaPairs m n}

theorem omegaVec_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    omegaVec m n A = {γ | (A, γ) ∈ omegaPairs m n} := by rfl

@[simp, grind =] theorem mem_omegaVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} :
    γ ∈ omegaVec m n A ↔ (A, γ) ∈ omegaPairs m n := by rfl

/-- Representation of `omegaVec` as the intersection of `inhomWellApproxVec` over all divergent
approximation rates $\psi \in \mathcal{D}_{m,n}$. -/
theorem omegaVec_eq_iInter (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    omegaVec m n A = ⋂ (ψ : ℕ → ℝ) (_ : IsDivergentApproxRate m n ψ),
      inhomWellApproxVec m n A ψ := by
  ext γ; simp only [mem_omegaVec, mem_omegaPairs, mem_iInter, mem_inhomWellApproxVec]

/-- Every shift vector in `omegaVec m n A` lies in the unit cube $[0, 1)^m$. -/
theorem omegaVec_subset_unitCubeVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    omegaVec m n A ⊆ unitCubeVec m := fun _ hγ ↦ (omegaPairs_subset_prod m n hγ).2

/-- Outside $[0, 1)^{m \times n}$, the shift fiber `omegaVec m n A` is empty. -/
theorem omegaVec_eq_empty_of_notMem {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ∉ unitCubeMat m n) : omegaVec m n A = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hγ ↦ hA (omegaPairs_subset_prod m n hγ).1

/-! ### Dual Convergent-Rate Union Set $\Lambda(m, n)$ and Its Fibers -/

/-- The dual convergent-rate union set
$\Lambda(m, n) = \bigcup_{\psi \in \mathcal{C}_{m,n}} W_{m,n}(\psi)$ in
$[0, 1)^{m \times n} \times [0, 1)^m$. -/
def lambdaPairs (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  ⋃ (ψ : ℕ → ℝ) (_ : IsConvergentApproxRate m n ψ), inhomWellApproxPairs m n ψ

theorem lambdaPairs_def (m n : ℕ) :
    lambdaPairs m n = ⋃ (ψ : ℕ → ℝ) (_ : IsConvergentApproxRate m n ψ),
      inhomWellApproxPairs m n ψ := by rfl

@[simp, grind =] theorem mem_lambdaPairs {m n : ℕ} {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)} :
    p ∈ lambdaPairs m n ↔ ∃ ψ : ℕ → ℝ, IsConvergentApproxRate m n ψ ∧
      p ∈ inhomWellApproxPairs m n ψ := by
  simp only [lambdaPairs, mem_iUnion, exists_prop]

/-- Every pair in `lambdaPairs m n` lies in $[0, 1)^{m \times n} \times [0, 1)^m$. -/
theorem lambdaPairs_subset_prod (m n : ℕ) :
    lambdaPairs m n ⊆ unitCubeMat m n ×ˢ unitCubeVec m := by
  rintro _ hp; obtain ⟨_, _, hmem⟩ := mem_lambdaPairs.mp hp; exact ⟨hmem.1, hmem.2.1⟩

/-- Matrix fiber $\Lambda^{\bm{\gamma}}(m, n) = \{A \in [0, 1)^{m \times n} :
(A, \bm{\gamma}) \in \Lambda(m, n)\}$. -/
@[expose] def lambdaMat (m n : ℕ) (γ : Fin m → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | (A, γ) ∈ lambdaPairs m n}

theorem lambdaMat_def (m n : ℕ) (γ : Fin m → ℝ) :
    lambdaMat m n γ = {A | (A, γ) ∈ lambdaPairs m n} := by rfl

@[simp, grind =] theorem mem_lambdaMat {m n : ℕ} {γ : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ lambdaMat m n γ ↔ (A, γ) ∈ lambdaPairs m n := by rfl

/-- Representation of `lambdaMat` as the union of `inhomWellApproxMat` over all convergent
approximation rates $\psi \in \mathcal{C}_{m,n}$. -/
theorem lambdaMat_eq_iUnion (m n : ℕ) (γ : Fin m → ℝ) :
    lambdaMat m n γ = ⋃ (ψ : ℕ → ℝ) (_ : IsConvergentApproxRate m n ψ),
      inhomWellApproxMat m n γ ψ := by
  ext A; simp only [mem_lambdaMat, mem_lambdaPairs, mem_iUnion, exists_prop,
    mem_inhomWellApproxMat]

/-- Every matrix in `lambdaMat m n γ` lies in the unit matrix cube $[0, 1)^{m \times n}$. -/
theorem lambdaMat_subset_unitCubeMat (m n : ℕ) (γ : Fin m → ℝ) :
    lambdaMat m n γ ⊆ unitCubeMat m n := fun _ hA ↦ (lambdaPairs_subset_prod m n hA).1

/-- Shift fiber $\Lambda_A(m, n) = \{\bm{\gamma} \in [0, 1)^m :
(A, \bm{\gamma}) \in \Lambda(m, n)\}$. -/
@[expose] def lambdaVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {γ | (A, γ) ∈ lambdaPairs m n}

theorem lambdaVec_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    lambdaVec m n A = {γ | (A, γ) ∈ lambdaPairs m n} := by rfl

@[simp, grind =] theorem mem_lambdaVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} :
    γ ∈ lambdaVec m n A ↔ (A, γ) ∈ lambdaPairs m n := by rfl

/-- Representation of `lambdaVec` as the union of `inhomWellApproxVec` over all convergent
approximation rates $\psi \in \mathcal{C}_{m,n}$. -/
theorem lambdaVec_eq_iUnion (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    lambdaVec m n A = ⋃ (ψ : ℕ → ℝ) (_ : IsConvergentApproxRate m n ψ),
      inhomWellApproxVec m n A ψ := by
  ext γ; simp only [mem_lambdaVec, mem_lambdaPairs, mem_iUnion, exists_prop,
    mem_inhomWellApproxVec]

/-- Every shift vector in `lambdaVec m n A` lies in the unit cube $[0, 1)^m$. -/
theorem lambdaVec_subset_unitCubeVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    lambdaVec m n A ⊆ unitCubeVec m := fun _ hγ ↦ (lambdaPairs_subset_prod m n hγ).2

/-! ### Complete Metric Space $(\mathcal{C}_{m,n}, d)$ and Approximation Function Set -/

/-- Elements of the convergent approximation rate space $\mathcal{C}_{m,n}$: non-increasing
functions $\psi : \mathbb{N}_+ \to \mathbb{R}_{\ge 0}$ such that
$\sum_{q=1}^\infty q^{n-1} \psi(q)^m < \infty$. -/
structure ConvergentApproxFun (m n : ℕ) : Type where
  /-- Underlying function on positive integers $\mathbb{N}_+$. -/
  toFun : ℕ+ → ℝ≥0
  /-- Monotone non-increasing property on $\mathbb{N}_+$. -/
  antitone' : Antitone toFun
  /-- Convergence of the Khintchine–Groshev series $\sum_{q=1}^\infty q^{n-1} \psi(q)^m$. -/
  summable' : Summable (fun q : ℕ+ ↦ ((q : ℕ) : ℝ) ^ (n - 1) * (toFun q : ℝ) ^ m)

namespace ConvergentApproxFun

/-- Function coercion from `ConvergentApproxFun m n` to `ℕ+ → ℝ≥0`. -/
instance instCoeFun (m n : ℕ) : CoeFun (ConvergentApproxFun m n) (fun _ ↦ ℕ+ → ℝ≥0) where
  coe := toFun

/-- Extensionality for `ConvergentApproxFun m n`. -/
@[ext]
theorem ext {m n : ℕ} {ψ₁ ψ₂ : ConvergentApproxFun m n} (h : ∀ q : ℕ+, ψ₁ q = ψ₂ q) :
    ψ₁ = ψ₂ := by cases ψ₁; cases ψ₂; congr; exact funext h

/-- Non-increasing monotonicity of a convergent approximation function on $\mathbb{N}_+$. -/
theorem antitone {m n : ℕ} (ψ : ConvergentApproxFun m n) : Antitone ψ := ψ.antitone'

/-- Real-valued non-increasing monotonicity of a convergent approximation function. -/
theorem antitone_coe {m n : ℕ} (ψ : ConvergentApproxFun m n) :
    Antitone (fun q : ℕ+ ↦ (ψ q : ℝ)) := fun _ _ h ↦ NNReal.coe_le_coe.mpr (ψ.antitone h)

/-- Summability of the Khintchine–Groshev series for a convergent approximation function. -/
theorem summable {m n : ℕ} (ψ : ConvergentApproxFun m n) :
    Summable (fun q : ℕ+ ↦ ((q : ℕ) : ℝ) ^ (n - 1) * (ψ q : ℝ) ^ m) := ψ.summable'

/-- The identically zero convergent approximation function (for $m \ge 1$). -/
instance instZero (m n : ℕ) [NeZero m] : Zero (ConvergentApproxFun m n) where
  zero :=
    { toFun := 0
      antitone' := by intro _ _ _; exact le_rfl
      summable' := by simp [zero_pow (NeZero.ne m)] }

/-- Canonical inhabited instance on `ConvergentApproxFun m n` for $m \ge 1$. -/
instance instInhabited (m n : ℕ) [NeZero m] : Inhabited (ConvergentApproxFun m n) := ⟨0⟩

@[simp, grind =]
theorem zero_apply (m n : ℕ) [NeZero m] (q : ℕ+) : (0 : ConvergentApproxFun m n) q = 0 := by rfl

/-- Extension of $\psi \in \mathcal{C}_{m,n}$ to $\mathbb{N} \to \mathbb{R}$, sending $0$ to
$\psi(1)$ and $q + 1$ to $\psi(q + 1)$ so monotonicity is preserved on all of $\mathbb{N}$. -/
def toNatFun {m n : ℕ} (ψ : ConvergentApproxFun m n) : ℕ → ℝ
  | 0 => (ψ 1 : ℝ)
  | q + 1 => (ψ q.succPNat : ℝ)

@[simp, grind =] theorem toNatFun_zero {m n : ℕ} (ψ : ConvergentApproxFun m n) :
    ψ.toNatFun 0 = (ψ 1 : ℝ) := by rfl

@[simp, grind =] theorem toNatFun_succ {m n : ℕ} (ψ : ConvergentApproxFun m n) (q : ℕ) :
    ψ.toNatFun (q + 1) = (ψ q.succPNat : ℝ) := by rfl

@[simp, grind =] theorem toNatFun_pnat {m n : ℕ} (ψ : ConvergentApproxFun m n) (q : ℕ+) :
    ψ.toNatFun (q : ℕ) = (ψ q : ℝ) := by
  rcases q with ⟨_ | k, hk⟩
  · omega
  · rfl

/-- Evaluation of `toNatFun` at any positive natural number `q > 0`. -/
theorem toNatFun_of_pos {m n : ℕ} (ψ : ConvergentApproxFun m n) {q : ℕ} (hq : 0 < q) :
    ψ.toNatFun q = (ψ (q.toPNat hq) : ℝ) := ψ.toNatFun_pnat (q.toPNat hq)

/-- Nonnegativity of `toNatFun` everywhere on $\mathbb{N}$. -/
theorem toNatFun_nonneg {m n : ℕ} (ψ : ConvergentApproxFun m n) (q : ℕ) :
    0 ≤ ψ.toNatFun q := by cases q <;> exact NNReal.coe_nonneg _

/-- Monotone non-increasing property of `toNatFun` on all of $\mathbb{N}$. -/
theorem toNatFun_antitone {m n : ℕ} (ψ : ConvergentApproxFun m n) : Antitone ψ.toNatFun := by
  intro q₁ q₂ hle
  cases q₁ with
  | zero =>
    cases q₂ with
    | zero => exact le_rfl
    | succ k => exact NNReal.coe_le_coe.mpr (ψ.antitone (Subtype.mk_le_mk.mpr (Nat.succ_pos k)))
  | succ k₁ =>
    cases q₂ with
    | zero => omega
    | succ k₂ =>
      exact NNReal.coe_le_coe.mpr (ψ.antitone (Nat.succPNat_le_succPNat.mpr (by omega)))

@[simp] theorem toNatFun_zero_rate (m n : ℕ) [NeZero m] :
    (0 : ConvergentApproxFun m n).toNatFun = 0 := by ext (_ | _) <;> rfl

/-- For every $\psi \in \mathcal{C}_{m,n}$, `ψ.toNatFun` satisfies
`IsConvergentApproxRate m n`. -/
theorem isConvergentApproxRate_toNatFun {m n : ℕ} (ψ : ConvergentApproxFun m n) :
    IsConvergentApproxRate m n ψ.toNatFun := by
  refine ⟨fun q _ ↦ ψ.toNatFun_nonneg q, fun _ _ _ hle ↦ ψ.toNatFun_antitone hle, ?_⟩
  rw [summable_approxRate_iff_succ]
  exact (Equiv.pnatEquivNat.symm.summable_iff.mpr ψ.summable).congr fun _ ↦ rfl

/-- Restricts any `ℕ → ℝ` rate satisfying `IsConvergentApproxRate m n` to an element of
`ConvergentApproxFun m n` agreeing on all $q \ge 1$. -/
def ofNatFun {m n : ℕ} (ψ : ℕ → ℝ) (hψ : IsConvergentApproxRate m n ψ) :
    ConvergentApproxFun m n where
  toFun q := (ψ (q : ℕ)).toNNReal
  antitone' := fun q₁ _ hle ↦ Real.toNNReal_le_toNNReal (hψ.2.1 (Nat.succ_le_of_lt q₁.pos) hle)
  summable' := by
    rw [← Equiv.pnatEquivNat.symm.summable_iff]
    refine (summable_approxRate_iff_succ.mp hψ.2.2).congr fun k ↦ ?_
    change ((k + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (k + 1)) ^ m =
      ((k.succPNat : ℕ) : ℝ) ^ (n - 1) * (((ψ (k.succPNat : ℕ)).toNNReal : ℝ)) ^ m
    rw [Nat.succPNat_coe, Nat.succ_eq_add_one,
      Real.coe_toNNReal _ (hψ.1 (k + 1) (Nat.succ_pos k))]

@[simp, grind =] theorem coe_ofNatFun_apply {m n : ℕ} (ψ : ℕ → ℝ)
    (hψ : IsConvergentApproxRate m n ψ) (q : ℕ+) :
    ((ofNatFun ψ hψ q : ℝ≥0) : ℝ) = ψ (q : ℕ) :=
  Real.coe_toNNReal _ (hψ.1 (q : ℕ) (Nat.succ_le_of_lt q.pos))

/-- Agreement of `(ofNatFun ψ hψ).toNatFun` with `ψ` on positive integers $q > 0$. -/
theorem toNatFun_ofNatFun_of_pos {m n : ℕ} (ψ : ℕ → ℝ)
    (hψ : IsConvergentApproxRate m n ψ) {q : ℕ} (hq : 0 < q) :
    (ofNatFun ψ hψ).toNatFun q = ψ q :=
  ((ofNatFun ψ hψ).toNatFun_of_pos hq).trans (coe_ofNatFun_apply ψ hψ (q.toPNat hq))

/-- Agreement of `(ofNatFun ψ hψ).toNatFun` with `ψ` on $q \ge 1$. -/
theorem toNatFun_ofNatFun_of_one_le {m n : ℕ} (ψ : ℕ → ℝ)
    (hψ : IsConvergentApproxRate m n ψ) {q : ℕ} (hq : 1 ≤ q) :
    (ofNatFun ψ hψ).toNatFun q = ψ q :=
  toNatFun_ofNatFun_of_pos ψ hψ (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)

@[simp] theorem ofNatFun_toNatFun {m n : ℕ} (ψ : ConvergentApproxFun m n) :
    ofNatFun ψ.toNatFun ψ.isConvergentApproxRate_toNatFun = ψ := by
  ext q
  exact (coe_ofNatFun_apply ψ.toNatFun ψ.isConvergentApproxRate_toNatFun q).trans
    (ψ.toNatFun_pnat q)

/-- Isometric nonlinear embedding of $\mathcal{C}_{m,n}$ into $\ell^1(\mathbb{N}_+, \mathbb{R})$
sending $\psi$ to $q \mapsto q^{n-1} \psi(q)^m$. -/
noncomputable def toLpOne {m n : ℕ} (ψ : ConvergentApproxFun m n) : lp (fun _ : ℕ+ ↦ ℝ) 1 :=
  ⟨fun q : ℕ+ ↦ ((q : ℕ) : ℝ) ^ (n - 1) * (ψ q : ℝ) ^ m, by
    refine memℓp_gen (ψ.summable.congr fun q ↦ ?_)
    have hnn : 0 ≤ ((q : ℕ) : ℝ) ^ (n - 1) * (ψ q : ℝ) ^ m :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (NNReal.coe_nonneg _) m)
    rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hnn]⟩

@[simp, grind =]
theorem toLpOne_apply {m n : ℕ} (ψ : ConvergentApproxFun m n) (q : ℕ+) :
    ψ.toLpOne q = ((q : ℕ) : ℝ) ^ (n - 1) * (ψ q : ℝ) ^ m := by rfl

/-- Injectivity of `ConvergentApproxFun.toLpOne` for $m \ge 1$ (`[NeZero m]`). -/
theorem toLpOne_injective (m n : ℕ) [NeZero m] :
    Function.Injective (toLpOne (m := m) (n := n)) := by
  intro ψ₁ ψ₂ h
  ext q
  have hq := congr_arg (fun f : lp (fun _ : ℕ+ ↦ ℝ) 1 ↦ f q) h
  simp only [toLpOne_apply] at hq
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) ^ (n - 1) := by
    have : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.mpr q.pos; positivity
  have hpow : (ψ₁ q : ℝ) ^ m = (ψ₂ q : ℝ) ^ m := mul_left_cancel₀ hq_pos.ne' hq
  have hcoe := congr_arg (fun x : ℝ ↦ x ^ (m : ℝ)⁻¹) hpow
  rw [Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) (NeZero.ne m),
    Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) (NeZero.ne m)] at hcoe
  exact hcoe

/-- Metric space structure on $\mathcal{C}_{m,n}$ ($m \ge 1$) induced from
$\ell^1(\mathbb{N}_+, \mathbb{R})$ via `ConvergentApproxFun.toLpOne`. -/
noncomputable instance instMetricSpace (m n : ℕ) [NeZero m] :
    MetricSpace (ConvergentApproxFun m n) :=
  MetricSpace.induced toLpOne (toLpOne_injective m n) inferInstance

/-- `ConvergentApproxFun.toLpOne` is an isometry into `lp (fun _ : ℕ+ ↦ ℝ) 1`. -/
theorem isometry_toLpOne (m n : ℕ) [NeZero m] :
    Isometry (toLpOne (m := m) (n := n)) := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Distance on `ConvergentApproxFun m n` equals the $\ell^1$ norm difference of images under
`toLpOne`. -/
theorem dist_eq_norm_sub {m n : ℕ} [NeZero m] (ψ₁ ψ₂ : ConvergentApproxFun m n) :
    dist ψ₁ ψ₂ = ‖ψ₁.toLpOne - ψ₂.toLpOne‖ := dist_eq_norm ψ₁.toLpOne ψ₂.toLpOne

/-- Summability of the metric series summands $q^{n-1} |\psi_1(q)^m - \psi_2(q)^m|$. -/
theorem summable_dist_term {m n : ℕ} (ψ₁ ψ₂ : ConvergentApproxFun m n) :
    Summable (fun q : ℕ+ ↦ ((q : ℕ) : ℝ) ^ (n - 1) * |(ψ₁ q : ℝ) ^ m - (ψ₂ q : ℝ) ^ m|) := by
  have hdiff := (lp.memℓp (ψ₁.toLpOne - ψ₂.toLpOne)).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  refine hdiff.congr fun q ↦ ?_
  have hq_nn : (0 : ℝ) ≤ ((q : ℕ) : ℝ) ^ (n - 1) := by positivity
  simp only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply, toLpOne_apply,
    Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hq_nn]

/-- Explicit series formula for the metric on $\mathcal{C}_{m,n}$:
$d(\psi_1, \psi_2) = \sum_{q=1}^\infty q^{n-1} |\psi_1(q)^m - \psi_2(q)^m|$. -/
theorem dist_eq_tsum {m n : ℕ} [NeZero m] (ψ₁ ψ₂ : ConvergentApproxFun m n) :
    dist ψ₁ ψ₂ =
      ∑' q : ℕ+, ((q : ℕ) : ℝ) ^ (n - 1) * |(ψ₁ q : ℝ) ^ m - (ψ₂ q : ℝ) ^ m| := by
  rw [dist_eq_norm_sub, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, Real.rpow_one]
  refine tsum_congr fun q ↦ ?_
  have hq_nn : (0 : ℝ) ≤ ((q : ℕ) : ℝ) ^ (n - 1) := by positivity
  simp only [lp.coeFn_sub, Pi.sub_apply, toLpOne_apply, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_nonneg hq_nn]

/-- Exact coordinatewise characterization of `Set.range ConvergentApproxFun.toLpOne` inside
$\ell^1(\mathbb{N}_+, \mathbb{R})$ for $m \ge 1$. -/
theorem range_toLpOne (m n : ℕ) [NeZero m] :
    Set.range (toLpOne (m := m) (n := n)) =
      {f : lp (fun _ : ℕ+ ↦ ℝ) 1 | (∀ q : ℕ+, 0 ≤ f q) ∧
        ∀ ⦃q₁ q₂ : ℕ+⦄, q₁ ≤ q₂ →
          (((q₂ : ℕ) : ℝ) ^ (n - 1))⁻¹ * f q₂ ≤ (((q₁ : ℕ) : ℝ) ^ (n - 1))⁻¹ * f q₁} := by
  ext f; constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨fun q ↦ mul_nonneg (by positivity) (pow_nonneg (NNReal.coe_nonneg _) m),
      fun q₁ q₂ hle ↦ ?_⟩
    have hq₁_ne : (((q₁ : ℕ) : ℝ) ^ (n - 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr q₁.ne_zero)
    have hq₂_ne : (((q₂ : ℕ) : ℝ) ^ (n - 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr q₂.ne_zero)
    simp only [toLpOne_apply, inv_mul_cancel_left₀ hq₁_ne, inv_mul_cancel_left₀ hq₂_ne]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (ψ.antitone_coe hle) m
  · rintro ⟨hnn, hanti⟩
    let u : ℕ+ → ℝ := fun q ↦ (((q : ℕ) : ℝ) ^ (n - 1))⁻¹ * f q
    have hu_nn : ∀ q : ℕ+, 0 ≤ u q := fun q ↦ mul_nonneg (by positivity) (hnn q)
    let g : ℕ+ → ℝ≥0 := fun q ↦ ((u q) ^ (m : ℝ)⁻¹).toNNReal
    have hg_coe : ∀ q : ℕ+, (g q : ℝ) = (u q) ^ (m : ℝ)⁻¹ := fun q ↦
      Real.coe_toNNReal _ (Real.rpow_nonneg (hu_nn q) _)
    have hg_term : ∀ q : ℕ+, ((q : ℕ) : ℝ) ^ (n - 1) * (g q : ℝ) ^ m = f q := fun q ↦ by
      have hq_ne : (((q : ℕ) : ℝ) ^ (n - 1)) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr q.ne_zero)
      rw [hg_coe, Real.rpow_inv_natCast_pow (hu_nn q) (NeZero.ne m)]
      exact mul_inv_cancel_left₀ hq_ne (f q)
    refine ⟨{
      toFun := g
      antitone' := fun q₁ q₂ hle ↦ by
        rw [← NNReal.coe_le_coe, hg_coe, hg_coe]
        exact Real.rpow_le_rpow (hu_nn q₂) (hanti hle) (by positivity)
      summable' := (Memℓp.summable_of_one (lp.memℓp f)).congr fun q ↦ (hg_term q).symm
    }, ?_⟩
    ext q; exact hg_term q

/-- `Set.range ConvergentApproxFun.toLpOne` is closed in $\ell^1(\mathbb{N}_+, \mathbb{R})$. -/
theorem isClosed_range_toLpOne (m n : ℕ) [NeZero m] :
    IsClosed (Set.range (toLpOne (m := m) (n := n))) := by
  have heval : ∀ q : ℕ+, Continuous (fun f : lp (fun _ : ℕ+ ↦ ℝ) 1 ↦ f q) := fun q ↦
    (lp.evalCLM ℝ (fun _ : ℕ+ ↦ ℝ) 1 q).continuous
  have heq : Set.range (toLpOne (m := m) (n := n)) =
      (⋂ q : ℕ+, {f : lp (fun _ : ℕ+ ↦ ℝ) 1 | 0 ≤ f q}) ∩
        ⋂ (q₁ : ℕ+) (q₂ : ℕ+) (_ : q₁ ≤ q₂),
          {f : lp (fun _ : ℕ+ ↦ ℝ) 1 |
            (((q₂ : ℕ) : ℝ) ^ (n - 1))⁻¹ * f q₂ ≤ (((q₁ : ℕ) : ℝ) ^ (n - 1))⁻¹ * f q₁} := by
    rw [range_toLpOne]; ext f; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun q ↦ isClosed_le continuous_const (heval q)) ?_
  refine isClosed_iInter fun q₁ ↦ isClosed_iInter fun q₂ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le (continuous_const.mul (heval q₂)) (continuous_const.mul (heval q₁))

/-- Completeness of the metric space $(\mathcal{C}_{m,n}, d)$ for $m \ge 1$. -/
instance instCompleteSpace (m n : ℕ) [NeZero m] : CompleteSpace (ConvergentApproxFun m n) :=
  (completeSpace_iff_isComplete_range (isometry_toLpOne m n).isUniformInducing).mpr
    (isClosed_range_toLpOne m n).isComplete

/-- Continuity of real-valued coordinate evaluation $\psi \mapsto (\psi(q) : \mathbb{R})$ on
$(\mathcal{C}_{m,n}, d)$. -/
@[fun_prop] theorem continuous_coe_apply {m n : ℕ} [NeZero m] (q : ℕ+) :
    Continuous (fun ψ : ConvergentApproxFun m n ↦ (ψ q : ℝ)) := by
  have hfun : (fun ψ : ConvergentApproxFun m n ↦ (ψ q : ℝ)) =
      fun ψ ↦ ((((q : ℕ) : ℝ) ^ (n - 1))⁻¹ * ψ.toLpOne q) ^ (m : ℝ)⁻¹ := by
    ext ψ
    have hq_ne : (((q : ℕ) : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr q.ne_zero)
    rw [toLpOne_apply, inv_mul_cancel_left₀ hq_ne,
      Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) (NeZero.ne m)]
  rw [hfun]
  have heval : Continuous (fun ψ : ConvergentApproxFun m n ↦ ψ.toLpOne q) :=
    ((lp.evalCLM ℝ (fun _ : ℕ+ ↦ ℝ) 1 q).continuous).comp (isometry_toLpOne m n).continuous
  exact (continuous_const.mul heval).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Continuity of coordinate evaluation $\psi \mapsto \psi(q)$ on $(\mathcal{C}_{m,n}, d)$. -/
@[fun_prop] theorem continuous_apply {m n : ℕ} [NeZero m] (q : ℕ+) :
    Continuous (fun ψ : ConvergentApproxFun m n ↦ ψ q) := by
  have hfun : (fun ψ : ConvergentApproxFun m n ↦ ψ q) = fun ψ ↦ ((ψ q : ℝ)).toNNReal := by
    ext ψ; simp
  rw [hfun]; exact continuous_real_toNNReal.comp (continuous_coe_apply q)

/-- Continuity of `toNatFun` evaluation $\psi \mapsto \psi.\mathrm{toNatFun}(k)$ on
$(\mathcal{C}_{m,n}, d)$. -/
@[fun_prop] theorem continuous_toNatFun_apply {m n : ℕ} [NeZero m] (k : ℕ) :
    Continuous (fun ψ : ConvergentApproxFun m n ↦ ψ.toNatFun k) := by
  cases k with
  | zero => exact continuous_coe_apply 1
  | succ j => exact continuous_coe_apply j.succPNat

end ConvergentApproxFun

/-- $(\mathcal{C}_{m,n}, d)$ is a Baire space for every $m \ge 1$ and $n \in \mathbb{N}$. -/
theorem baireSpace_convergentApproxFun (m n : ℕ) [NeZero m] :
    BaireSpace (ConvergentApproxFun m n) := inferInstance

/-- The set $\mathcal{C}(A, \bm{\gamma})$ of convergent approximation functions
$\psi \in \mathcal{C}_{m,n}$ for which $\langle A\bm{q} - \bm{\gamma} \rangle < \psi(\|\bm{q}\|)$
holds for infinitely many $\bm{q} \in \mathbb{Z}^n$. -/
def approxFunSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) :
    Set (ConvergentApproxFun m n) :=
  {ψ : ConvergentApproxFun m n |
    {q : Fin n → ℤ | distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q)}.Infinite}

theorem approxFunSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) :
    approxFunSet A γ = {ψ : ConvergentApproxFun m n |
      {q : Fin n → ℤ | distIntVec (affineResidual A γ q) <
        ψ.toNatFun (intVecSupNorm q)}.Infinite} := by rfl

@[simp, grind =] theorem mem_approxFunSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    {ψ : ConvergentApproxFun m n} :
    ψ ∈ approxFunSet A γ ↔ {q : Fin n → ℤ | distIntVec (affineResidual A γ q) <
      ψ.toNatFun (intVecSupNorm q)}.Infinite := by rfl

/-- Characterization of `approxFunSet` via $0 < \|\bm{q}\|$, evaluating `ψ` directly on `ℕ+`. -/
theorem mem_approxFunSet_iff_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    {ψ : ConvergentApproxFun m n} :
    ψ ∈ approxFunSet A γ ↔
      {q : Fin n → ℤ | ∃ hq : 0 < intVecSupNorm q,
        distIntVec (affineResidual A γ q) <
          (ψ ((intVecSupNorm q).toPNat hq) : ℝ)}.Infinite := by
  rw [mem_approxFunSet, infinite_affineResidual_lt_iff_ne_zero]
  have hset : {q : Fin n → ℤ | q ≠ 0 ∧
      distIntVec (affineResidual A γ q) < ψ.toNatFun (intVecSupNorm q)} =
    {q : Fin n → ℤ | ∃ hq : 0 < intVecSupNorm q,
      distIntVec (affineResidual A γ q) < (ψ ((intVecSupNorm q).toPNat hq) : ℝ)} := by
    ext q; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨hq, hd⟩
      have hpos : 0 < intVecSupNorm q :=
        Nat.pos_of_ne_zero (mt intVecSupNorm_eq_zero_iff.mp hq)
      exact ⟨hpos, by rwa [ψ.toNatFun_of_pos hpos] at hd⟩
    · rintro ⟨hpos, hd⟩
      exact ⟨intVecSupNorm_eq_zero_iff.not.mp hpos.ne', by rwa [ψ.toNatFun_of_pos hpos]⟩
  rw [hset]

/-- Characterization of `approxFunSet` restricting to nonzero integer vectors $\bm{q} \neq \bm{0}$.
-/
theorem mem_approxFunSet_iff_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    {ψ : ConvergentApproxFun m n} :
    ψ ∈ approxFunSet A γ ↔
      {q : Fin n → ℤ | ∃ hq : q ≠ 0,
        distIntVec (affineResidual A γ q) <
          (ψ ((intVecSupNorm q).toPNat
            (Nat.pos_of_ne_zero (mt intVecSupNorm_eq_zero_iff.mp hq))) : ℝ)}.Infinite := by
  rw [mem_approxFunSet_iff_pos]
  have hset : {q : Fin n → ℤ | ∃ hq : 0 < intVecSupNorm q,
      distIntVec (affineResidual A γ q) < (ψ ((intVecSupNorm q).toPNat hq) : ℝ)} =
    {q : Fin n → ℤ | ∃ hq : q ≠ 0,
      distIntVec (affineResidual A γ q) <
        (ψ ((intVecSupNorm q).toPNat
          (Nat.pos_of_ne_zero (mt intVecSupNorm_eq_zero_iff.mp hq))) : ℝ)} := by
    ext q; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hpos, hd⟩ ↦ ⟨intVecSupNorm_eq_zero_iff.not.mp hpos.ne', hd⟩,
      fun ⟨hq, hd⟩ ↦ ⟨Nat.pos_of_ne_zero (mt intVecSupNorm_eq_zero_iff.mp hq), hd⟩⟩
  rw [hset]

/-- On the unit cubes, $\psi \in \mathcal{C}(A, \bm{\gamma})$ is equivalent to
$(A, \bm{\gamma}) \in W_{m,n}(\psi.\mathrm{toNatFun})$. -/
theorem mem_approxFunSet_iff_inhomWellApproxPairs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {γ : Fin m → ℝ} (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    {ψ : ConvergentApproxFun m n} :
    ψ ∈ approxFunSet A γ ↔ (A, γ) ∈ inhomWellApproxPairs m n ψ.toNatFun := by simp [hA, hγ]

/-- For $(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^m$, $\mathcal{C}(A, \bm{\gamma})$
is nonempty if and only if $(A, \bm{\gamma}) \in \Lambda(m, n)$. -/
theorem nonempty_approxFunSet_iff_mem_lambdaPairs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {γ : Fin m → ℝ} (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m) :
    (approxFunSet A γ).Nonempty ↔ (A, γ) ∈ lambdaPairs m n := by
  constructor
  · rintro ⟨ψ, hψ⟩
    exact mem_lambdaPairs.mpr ⟨ψ.toNatFun, ψ.isConvergentApproxRate_toNatFun, hA, hγ, hψ⟩
  · intro hmem
    obtain ⟨φ, hφ, hpair⟩ := mem_lambdaPairs.mp hmem
    refine ⟨ConvergentApproxFun.ofNatFun φ hφ, ?_⟩
    rw [mem_approxFunSet_iff_pos]
    rw [mem_inhomWellApproxPairs_iff_ne_zero] at hpair
    refine Set.Infinite.mono (fun q hq ↦ ?_) hpair.2.2
    have hpos : 0 < intVecSupNorm q :=
      Nat.pos_of_ne_zero (mt intVecSupNorm_eq_zero_iff.mp hq.1)
    refine ⟨hpos, ?_⟩
    rw [ConvergentApproxFun.coe_ofNatFun_apply]
    exact hq.2

/-! ### Shell Minimum Distance and Shell Minimum Series $S_l(A, \bm{\gamma})$ -/

/-- The finite integer supremum-norm shell
$\{\bm{q} \in \mathbb{Z}^n : l \le \|\bm{q}\| \le t\}$. -/
def intVecShellIcc (n l t : ℕ) : Finset (Fin n → ℤ) :=
  (intVecSupBallFinset n t).filter fun q ↦ l ≤ intVecSupNorm q

theorem intVecShellIcc_def (n l t : ℕ) : intVecShellIcc n l t =
    (intVecSupBallFinset n t).filter fun q ↦ l ≤ intVecSupNorm q := by rfl

@[simp, grind =] theorem mem_intVecShellIcc {n l t : ℕ} {q : Fin n → ℤ} :
    q ∈ intVecShellIcc n l t ↔ l ≤ intVecSupNorm q ∧ intVecSupNorm q ≤ t := by
  simp [intVecShellIcc, and_comm]

/-- Nonemptiness of `intVecShellIcc n l t` whenever $n \ge 1$ and $l \le t$. -/
theorem nonempty_intVecShellIcc {n l t : ℕ} (hn : 1 ≤ n) (hlt : l ≤ t) :
    (intVecShellIcc n l t).Nonempty := by
  let q₀ : Fin n → ℤ := fun _ ↦ (l : ℤ)
  have hnorm : intVecSupNorm q₀ = l := le_antisymm
    (by rw [intVecSupNorm_le_iff]; simp [q₀])
    (by simpa [q₀] using natAbs_le_intVecSupNorm q₀ ⟨0, hn⟩)
  exact ⟨q₀, mem_intVecShellIcc.mpr ⟨hnorm.ge, hnorm.le.trans hlt⟩⟩

/-- Increasing the upper radius enlarges `intVecShellIcc`. -/
theorem intVecShellIcc_subset_right {n l t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    intVecShellIcc n l t₁ ⊆ intVecShellIcc n l t₂ := fun _ hq ↦ by
  rw [mem_intVecShellIcc] at hq ⊢; exact ⟨hq.1, hq.2.trans ht⟩

/-- Decreasing the lower radius enlarges `intVecShellIcc`. -/
theorem intVecShellIcc_subset_left {n l₁ l₂ t : ℕ} (hl : l₁ ≤ l₂) :
    intVecShellIcc n l₂ t ⊆ intVecShellIcc n l₁ t := fun _ hq ↦ by
  rw [mem_intVecShellIcc] at hq ⊢; exact ⟨hl.trans hq.1, hq.2⟩

/-- Minimum torus residual $\min_{l \le \|\bm{q}\| \le t} \langle A\bm{q} - \bm{\gamma} \rangle$
over the finite shell `intVecShellIcc n l t` (returning $0$ when the shell is empty). -/
noncomputable def shellMinDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ)
    (l t : ℕ) : ℝ :=
  if h : (intVecShellIcc n l t).Nonempty then
    (intVecShellIcc n l t).inf' h (fun q ↦ distIntVec (affineResidual A γ q))
  else 0

theorem shellMinDist_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) (l t : ℕ) :
    shellMinDist A γ l t = if h : (intVecShellIcc n l t).Nonempty then
      (intVecShellIcc n l t).inf' h (fun q ↦ distIntVec (affineResidual A γ q))
    else 0 := by rfl

/-- Explicit `Finset.inf'` expression for `shellMinDist` when $n \ge 1$ and $l \le t$. -/
theorem shellMinDist_eq_inf' {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) {l t : ℕ} (hlt : l ≤ t) :
    shellMinDist A γ l t = (intVecShellIcc n l t).inf' (nonempty_intVecShellIcc hn hlt)
      (fun q ↦ distIntVec (affineResidual A γ q)) :=
  dite_eq_left (nonempty_intVecShellIcc hn hlt)

/-- Nonnegativity of `shellMinDist`. -/
theorem shellMinDist_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ)
    (l t : ℕ) : 0 ≤ shellMinDist A γ l t := by
  rw [shellMinDist_def]; split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ distIntVec_nonneg _
  · exact le_rfl

/-- `shellMinDist A γ l t` bounds every residual in the shell $l \le \|\bm{q}\| \le t$ from below.
-/
theorem shellMinDist_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) {l t : ℕ}
    {q : Fin n → ℤ} (hq1 : l ≤ intVecSupNorm q) (hq2 : intVecSupNorm q ≤ t) :
    shellMinDist A γ l t ≤ distIntVec (affineResidual A γ q) := by
  have hmem : q ∈ intVecShellIcc n l t := mem_intVecShellIcc.mpr ⟨hq1, hq2⟩
  rw [shellMinDist_def, dite_eq_left ⟨q, hmem⟩]; exact Finset.inf'_le _ hmem

/-- Attainment of `shellMinDist A γ l t` at an integer vector in the shell
$l \le \|\bm{q}\| \le t$. -/
theorem exists_mem_shell_eq_shellMinDist {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) {l t : ℕ} (hlt : l ≤ t) :
    ∃ q : Fin n → ℤ, l ≤ intVecSupNorm q ∧ intVecSupNorm q ≤ t ∧
      distIntVec (affineResidual A γ q) = shellMinDist A γ l t := by
  rw [shellMinDist_eq_inf' hn A γ hlt]
  obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_inf' (nonempty_intVecShellIcc hn hlt)
    (fun q ↦ distIntVec (affineResidual A γ q))
  rw [mem_intVecShellIcc] at hq; exact ⟨q, hq.1, hq.2, heq.symm⟩

/-- Identification of `shellMinDist A γ l t` with the `sInf` over the set
$\{\bm{q} \in \mathbb{Z}^n : l \le \|\bm{q}\| \le t\}$. -/
theorem shellMinDist_eq_csInf {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) {l t : ℕ} (hlt : l ≤ t) :
    shellMinDist A γ l t =
      sInf ((fun q : Fin n → ℤ ↦ distIntVec (affineResidual A γ q)) ''
        {q : Fin n → ℤ | l ≤ intVecSupNorm q ∧ intVecSupNorm q ≤ t}) := by
  obtain ⟨q₀, hq₀1, hq₀2, hq₀_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ hlt
  refine le_antisymm (le_csInf ⟨_, ⟨q₀, ⟨hq₀1, hq₀2⟩, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩; exact shellMinDist_le A γ hq1 hq2
  · rw [← hq₀_eq]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact distIntVec_nonneg _⟩
      ⟨q₀, ⟨hq₀1, hq₀2⟩, rfl⟩

/-- Antitonicity of `shellMinDist A γ l t` in the upper shell radius $t$. -/
theorem shellMinDist_anti_right {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) {l t₁ t₂ : ℕ} (hlt₁ : l ≤ t₁) (ht : t₁ ≤ t₂) :
    shellMinDist A γ l t₂ ≤ shellMinDist A γ l t₁ := by
  obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ hlt₁
  rw [← hq_eq]; exact shellMinDist_le A γ hq1 (hq2.trans ht)

/-- Monotonicity of `shellMinDist A γ l t` in the lower shell radius $l$. -/
theorem shellMinDist_mono_left {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) {l₁ l₂ t : ℕ} (hl : l₁ ≤ l₂) (hl₂t : l₂ ≤ t) :
    shellMinDist A γ l₁ t ≤ shellMinDist A γ l₂ t := by
  obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ hl₂t
  rw [← hq_eq]; exact shellMinDist_le A γ (hl.trans hq1) hq2

/-- Strict positivity of `shellMinDist A γ l t` when $1 \le l \le t$ and all nonzero residuals are
strictly positive. -/
theorem shellMinDist_pos_of_forall_pos {m n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    {γ : Fin m → ℝ} {l t : ℕ} (hl : 1 ≤ l) (hlt : l ≤ t)
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q)) :
    0 < shellMinDist A γ l t := by
  obtain ⟨q, hq1, _, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ hlt
  rw [← hq_eq]; exact hpos q (intVecSupNorm_pos_iff.mp (hl.trans hq1))

/-- The shell minimum series
$S_l(A, \bm{\gamma}) = \sum_{t=l}^\infty t^{n-1} \min_{l \le \|\bm{q}\| \le t}
\langle A\bm{q} - \bm{\gamma} \rangle^m \in [0, \infty]$. -/
noncomputable def shellMinSeries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ)
    (l : ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ, if l ≤ t then ENNReal.ofReal ((t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m) else 0

theorem shellMinSeries_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ) (l : ℕ) :
    shellMinSeries A γ l = ∑' t : ℕ,
      if l ≤ t then ENNReal.ofReal ((t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m) else 0 := by rfl

/-- Finiteness `shellMinSeries A γ l < ⊤` is equivalent to summability of the real series
$\sum_{t=l}^\infty t^{n-1} \min_{l \le \|\bm{q}\| \le t} \langle A\bm{q} - \bm{\gamma}\rangle^m$. -/
theorem shellMinSeries_lt_top_iff_summable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (l : ℕ) :
    shellMinSeries A γ l < ⊤ ↔ Summable (fun t : ℕ ↦
      if l ≤ t then (t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m else 0) := by
  let f : ℕ → ℝ := fun t ↦ if l ≤ t then (t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m else 0
  have hf_nn : ∀ t : ℕ, 0 ≤ f t := fun t ↦ by
    dsimp [f]; split_ifs
    · exact mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg A γ l t) m)
    · exact le_rfl
  let g : ℕ → ℝ≥0 := fun t ↦ (f t).toNNReal
  have hterm : ∀ t : ℕ,
      (if l ≤ t then ENNReal.ofReal ((t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m) else 0) =
        (g t : ℝ≥0∞) := fun t ↦ by dsimp [g, f]; split_ifs <;> simp [ENNReal.ofReal]
  have hfg : f = fun t ↦ (g t : ℝ) := funext fun t ↦ (Real.coe_toNNReal (f t) (hf_nn t)).symm
  rw [shellMinSeries_def, tsum_congr hterm, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  change Summable g ↔ Summable f; rw [hfg, NNReal.summable_coe]

/-- Divergence `shellMinSeries A γ l = ⊤` is equivalent to non-summability of the real series. -/
theorem shellMinSeries_eq_top_iff_not_summable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (l : ℕ) :
    shellMinSeries A γ l = ⊤ ↔ ¬ Summable (fun t : ℕ ↦
      if l ≤ t then (t : ℝ) ^ (n - 1) * (shellMinDist A γ l t) ^ m else 0) := by
  rw [← shellMinSeries_lt_top_iff_summable, not_lt, top_le_iff]

/-- Shifted summability characterization of `shellMinSeries A γ l < ⊤` indexed by $k \mapsto k + l$.
-/
theorem shellMinSeries_lt_top_iff_summable_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (l : ℕ) :
    shellMinSeries A γ l < ⊤ ↔
      Summable (fun k : ℕ ↦ ((k + l : ℕ) : ℝ) ^ (n - 1) * (shellMinDist A γ l (k + l)) ^ m) := by
  rw [shellMinSeries_lt_top_iff_summable, ← summable_nat_add_iff l]; simp

end Papers.arxiv_2504_02583
