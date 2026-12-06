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

public import Papers.arxiv_2504_02583.Defs

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Preliminaries: Shell-Series Characterization, Norm Bounds, and Olivier's Lemma

This module formalizes the preliminary Section 2 shell-series, bad-approximability norm lower
bound, and generalized Olivier / De La Vallée Poussin asymptotic lemmas under standard Lean axioms
for systems of $m$ real affine forms in $n$ integer variables from `arXiv:2504.02583v1`.

## Main declarations

- `Papers.arxiv_2504_02583.mem_omegaPairs_iff_forall_shellMinSeries_lt_top`: characterization
  of $\Omega(m, n)$ via finiteness of $S_l(A, \bm{\gamma})$ for all $l \ge 1$.
- `Papers.arxiv_2504_02583.shellMinSeries_lt_top_of_le`,
  `Papers.arxiv_2504_02583.shellMinSeries_lt_top_iff_of_pos`,
  `Papers.arxiv_2504_02583.shellMinSeries_lt_top_iff_one`,
  `Papers.arxiv_2504_02583.shellMinSeries_lt_top_or_eq_top`: downward monotonicity of
  shell-series finiteness and the all-or-nothing convergence dichotomy under positive nonzero
  residuals.
- `Papers.arxiv_2504_02583.mem_omegaPairs_iff_shellMinSeries_one_lt_top`,
  `Papers.arxiv_2504_02583.mem_omegaMat_iff_shellMinSeries_one_lt_top`,
  `Papers.arxiv_2504_02583.mem_omegaVec_iff_shellMinSeries_one_lt_top`: reduction of
  $\Omega(m, n)$ membership to $S_1(A, \bm{\gamma}) < \infty$ when nonzero residuals are positive.
- `Papers.arxiv_2504_02583.exists_pos_forall_lt_rpow_le_intVecSupNorm`,
  `Papers.arxiv_2504_02583.exists_pos_forall_rpow_le_sInf_intVecSupNorm`: homogeneous bad
  approximability lower bound on
  $\min\{\|\bm{q}\| : \bm{q} \neq \bm{0},\, \langle A\bm{q} \rangle < \varepsilon\}$.
- `Papers.arxiv_2504_02583.tendsto_pow_mul_eq_zero_of_summable`,
  `Papers.arxiv_2504_02583.tendsto_pow_mul_eq_zero_of_summable_pnat`,
  `Papers.arxiv_2504_02583.tendsto_pow_mul_pow_of_isConvergentApproxRate`,
  `Papers.arxiv_2504_02583.tendsto_pow_mul_shellMinDist_pow`: generalized Olivier /
  De La Vallée Poussin asymptotic $\lim_{t \to \infty} t^n a_t = 0$ for non-increasing nonnegative
  sequences with $\sum_{t=1}^\infty t^{n-1} a_t < \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 2, Lemma 2.1 (`main.tex` lines 370–398):
  `mem_omegaPairs_iff_forall_shellMinSeries_lt_top`.
- Section 2, Lemma 2.2 (`main.tex` lines 400–431):
  `shellMinSeries_lt_top_of_le`, `shellMinSeries_lt_top_iff_of_pos`,
  `shellMinSeries_lt_top_iff_one`, `shellMinSeries_lt_top_or_eq_top`.
- Section 2, Corollary 2.3 (`main.tex` lines 433–438):
  `mem_omegaPairs_iff_shellMinSeries_one_lt_top`, `mem_omegaMat_iff_shellMinSeries_one_lt_top`,
  `mem_omegaVec_iff_shellMinSeries_one_lt_top`.
- Section 2, Lemma 2.4 (`main.tex` lines 440–460):
  `exists_pos_forall_lt_rpow_le_intVecSupNorm`, `exists_pos_forall_rpow_le_sInf_intVecSupNorm`.
- Section 2, Lemma 2.5 (`main.tex` lines 462–471):
  `tendsto_pow_mul_eq_zero_of_summable`, `tendsto_pow_mul_eq_zero_of_summable_pnat`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Shell-Series Characterization of $\Omega(m, n)$ and Dichotomy -/

/-- **Shell-series characterization of $\Omega(m, n)$**: for $n \ge 1$ and
$(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^m$, $(A, \bm{\gamma}) \in \Omega(m, n)$
if and only if $S_l(A, \bm{\gamma}) < \infty$ for all $l \ge 1$. -/
theorem mem_omegaPairs_iff_forall_shellMinSeries_lt_top {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m) :
    (A, γ) ∈ omegaPairs m n ↔ ∀ l : ℕ, 1 ≤ l → shellMinSeries A γ l < ⊤ := by
  constructor
  · intro hmem l₀ hl₀; by_contra hdiv
    have hnot_sum : ¬ Summable (fun k : ℕ ↦
        ((k + l₀ : ℕ) : ℝ) ^ (n - 1) * (shellMinDist A γ l₀ (k + l₀)) ^ m) :=
      fun hs ↦ hdiv ((shellMinSeries_lt_top_iff_summable_add A γ l₀).mpr hs)
    let ψ₀ : ℕ → ℝ := fun t ↦ if l₀ ≤ t then shellMinDist A γ l₀ t else shellMinDist A γ l₀ l₀
    have hψ₀_rate : IsDivergentApproxRate m n ψ₀ := by
      refine ⟨fun _ _ ↦ ?_, fun _ _ _ hle ↦ ?_, fun hsum ↦ hnot_sum ?_⟩
      · dsimp [ψ₀]; split_ifs <;> exact shellMinDist_nonneg _ _ _ _
      · dsimp [ψ₀]; split_ifs with h2 h1 h1
        · exact shellMinDist_anti_right hn A γ h1 hle
        · exact shellMinDist_anti_right hn A γ le_rfl h2
        · omega
        · exact le_rfl
      · rw [← summable_nat_add_iff l₀] at hsum; refine hsum.congr fun k ↦ ?_
        have hk1 : 1 ≤ k + l₀ := by omega
        simp [ψ₀, hk1, Nat.le_add_left l₀ k]
    have hpair := mem_omegaPairs.mp hmem ψ₀ hψ₀_rate
    obtain ⟨q, hgt, hd⟩ := infinite_intVec_iff_forall_exists_gt.mp hpair.2.2 l₀
    have hψ_eq : ψ₀ (intVecSupNorm q) = shellMinDist A γ l₀ (intVecSupNorm q) := by
      simp [ψ₀, hgt.le]
    rw [hψ_eq] at hd; exact hd.not_ge (shellMinDist_le A γ hgt.le le_rfl)
  · intro hfin; rw [mem_omegaPairs]; intro ψ hψ
    refine ⟨hA, hγ, infinite_intVec_iff_forall_exists_gt.mpr fun N ↦ ?_⟩
    let l := N + 1
    have hl1 : 1 ≤ l := Nat.succ_pos N
    have hsum_shell := (shellMinSeries_lt_top_iff_summable_add A γ l).mp (hfin l hl1)
    have hnot_sum_ψ : ¬ Summable (fun k : ℕ ↦ ((k + l : ℕ) : ℝ) ^ (n - 1) * (ψ (k + l)) ^ m) := by
      intro hs; apply hψ.2.2; rw [← summable_nat_add_iff l]; refine hs.congr fun k ↦ ?_
      have hk1 : 1 ≤ k + l := by omega
      simp [hk1]
    have hex_lt : ∃ k : ℕ,
        ((k + l : ℕ) : ℝ) ^ (n - 1) * (shellMinDist A γ l (k + l)) ^ m <
          ((k + l : ℕ) : ℝ) ^ (n - 1) * (ψ (k + l)) ^ m := by
      by_contra hall; push Not at hall
      refine hnot_sum_ψ (Summable.of_nonneg_of_le (fun k ↦ ?_) hall hsum_shell)
      exact mul_nonneg (by positivity) (pow_nonneg (hψ.1 (k + l) (by omega)) m)
    obtain ⟨k, hk_lt⟩ := hex_lt
    let t := k + l
    have ht_ge_l : l ≤ t := Nat.le_add_left l k
    have ht1 : 1 ≤ t := hl1.trans ht_ge_l
    have ht_pos : (0 : ℝ) < (t : ℝ) ^ (n - 1) := by
      have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      positivity
    have hpow_lt : (shellMinDist A γ l t) ^ m < (ψ t) ^ m := lt_of_mul_lt_mul_left hk_lt ht_pos.le
    have hdist_lt : shellMinDist A γ l t < ψ t := by
      by_contra hge; exact hpow_lt.not_ge (pow_le_pow_left₀ (hψ.1 t ht1) (not_lt.mp hge) m)
    obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ ht_ge_l
    refine ⟨q, by omega, ?_⟩
    calc distIntVec (affineResidual A γ q)
        = shellMinDist A γ l t := hq_eq
      _ < ψ t := hdist_lt
      _ ≤ ψ (intVecSupNorm q) := hψ.2.1 (hl1.trans hq1) hq2

/-- Downward monotonicity of shell-series finiteness: if $n \ge 1$ and $l \le l_0$, then
$S_{l_0}(A, \bm{\gamma}) < \infty$ implies $S_l(A, \bm{\gamma}) < \infty$ (without requiring
positivity of nonzero residuals). -/
theorem shellMinSeries_lt_top_of_le {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} {l l₀ : ℕ} (hle : l ≤ l₀)
    (hfin : shellMinSeries A γ l₀ < ⊤) : shellMinSeries A γ l < ⊤ := by
  rw [shellMinSeries_lt_top_iff_summable, ← summable_nat_add_iff l₀] at hfin ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ ?_) (fun k ↦ ?_) hfin
  · split_ifs
    · exact mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg _ _ _ _) m)
    · exact le_rfl
  · have hk_l₀ : l₀ ≤ k + l₀ := Nat.le_add_left l₀ k
    have hk_l : l ≤ k + l₀ := hle.trans hk_l₀
    simp only [hk_l, hk_l₀, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (shellMinDist_nonneg _ _ _ _)
        (shellMinDist_mono_left hn A γ hle hk_l₀) m) (by positivity)

/-- **Shift invariance of shell-series finiteness**: if $n \ge 1$ and
$\langle A\bm{q} - \bm{\gamma} \rangle > 0$ for every
$\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$, then for all $l_1, l_2 \ge 1$,
$S_{l_1}(A, \bm{\gamma}) < \infty$ iff $S_{l_2}(A, \bm{\gamma}) < \infty$. -/
theorem shellMinSeries_lt_top_iff_of_pos {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q))
    {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    shellMinSeries A γ l₁ < ⊤ ↔ shellMinSeries A γ l₂ < ⊤ := by
  suffices ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → shellMinSeries A γ a < ⊤ → shellMinSeries A γ b < ⊤ from
    ⟨this hl₁ hl₂, this hl₂ hl₁⟩
  intro l₀ l hl₀ _ hfin
  rcases le_or_gt l l₀ with hle | hgt
  · exact shellMinSeries_lt_top_of_le hn hle hfin
  · have hδ_pos : 0 < shellMinDist A γ l₀ (l - 1) :=
      shellMinDist_pos_of_forall_pos hn hl₀ (by omega) hpos
    have hsum₀ := (shellMinSeries_lt_top_iff_summable_add A γ l₀).mp hfin
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsum₀.tendsto_atTop_zero)
      ((shellMinDist A γ l₀ (l - 1)) ^ m) (pow_pos hδ_pos m)
    let L := max (K + l₀) l
    rw [shellMinSeries_lt_top_iff_summable, ← summable_nat_add_iff L] at hfin ⊢
    refine hfin.congr fun j ↦ ?_
    let t := j + L
    have ht_ge_L : L ≤ t := Nat.le_add_left L j
    have ht_ge_l : l ≤ t := (le_max_right _ _).trans ht_ge_L
    have ht_ge_l₀ : l₀ ≤ t := hgt.le.trans ht_ge_l
    simp only [t, ht_ge_l₀, ht_ge_l, ↓reduceIte]; congr 2
    apply le_antisymm (shellMinDist_mono_left hn A γ hgt.le ht_ge_l)
    have ht_sub : K ≤ t - l₀ := by have : K + l₀ ≤ t := (le_max_left _ _).trans ht_ge_L; omega
    have hlt_K := hK (t - l₀) ht_sub
    rw [Nat.sub_add_cancel ht_ge_l₀, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg _ _ _ _) m))]
      at hlt_K
    have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ (n - 1) :=
      one_le_pow₀ (by exact_mod_cast (hl₀.trans ht_ge_l₀))
    have hpow_lt : (shellMinDist A γ l₀ t) ^ m < (shellMinDist A γ l₀ (l - 1)) ^ m :=
      (le_mul_of_one_le_left (pow_nonneg (shellMinDist_nonneg _ _ _ _) m) ht1).trans_lt hlt_K
    have hdist_lt : shellMinDist A γ l₀ t < shellMinDist A γ l₀ (l - 1) := by
      by_contra hge; exact hpow_lt.not_ge (pow_le_pow_left₀ hδ_pos.le (not_lt.mp hge) m)
    obtain ⟨q, hq1, hq2, hq_eq⟩ := exists_mem_shell_eq_shellMinDist hn A γ ht_ge_l₀
    have hq_ge_l : l ≤ intVecSupNorm q := by
      by_contra hlt_l
      have hge_δ := shellMinDist_le A γ hq1 (by omega : intVecSupNorm q ≤ l - 1)
      rw [hq_eq] at hge_δ; exact hdist_lt.not_ge hge_δ
    rw [← hq_eq]; exact shellMinDist_le A γ hq_ge_l hq2

/-- Reduction of $S_l(A, \bm{\gamma}) < \infty$ ($l \ge 1$) to $S_1(A, \bm{\gamma}) < \infty$ when
all nonzero residuals are positive. -/
theorem shellMinSeries_lt_top_iff_one {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q))
    {l : ℕ} (hl : 1 ≤ l) :
    shellMinSeries A γ l < ⊤ ↔ shellMinSeries A γ 1 < ⊤ :=
  shellMinSeries_lt_top_iff_of_pos hn hpos hl le_rfl

/-- **All-or-nothing dichotomy for $S_l(A, \bm{\gamma})$**: if $n \ge 1$ and
$\langle A\bm{q} - \bm{\gamma} \rangle > 0$ for all $\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$,
then $S_l(A, \bm{\gamma})$ either converges for every $l \ge 1$ or diverges for every $l \ge 1$. -/
theorem shellMinSeries_lt_top_or_eq_top {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q)) :
    (∀ l : ℕ, 1 ≤ l → shellMinSeries A γ l < ⊤) ∨
      (∀ l : ℕ, 1 ≤ l → shellMinSeries A γ l = ⊤) := by
  by_cases h1 : shellMinSeries A γ 1 < ⊤
  · exact Or.inl fun l hl ↦ (shellMinSeries_lt_top_iff_one hn hpos hl).mpr h1
  · refine Or.inr fun l hl ↦ ?_; rw [← top_le_iff, ← not_lt]
    exact fun hlt ↦ h1 ((shellMinSeries_lt_top_iff_one hn hpos hl).mp hlt)

/-- **Single-series characterization of $\Omega(m, n)$**: for $n \ge 1$ and
$(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^m$ satisfying
$\langle A\bm{q} - \bm{\gamma} \rangle > 0$ for all $\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$,
$(A, \bm{\gamma}) \in \Omega(m, n)$ if and only if $S_1(A, \bm{\gamma}) < \infty$. -/
theorem mem_omegaPairs_iff_shellMinSeries_one_lt_top {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q)) :
    (A, γ) ∈ omegaPairs m n ↔ shellMinSeries A γ 1 < ⊤ := by
  rw [mem_omegaPairs_iff_forall_shellMinSeries_lt_top hn hA hγ]
  exact ⟨fun h ↦ h 1 le_rfl,
    fun h1 l hl ↦ (shellMinSeries_lt_top_iff_one hn hpos hl).mpr h1⟩

/-- Matrix-fiber version of `mem_omegaPairs_iff_shellMinSeries_one_lt_top`. -/
theorem mem_omegaMat_iff_shellMinSeries_one_lt_top {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q)) :
    A ∈ omegaMat m n γ ↔ shellMinSeries A γ 1 < ⊤ :=
  mem_omegaPairs_iff_shellMinSeries_one_lt_top hn hA hγ hpos

/-- Shift-fiber version of `mem_omegaPairs_iff_shellMinSeries_one_lt_top`. -/
theorem mem_omegaVec_iff_shellMinSeries_one_lt_top {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m)
    (hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q)) :
    γ ∈ omegaVec m n A ↔ shellMinSeries A γ 1 < ⊤ :=
  mem_omegaPairs_iff_shellMinSeries_one_lt_top hn hA hγ hpos

/-! ### Homogeneous Bad Approximability Norm Lower Bound and Olivier's Asymptotic Lemma -/

/-- By Dirichlet's theorem on linear forms, for any $m, n \ge 1$, real matrix $A$, and
$\varepsilon > 0$, there exists a nonzero integer vector $\bm{q} \neq \bm{0}$ with
$\langle A\bm{q} \rangle < \varepsilon$. -/
theorem nonempty_ne_zero_distIntVec_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    {q : Fin n → ℤ | q ≠ 0 ∧ distIntVec (affineResidual A 0 q) < ε}.Nonempty := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htend : Tendsto (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ)) ^ (-(n : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by positivity)).comp
      ((tendsto_add_atTop_iff_nat 2).mpr tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hQ_gt1 : (1 : ℝ) < ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < K + 2)
  obtain ⟨q, p, hq0, _, hp⟩ := Matrix.dirichlet_linearForms A hQ_gt1
  refine ⟨q, hq0, (?_ : _ ≤ (((K + 2 : ℕ) : ℝ)) ^ (-(n : ℝ) / (m : ℝ))).trans_lt (hK K le_rfl)⟩
  rw [distIntVec_le_iff (by positivity)]; intro i
  calc Real.distInt (affineResidual A 0 q i)
      ≤ |affineResidual A 0 q i - (p i : ℝ)| := Real.distInt_le_abs_sub_int _ (p i)
    _ ≤ (((K + 2 : ℕ) : ℝ)) ^ (-(Fintype.card (Fin n) : ℝ) / Fintype.card (Fin m)) := by
        simpa [affineResidual_apply] using hp i
    _ = (((K + 2 : ℕ) : ℝ)) ^ (-(n : ℝ) / (m : ℝ)) := by simp

/-- **Homogeneous bad approximability norm lower bound**: for $m, n \ge 1$ and
$A \in \mathbf{Bad}^{\bm{0}}(m, n)$, there exists $c > 0$ such that for every $\varepsilon > 0$
and every nonzero $\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$ satisfying
$\langle A\bm{q} \rangle < \varepsilon$, one has $(c / \varepsilon^m)^{1/n} \le \|\bm{q}\|$. -/
theorem exists_pos_forall_lt_rpow_le_intVecSupNorm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ badlyApproxMat m n 0) :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ q : Fin n → ℤ, q ≠ 0 →
      distIntVec (affineResidual A 0 q) < ε →
      (c / ε ^ m) ^ (1 / (n : ℝ)) ≤ (intVecSupNorm q : ℝ) := by
  obtain ⟨_, c, hc_pos, hc⟩ := (mem_badlyApproxMat_zero_iff hm hn).mp hA
  refine ⟨c, hc_pos, fun ε hε q hq0 hd ↦ ?_⟩
  have hpow_le : distIntVec (affineResidual A 0 q) ^ m ≤ ε ^ m :=
    pow_le_pow_left₀ (distIntVec_nonneg _) hd.le m
  have hdiv_le : c / ε ^ m ≤ (intVecSupNorm q : ℝ) ^ n :=
    (div_le_iff₀ (pow_pos hε m)).mpr
      ((hc q hq0).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
  calc (c / ε ^ m) ^ (1 / (n : ℝ))
      ≤ ((intVecSupNorm q : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    _ = (intVecSupNorm q : ℝ) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]

/-- Attained-minimum (`sInf`) formulation of `exists_pos_forall_lt_rpow_le_intVecSupNorm`: for
$m, n \ge 1$ and $A \in \mathbf{Bad}^{\bm{0}}(m, n)$, there exists $c > 0$ such that for every
$\varepsilon > 0$, $(c / \varepsilon^m)^{1/n} \le \min\{\|\bm{q}\| : \bm{q} \neq \bm{0},\,
\langle A\bm{q} \rangle < \varepsilon\}$. -/
theorem exists_pos_forall_rpow_le_sInf_intVecSupNorm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ badlyApproxMat m n 0) :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), (c / ε ^ m) ^ (1 / (n : ℝ)) ≤
      ((sInf (intVecSupNorm '' {q : Fin n → ℤ | q ≠ 0 ∧
        distIntVec (affineResidual A 0 q) < ε}) : ℕ) : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_forall_lt_rpow_le_intVecSupNorm hm hn hA
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  obtain ⟨q, ⟨hq0, hd⟩, hq_eq⟩ :=
    Nat.sInf_mem ((nonempty_ne_zero_distIntVec_lt hm hn A hε).image intVecSupNorm)
  rw [← hq_eq]; exact hc ε hε q hq0 hd

/-- **Generalized Olivier / De La Vallée Poussin asymptotic lemma**: for every $n \ge 1$ and every
sequence $a : \mathbb{N} \to \mathbb{R}$ that is nonnegative and non-increasing on $t \ge 1$ with
$\sum_{t=1}^\infty t^{n-1} a_t < \infty$, one has $\lim_{t \to \infty} t^n a_t = 0$. -/
theorem tendsto_pow_mul_eq_zero_of_summable {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ}
    (ha_nn : ∀ t, 1 ≤ t → 0 ≤ a t) (ha_anti : ∀ ⦃t₁ t₂⦄, 1 ≤ t₁ → t₁ ≤ t₂ → a t₂ ≤ a t₁)
    (hsum : Summable (fun t : ℕ ↦ if 1 ≤ t then (t : ℝ) ^ (n - 1) * a t else 0)) :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) ^ n * a t) Filter.atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun k ↦ if 1 ≤ k then (k : ℝ) ^ (n - 1) * a k else 0
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, f k
  have hS : Tendsto S atTop (𝓝 (∑' k : ℕ, f k)) := hsum.hasSum.tendsto_sum_nat
  have hhalf_atTop : Tendsto (fun t : ℕ ↦ t / 2 + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨2 * M, fun _ ht ↦ by omega⟩
  have hsucc_atTop : Tendsto (fun t : ℕ ↦ t + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨M, fun _ ht ↦ by omega⟩
  have hdiff : Tendsto (fun t : ℕ ↦ S (t + 1) - S (t / 2 + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using (hS.comp hsucc_atTop).sub (hS.comp hhalf_atTop)
  have hupper_tend :
      Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ n * (S (t + 1) - S (t / 2 + 1))) atTop (𝓝 0) := by
    simpa using hdiff.const_mul ((2 : ℝ) ^ n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact mul_nonneg (by positivity) (ha_nn t ht)
  · filter_upwards [Filter.eventually_ge_atTop 2] with t ht
    have hsub : Finset.range (t / 2 + 1) ⊆ Finset.range (t + 1) := Finset.range_mono (by omega)
    have hsdiff_range : Finset.range (t + 1) \ Finset.range (t / 2 + 1) =
        Finset.Ico (t / 2 + 1) (t + 1) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
    have hsdiff_eq : S (t + 1) - S (t / 2 + 1) = ∑ k ∈ Finset.Ico (t / 2 + 1) (t + 1), f k := by
      dsimp [S]; rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff_range]
    have hterm_ge : ∀ k ∈ Finset.Ico (t / 2 + 1) (t + 1),
        ((t : ℝ) / 2) ^ (n - 1) * a t ≤ f k := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; have hk1 : 1 ≤ k := by omega
      have hk_half : (t : ℝ) / 2 ≤ (k : ℝ) := by
        have hR : (t : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show t ≤ 2 * k by omega)
        linarith
      simp only [f, hk1, ↓reduceIte]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hk_half (n - 1))
        (ha_anti hk1 (by omega)) (ha_nn t (by omega)) (by positivity)
    have hcard_ge : (t : ℝ) / 2 ≤ ((Finset.Ico (t / 2 + 1) (t + 1)).card : ℝ) := by
      rw [Nat.card_Ico]
      have hR : (t : ℝ) ≤ 2 * (((t + 1 - (t / 2 + 1) : ℕ) : ℝ)) := by
        exact_mod_cast (show t ≤ 2 * (t + 1 - (t / 2 + 1)) by omega)
      linarith
    have hpow_split : ((t : ℝ) / 2) * ((t : ℝ) / 2) ^ (n - 1) = ((t : ℝ) / 2) ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ']
    have hsum_ge : ((t : ℝ) / 2) ^ n * a t ≤ S (t + 1) - S (t / 2 + 1) := by
      rw [hsdiff_eq]
      calc ((t : ℝ) / 2) ^ n * a t
          = ((t : ℝ) / 2) * (((t : ℝ) / 2) ^ (n - 1) * a t) := by rw [← mul_assoc, hpow_split]
        _ ≤ ((Finset.Ico (t / 2 + 1) (t + 1)).card : ℝ) * (((t : ℝ) / 2) ^ (n - 1) * a t) :=
            mul_le_mul_of_nonneg_right hcard_ge (mul_nonneg (by positivity) (ha_nn t (by omega)))
        _ = ∑ _k ∈ Finset.Ico (t / 2 + 1) (t + 1), ((t : ℝ) / 2) ^ (n - 1) * a t := by simp
        _ ≤ ∑ k ∈ Finset.Ico (t / 2 + 1) (t + 1), f k := Finset.sum_le_sum hterm_ge
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    rwa [div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at hmul

/-- Positive-integer (`ℕ+`) version of `tendsto_pow_mul_eq_zero_of_summable`. -/
theorem tendsto_pow_mul_eq_zero_of_summable_pnat {n : ℕ} (hn : 1 ≤ n) {a : ℕ+ → ℝ}
    (ha_nn : ∀ t : ℕ+, 0 ≤ a t) (ha_anti : Antitone a)
    (hsum : Summable (fun t : ℕ+ ↦ ((t : ℕ) : ℝ) ^ (n - 1) * a t)) :
    Filter.Tendsto (fun t : ℕ+ ↦ ((t : ℕ) : ℝ) ^ n * a t) Filter.atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k ↦ if hk : 0 < k then a (k.toPNat hk) else a 1
  have hb_tend : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ n * b t) atTop (𝓝 0) := by
    refine tendsto_pow_mul_eq_zero_of_summable hn (fun t ht ↦ ?_) (fun t₁ t₂ ht₁ hle ↦ ?_) ?_
    · have hk : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one ht
      dsimp [b]; rw [dite_eq_left hk]; exact ha_nn (t.toPNat hk)
    · have hk₁ : 0 < t₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one ht₁
      have hk₂ : 0 < t₂ := hk₁.trans_le hle
      dsimp [b]; rw [dite_eq_left hk₁, dite_eq_left hk₂]; exact ha_anti (Subtype.mk_le_mk.mpr hle)
    · rw [← summable_nat_add_iff 1]
      refine (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum).congr fun k ↦ ?_
      change ((k.succPNat : ℕ) : ℝ) ^ (n - 1) * a k.succPNat =
        if 1 ≤ k + 1 then ((k + 1 : ℕ) : ℝ) ^ (n - 1) * b (k + 1) else 0
      rw [ite_eq_left (by omega : 1 ≤ k + 1)]; dsimp [b]; rfl
  have hcoe_atTop : Tendsto (fun t : ℕ+ ↦ (t : ℕ)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨(max M 1).toPNat (by omega),
      fun _ ht ↦ (le_max_left M 1).trans (Subtype.mk_le_mk.mp ht)⟩
  refine (hb_tend.comp hcoe_atTop).congr fun t ↦ ?_
  dsimp [Function.comp, b]; rw [dite_eq_left t.pos]; rfl

/-- Specialization of `tendsto_pow_mul_eq_zero_of_summable` to any convergent approximation rate
$\psi \in \mathcal{C}_{m,n}$: $\lim_{t \to \infty} t^n \psi(t)^m = 0$. -/
theorem tendsto_pow_mul_pow_of_isConvergentApproxRate {m n : ℕ} (hn : 1 ≤ n) {ψ : ℕ → ℝ}
    (hψ : IsConvergentApproxRate m n ψ) :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) ^ n * (ψ t) ^ m) Filter.atTop (𝓝 0) :=
  tendsto_pow_mul_eq_zero_of_summable hn (fun t ht ↦ pow_nonneg (hψ.1 t ht) m)
    (fun _ t₂ ht₁ hle ↦ pow_le_pow_left₀ (hψ.1 t₂ (ht₁.trans hle)) (hψ.2.1 ht₁ hle) m) hψ.2.2

/-- Specialization of `tendsto_pow_mul_eq_zero_of_summable` to $S_1(A, \bm{\gamma}) < \infty$:
$\lim_{t \to \infty} t^n \min_{1 \le \|\bm{q}\| \le t} \langle A\bm{q} - \bm{\gamma}\rangle^m = 0$.
-/
theorem tendsto_pow_mul_shellMinDist_pow {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} (hfin : shellMinSeries A γ 1 < ⊤) :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) ^ n * (shellMinDist A γ 1 t) ^ m) Filter.atTop (𝓝 0) :=
  tendsto_pow_mul_eq_zero_of_summable hn (fun t _ ↦ pow_nonneg (shellMinDist_nonneg A γ 1 t) m)
    (fun _ _ ht₁ hle ↦ pow_le_pow_left₀ (shellMinDist_nonneg _ _ _ _)
      (shellMinDist_anti_right hn A γ ht₁ hle) m)
    ((shellMinSeries_lt_top_iff_summable A γ 1).mp hfin)

end Papers.arxiv_2504_02583
