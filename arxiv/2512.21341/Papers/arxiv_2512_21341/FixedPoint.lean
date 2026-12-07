module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhamid Moussaoui, "Novel Perturbed
   b-Metric and Perturbed Extended b-Metric Spaces with Banach-Type Fixed Point Theorem",
   arXiv:2512.21341v1, https://arxiv.org/abs/2512.21341v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.InducedTopology
public import Papers.arxiv_2512_21341.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic

/-!
# Banach-Type Fixed Point Theorem in Perturbed Extended $b$-Metric Spaces

This module formalizes the main fixed-point theorem of Abdelhamid Moussaoui, *Novel Perturbed
b-Metric and Perturbed Extended b-Metric Spaces with Banach-Type Fixed Point Theorem*
(`arXiv:2512.21341v1`), its specialization to extended $b$-metric spaces, a joint non-vacuity
witness on a non-constant-control perturbed extended $b$-metric space, and a concrete
counterexample demonstrating the necessity of the perturbed continuity hypothesis:

1. **Banach-type fixed point theorem**: `perturbed_extended_bMetric_banach_fixedPoint`
   establishes existence and uniqueness of a fixed point $\vartheta \in X$ and perturbed
   convergence of every Picard orbit $(T^n v)$ to $\vartheta$ in a complete perturbed extended
   $b$-metric space $(X, \mathcal{D}_\zeta, \hbar)$ under the contractive condition
   $\mathcal{D}_\zeta(T v, T \omega) \le c \, \mathcal{D}_\zeta(v, \omega)$ ($0 \le c < 1$),
   perturbed continuity of $T$, and the asymptotic control bound
   $\lim_{n, m \to \infty} c \, \zeta(T^n v_0, T^m v_0) < 1$.
2. **Specialization to extended $b$-metric spaces**: `extended_bMetric_banach_fixedPoint` recovers
   the Kamran–Samreen–Ul Ain fixed-point theorem by taking $\hbar \equiv 0$.
3. **Non-vacuity and sharpness**: `nonempty_perturbed_extended_bMetric_contraction_example`
   exhibits a nontrivial complete perturbed extended $b$-metric space with unbounded control
   function and non-vanishing perturbation satisfying all hypotheses jointly;
   `exists_counterexample_without_perturbedContinuous` exhibits a fixed-point-free map on a
   compact Euclidean subspace satisfying every hypothesis except perturbed continuity.

## Main declarations

- `Papers.arxiv_2512_21341.perturbed_extended_bMetric_banach_fixedPoint`
- `Papers.arxiv_2512_21341.extended_bMetric_banach_fixedPoint`
- `Papers.arxiv_2512_21341.nonempty_perturbed_extended_bMetric_contraction_example`
- `Papers.arxiv_2512_21341.exists_counterexample_without_perturbedContinuous`

## Source correspondence

- `sn-article.tex`:
  - Section 2 (`sn-article.tex:625-839`):
    - Theorem 2 (`sn-article.tex:625-641`, proof `643-813`):
      `perturbed_extended_bMetric_banach_fixedPoint`.
    - Corollary 1 (`sn-article.tex:815-831`, proof `832-839`):
      `extended_bMetric_banach_fixedPoint`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2512_21341

section Helpers

variable {X : Type*}

/-- Along a Picard orbit $v_n = T^n v_0$, the contractive condition
$\mathcal{D}_\zeta(T v, T \omega) \le c \, \mathcal{D}_\zeta(v, \omega)$ yields
$\mathcal{D}_\zeta(T^n v_0, T^{n+1} v_0) \le c^n \mathcal{D}_\zeta(v_0, T v_0)$. -/
private lemma iterate_dist_le {D : X → X → ℝ} {T : X → X} {c : ℝ}
    (hc₀ : 0 ≤ c) (hcontr : ∀ v ω, D (T v) (T ω) ≤ c * D v ω) (v₀ : X) (n : ℕ) :
    D (T^[n] v₀) (T^[n + 1] v₀) ≤ c ^ n * D v₀ (T v₀) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    calc
      D (T^[n + 1] v₀) (T^[n + 2] v₀)
          = D (T (T^[n] v₀)) (T (T^[n + 1] v₀)) := by
            simp only [Function.iterate_succ_apply']
      _ ≤ c * D (T^[n] v₀) (T^[n + 1] v₀) := hcontr _ _
      _ ≤ c * (c ^ n * D v₀ (T v₀)) := mul_le_mul_of_nonneg_left ih hc₀
      _ = c ^ (n + 1) * D v₀ (T v₀) := by ring

/-- Exact-distance step bound along a Picard orbit:
$d_\zeta(T^n v_0, T^{n+1} v_0) \le c^n \mathcal{D}_\zeta(v_0, T v_0)$. -/
private lemma iterate_exactDist_le {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h) {T : X → X} {c : ℝ}
    (hc₀ : 0 ≤ c) (hcontr : ∀ v ω, D (T v) (T ω) ≤ c * D v ω) (v₀ : X) (n : ℕ) :
    exactDist D h (T^[n] v₀) (T^[n + 1] v₀) ≤ c ^ n * D v₀ (T v₀) :=
  (hD.exactDist_le _ _).trans (iterate_dist_le hc₀ hcontr v₀ n)

/-- Iterated extended $b$-metric triangle inequality along a chain $v_n, v_{n+1}, \dots, v_{n+k}$:
$$d_\zeta(v_n, v_{n+k}) \le \sum_{j=n}^{n+k-1}
  \left(\prod_{i=n}^j \zeta(v_i, v_{n+k})\right) d_\zeta(v_j, v_{j+1}).$$ -/
private lemma extended_triangle_chain {ζ d : X → X → ℝ} (hd : IsExtendedBMetric ζ d)
    (v : ℕ → X) (n k : ℕ) :
    d (v n) (v (n + k)) ≤
      ∑ j ∈ Finset.Ico n (n + k),
        (∏ i ∈ Finset.Icc n j, ζ (v i) (v (n + k))) * d (v j) (v (j + 1)) := by
  induction k generalizing n with
  | zero =>
    simp [hd.self]
  | succ k ih =>
    have h1 : d (v n) (v (n + (k + 1))) ≤
        ζ (v n) (v (n + (k + 1))) * (d (v n) (v (n + 1)) + d (v (n + 1)) (v (n + (k + 1)))) :=
      hd.triangle (v n) (v (n + 1)) (v (n + (k + 1)))
    have h2 : d (v (n + 1)) (v (n + (k + 1))) ≤
        ∑ j ∈ Finset.Ico (n + 1) (n + (k + 1)),
          (∏ i ∈ Finset.Icc (n + 1) j, ζ (v i) (v (n + (k + 1)))) * d (v j) (v (j + 1)) := by
      have hshift : n + 1 + k = n + (k + 1) := by omega
      simpa [hshift] using ih (n + 1)
    have hζpos : 0 ≤ ζ (v n) (v (n + (k + 1))) := (hd.zeta_pos _ _).le
    have hmul : ζ (v n) (v (n + (k + 1))) * d (v (n + 1)) (v (n + (k + 1))) ≤
        ∑ j ∈ Finset.Ico (n + 1) (n + (k + 1)),
          (∏ i ∈ Finset.Icc n j, ζ (v i) (v (n + (k + 1)))) * d (v j) (v (j + 1)) := by
      calc
        ζ (v n) (v (n + (k + 1))) * d (v (n + 1)) (v (n + (k + 1)))
            ≤ ζ (v n) (v (n + (k + 1))) *
                ∑ j ∈ Finset.Ico (n + 1) (n + (k + 1)),
                  (∏ i ∈ Finset.Icc (n + 1) j, ζ (v i) (v (n + (k + 1)))) *
                    d (v j) (v (j + 1)) := mul_le_mul_of_nonneg_left h2 hζpos
        _ = ∑ j ∈ Finset.Ico (n + 1) (n + (k + 1)),
              ζ (v n) (v (n + (k + 1))) *
                ((∏ i ∈ Finset.Icc (n + 1) j, ζ (v i) (v (n + (k + 1)))) *
                  d (v j) (v (j + 1))) := Finset.mul_sum _ _ _
        _ = ∑ j ∈ Finset.Ico (n + 1) (n + (k + 1)),
              (∏ i ∈ Finset.Icc n j, ζ (v i) (v (n + (k + 1)))) * d (v j) (v (j + 1)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hnj : n + 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hnotmem : n ∉ Finset.Icc (n + 1) j := by
              simp only [Finset.mem_Icc]
              omega
            have hins : insert n (Finset.Icc (n + 1) j) = Finset.Icc n j := by
              ext i
              simp only [Finset.mem_insert, Finset.mem_Icc]
              omega
            rw [← mul_assoc, ← hins, Finset.prod_insert hnotmem]
    have hsplit : Finset.Ico n (n + (k + 1)) =
        insert n (Finset.Ico (n + 1) (n + (k + 1))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem_ico : n ∉ Finset.Ico (n + 1) (n + (k + 1)) := by
      simp only [Finset.mem_Ico]
      omega
    calc
      d (v n) (v (n + (k + 1)))
          ≤ ζ (v n) (v (n + (k + 1))) * d (v n) (v (n + 1)) +
              ζ (v n) (v (n + (k + 1))) * d (v (n + 1)) (v (n + (k + 1))) := by
            linarith
      _ ≤ (∏ i ∈ Finset.Icc n n, ζ (v i) (v (n + (k + 1)))) * d (v n) (v (n + 1)) +
            ∑ j ∈ Finset.Ico (n + 1) (n + (k + 1)),
              (∏ i ∈ Finset.Icc n j, ζ (v i) (v (n + (k + 1)))) * d (v j) (v (j + 1)) := by
            simp only [Finset.Icc_self, Finset.prod_singleton]
            linarith
      _ = ∑ j ∈ Finset.Ico n (n + (k + 1)),
            (∏ i ∈ Finset.Icc n j, ζ (v i) (v (n + (k + 1)))) * d (v j) (v (j + 1)) := by
            rw [hsplit, Finset.sum_insert hnotmem_ico]

/-- Product-power bound along a tail where $c \, \zeta(v_i, v_m) \le r$: for $1 \le n \le j < m$,
$c^j \prod_{i=n}^j \zeta(v_i, v_m) \le r^j$. -/
private lemma pow_mul_prod_zeta_le {ζ : X → X → ℝ} (v : ℕ → X) {c r : ℝ}
    (hc₀ : 0 ≤ c) (hr₀ : 0 ≤ r) {N₀ : ℕ}
    (hbound : ∀ i ≥ N₀, ∀ m ≥ N₀, c * ζ (v i) (v m) ≤ r)
    {n j m : ℕ} (hN₀ : N₀ ≤ n) (hn₁ : 1 ≤ n) (hnj : n ≤ j) (hjm : j < m)
    (hzeta : ∀ a b, 1 ≤ ζ a b) :
    c ^ j * (∏ i ∈ Finset.Icc n j, ζ (v i) (v m)) ≤ r ^ j := by
  have hmN₀ : N₀ ≤ m := hN₀.trans (hnj.trans hjm.le)
  have hcr : c ≤ r := by
    calc
      c = c * 1 := (mul_one c).symm
      _ ≤ c * ζ (v n) (v m) := mul_le_mul_of_nonneg_left (hzeta _ _) hc₀
      _ ≤ r := hbound n hN₀ m hmN₀
  have hcard : (Finset.Icc n j).card = j + 1 - n := Nat.card_Icc n j
  have hpow : c ^ j = c ^ (n - 1) * c ^ (Finset.Icc n j).card := by
    rw [hcard, ← pow_add]
    congr 1
    omega
  have hprod : c ^ (Finset.Icc n j).card * (∏ i ∈ Finset.Icc n j, ζ (v i) (v m)) ≤
      r ^ (Finset.Icc n j).card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    have hle : ∏ i ∈ Finset.Icc n j, c * ζ (v i) (v m) ≤
        ∏ _i ∈ Finset.Icc n j, r := by
      have hterm : ∀ i ∈ Finset.Icc n j, c * ζ (v i) (v m) ≤ r := fun i hi ↦
        hbound i (hN₀.trans (Finset.mem_Icc.mp hi).1) m hmN₀
      have hnonneg : ∀ i ∈ Finset.Icc n j, 0 ≤ c * ζ (v i) (v m) := fun i _ ↦
        mul_nonneg hc₀ (zero_le_one.trans (hzeta _ _))
      revert hterm hnonneg
      refine Finset.induction_on (Finset.Icc n j) ?_ ?_
      · intro _ _; simp
      · intro a s ha ih hterm hnonneg
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hterm i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hnonneg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hnonneg i (Finset.mem_insert_of_mem hi)) hr₀
    simpa [Finset.prod_const] using hle
  calc
    c ^ j * (∏ i ∈ Finset.Icc n j, ζ (v i) (v m))
        = c ^ (n - 1) * (c ^ (Finset.Icc n j).card * (∏ i ∈ Finset.Icc n j, ζ (v i) (v m))) := by
          rw [hpow, mul_assoc]
    _ ≤ r ^ (n - 1) * r ^ (Finset.Icc n j).card := by
          refine mul_le_mul (pow_le_pow_left₀ hc₀ hcr _) hprod ?_ (pow_nonneg hr₀ _)
          exact mul_nonneg (pow_nonneg hc₀ _)
            (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (hzeta _ _))
    _ = r ^ j := by
          rw [hcard, ← pow_add]
          congr 1
          omega

/-- Geometric partial-sum bound $\sum_{j \in [n, m)} r^j \le r^n / (1 - r)$ for $0 \le r < 1$. -/
private lemma sum_Ico_pow_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {n m : ℕ} (hnm : n ≤ m) :
    ∑ j ∈ Finset.Ico n m, r ^ j ≤ r ^ n / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hgeom : (∑ j ∈ Finset.Ico n m, r ^ j) * (1 - r) = r ^ n - r ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ico n (n + (k + 1)) = insert (n + k) (Finset.Ico n (n + k)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : n + k ∉ Finset.Ico n (n + k) := by
        simp only [Finset.mem_Ico]
        omega
      rw [hsplit, Finset.sum_insert hnot, add_mul, ih (by omega)]
      ring
  rw [le_div_iff₀ h1r, hgeom]
  linarith [pow_nonneg hr₀ m]

/-- Every Picard orbit $(T^n v_0)$ is a perturbed Cauchy sequence under the contractive and
asymptotic control hypotheses. -/
private lemma iterate_isPerturbedCauchySeq {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h) {T : X → X} {c : ℝ}
    (hc₀ : 0 ≤ c) (hcontr : ∀ v ω, D (T v) (T ω) ≤ c * D v ω)
    (hζ : ∀ v₀ : X, ∃ L : ℝ,
      Tendsto (fun p : ℕ × ℕ ↦ ζ (T^[p.1] v₀) (T^[p.2] v₀)) (atTop ×ˢ atTop) (nhds L) ∧
        c * L < 1)
    (v₀ : X) : IsPerturbedCauchySeq D h (fun n ↦ T^[n] v₀) := by
  rw [isPerturbedCauchySeq_iff, BMetric.isCauchySeq_iff]
  intro ε hε
  obtain ⟨L, hLtend, hcL⟩ := hζ v₀
  set r : ℝ := (1 + c * L) / 2
  have hLge : 1 ≤ L := by
    refine ge_of_tendsto' hLtend fun p ↦ hD.isExtendedBMetric.one_le_zeta _ _
  have hcL_nonneg : 0 ≤ c * L := mul_nonneg hc₀ (zero_le_one.trans hLge)
  have hr₀ : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hctend : Tendsto (fun p : ℕ × ℕ ↦ c * ζ (T^[p.1] v₀) (T^[p.2] v₀))
      (atTop ×ˢ atTop) (nhds (c * L)) :=
    tendsto_const_nhds.mul hLtend
  have hcLr : c * L < r := by dsimp [r]; linarith
  have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, c * ζ (T^[p.1] v₀) (T^[p.2] v₀) < r :=
    hctend.eventually (Iio_mem_nhds hcLr)
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  rw [Filter.eventually_atTop] at hP hQ
  obtain ⟨N₁, hN₁⟩ := hP
  obtain ⟨N₂, hN₂⟩ := hQ
  let N₀ := max N₁ N₂
  have hbound : ∀ i ≥ N₀, ∀ m ≥ N₀, c * ζ (T^[i] v₀) (T^[m] v₀) ≤ r := by
    intro i hi m hm
    exact (hPQ (hN₁ i ((le_max_left _ _).trans hi)) (hN₂ m ((le_max_right _ _).trans hm))).le
  set K : ℝ := D v₀ (T v₀) + 1
  have hKpos : 0 < K := by
    dsimp [K]
    linarith [hD.nonneg v₀ (T v₀)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have htend_pow : Tendsto (fun n : ℕ ↦ K * (r ^ n / (1 - r))) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ r ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁
    simpa using (tendsto_const_nhds.mul (h0.div_const (1 - r)))
  rw [Metric.tendsto_atTop] at htend_pow
  obtain ⟨N₃, hN₃⟩ := htend_pow ε hε
  let N := max (max N₀ 1) N₃
  have htail : ∀ a b : ℕ, N ≤ a → a < b →
      exactDist D h (T^[a] v₀) (T^[b] v₀) < ε := by
    intro a b ha hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    have hchain := extended_triangle_chain hD.isExtendedBMetric (fun n ↦ T^[n] v₀) a k
    have haN₀ : N₀ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
    have ha₁ : 1 ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
    have hsum_le : ∑ j ∈ Finset.Ico a (a + k),
        (∏ i ∈ Finset.Icc a j, ζ (T^[i] v₀) (T^[a + k] v₀)) *
          exactDist D h (T^[j] v₀) (T^[j + 1] v₀) ≤
        K * (r ^ a / (1 - r)) := by
      calc
        ∑ j ∈ Finset.Ico a (a + k),
            (∏ i ∈ Finset.Icc a j, ζ (T^[i] v₀) (T^[a + k] v₀)) *
              exactDist D h (T^[j] v₀) (T^[j + 1] v₀)
            ≤ ∑ j ∈ Finset.Ico a (a + k),
                (∏ i ∈ Finset.Icc a j, ζ (T^[i] v₀) (T^[a + k] v₀)) *
                  (c ^ j * D v₀ (T v₀)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_left
                (iterate_exactDist_le hD hc₀ hcontr v₀ j) ?_
              exact Finset.prod_nonneg fun _ _ ↦
                zero_le_one.trans (hD.isExtendedBMetric.one_le_zeta _ _)
        _ = D v₀ (T v₀) * ∑ j ∈ Finset.Ico a (a + k),
              c ^ j * (∏ i ∈ Finset.Icc a j, ζ (T^[i] v₀) (T^[a + k] v₀)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ D v₀ (T v₀) * ∑ j ∈ Finset.Ico a (a + k), r ^ j := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
                (hD.nonneg _ _)
              have hmem := Finset.mem_Ico.mp hj
              exact pow_mul_prod_zeta_le (fun n ↦ T^[n] v₀) hc₀ hr₀.le hbound haN₀ ha₁
                hmem.1 hmem.2 hD.isExtendedBMetric.one_le_zeta
        _ ≤ D v₀ (T v₀) * (r ^ a / (1 - r)) := by
              refine mul_le_mul_of_nonneg_left (sum_Ico_pow_le hr₀.le hr₁ hab.le)
                (hD.nonneg _ _)
        _ ≤ K * (r ^ a / (1 - r)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hr₀.le a) h1r.le)
              dsimp [K]
              linarith
    have haN₃ : N₃ ≤ a := (le_max_right _ _).trans ha
    have hdist := hN₃ a haN₃
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hKpos.le (div_nonneg (pow_nonneg hr₀.le a) h1r.le))] at hdist
    exact (hchain.trans hsum_le).trans_lt hdist
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact htail m n hm hmn
  · rw [hD.isExtendedBMetric.self]
    exact hε
  · rw [hD.isExtendedBMetric.symm]
    exact htail n m hn hnm

end Helpers

section MainTheorems

variable {X : Type*}

/-- **Banach-type fixed point theorem in perturbed extended $b$-metric spaces**:
Let $(X, \mathcal{D}_\zeta, \hbar)$ be a nonempty complete perturbed extended $b$-metric space
whose associated exact extended $b$-metric $d_\zeta = \mathcal{D}_\zeta - \hbar$ is continuous
with respect to the topology induced by $d_\zeta$. Let $T : X \to X$ be a perturbed continuous
mapping satisfying $\mathcal{D}_\zeta(T v, T \omega) \le c \, \mathcal{D}_\zeta(v, \omega)$ for all
$v, \omega \in X$ with $0 \le c < 1$, such that for every $v_0 \in X$, the orbit $v_n = T^n v_0$
satisfies $\lim_{n, m \to \infty} \zeta(v_n, v_m) = L$ with $c L < 1$. Then $T$ admits a unique
fixed point $\vartheta \in X$, and every Picard orbit $(T^n v)$ is perturbed convergent to
$\vartheta$. -/
theorem perturbed_extended_bMetric_banach_fixedPoint [Nonempty X]
    {ζ D h : X → X → ℝ} (hD : IsPerturbedExtendedBMetric ζ D h)
    (hcomp : IsPerturbedComplete D h)
    (hcont_exact : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X
      (BMetric.inducedTopology (exactDist D h)) (BMetric.inducedTopology (exactDist D h))) _
      (Function.uncurry (exactDist D h)))
    {T : X → X} (hcont_T : IsPerturbedContinuous D h T)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hcontr : ∀ v ω, D (T v) (T ω) ≤ c * D v ω)
    (hζ : ∀ v₀ : X, ∃ L : ℝ,
      Tendsto (fun p : ℕ × ℕ ↦ ζ (T^[p.1] v₀) (T^[p.2] v₀)) (atTop ×ˢ atTop) (nhds L) ∧
        c * L < 1) :
    ∃! ϑ : X, Function.IsFixedPt T ϑ ∧
      ∀ v : X, IsPerturbedConvergent D h (fun n ↦ T^[n] v) ϑ := by
  have horbit : ∀ v₀ : X, ∃ ϑ : X,
      Function.IsFixedPt T ϑ ∧ IsPerturbedConvergent D h (fun n ↦ T^[n] v₀) ϑ := by
    intro v₀
    have hcauchy : BMetric.IsCauchySeq (exactDist D h) (fun n ↦ T^[n] v₀) :=
      iterate_isPerturbedCauchySeq hD hc₀ hcontr hζ v₀
    obtain ⟨ϑ, hϑ⟩ := hcomp _ hcauchy
    have hTϑ : BMetric.ConvergesTo (exactDist D h) (fun n ↦ T (T^[n] v₀)) (T ϑ) :=
      hcont_T (fun n ↦ T^[n] v₀) ϑ hϑ
    have hshift : BMetric.ConvergesTo (exactDist D h) (fun n ↦ T (T^[n] v₀)) ϑ := by
      have hs := hϑ.shift 1
      simpa only [Function.iterate_succ_apply'] using hs
    have hfix : Function.IsFixedPt T ϑ :=
      hD.isExtendedBMetric.convergesTo_unique_of_continuous hcont_exact hTϑ hshift
    exact ⟨ϑ, hfix, hϑ⟩
  have hunique : ∀ p q : X, Function.IsFixedPt T p → Function.IsFixedPt T q → p = q := by
    intro p q hp hq
    by_contra hpq
    have hdpos : 0 < exactDist D h p q := hD.isExtendedBMetric.pos_of_ne hpq
    have hDpos : 0 < D p q := hdpos.trans_le (hD.exactDist_le p q)
    have hle : D p q ≤ c * D p q := by
      calc
        D p q = D (T p) (T q) := by rw [hp, hq]
        _ ≤ c * D p q := hcontr p q
    linarith [mul_lt_mul_of_pos_right hc₁ hDpos]
  obtain ⟨v₀⟩ := ‹Nonempty X›
  obtain ⟨ϑ, hfix, _⟩ := horbit v₀
  refine ⟨ϑ, ⟨hfix, fun v ↦ ?_⟩, fun ϑ' hϑ' ↦ hunique ϑ' ϑ hϑ'.1 hfix⟩
  obtain ⟨ϑv, hfixv, hconvv⟩ := horbit v
  rwa [hunique ϑv ϑ hfixv hfix] at hconvv

/-- **Banach-type fixed point theorem in extended $b$-metric spaces**:
Let $(X, d_\zeta)$ be a nonempty complete extended $b$-metric space such that $d_\zeta$ is
continuous with respect to the induced topology. Let $T : X \to X$ satisfy
$d_\zeta(T v, T \omega) \le c \, d_\zeta(v, \omega)$ for all $v, \omega \in X$ with $0 \le c < 1$
and $\lim_{n, m \to \infty} \zeta(T^n v_0, T^m v_0) = L$ with $c L < 1$ for every $v_0 \in X$. Then
$T$ has a unique fixed point $v^* \in X$, and $d_\zeta(T^n \omega, v^*) \to 0$ for every
$\omega \in X$. -/
theorem extended_bMetric_banach_fixedPoint [Nonempty X]
    {ζ d : X → X → ℝ} (hd : IsExtendedBMetric ζ d)
    (hcomp : BMetric.IsComplete d)
    (hcont_d : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X
      (BMetric.inducedTopology d) (BMetric.inducedTopology d)) _
      (Function.uncurry d))
    {T : X → X} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hcontr : ∀ v ω, d (T v) (T ω) ≤ c * d v ω)
    (hζ : ∀ v₀ : X, ∃ L : ℝ,
      Tendsto (fun p : ℕ × ℕ ↦ ζ (T^[p.1] v₀) (T^[p.2] v₀)) (atTop ×ˢ atTop) (nhds L) ∧
        c * L < 1) :
    ∃! vStar : X, Function.IsFixedPt T vStar ∧
      ∀ ω : X, BMetric.ConvergesTo d (fun n ↦ T^[n] ω) vStar := by
  let h : X → X → ℝ := fun _ _ ↦ 0
  have hexact : exactDist d h = d := by
    ext v ω
    simp [h]
  have hD : IsPerturbedExtendedBMetric ζ d h := by
    refine ⟨hd.nonneg, fun _ _ ↦ le_rfl, ?_⟩
    rwa [hexact]
  have hcomp' : IsPerturbedComplete d h := by
    rw [isPerturbedComplete_iff, hexact]
    exact hcomp
  have hcont_exact : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X
      (BMetric.inducedTopology (exactDist d h)) (BMetric.inducedTopology (exactDist d h))) _
      (Function.uncurry (exactDist d h)) := by
    rw [hexact]
    exact hcont_d
  have hcont_T : IsPerturbedContinuous d h T := by
    rw [isPerturbedContinuous_iff]
    intro seq v hseq
    rw [isPerturbedConvergent_iff, hexact, BMetric.convergesTo_iff] at hseq ⊢
    have h0 : Tendsto (fun n ↦ c * d (seq n) v) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hseq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n ↦ ?_)
      (fun n ↦ ?_)
    · exact hd.nonneg _ _
    · exact hcontr (seq n) v
  simpa only [isPerturbedConvergent_iff, hexact] using
    perturbed_extended_bMetric_banach_fixedPoint hD hcomp' hcont_exact hcont_T hc₀ hc₁ hcontr hζ

end MainTheorems

section NonVacuityAndSharpness

/-- Joint non-vacuity witness for `perturbed_extended_bMetric_banach_fixedPoint`: on $\mathbb{R}$
with unbounded control function $\zeta(v, \omega) = 1 + |v - \omega|$, non-vanishing perturbation
$\hbar(v, \omega) = |v| + |\omega|$, perturbed distance
$\mathcal{D}_\zeta(v, \omega) = |v - \omega| + |v| + |\omega|$, and contraction $T(v) = v / 2$
($c = 1/2$), every hypothesis holds simultaneously and $0$ is the unique fixed point. -/
theorem nonempty_perturbed_extended_bMetric_contraction_example :
    ∃ (ζ D h : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (c : ℝ),
      IsPerturbedExtendedBMetric ζ D h ∧
      (∃ v ω, ζ v ω ≠ ζ 0 0) ∧
      (∃ v, 0 < h v v) ∧
      IsPerturbedComplete D h ∧
      (@Continuous (ℝ × ℝ) ℝ (@instTopologicalSpaceProd ℝ ℝ
        (BMetric.inducedTopology (exactDist D h)) (BMetric.inducedTopology (exactDist D h))) _
        (Function.uncurry (exactDist D h))) ∧
      IsPerturbedContinuous D h T ∧
      0 ≤ c ∧ c < 1 ∧
      (∀ v ω, D (T v) (T ω) ≤ c * D v ω) ∧
      (∀ v₀ : ℝ, ∃ L : ℝ,
        Tendsto (fun p : ℕ × ℕ ↦ ζ (T^[p.1] v₀) (T^[p.2] v₀)) (atTop ×ˢ atTop) (nhds L) ∧
          c * L < 1) := by
  let ζ : ℝ → ℝ → ℝ := fun v ω ↦ 1 + |v - ω|
  let h : ℝ → ℝ → ℝ := fun v ω ↦ |v| + |ω|
  let D : ℝ → ℝ → ℝ := fun v ω ↦ |v - ω| + |v| + |ω|
  let T : ℝ → ℝ := fun v ↦ v / 2
  have hexact : exactDist D h = (dist : ℝ → ℝ → ℝ) := by
    ext v ω
    simp [D, h, Real.dist_eq]
  refine ⟨ζ, D, h, T, 1 / 2, ?_, ⟨0, 1, by norm_num [ζ]⟩, ⟨1, by norm_num [h]⟩, ?_, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨fun v ω ↦ by dsimp [D]; positivity, fun v ω ↦ by dsimp [h]; positivity, ?_⟩
    rw [hexact]
    refine ⟨fun v ω ↦ by dsimp [ζ]; linarith [abs_nonneg (v - ω)], fun _ _ ↦ dist_nonneg,
      fun _ _ ↦ dist_eq_zero, dist_comm, fun v ω z ↦ ?_⟩
    have htri : dist v z ≤ dist v ω + dist ω z := dist_triangle v ω z
    have hzeta1 : 1 ≤ ζ v z := by dsimp [ζ]; linarith [abs_nonneg (v - z)]
    have hsum : 0 ≤ dist v ω + dist ω z := add_nonneg dist_nonneg dist_nonneg
    nlinarith
  · rw [isPerturbedComplete_iff, hexact, BMetric.isComplete_dist_iff]
    infer_instance
  · have htop : BMetric.inducedTopology (exactDist D h) = (inferInstance : TopologicalSpace ℝ) := by
      rw [hexact]
      exact BMetric.inducedTopology_dist_eq
    have heq : Function.uncurry (exactDist D h) = fun p : ℝ × ℝ ↦ dist p.1 p.2 := by
      ext p
      exact congrFun (congrFun hexact p.1) p.2
    convert (continuous_dist : Continuous (fun p : ℝ × ℝ ↦ dist p.1 p.2))
  · rw [isPerturbedContinuous_iff]
    intro seq v hseq
    rw [isPerturbedConvergent_iff, hexact, BMetric.convergesTo_dist_iff] at hseq ⊢
    exact (continuous_id.div_const 2).continuousAt.tendsto.comp hseq
  · intro v ω
    dsimp [D, T]
    have h1 : |v / 2 - ω / 2| = (1 / 2 : ℝ) * |v - ω| := by
      have : v / 2 - ω / 2 = (1 / 2 : ℝ) * (v - ω) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : |v / 2| = (1 / 2 : ℝ) * |v| := by
      have : v / 2 = (1 / 2 : ℝ) * v := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 : |ω / 2| = (1 / 2 : ℝ) * |ω| := by
      have : ω / 2 = (1 / 2 : ℝ) * ω := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · intro v₀
    refine ⟨1, ?_, by norm_num⟩
    have hiter : ∀ n : ℕ, T^[n] v₀ = v₀ * (1 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp [T]
        ring
    have htend0 : Tendsto (fun n : ℕ ↦ T^[n] v₀) atTop (nhds 0) := by
      simp_rw [hiter]
      simpa using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
    have hsub : Tendsto (fun p : ℕ × ℕ ↦ T^[p.1] v₀ - T^[p.2] v₀)
        (atTop ×ˢ atTop) (nhds (0 - 0)) :=
      (htend0.comp tendsto_fst).sub (htend0.comp tendsto_snd)
    have habs : Tendsto (fun p : ℕ × ℕ ↦ |T^[p.1] v₀ - T^[p.2] v₀|)
        (atTop ×ˢ atTop) (nhds 0) := by
      simpa using hsub.abs
    simpa [ζ] using tendsto_const_nhds.add habs

/-- Carrier subset $X = \{0\} \cup \{2^{-n} : n \in \mathbb{N}\} \subset \mathbb{R}$ for the
sharpness counterexample showing that `IsPerturbedContinuous` cannot be dropped from
`perturbed_extended_bMetric_banach_fixedPoint`. -/
private def dyadicCompactSet : Set ℝ :=
  {x : ℝ | x = 0 ∨ ∃ n : ℕ, x = (1 / 2 : ℝ) ^ n}

private lemma isClosed_dyadicCompactSet : IsClosed dyadicCompactSet := by
  rw [← isSeqClosed_iff_isClosed]
  intro u l hu hl
  by_cases hl0 : l = 0
  · exact Or.inl hl0
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (|l| / 2) (half_pos (abs_pos.mpr hl0))
    have hne : ∀ m ≥ N, u m ≠ 0 := by
      intro m hm h0
      have hdist := hN m hm
      rw [h0, Real.dist_eq, zero_sub, abs_neg] at hdist
      linarith [abs_pos.mpr hl0]
    have hex : ∀ m : ℕ, N ≤ m → ∃ n : ℕ, u m = (1 / 2 : ℝ) ^ n := by
      intro m hm
      rcases hu m with h0 | hex
      · exact False.elim (hne m hm h0)
      · exact hex
    choose idx hidx using hex
    have hbdd : ∀ (m : ℕ) (hm : N ≤ m), idx m hm ≤ Nat.ceil (|l|⁻¹ * 2) + 1 := by
      intro m hm
      have hdist := hN m hm
      rw [Real.dist_eq, abs_sub_comm] at hdist
      have hle : |l| / 2 ≤ |u m| := by
        have htri_abs : |l| - |u m| ≤ |l - u m| := abs_sub_abs_le_abs_sub l (u m)
        linarith
      rw [hidx m hm, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (idx m hm))] at hle
      by_contra hgt
      rw [not_le] at hgt
      have hpow : (1 / 2 : ℝ) ^ idx m hm < (1 / 2 : ℝ) ^ (Nat.ceil (|l|⁻¹ * 2) + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hgt
      have h2 : ((Nat.ceil (|l|⁻¹ * 2) + 1 : ℕ) : ℝ) <
          (2 : ℝ) ^ (Nat.ceil (|l|⁻¹ * 2) + 1) := by
        exact_mod_cast Nat.lt_two_pow_self
      have hceil : |l|⁻¹ * 2 ≤ (Nat.ceil (|l|⁻¹ * 2) : ℝ) := Nat.le_ceil _
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (Nat.ceil (|l|⁻¹ * 2) + 1) :=
        pow_pos (by norm_num) _
      have hpow' : (1 / 2 : ℝ) ^ (Nat.ceil (|l|⁻¹ * 2) + 1) < |l| / 2 := by
        rw [one_div, inv_pow, inv_lt_comm₀ hpos2 (half_pos (abs_pos.mpr hl0))]
        push_cast at h2
        have hposl : 0 < |l| := abs_pos.mpr hl0
        have hinv : (|l| / 2)⁻¹ = |l|⁻¹ * 2 := by field_simp [hposl.ne']
        linarith
      linarith
    have hfin : Set.Finite (Set.range fun k : Fin (Nat.ceil (|l|⁻¹ * 2) + 2) ↦
        (1 / 2 : ℝ) ^ (k : ℕ)) :=
      Set.finite_range _
    have hsub : ∀ m ≥ N, u m ∈ Set.range (fun k : Fin (Nat.ceil (|l|⁻¹ * 2) + 2) ↦
        (1 / 2 : ℝ) ^ (k : ℕ)) := by
      intro m hm
      refine ⟨⟨idx m hm, Nat.lt_succ_of_le (hbdd m hm)⟩, ?_⟩
      exact (hidx m hm).symm
    have hmem_l : l ∈ Set.range (fun k : Fin (Nat.ceil (|l|⁻¹ * 2) + 2) ↦
        (1 / 2 : ℝ) ^ (k : ℕ)) :=
      hfin.isClosed.mem_of_tendsto hl (Eventually.mono (eventually_ge_atTop N) hsub)
    rcases hmem_l with ⟨k, hk⟩
    exact Or.inr ⟨k, hk.symm⟩

/-- Self-map $T$ on `dyadicCompactSet` sending $0 \mapsto 1$ and $2^{-n} \mapsto 2^{-(n+1)}$. -/
private noncomputable def dyadicShiftMap (x : dyadicCompactSet) : dyadicCompactSet :=
  ⟨if (x : ℝ) = 0 then 1 else (x : ℝ) / 2, by
    split_ifs with hx0
    · exact Or.inr ⟨0, by norm_num⟩
    · rcases x.2 with h0 | ⟨n, hn⟩
      · exact False.elim (hx0 h0)
      · exact Or.inr ⟨n + 1, by rw [hn, pow_succ]; ring⟩⟩

/-- **Sharpness counterexample**: without perturbed continuity (`IsPerturbedContinuous`),
Theorem 2 fails. On
$X = \{0\} \cup \{2^{-n} : n \in \mathbb{N}\} \subset \mathbb{R}$
with $d_\zeta(x, y) = |x - y|$, $\zeta(x, y) = 1$, perturbation $\hbar(x, y) = 2$ when exactly one
of $x, y$ is $0$ (and $0$ otherwise), and $T(0) = 1$, $T(2^{-n}) = 2^{-(n+1)}$, all printed
hypotheses hold for $c = 1/2$, yet $T$ has no fixed point. -/
theorem exists_counterexample_without_perturbedContinuous :
    ∃ (Y : Type) (_ : Nonempty Y) (ζ D h : Y → Y → ℝ) (T : Y → Y) (c : ℝ),
      IsPerturbedExtendedBMetric ζ D h ∧
      IsPerturbedComplete D h ∧
      (@Continuous (Y × Y) ℝ (@instTopologicalSpaceProd Y Y
        (BMetric.inducedTopology (exactDist D h)) (BMetric.inducedTopology (exactDist D h))) _
        (Function.uncurry (exactDist D h))) ∧
      0 ≤ c ∧ c < 1 ∧
      (∀ v ω, D (T v) (T ω) ≤ c * D v ω) ∧
      (∀ v₀ : Y, ∃ L : ℝ,
        Tendsto (fun p : ℕ × ℕ ↦ ζ (T^[p.1] v₀) (T^[p.2] v₀)) (atTop ×ˢ atTop) (nhds L) ∧
          c * L < 1) ∧
      ¬ ∃ ϑ : Y, Function.IsFixedPt T ϑ := by
  classical
  let Y := dyadicCompactSet
  have hneY : Nonempty Y := ⟨⟨0, Or.inl rfl⟩⟩
  let ζ : Y → Y → ℝ := fun _ _ ↦ 1
  let h : Y → Y → ℝ := fun x y ↦ if ((x : ℝ) = 0 ↔ (y : ℝ) = 0) then 0 else 2
  let D : Y → Y → ℝ := fun x y ↦ dist x y + h x y
  have hexact : exactDist D h = (dist : Y → Y → ℝ) := by
    ext x y
    simp [D]
  have hD : IsPerturbedExtendedBMetric ζ D h := by
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, ?_⟩
    · dsimp [D, h]
      split_ifs <;> linarith [dist_nonneg (x := x) (y := y)]
    · dsimp [h]
      split_ifs <;> norm_num
    · rw [hexact]
      exact isExtendedBMetric_of_isBMetric BMetric.isBMetric_dist
  have hcomp : IsPerturbedComplete D h := by
    rw [isPerturbedComplete_iff, hexact, BMetric.isComplete_dist_iff]
    exact isClosed_dyadicCompactSet.completeSpace_coe
  have hcont_exact : @Continuous (Y × Y) ℝ (@instTopologicalSpaceProd Y Y
      (BMetric.inducedTopology (exactDist D h)) (BMetric.inducedTopology (exactDist D h))) _
      (Function.uncurry (exactDist D h)) := by
    have htop : BMetric.inducedTopology (exactDist D h) = (inferInstance : TopologicalSpace Y) := by
      rw [hexact]
      exact BMetric.inducedTopology_dist_eq
    have heq : Function.uncurry (exactDist D h) = fun p : Y × Y ↦ dist p.1 p.2 := by
      ext p
      exact congrFun (congrFun hexact p.1) p.2
    convert (continuous_dist : Continuous (fun p : Y × Y ↦ dist p.1 p.2))
  refine ⟨Y, hneY, ζ, D, h, dyadicShiftMap, 1 / 2, hD, hcomp, hcont_exact,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x y
    have hshift_ne : ∀ z : Y, (dyadicShiftMap z : ℝ) ≠ 0 := by
      intro z
      dsimp [dyadicShiftMap]
      split_ifs with hz0
      · norm_num
      · exact div_ne_zero hz0 (by norm_num)
    have hh_shift : h (dyadicShiftMap x) (dyadicShiftMap y) = 0 := by
      simp [h, hshift_ne x, hshift_ne y]
    dsimp [D]
    rw [hh_shift, add_zero]
    by_cases hx0 : (x : ℝ) = 0 <;> by_cases hy0 : (y : ℝ) = 0
    · have hxy_eq : x = y := Subtype.ext (hx0.trans hy0.symm)
      subst hxy_eq
      simp [h]
    · have hhxy : h x y = 2 := by simp [h, hx0, hy0]
      rw [hhxy]
      have hdx : (dyadicShiftMap x : ℝ) = 1 := by simp [dyadicShiftMap, hx0]
      have hdy : (dyadicShiftMap y : ℝ) = (y : ℝ) / 2 := by simp [dyadicShiftMap, hy0]
      have hy_bounds : 0 < (y : ℝ) ∧ (y : ℝ) ≤ 1 := by
        rcases y.2 with h0 | ⟨n, hn⟩
        · exact False.elim (hy0 h0)
        · rw [hn]
          exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      rw [Subtype.dist_eq, Real.dist_eq, hdx, hdy, Subtype.dist_eq, Real.dist_eq, hx0, zero_sub,
        abs_neg, abs_of_pos hy_bounds.1, abs_of_pos (by linarith)]
      linarith
    · have hhxy : h x y = 2 := by simp [h, hx0, hy0]
      rw [hhxy]
      have hdx : (dyadicShiftMap x : ℝ) = (x : ℝ) / 2 := by simp [dyadicShiftMap, hx0]
      have hdy : (dyadicShiftMap y : ℝ) = 1 := by simp [dyadicShiftMap, hy0]
      have hx_bounds : 0 < (x : ℝ) ∧ (x : ℝ) ≤ 1 := by
        rcases x.2 with h0 | ⟨n, hn⟩
        · exact False.elim (hx0 h0)
        · rw [hn]
          exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      rw [Subtype.dist_eq, Real.dist_eq, hdx, hdy, Subtype.dist_eq, Real.dist_eq, hy0, sub_zero,
        abs_of_pos hx_bounds.1, abs_of_nonpos (by linarith), neg_sub]
      linarith
    · have hhxy : h x y = 0 := by simp [h, hx0, hy0]
      rw [hhxy, add_zero]
      have hdx : (dyadicShiftMap x : ℝ) = (x : ℝ) / 2 := by simp [dyadicShiftMap, hx0]
      have hdy : (dyadicShiftMap y : ℝ) = (y : ℝ) / 2 := by simp [dyadicShiftMap, hy0]
      rw [Subtype.dist_eq, Real.dist_eq, hdx, hdy, Subtype.dist_eq, Real.dist_eq]
      have hsub : (x : ℝ) / 2 - (y : ℝ) / 2 = (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · intro _
    exact ⟨1, tendsto_const_nhds, by norm_num⟩
  · rintro ⟨ϑ, hϑ⟩
    have hval : (dyadicShiftMap ϑ : ℝ) = (ϑ : ℝ) := congrArg Subtype.val hϑ
    dsimp [dyadicShiftMap] at hval
    split_ifs at hval with h0
    · linarith
    · exact h0 (by linarith)

end NonVacuityAndSharpness

end Papers.arxiv_2512_21341
