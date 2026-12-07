module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.MultiplicativeAverages
public import Papers.arxiv_2511_09365.DiophantineBasic
public import Papers.arxiv_2511_09365.PrimeMajorantDecomp

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi

/-!
# Auxiliary Lemmas for the Inverse Theorem

This module develops the combinatorial, multiplicative-averaging, and subdyadic-foliation lemmas
required in the proof of the inverse theorem (Section 5 of Green and Sawhney, `arXiv:2511.09365v2`).

## Main declarations

* `primeIntervalSet`, `almostPrimeSet`: prime slices $I_\ell \cap \mathbb{P}$ and $k$-fold
  almost-prime product sets $\mathcal{P}' = \{p_1 \cdots p_k : p_\ell \in I_\ell \cap \mathbb{P}\}$.
* `logAvg_almostPrimeSet_eq_iterLogAvg`: identification of logarithmic averages over
  $\mathcal{P}'$ with iterated logarithmic averages over the prime slices.
* `coprimality_lem`: pairwise coprimality defect bound $\gamma(\mathcal{P}') \le
  \delta^{81/20}$, together with coprimality-cutoff replacement bounds
  (`logAvg_lcm_sub_mul_dvd_le`, `logAvg_gcd_ne_one_re_le`, `norm_logAvg_gcd_ne_one_le`).
* `subdyadicSteps`, `subdyadicPoint`, `subdyadicEta`, `subdyadicPrimeBlock`,
  `almostPrimeSubblock`, `exists_subdyadic_almostPrime_pair`: subdyadic foliation of almost-prime
  product sets and logarithmic-to-uniform subblock localization.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5:
* `\label{coprimality-lem}` (lines 550–562): `coprimality_lem`.
* `\label{eq302}` (lines 588–591, 692–694, 706): `logAvg_lcm_sub_mul_dvd_le`,
  `logAvg_gcd_ne_one_re_le`, `norm_logAvg_gcd_ne_one_le`.
* Subdyadic foliation (lines 605–608, 708–709): `subdyadic_interval_props`,
  `subdyadic_tuple_props`, `exists_subdyadic_almostPrime_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset MeasureTheory

/-! ### 1. Almost-Prime Product Sets and Iterated Logarithmic Averages -/

/-- The finite set of primes in the closed integer interval $[a, b]$. -/
def primeIntervalSet (a b : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter Nat.Prime

/-- Definitional equality for `primeIntervalSet`. -/
theorem primeIntervalSet_def (a b : ℕ) :
    primeIntervalSet a b = (Finset.Icc a b).filter Nat.Prime := by rfl

@[simp, grind =]
theorem mem_primeIntervalSet {a b p : ℕ} :
    p ∈ primeIntervalSet a b ↔ a ≤ p ∧ p ≤ b ∧ p.Prime := by
  rw [primeIntervalSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The $k$-fold almost-prime product set
$\mathcal{P}' = \{p_1 \cdots p_k : p_\ell \in [a_\ell, b_\ell] \cap \mathbb{P}\}$. -/
def almostPrimeSet {k : ℕ} (a b : Fin k → ℕ) : Finset ℕ :=
  (Fintype.piFinset fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)).image (fun p ↦ ∏ ℓ, p ℓ)

/-- Definitional equality for `almostPrimeSet`. -/
theorem almostPrimeSet_def {k : ℕ} (a b : Fin k → ℕ) :
    almostPrimeSet a b =
      (Fintype.piFinset fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)).image (fun p ↦ ∏ ℓ, p ℓ) := by
  rfl

theorem mem_almostPrimeSet {k : ℕ} {a b : Fin k → ℕ} {n : ℕ} :
    n ∈ almostPrimeSet a b ↔
      ∃ p : Fin k → ℕ, (∀ ℓ, p ℓ ∈ primeIntervalSet (a ℓ) (b ℓ)) ∧ ∏ ℓ, p ℓ = n := by
  simp only [almostPrimeSet_def, Finset.mem_image, Fintype.mem_piFinset]

private lemma prime_dvd_fin_prod :
    ∀ {m : ℕ} {p : ℕ}, p.Prime → ∀ {f : Fin m → ℕ}, p ∣ ∏ ℓ, f ℓ → ∃ j, p ∣ f j
  | 0, _, hp, _, hdvd => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
      exact absurd hdvd hp.not_dvd_one
  | _ + 1, _, hp, f, hdvd => by
      rw [Fin.prod_univ_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h0 | htail
      · exact ⟨0, h0⟩
      · obtain ⟨j, hj⟩ := prime_dvd_fin_prod hp htail
        exact ⟨j.succ, hj⟩

/-- Unique prime factorization makes the product map injective on any Cartesian product of
pairwise disjoint finite sets of primes. -/
theorem injOn_prod_piFinset_of_disjoint_primes {k : ℕ} {mcP : Fin k → Finset ℕ}
    (hprime : ∀ ℓ, ∀ p ∈ mcP ℓ, p.Prime)
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (mcP ℓ₁) (mcP ℓ₂))) :
    Set.InjOn (fun p : Fin k → ℕ ↦ ∏ ℓ, p ℓ) (Fintype.piFinset mcP : Set (Fin k → ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ hprod
  rw [Finset.mem_coe, Fintype.mem_piFinset] at hp₁ hp₂
  ext i
  have hpi : (p₁ i).Prime := hprime i (p₁ i) (hp₁ i)
  have hdvd : p₁ i ∣ ∏ ℓ, p₂ ℓ := by
    have hmem := Finset.dvd_prod_of_mem p₁ (Finset.mem_univ i)
    dsimp only at hprod; rwa [hprod] at hmem
  obtain ⟨j, hj_dvd⟩ := prime_dvd_fin_prod hpi hdvd
  have hpj : (p₂ j).Prime := hprime j (p₂ j) (hp₂ j)
  have heq : p₁ i = p₂ j := (Nat.prime_dvd_prime_iff_eq hpi hpj).mp hj_dvd
  by_cases hij : i = j
  · subst hij; exact heq
  · exact absurd (heq ▸ hp₂ j) (Finset.disjoint_left.mp (hdisj hij) (hp₁ i))

/-- Injectivity of the tuple-product map on `Fintype.piFinset` of `primeIntervalSet`s over
pairwise disjoint intervals. -/
theorem injOn_prod_piFinset_primeIntervalSet {k : ℕ} {a b : Fin k → ℕ}
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂)))) :
    Set.InjOn (fun p : Fin k → ℕ ↦ ∏ ℓ, p ℓ)
      (Fintype.piFinset (fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)) : Set (Fin k → ℕ)) := by
  refine injOn_prod_piFinset_of_disjoint_primes
    (fun ℓ p hp ↦ (mem_primeIntervalSet.mp hp).2.2) ?_
  intro ℓ₁ ℓ₂ hne
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨h1a, h1b, _⟩ := mem_primeIntervalSet.mp hp₁
  obtain ⟨h2a, h2b, _⟩ := mem_primeIntervalSet.mp hp₂
  exact Set.disjoint_left.mp (hdisj hne) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩

private lemma sum_piFinset_succ {m : ℕ} {β : Type*} [AddCommMonoid β]
    (mcP : Fin (m + 1) → Finset ℕ) (g : (Fin (m + 1) → ℕ) → β) :
    ∑ p ∈ Fintype.piFinset mcP, g p =
      ∑ p₀ ∈ mcP 0, ∑ ps ∈ Fintype.piFinset (fun i : Fin m ↦ mcP i.succ),
        g (Fin.cons p₀ ps) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun q _ ↦ Fin.cons q.1 q.2) (fun q hq ↦ ?_)
    (fun q₁ _ q₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    rw [Fintype.mem_piFinset] at hq2 ⊢
    exact Fin.cases hq1 (fun j ↦ hq2 j)
  · exact Prod.ext (by simpa using congrFun heq 0)
      (funext fun j ↦ by simpa using congrFun heq j.succ)
  · rw [Fintype.mem_piFinset] at hp
    refine ⟨(p 0, fun j ↦ p j.succ), Finset.mem_product.mpr ⟨hp 0,
      Fintype.mem_piFinset.mpr fun j ↦ hp j.succ⟩, ?_⟩
    ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma sum_div_prod_piFinset_eq_iter :
    ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (G : (Fin m → ℕ) → ℂ),
      (∑ p ∈ Fintype.piFinset mcP, G p / ((∏ ℓ, p ℓ : ℕ) : ℂ)) /
        (∑ p ∈ Fintype.piFinset mcP, (((∏ ℓ, p ℓ : ℕ) : ℂ)⁻¹)) =
        iterLogAvg mcP G
  | 0, mcP, G => by
      have huniv : Fintype.piFinset mcP = ({Fin.elim0} : Finset (Fin 0 → ℕ)) := by
        ext p; rw [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim p Fin.elim0, fun _ i ↦ Fin.elim0 i⟩
      rw [huniv]; simp [iterLogAvg_zero]
  | m + 1, mcP, G => by
      rw [iterLogAvg_succ, sum_piFinset_succ, sum_piFinset_succ]
      let mcP' : Fin m → Finset ℕ := fun i ↦ mcP i.succ
      have hden :
          (∑ p₀ ∈ mcP 0, ∑ ps ∈ Fintype.piFinset mcP',
            (((∏ ℓ : Fin (m + 1), Fin.cons (α := fun _ ↦ ℕ) p₀ ps ℓ : ℕ) : ℂ)⁻¹)) =
            (∑ p₀ ∈ mcP 0, ((p₀ : ℂ)⁻¹)) *
              (∑ ps ∈ Fintype.piFinset mcP', (((∏ i : Fin m, ps i : ℕ) : ℂ)⁻¹)) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p₀ _ ↦ Finset.sum_congr rfl fun ps _ ↦ ?_
        rw [Fin.prod_univ_succ, Nat.cast_mul, mul_inv]; simp
      have hnum :
          (∑ p₀ ∈ mcP 0, ∑ ps ∈ Fintype.piFinset mcP',
            G (Fin.cons (α := fun _ ↦ ℕ) p₀ ps) /
              ((∏ ℓ : Fin (m + 1), Fin.cons (α := fun _ ↦ ℕ) p₀ ps ℓ : ℕ) : ℂ)) =
            ∑ p₀ ∈ mcP 0,
              (∑ ps ∈ Fintype.piFinset mcP',
                G (Fin.cons (α := fun _ ↦ ℕ) p₀ ps) /
                  ((∏ i : Fin m, ps i : ℕ) : ℂ)) / (p₀ : ℂ) := by
        refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ps _ ↦ ?_
        rw [Fin.prod_univ_succ, Nat.cast_mul, div_div]; simp [mul_comm]
      rw [hden, hnum, mul_comm (∑ p₀ ∈ mcP 0, _), ← div_div, Finset.sum_div, logAvg_def]
      congr 1; refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
      rw [div_right_comm, sum_div_prod_piFinset_eq_iter mcP' (fun ps ↦ G (Fin.cons p₀ ps))]

/-- Logarithmic average over an injective product image of `Fintype.piFinset mcP` equals the
iterated logarithmic average `iterLogAvg mcP`. -/
theorem logAvg_image_prod_piFinset_eq_iterLogAvg {k : ℕ} {mcP : Fin k → Finset ℕ}
    (hinj : Set.InjOn (fun p : Fin k → ℕ ↦ ∏ ℓ, p ℓ) (Fintype.piFinset mcP : Set (Fin k → ℕ)))
    (F : ℕ → ℂ) :
    logAvg ((Fintype.piFinset mcP).image (fun p ↦ ∏ ℓ, p ℓ)) F =
      iterLogAvg mcP (fun p ↦ F (∏ ℓ, p ℓ)) := by
  rw [logAvg_def, Finset.sum_image hinj, Finset.sum_image hinj]
  exact sum_div_prod_piFinset_eq_iter mcP (fun p ↦ F (∏ ℓ, p ℓ))

/-- Logarithmic average over `almostPrimeSet a b` equals the iterated logarithmic average over the
constituent prime intervals when the intervals are pairwise disjoint. -/
theorem logAvg_almostPrimeSet_eq_iterLogAvg {k : ℕ} {a b : Fin k → ℕ}
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (F : ℕ → ℂ) :
    logAvg (almostPrimeSet a b) F =
      iterLogAvg (fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)) (fun p ↦ F (∏ ℓ, p ℓ)) := by
  rw [almostPrimeSet_def]
  exact logAvg_image_prod_piFinset_eq_iterLogAvg (injOn_prod_piFinset_primeIntervalSet hdisj) F

/-! ### 2. Coprimality Defect of Almost-Prime Sets and Cutoff Replacement -/

private lemma gcd_prod_piFinset_of_disjoint_primes :
    ∀ {m : ℕ} {mcP : Fin m → Finset ℕ},
      (∀ ℓ, ∀ p ∈ mcP ℓ, p.Prime) →
      Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (mcP ℓ₁) (mcP ℓ₂)) →
      ∀ {p q : Fin m → ℕ},
        (∀ ℓ, p ℓ ∈ mcP ℓ) → (∀ ℓ, q ℓ ∈ mcP ℓ) →
        Nat.gcd (∏ ℓ, p ℓ) (∏ ℓ, q ℓ) = ∏ ℓ, Nat.gcd (p ℓ) (q ℓ)
  | 0, _, _, _, _, _, _, _ => by simp
  | m + 1, mcP, hprime, hdisj, p, q, hp, hq => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have ih := gcd_prod_piFinset_of_disjoint_primes (mcP := fun i : Fin m ↦ mcP i.succ)
        (fun i ↦ hprime i.succ) (fun i₁ i₂ hne ↦ hdisj (Fin.succ_injective _ |>.ne hne))
        (fun i ↦ hp i.succ) (fun i ↦ hq i.succ)
      have hp0 : (p 0).Prime := hprime 0 (p 0) (hp 0)
      have hq0 : (q 0).Prime := hprime 0 (q 0) (hq 0)
      by_cases hpq : p 0 = q 0
      · rw [hpq, Nat.gcd_mul_left, Nat.gcd_self, ih]
      · have hcop_pq : Nat.Coprime (p 0) (q 0) :=
          hp0.coprime_iff_not_dvd.mpr fun hdvd ↦
            hpq ((Nat.prime_dvd_prime_iff_eq hp0 hq0).mp hdvd)
        have hcop_pQ : Nat.Coprime (p 0) (∏ i : Fin m, q i.succ) := by
          refine Nat.Coprime.prod_right fun i _ ↦ hp0.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hpq' := Nat.prime_dvd_prime_iff_eq hp0 (hprime i.succ (q i.succ) (hq i.succ))
          have heq := hpq'.mp hdvd
          exact Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) (hp 0) (heq ▸ hq i.succ)
        have hcop_Pq : Nat.Coprime (∏ i : Fin m, p i.succ) (q 0) := by
          refine Nat.Coprime.prod_left fun i _ ↦ (hq0.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
          have hqp' := Nat.prime_dvd_prime_iff_eq hq0 (hprime i.succ (p i.succ) (hp i.succ))
          have heq := hqp'.mp hdvd
          exact Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) (hq 0) (heq ▸ hp i.succ)
        have h1 := (hcop_pq.mul_right hcop_pQ).gcd_mul_left_cancel (∏ i : Fin m, p i.succ)
        have h2 := hcop_Pq.symm.gcd_mul_left_cancel_right (∏ i : Fin m, q i.succ)
        rw [h1, h2, ih, hcop_pq.gcd_eq_one, one_mul]

private lemma iterLogAvg_const_mul :
    ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (c : ℂ) (f : (Fin m → ℕ) → ℂ),
      iterLogAvg mcP (fun p ↦ c * f p) = c * iterLogAvg mcP f
  | 0, _, _, _ => rfl
  | _ + 1, mcP, c, f => by
      simp only [iterLogAvg_succ]; simp_rw [iterLogAvg_const_mul]; exact logAvg_const_mul _ _ _

private lemma iterLogAvg_prod_pair :
    ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (g : Fin m → ℕ → ℕ → ℂ),
      iterLogAvg mcP (fun p ↦ iterLogAvg mcP (fun q ↦ ∏ ℓ, g ℓ (p ℓ) (q ℓ))) =
        ∏ ℓ, logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ g ℓ p q))
  | 0, _, _ => by simp
  | m + 1, mcP, g => by
      rw [iterLogAvg_succ, Fin.prod_univ_succ]
      have ih := iterLogAvg_prod_pair (fun i : Fin m ↦ mcP i.succ) (fun i ↦ g i.succ)
      have hinner : ∀ p₀ : ℕ, ∀ ps : Fin m → ℕ,
          iterLogAvg mcP
              (fun q ↦ ∏ ℓ : Fin (m + 1), g ℓ (Fin.cons (α := fun _ ↦ ℕ) p₀ ps ℓ) (q ℓ)) =
            logAvg (mcP 0) (fun q₀ ↦ g 0 p₀ q₀) *
              iterLogAvg (fun i : Fin m ↦ mcP i.succ)
                (fun qs ↦ ∏ i : Fin m, g i.succ (ps i) (qs i)) := by
        intro p₀ ps
        rw [iterLogAvg_succ]
        have hstep : ∀ q₀ : ℕ,
            iterLogAvg (fun i : Fin m ↦ mcP i.succ)
                (fun qs ↦ ∏ ℓ : Fin (m + 1),
                  g ℓ (Fin.cons (α := fun _ ↦ ℕ) p₀ ps ℓ) (Fin.cons (α := fun _ ↦ ℕ) q₀ qs ℓ)) =
              g 0 p₀ q₀ * iterLogAvg (fun i : Fin m ↦ mcP i.succ)
                (fun qs ↦ ∏ i : Fin m, g i.succ (ps i) (qs i)) := by
          intro q₀
          simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact iterLogAvg_const_mul _ _ _
        simp_rw [hstep, mul_comm _ (iterLogAvg _ _)]
        rw [logAvg_const_mul, mul_comm]
      simp_rw [hinner, iterLogAvg_const_mul, ih, mul_comm _ (∏ i : Fin m, _)]
      rw [logAvg_const_mul, mul_comm]

private lemma logAvg_ofReal_eq_re (S : Finset ℕ) (f : ℕ → ℝ) :
    logAvg S (fun n ↦ (f n : ℂ)) = (((logAvg S fun n ↦ (f n : ℂ)).re : ℝ) : ℂ) := by
  rw [logAvg_ofReal, Complex.ofReal_re]

private lemma logAvg_ofReal_re_eq (S : Finset ℕ) (f : ℕ → ℝ) :
    (logAvg S (fun n ↦ (f n : ℂ))).re =
      (∑ n ∈ S, f n / (n : ℝ)) / (∑ n ∈ S, ((n : ℝ)⁻¹)) := by
  rw [logAvg_ofReal, Complex.ofReal_re]

private lemma logAvg_double_ofReal_eq_re (S₁ S₂ : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    logAvg S₁ (fun p₁ ↦ logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)) =
      (((logAvg S₁ fun p₁ ↦ logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)).re : ℝ) : ℂ) := by
  have h1 : (fun p₁ ↦ logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)) =
      fun p₁ ↦ (((logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)).re : ℝ) : ℂ) :=
    funext fun p₁ ↦ logAvg_ofReal_eq_re S₂ (f p₁)
  rw [h1, logAvg_ofReal, Complex.ofReal_re]

private lemma logAvg_double_ofReal_re (S₁ S₂ : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (logAvg S₁ fun p₁ ↦ logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)).re =
      (∑ p₁ ∈ S₁, (∑ p₂ ∈ S₂, f p₁ p₂ / (p₂ : ℝ)) / (p₁ : ℝ)) /
        ((∑ p₁ ∈ S₁, ((p₁ : ℝ)⁻¹)) * (∑ p₂ ∈ S₂, ((p₂ : ℝ)⁻¹))) := by
  have h1 : (fun p₁ ↦ logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)) =
      fun p₁ ↦ (((logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)).re : ℝ) : ℂ) :=
    funext fun p₁ ↦ logAvg_ofReal_eq_re S₂ (f p₁)
  rw [h1, logAvg_ofReal_re_eq]
  simp_rw [logAvg_ofReal_re_eq, div_right_comm]
  rw [← Finset.sum_div, div_div, mul_comm (∑ p₂ ∈ S₂, ((p₂ : ℝ)⁻¹))]

private lemma logAvg_double_ofReal_mono (S₁ S₂ : Finset ℕ) {f g : ℕ → ℕ → ℝ}
    (hfg : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, f p₁ p₂ ≤ g p₁ p₂) :
    (logAvg S₁ fun p₁ ↦ logAvg S₂ fun p₂ ↦ (f p₁ p₂ : ℂ)).re ≤
      (logAvg S₁ fun p₁ ↦ logAvg S₂ fun p₂ ↦ (g p₁ p₂ : ℂ)).re := by
  rw [logAvg_double_ofReal_re, logAvg_double_ofReal_re]
  have hden : 0 ≤ (∑ p₁ ∈ S₁, ((p₁ : ℝ)⁻¹)) * (∑ p₂ ∈ S₂, ((p₂ : ℝ)⁻¹)) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p₁ hp₁ ↦ ?_) hden
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p₂ hp₂ ↦
    div_le_div_of_nonneg_right (hfg p₁ hp₁ p₂ hp₂) (Nat.cast_nonneg p₂)) (Nat.cast_nonneg p₁)

private lemma sum_primeIntervalSet_inv_ge {a b : ℕ} {L : ℝ}
    (ha : Real.exp (Real.exp 1) ≤ (a : ℝ)) (hL : 30 ≤ L)
    (hlog : L ≤ Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) :
    (1 / 2 : ℝ) * L ≤ ∑ p ∈ primeIntervalSet a b, ((p : ℝ)⁻¹) := by
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hhalf 2]
  have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by linarith [Real.add_one_le_exp (Real.exp 1)]
  have hloga : Real.exp 1 ≤ Real.log (a : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) ha; rwa [Real.log_exp] at this
  have hlogloga : 1 ≤ Real.log (Real.log (a : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hloga; rwa [Real.log_exp] at this
  have hloglogb : 31 ≤ Real.log (Real.log (b : ℝ)) := by linarith
  have hb_ge3 : 3 ≤ b := by
    by_contra! hlt
    interval_cases b
    · norm_num at hloglogb
    · norm_num at hloglogb
    · have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
      have hloglog2 := Real.log_nonpos (Real.log_nonneg (by norm_num)) hlog2_lt1.le
      norm_cast at hloglogb; linarith
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
  have hlogb_gt : Real.log (a : ℝ) < Real.log (b : ℝ) := by
    by_contra! hle
    linarith [Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < b))) hle]
  have hab : a < b := by
    by_contra! hle
    exact absurd (Real.log_le_log (by linarith) (by exact_mod_cast hle)) (not_le_of_gt hlogb_gt)
  have hm_a := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le ha_ge2
  have hm_b := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hb_ge2
  have herr_a : 15 / Real.log (a : ℝ) ≤ 15 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have herr_b : 15 / Real.log (b : ℝ) ≤ 15 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hdiff_mertens :
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) - 15 ≤
        EulerProduct.mertensSecondSum (b : ℝ) - EulerProduct.mertensSecondSum (a : ℝ) := by
    linarith [(abs_le.mp hm_a).2, (abs_le.mp hm_b).1, herr_a, herr_b]
  have hmert_sub :
      EulerProduct.mertensSecondSum (b : ℝ) - EulerProduct.mertensSecondSum (a : ℝ) ≤
        ∑ p ∈ primeIntervalSet a b, ((p : ℝ)⁻¹) := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
      Nat.floor_natCast, Nat.floor_natCast, ← Finset.sum_sdiff (Nat.primesLE_mono hab.le)]
    simp_rw [one_div]
    have hsdiff_sub : Nat.primesLE b \ Nat.primesLE a ⊆ primeIntervalSet a b := by
      intro p hp; rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
      have hap : a < p := by by_contra! hle; exact hp.2 ⟨hle, hp.1.2⟩
      exact mem_primeIntervalSet.mpr ⟨hap.le, hp.1.1, hp.1.2⟩
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub
      (f := fun p : ℕ ↦ ((p : ℝ)⁻¹)) (fun _ _ _ ↦ by positivity)]
  linarith

private lemma logAvg_prime_gcd_le {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hSne : S.Nonempty) :
    (logAvg S (fun p ↦ logAvg S (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re ≤
      1 + (∑ p ∈ S, ((p : ℝ)⁻¹))⁻¹ := by
  let D : ℝ := ∑ p ∈ S, ((p : ℝ)⁻¹)
  have hD_pos : 0 < D :=
    Finset.sum_pos (fun p hp ↦ by have := (hprime p hp).pos; positivity) hSne
  have hinner : ∀ p ∈ S,
      logAvg S (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)) =
        ((((D + ((p : ℝ) - 1) / (p : ℝ)) / D : ℝ)) : ℂ) := by
    intro p hp; rw [logAvg_ofReal]; congr 2
    have hpt : ∀ q ∈ S, (Nat.gcd p q : ℝ) / (q : ℝ) =
        (q : ℝ)⁻¹ + if q = p then ((p : ℝ) - 1) / (p : ℝ) else 0 := by
      intro q hq
      by_cases hqp : q = p
      · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime p hp).ne_zero
        rw [hqp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Nat.gcd_self, div_self hp0]
        field_simp [hp0]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
        have hcop : Nat.Coprime p q := (hprime p hp).coprime_iff_not_dvd.mpr fun hdvd ↦
          hqp ((Nat.prime_dvd_prime_iff_eq (hprime p hp) (hprime q hq)).mp hdvd).symm
        rw [hcop.gcd_eq_one, Nat.cast_one, one_div, add_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' S p,
      ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  have hcongr : logAvg S (fun p ↦ logAvg S (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ))) =
      logAvg S (fun p ↦ ((((D + ((p : ℝ) - 1) / (p : ℝ)) / D : ℝ)) : ℂ)) := by
    rw [logAvg_def, logAvg_def]; congr 1
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hinner p hp]
  rw [hcongr, logAvg_ofReal, Complex.ofReal_re]
  have hnum_le : ∑ p ∈ S, ((D + ((p : ℝ) - 1) / (p : ℝ)) / D) / (p : ℝ) ≤ D + 1 := by
    have hpt : ∀ p ∈ S, ((D + ((p : ℝ) - 1) / (p : ℝ)) / D) / (p : ℝ) ≤
        (p : ℝ)⁻¹ + ((p : ℝ)⁻¹) / D := fun p hp ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hprime p hp).pos
      have h1 : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
      calc ((D + ((p : ℝ) - 1) / (p : ℝ)) / D) / (p : ℝ)
          ≤ ((D + 1) / D) / (p : ℝ) := by gcongr
        _ = (p : ℝ)⁻¹ + ((p : ℝ)⁻¹) / D := by field_simp [hD_pos.ne', hp_pos.ne']
    calc ∑ p ∈ S, ((D + ((p : ℝ) - 1) / (p : ℝ)) / D) / (p : ℝ)
        ≤ ∑ p ∈ S, ((p : ℝ)⁻¹ + ((p : ℝ)⁻¹) / D) := Finset.sum_le_sum hpt
      _ = D + D / D := by rw [Finset.sum_add_distrib, ← Finset.sum_div]
      _ = D + 1 := by rw [div_self hD_pos.ne']
  calc (∑ p ∈ S, ((D + ((p : ℝ) - 1) / (p : ℝ)) / D) / (p : ℝ)) / D
      ≤ (D + 1) / D := div_le_div_of_nonneg_right hnum_le hD_pos.le
    _ = 1 + D⁻¹ := by field_simp [hD_pos.ne']

/-- Pairwise coprimality defect bound for almost-prime product sets:
for sufficiently small $\delta > 0$, if $I_1, \dots, I_k$ are pairwise disjoint intervals with
$a_\ell \ge e^e$ and $\log\log b_\ell - \log\log a_\ell \ge k \delta^{-41/10}$, then
$\mathcal{P}'$ is nonempty and $\gamma(\mathcal{P}') \le \delta^{81/20}$. -/
theorem coprimality_lem :
    ∃ δ₀ > 0, ∀ {δ : ℝ} {k : ℕ} {a b : Fin k → ℕ},
      0 < δ → δ ≤ δ₀ → 1 ≤ k →
      Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))) →
      (∀ ℓ, Real.exp (Real.exp 1) ≤ (a ℓ : ℝ)) →
      (∀ ℓ, (k : ℝ) * δ ^ (-(41 / 10 : ℝ)) ≤
        Real.log (Real.log (b ℓ : ℝ)) - Real.log (Real.log (a ℓ : ℝ))) →
      (almostPrimeSet a b).Nonempty ∧
        coprimeDefect (almostPrimeSet a b) ≤ δ ^ (81 / 20 : ℝ) := by
  let δ₀ : ℝ := (1 / 10 : ℝ) ^ (20 : ℕ)
  refine ⟨δ₀, by positivity, fun {δ k a b} hδ0 hδ_le hk hdisj ha hlog ↦ ?_⟩
  let mcP : Fin k → Finset ℕ := fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)
  have hδ_le_tenth : δ ≤ 1 / 10 := hδ_le.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : 1 ≤ 20)).trans_eq (by norm_num))
  have hδ_neg41_ge : (10000 : ℝ) ≤ δ ^ (-(41 / 10 : ℝ)) := by
    have h1 : (1 / 10 : ℝ) ^ (-(41 / 10 : ℝ)) ≤ δ ^ (-(41 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδ0 hδ_le_tenth (by norm_num)
    have h2 : (10000 : ℝ) ≤ (1 / 10 : ℝ) ^ (-(41 / 10 : ℝ)) := by
      have heq : (1 / 10 : ℝ) ^ (-(41 / 10 : ℝ)) = (10 : ℝ) ^ (41 / 10 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      rw [heq, show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h2.trans h1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS_ge : ∀ ℓ,
      (1 / 2 : ℝ) * ((k : ℝ) * δ ^ (-(41 / 10 : ℝ))) ≤ ∑ p ∈ mcP ℓ, ((p : ℝ)⁻¹) := fun ℓ ↦
    sum_primeIntervalSet_inv_ge (ha ℓ) (by nlinarith) (hlog ℓ)
  have hmcP_ne : ∀ ℓ, (mcP ℓ).Nonempty := fun ℓ ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hS_ge ℓ; rw [hemp, Finset.sum_empty] at h0
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) * ((k : ℝ) * δ ^ (-(41 / 10 : ℝ))) by positivity]
  have halmost_ne : (almostPrimeSet a b).Nonempty := by
    rw [almostPrimeSet_def]; exact (Fintype.piFinset_nonempty.mpr hmcP_ne).image _
  refine ⟨halmost_ne, ?_⟩
  have halmost_pos : ∀ n ∈ almostPrimeSet a b, 1 ≤ n := fun n hn ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_almostPrimeSet.mp hn
    exact Finset.prod_pos fun ℓ _ ↦ (mem_primeIntervalSet.mp (hp ℓ)).2.2.pos
  have hdisj_mcP : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (mcP ℓ₁) (mcP ℓ₂)) := by
    intro ℓ₁ ℓ₂ hne; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨h1a, h1b, _⟩ := mem_primeIntervalSet.mp hp₁
    obtain ⟨h2a, h2b, _⟩ := mem_primeIntervalSet.mp hp₂
    exact Set.disjoint_left.mp (hdisj hne) ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  have hdef : coprimeDefect (almostPrimeSet a b) =
      (logAvg (almostPrimeSet a b) (fun n ↦
        logAvg (almostPrimeSet a b) (fun n' ↦ ((Nat.gcd n n' : ℝ) : ℂ)))).re - 1 := by
    rw [coprimeDefect_def]
    have hsub_in : ∀ n : ℕ,
        logAvg (almostPrimeSet a b) (fun n' ↦ (((Nat.gcd n n' : ℝ) - 1 : ℝ) : ℂ)) =
          logAvg (almostPrimeSet a b) (fun n' ↦ ((Nat.gcd n n' : ℝ) : ℂ)) - 1 := fun n ↦ by
      simp_rw [Complex.ofReal_sub, Complex.ofReal_one]
      rw [logAvg_sub, logAvg_const halmost_ne halmost_pos (1 : ℂ)]
    simp_rw [hsub_in]
    rw [logAvg_sub, logAvg_const halmost_ne halmost_pos (1 : ℂ), Complex.sub_re, Complex.one_re]
  have hprod_eq :
      logAvg (almostPrimeSet a b) (fun n ↦
          logAvg (almostPrimeSet a b) (fun n' ↦ ((Nat.gcd n n' : ℝ) : ℂ))) =
        ∏ ℓ, logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ))) := by
    rw [logAvg_almostPrimeSet_eq_iterLogAvg hdisj]
    have h2 : ∀ p : Fin k → ℕ,
        logAvg (almostPrimeSet a b) (fun n' ↦ ((Nat.gcd (∏ ℓ, p ℓ) n' : ℝ) : ℂ)) =
          iterLogAvg mcP (fun q ↦ ((Nat.gcd (∏ ℓ, p ℓ) (∏ ℓ, q ℓ) : ℝ) : ℂ)) :=
      fun p ↦ logAvg_almostPrimeSet_eq_iterLogAvg hdisj _
    simp_rw [h2, ← iterLogAvg_prod_pair mcP (fun _ p q ↦ ((Nat.gcd p q : ℝ) : ℂ))]
    symm; rw [← sub_eq_zero, ← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
    rw [← iterLogAvg_sub]
    refine norm_iterLogAvg_le mcP (fun ℓ p hp ↦ (mem_primeIntervalSet.mp hp).2.2.pos) _
      le_rfl fun p hp ↦ ?_
    rw [← iterLogAvg_sub]
    refine norm_iterLogAvg_le mcP (fun ℓ q hq ↦ (mem_primeIntervalSet.mp hq).2.2.pos) _
      le_rfl fun q hq ↦ ?_
    have hgcd := gcd_prod_piFinset_of_disjoint_primes
      (fun ℓ r hr ↦ (mem_primeIntervalSet.mp hr).2.2) hdisj_mcP hp hq
    rw [hgcd, Nat.cast_prod, Complex.ofReal_prod, sub_self, norm_zero]
  have hre_prod :
      (∏ ℓ, logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re =
        ∏ ℓ, (logAvg (mcP ℓ) (fun p ↦
          logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re := by
    have hprod_cast :
        (∏ ℓ, logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))) =
          ∏ ℓ, (((logAvg (mcP ℓ) (fun p ↦
            logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun ℓ _ ↦ logAvg_double_ofReal_eq_re (mcP ℓ) (mcP ℓ) _
    rw [hprod_cast, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hdef, hprod_eq, hre_prod]
  let x : ℝ := 2 * δ ^ (41 / 10 : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hterm_le : ∀ ℓ,
      (logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re ≤
        1 + x / (k : ℝ) := fun ℓ ↦ by
    have h1 := logAvg_prime_gcd_le (fun p hp ↦ (mem_primeIntervalSet.mp hp).2.2) (hmcP_ne ℓ)
    have hposL : 0 < (1 / 2 : ℝ) * ((k : ℝ) * δ ^ (-(41 / 10 : ℝ))) := by positivity
    have hinv : (∑ p ∈ mcP ℓ, ((p : ℝ)⁻¹))⁻¹ ≤ x / (k : ℝ) := by
      refine (inv_anti₀ hposL (hS_ge ℓ)).trans_eq ?_
      dsimp [x]; rw [mul_inv, mul_inv, Real.rpow_neg hδ0.le, inv_inv]; field_simp [hk_pos.ne']
    linarith
  have hterm_nn : ∀ ℓ,
      0 ≤ (logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re := by
    intro ℓ; rw [logAvg_double_ofReal_re]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hprod_le :
      (∏ ℓ, (logAvg (mcP ℓ) (fun p ↦ logAvg (mcP ℓ) (fun q ↦ ((Nat.gcd p q : ℝ) : ℂ)))).re) ≤
        (1 + x / (k : ℝ)) ^ k :=
    (Finset.prod_le_prod₀ (fun ℓ _ ↦ hterm_nn ℓ) (fun ℓ _ ↦ hterm_le ℓ)).trans_eq (by simp)
  have hexp_k : (1 + x / (k : ℝ)) ^ k ≤ Real.exp x := by
    calc (1 + x / (k : ℝ)) ^ k ≤ (Real.exp (x / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / (k : ℝ))]) k
      _ = Real.exp x := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk_pos.ne']
  have hx_le_half : x ≤ 1 / 2 := by
    have hpow := Real.rpow_le_rpow hδ0.le hδ_le_tenth (by norm_num : (0 : ℝ) ≤ 41 / 10)
    have h10 : (1 / 10 : ℝ) ^ (41 / 10 : ℝ) ≤ (1 / 10 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h10; dsimp [x]; linarith
  have hexp_sub : Real.exp x - 1 ≤ 2 * x := by
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x = (-x + 1) * Real.exp x := by ring
        _ ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    linarith [le_of_mul_le_mul_left (hmul.trans hquad) (by linarith : 0 < 1 - x)]
  have h2x_le : 2 * x ≤ δ ^ (81 / 20 : ℝ) := by
    have hsplit : δ ^ (41 / 10 : ℝ) = δ ^ (1 / 20 : ℝ) * δ ^ (81 / 20 : ℝ) := by
      rw [← Real.rpow_add hδ0]; norm_num
    have hδ20 : δ ^ (1 / 20 : ℝ) ≤ 1 / 10 := by
      calc δ ^ (1 / 20 : ℝ) ≤ δ₀ ^ (1 / 20 : ℝ) := Real.rpow_le_rpow hδ0.le hδ_le (by norm_num)
        _ = 1 / 10 := by
            dsimp [δ₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h81_pos : 0 < δ ^ (81 / 20 : ℝ) := Real.rpow_pos_of_pos hδ0 _
    dsimp [x]; rw [hsplit]; nlinarith
  linarith

private lemma logAvg_dvd_indicator_le {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    (logAvg (intervalIcc N) (fun n ↦ (if d ∣ n then (1 : ℂ) else 0))).re ≤ (d : ℝ)⁻¹ := by
  have hrew : (fun n : ℕ ↦ (if d ∣ n then (1 : ℂ) else 0)) =
      fun n : ℕ ↦ (((if d ∣ n then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    ext n; split_ifs <;> simp
  rw [hrew, logAvg_ofReal_re_eq]
  have hden_pos : 0 < ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) :=
    Finset.sum_pos (fun n hn ↦ by have := (mem_intervalIcc.mp hn).1; positivity)
      (intervalIcc_nonempty_iff.mpr hN)
  rw [div_le_iff₀ hden_pos]
  have hnum : ∑ n ∈ intervalIcc N, (if d ∣ n then (1 : ℝ) else 0) / (n : ℝ) =
      (d : ℝ)⁻¹ * ∑ m ∈ intervalIcc (N / d), ((m : ℝ)⁻¹) := by
    have hite : ∀ n : ℕ, (if d ∣ n then (1 : ℝ) else 0) / (n : ℝ) =
        if d ∣ n then (n : ℝ)⁻¹ else 0 := fun n ↦ by split_ifs <;> simp [one_div]
    simp_rw [hite, ← Finset.sum_filter (p := (d ∣ ·)), Finset.mul_sum]
    refine Finset.sum_bij (fun n _ ↦ n / d) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h12 ↦ ?_)
      (fun m hm ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_filter, mem_intervalIcc] at hn
      exact mem_intervalIcc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd,
        Nat.div_le_div_right hn.1.2⟩
    · rw [Finset.mem_filter] at hn₁ hn₂
      calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hn₁.2).symm
        _ = d * (n₂ / d) := by rw [h12]
        _ = n₂ := Nat.mul_div_cancel' hn₂.2
    · rw [mem_intervalIcc] at hm
      refine ⟨d * m, Finset.mem_filter.mpr ⟨mem_intervalIcc.mpr ⟨Nat.mul_pos hd hm.1,
        (Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d m⟩,
        Nat.mul_div_cancel_left m hd⟩
    · rw [Finset.mem_filter] at hn
      have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hn.2).symm
      rw [hcast, mul_inv]
  rw [hnum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.div_le_self N d)) fun _ _ _ ↦ by positivity

private lemma logAvg_ofReal_mono (S : Finset ℕ) {f g : ℕ → ℝ}
    (hfg : ∀ n ∈ S, f n ≤ g n) :
    (logAvg S (fun n ↦ (f n : ℂ))).re ≤ (logAvg S (fun n ↦ (g n : ℂ))).re := by
  rw [logAvg_ofReal_re_eq, logAvg_ofReal_re_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  exact div_le_div_of_nonneg_right (hfg n hn) (Nat.cast_nonneg n)

/-- Quantitative bound on `\label{eq302}` replacing $\mathbf{1}_{[p_1, p_2] \mid n}$ by
$\mathbf{1}_{p_1 p_2 \mid n}$ in terms of `coprimeDefect S`. -/
theorem logAvg_lcm_sub_mul_dvd_le {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hSpos : ∀ p ∈ S, 1 ≤ p) :
    (logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦
      ((((p₁ * p₂ : ℕ) : ℝ) *
        |(if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) -
          (if p₁ * p₂ ∣ n then (1 : ℝ) else 0)| : ℝ) : ℂ))))).re ≤
      2 * coprimeDefect S := by
  let Φ : ℕ → ℕ → ℝ := fun p₁ p₂ ↦ (logAvg (intervalIcc N) (fun n ↦
    ((((p₁ * p₂ : ℕ) : ℝ) * |(if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) -
      (if p₁ * p₂ ∣ n then (1 : ℝ) else 0)| : ℝ) : ℂ))).re
  have hpt_n : ∀ p₁ ∈ S, ∀ p₂ ∈ S, Φ p₁ p₂ ≤ 2 * ((Nat.gcd p₁ p₂ : ℝ) - 1) := by
    intro p₁ hp₁ p₂ hp₂
    have hp1 : 1 ≤ p₁ := hSpos p₁ hp₁; have hp2 : 1 ≤ p₂ := hSpos p₂ hp₂
    by_cases hcop : Nat.gcd p₁ p₂ = 1
    · have hlcm : Nat.lcm p₁ p₂ = p₁ * p₂ := Nat.Coprime.lcm_eq_mul hcop
      dsimp [Φ]; simp [hlcm, hcop, logAvg_def]
    · have hgcd_ge2 : 2 ≤ Nat.gcd p₁ p₂ := by
        have := Nat.gcd_pos_of_pos_left p₂ hp1; omega
      have hlcm_pos : 1 ≤ Nat.lcm p₁ p₂ :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have habs_le : ∀ n ∈ intervalIcc N,
          ((p₁ * p₂ : ℕ) : ℝ) *
            |(if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) -
              (if p₁ * p₂ ∣ n then (1 : ℝ) else 0)| ≤
          ((p₁ * p₂ : ℕ) : ℝ) * (if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) := by
        intro n _; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases hm : p₁ * p₂ ∣ n
        · simp [dvd_trans (Nat.lcm_dvd_mul p₁ p₂) hm, hm]
        · by_cases hl : Nat.lcm p₁ p₂ ∣ n <;> simp [hl, hm]
      have h1 := logAvg_ofReal_mono (intervalIcc N) habs_le
      have hpull : (logAvg (intervalIcc N) (fun n ↦
          ((((p₁ * p₂ : ℕ) : ℝ) * (if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) : ℝ) : ℂ))).re =
          ((p₁ * p₂ : ℕ) : ℝ) *
            (logAvg (intervalIcc N) (fun n ↦ if Nat.lcm p₁ p₂ ∣ n then (1 : ℂ) else 0)).re := by
        have hfun : (fun n : ℕ ↦
            ((((p₁ * p₂ : ℕ) : ℝ) * (if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) : ℝ) : ℂ)) =
            fun n : ℕ ↦ (((p₁ * p₂ : ℕ) : ℝ) : ℂ) *
              (if Nat.lcm p₁ p₂ ∣ n then (1 : ℂ) else 0) := by
          ext n; split_ifs <;> simp
        rw [hfun, logAvg_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hprod_lcm : ((p₁ * p₂ : ℕ) : ℝ) * (Nat.lcm p₁ p₂ : ℝ)⁻¹ = (Nat.gcd p₁ p₂ : ℝ) := by
        have hgl : (Nat.gcd p₁ p₂ : ℝ) * (Nat.lcm p₁ p₂ : ℝ) = ((p₁ * p₂ : ℕ) : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm p₁ p₂
        rw [← hgl, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr (by omega))]
      have hgcd2 : (Nat.gcd p₁ p₂ : ℝ) ≤ 2 * ((Nat.gcd p₁ p₂ : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (Nat.gcd p₁ p₂ : ℝ) := by exact_mod_cast hgcd_ge2
        linarith
      calc Φ p₁ p₂ ≤ ((p₁ * p₂ : ℕ) : ℝ) *
              (logAvg (intervalIcc N) (fun n ↦ if Nat.lcm p₁ p₂ ∣ n then (1 : ℂ) else 0)).re := by
            dsimp [Φ]; rwa [hpull] at h1
        _ ≤ ((p₁ * p₂ : ℕ) : ℝ) * (Nat.lcm p₁ p₂ : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (logAvg_dvd_indicator_le hN hlcm_pos) (Nat.cast_nonneg _)
        _ = (Nat.gcd p₁ p₂ : ℝ) := hprod_lcm
        _ ≤ 2 * ((Nat.gcd p₁ p₂ : ℝ) - 1) := hgcd2
  have hrew : logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ logAvg (intervalIcc N) (fun n ↦
      ((((p₁ * p₂ : ℕ) : ℝ) * |(if Nat.lcm p₁ p₂ ∣ n then (1 : ℝ) else 0) -
        (if p₁ * p₂ ∣ n then (1 : ℝ) else 0)| : ℝ) : ℂ)))) =
      logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ (Φ p₁ p₂ : ℂ))) :=
    congrArg (logAvg S) (funext fun p₁ ↦ congrArg (logAvg S) (funext fun p₂ ↦
      logAvg_ofReal_eq_re (intervalIcc N) _))
  rw [hrew]
  refine (logAvg_double_ofReal_mono S S hpt_n).trans_eq ?_
  have hcongr : (fun p₁ ↦ logAvg S (fun p₂ ↦ ((2 * ((Nat.gcd p₁ p₂ : ℝ) - 1) : ℝ) : ℂ))) =
      fun p₁ ↦ logAvg S (fun p₂ ↦ (2 : ℂ) * (((Nat.gcd p₁ p₂ : ℝ) - 1 : ℝ) : ℂ)) :=
    funext fun p₁ ↦ congrArg (logAvg S) (funext fun p₂ ↦ by push_cast; rfl)
  rw [hcongr]; simp_rw [logAvg_const_mul]
  rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, ← coprimeDefect_def]

/-- Logarithmic density of non-coprime pairs is bounded by `coprimeDefect S`. -/
theorem logAvg_gcd_ne_one_re_le {S : Finset ℕ} (hSpos : ∀ p ∈ S, 1 ≤ p) :
    (logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦
      if Nat.gcd p₁ p₂ ≠ 1 then (1 : ℂ) else 0))).re ≤ coprimeDefect S := by
  have hL : (fun p₁ ↦ logAvg S (fun p₂ ↦ if Nat.gcd p₁ p₂ ≠ 1 then (1 : ℂ) else 0)) =
      fun p₁ ↦ logAvg S (fun p₂ ↦ (((if Nat.gcd p₁ p₂ ≠ 1 then (1 : ℝ) else 0) : ℝ) : ℂ)) :=
    funext fun p₁ ↦ congrArg (logAvg S) (funext fun p₂ ↦ by split_ifs <;> simp)
  rw [coprimeDefect_def, hL]
  refine logAvg_double_ofReal_mono S S fun p₁ hp₁ p₂ hp₂ ↦ ?_
  by_cases hne : Nat.gcd p₁ p₂ ≠ 1
  · have hpos : 1 ≤ Nat.gcd p₁ p₂ := Nat.gcd_pos_of_pos_left p₂ (hSpos p₁ hp₁)
    have hge2 : (2 : ℝ) ≤ (Nat.gcd p₁ p₂ : ℝ) := by exact_mod_cast (by omega : 2 ≤ Nat.gcd p₁ p₂)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]; linarith
  · push Not at hne; simp [hne]

/-- Norm bound for restricting a $1$-bounded double logarithmic average to non-coprime pairs. -/
theorem norm_logAvg_gcd_ne_one_le {S : Finset ℕ} (hSpos : ∀ p ∈ S, 1 ≤ p)
    {F : ℕ → ℕ → ℂ} (hF : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ‖F p₁ p₂‖ ≤ 1) :
    ‖logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦
      if Nat.gcd p₁ p₂ ≠ 1 then F p₁ p₂ else 0))‖ ≤ coprimeDefect S := by
  by_cases hS : S = ∅
  · subst hS; simp [coprimeDefect_def]
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let D : ℝ := ∑ p ∈ S, ((p : ℝ)⁻¹)
  have hD_pos : 0 < D := Finset.sum_pos (fun p hp ↦ by have := hSpos p hp; positivity) hSne
  have hden : ∑ p ∈ S, ((p : ℂ)⁻¹) = (D : ℂ) := by dsimp [D]; push_cast; rfl
  let ind : ℕ → ℕ → ℝ := fun p₁ p₂ ↦ if Nat.gcd p₁ p₂ ≠ 1 then 1 else 0
  have hind_cast : ∀ p₁ : ℕ, (fun p₂ : ℕ ↦ if Nat.gcd p₁ p₂ ≠ 1 then (1 : ℂ) else 0) =
      fun p₂ ↦ (ind p₁ p₂ : ℂ) := fun p₁ ↦ funext fun p₂ ↦ by dsimp [ind]; split_ifs <;> simp
  have hin_norm : ∀ p₁ ∈ S,
      ‖logAvg S (fun p₂ ↦ if Nat.gcd p₁ p₂ ≠ 1 then F p₁ p₂ else 0)‖ ≤
        (logAvg S (fun p₂ ↦ (ind p₁ p₂ : ℂ))).re := fun p₁ hp₁ ↦ by
    rw [logAvg_ofReal_re_eq, logAvg_def, hden, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hD_pos.le]
    refine div_le_div_of_nonneg_right
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ ↦ ?_)) hD_pos.le
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p₂)
    by_cases hgcd : Nat.gcd p₁ p₂ = 1
    · simp [ind, hgcd]
    · simp [ind, hgcd, hF p₁ hp₁ p₂ hp₂]
  have hout :
      ‖logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ if Nat.gcd p₁ p₂ ≠ 1 then F p₁ p₂ else 0))‖ ≤
        (logAvg S (fun p₁ ↦ logAvg S (fun p₂ ↦ (ind p₁ p₂ : ℂ)))).re := by
    rw [logAvg_double_ofReal_re, logAvg_def, hden, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hD_pos.le]
    have hpull : ∀ p₁ : ℕ, (∑ p₂ ∈ S, ind p₁ p₂ / (p₂ : ℝ)) / D / (p₁ : ℝ) =
        ((∑ p₂ ∈ S, ind p₁ p₂ / (p₂ : ℝ)) / (p₁ : ℝ)) / D :=
      fun p₁ ↦ div_right_comm _ D (p₁ : ℝ)
    rw [show (∑ p₁ ∈ S, (∑ p₂ ∈ S, ind p₁ p₂ / (p₂ : ℝ)) / (p₁ : ℝ)) / (D * D) =
        (∑ p₁ ∈ S, ((∑ p₂ ∈ S, ind p₁ p₂ / (p₂ : ℝ)) / D) / (p₁ : ℝ)) / D by
      simp_rw [hpull, ← Finset.sum_div, div_div]]
    refine div_le_div_of_nonneg_right
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ ↦ ?_)) hD_pos.le
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      ((hin_norm p₁ hp₁).trans_eq (logAvg_ofReal_re_eq S (ind p₁))) (Nat.cast_nonneg p₁)
  refine hout.trans ?_; simp_rw [← hind_cast]; exact logAvg_gcd_ne_one_re_le hSpos

/-! ### 3. Subdyadic Foliation of Almost-Prime Sets -/

/-- Number of geometric subdyadic steps dividing $[a, b]$ with step factor near
$1 + \frac{7}{32k}$. -/
noncomputable def subdyadicSteps (k a b : ℕ) : ℕ :=
  ⌈Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / Real.log (1 + 7 / (32 * (k : ℝ)))⌉₊

/-- Geometric partition endpoints $M_{\ell, j}$ for $0 \le j \le s_\ell$, clipped to $a$ at
$j = 0$ and $b + 1$ at $j = s_\ell$. -/
noncomputable def subdyadicPoint (k a b j : ℕ) : ℕ :=
  if j = 0 then a
  else if subdyadicSteps k a b ≤ j then b + 1
  else ⌊(a : ℝ) * (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ^ ((j : ℝ) / (subdyadicSteps k a b : ℝ))⌋₊

/-- Relative subdyadic step width $\eta_{\ell, j} = (M_{\ell, j+1} - M_{\ell, j}) / M_{\ell, j}$. -/
noncomputable def subdyadicEta (k a b j : ℕ) : ℝ :=
  ((subdyadicPoint k a b (j + 1) - subdyadicPoint k a b j : ℕ) : ℝ) / (subdyadicPoint k a b j : ℝ)

/-- Prime slice in the $j$-th subdyadic block $[M_{\ell, j}, M_{\ell, j+1})$. -/
noncomputable def subdyadicPrimeBlock (k a b j : ℕ) : Finset ℕ :=
  (Finset.Ico (subdyadicPoint k a b j) (subdyadicPoint k a b (j + 1))).filter Nat.Prime

/-- Subdyadic almost-prime product block $\mathcal{P}'_{\vec{j}}$. -/
noncomputable def almostPrimeSubblock {k : ℕ} (a b j : Fin k → ℕ) : Finset ℕ :=
  (Fintype.piFinset fun ℓ ↦ subdyadicPrimeBlock k (a ℓ) (b ℓ) (j ℓ)).image (fun p ↦ ∏ ℓ, p ℓ)

theorem subdyadicPrimeBlock_def (k a b j : ℕ) :
    subdyadicPrimeBlock k a b j =
      (Finset.Ico (subdyadicPoint k a b j) (subdyadicPoint k a b (j + 1))).filter Nat.Prime := by
  rfl

theorem almostPrimeSubblock_def {k : ℕ} (a b j : Fin k → ℕ) :
    almostPrimeSubblock a b j =
      (Fintype.piFinset fun ℓ ↦ subdyadicPrimeBlock k (a ℓ) (b ℓ) (j ℓ)).image
        (fun p ↦ ∏ ℓ, p ℓ) := by
  rfl

private lemma exp_one_fourth_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  by_contra! hge
  have h4 := pow_le_pow_left₀ (by norm_num) hge 4
  rw [← Real.exp_nat_mul] at h4; norm_num at h4
  linarith [Real.exp_one_lt_d9]

private lemma log_one_add_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 7 / 32) :
    (32 / 39 : ℝ) * t ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]⟩
  have hpos : 0 < 1 + t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have h1 : (32 / 39 : ℝ) * t ≤ t / (1 + t) := by rw [le_div_iff₀ hpos]; nlinarith
  have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [hpos.ne']; ring
  linarith

private noncomputable def subdyadicGeom (a b s j : ℕ) : ℝ :=
  (a : ℝ) * (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ^ ((j : ℝ) / (s : ℝ))

private lemma subdyadicSteps_ge_seven {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : 4 * a ≤ b) :
    7 ≤ subdyadicSteps k a b := by
  let t : ℝ := 7 / (32 * (k : ℝ))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 7 / 32 := by
    dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog1t_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlog1t_le : Real.log (1 + t) ≤ 7 / 32 :=
    (log_one_add_bounds ht_pos ht_le).2.trans ht_le
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hratio_ge4 : (4 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos]; exact_mod_cast (by omega : 4 * a ≤ b + 1)
  have hlog4_ge : (11 / 8 : ℝ) < Real.log 4 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hlog_gt : (6 : ℝ) < Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / Real.log (1 + t) := by
    have hlog_ge : Real.log 4 ≤ Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) :=
      Real.log_le_log (by norm_num) hratio_ge4
    rw [lt_div_iff₀ hlog1t_pos]
    nlinarith
  have hceil : (6 : ℝ) < (subdyadicSteps k a b : ℝ) :=
    hlog_gt.trans_le (Nat.le_ceil _)
  have hnat : 6 < subdyadicSteps k a b := by exact_mod_cast hceil
  omega

private lemma subdyadicPoint_zero (k a b : ℕ) : subdyadicPoint k a b 0 = a := by
  simp [subdyadicPoint]

private lemma subdyadicPoint_steps {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : 4 * a ≤ b) :
    subdyadicPoint k a b (subdyadicSteps k a b) = b + 1 := by
  have hs := subdyadicSteps_ge_seven hk ha hab
  simp [subdyadicPoint, show subdyadicSteps k a b ≠ 0 by omega]

private lemma subdyadic_geom_bounds {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hab : 4 * a ≤ b)
    {j : ℕ} (hj : j ≤ subdyadicSteps k a b) :
    (subdyadicPoint k a b j : ℝ) ≤ subdyadicGeom a b (subdyadicSteps k a b) j ∧
      subdyadicGeom a b (subdyadicSteps k a b) j - 1 < (subdyadicPoint k a b j : ℝ) ∧
      a ≤ subdyadicPoint k a b j := by
  let s := subdyadicSteps k a b
  have hs7 := subdyadicSteps_ge_seven hk ha hab
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hratio_ge4 : (4 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos]; exact_mod_cast (by omega : 4 * a ≤ b + 1)
  have hfR_ge_a : (a : ℝ) ≤ subdyadicGeom a b s j := by
    dsimp [subdyadicGeom]
    have h1 : (1 : ℝ) ≤ (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ^ ((j : ℝ) / (s : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  rcases eq_or_ne j 0 with rfl | hj0
  · have h0 : subdyadicGeom a b s 0 = (a : ℝ) := by simp [subdyadicGeom]
    rw [subdyadicPoint_zero, h0]; exact ⟨le_rfl, by linarith, le_rfl⟩
  · rcases eq_or_lt_of_le hj with rfl | hjs
    · have hs_eq : subdyadicGeom a b s s = ((b + 1 : ℕ) : ℝ) := by
        dsimp [subdyadicGeom]
        rw [div_self (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, mul_div_cancel₀ _ ha_pos.ne']
      rw [subdyadicPoint_steps hk ha hab, hs_eq]
      exact ⟨le_rfl, by linarith, by omega⟩
    · have hfl : subdyadicPoint k a b j = ⌊subdyadicGeom a b s j⌋₊ := by
        dsimp [subdyadicPoint, subdyadicGeom]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hjs)]
      rw [hfl]
      exact ⟨Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one (subdyadicGeom a b s j)],
        Nat.le_floor hfR_ge_a⟩

private lemma subdyadicEta_bounds {k a b : ℕ} (hk : 1 ≤ k) (ha : 64 * k ^ 2 ≤ a) (hab : 4 * a ≤ b)
    {j : ℕ} (hj : j < subdyadicSteps k a b) :
    1 / (8 * (k : ℝ)) ≤ subdyadicEta k a b j ∧
      subdyadicEta k a b j ≤ 1 / (4 * (k : ℝ)) ∧
      subdyadicPoint k a b j < subdyadicPoint k a b (j + 1) := by
  let s := subdyadicSteps k a b
  let t : ℝ := 7 / (32 * (k : ℝ))
  have ha1 : 1 ≤ a := by nlinarith
  have hs7 := subdyadicSteps_ge_seven hk ha1 hab
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 7 / 32 := by
    dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog1t_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlog1t_bds := log_one_add_bounds ht_pos ht_le
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hbase_pos : 0 < ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by positivity
  let r : ℝ := (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ^ ((s : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hbase_pos _
  have hlog_r : Real.log r = Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / (s : ℝ) := by
    dsimp [r]; rw [Real.log_rpow hbase_pos, inv_mul_eq_div]
  have hstep_hi : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / (s : ℝ) ≤ Real.log (1 + t) := by
    have hceil := Nat.le_ceil (Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / Real.log (1 + t))
    rw [div_le_iff₀ hlog1t_pos] at hceil
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s)), mul_comm]; exact hceil
  have hr_hi : r ≤ 1 + 7 / (32 * (k : ℝ)) :=
    (Real.log_le_log_iff hr_pos (by linarith)).mp (hlog_r ▸ hstep_hi)
  have hlog_nn : 0 ≤ Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) :=
    Real.log_nonneg (by rw [one_le_div ha_pos]; exact_mod_cast (by omega : a ≤ b + 1))
  have hs_lt : (s : ℝ) < Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / Real.log (1 + t) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog_nn hlog1t_pos.le)
  have hs_ge7r : (7 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs7
  have hs_ratio_lo : (6 / 7 : ℝ) * Real.log (1 + t) ≤
      Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / (s : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < s))]
    have h67 : (6 / 7 : ℝ) * (s : ℝ) <
        Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) / Real.log (1 + t) := by linarith
    linarith [(lt_div_iff₀ hlog1t_pos).mp h67]
  have hr_lo : 1 + 9 / (64 * (k : ℝ)) ≤ r := by
    have h1 : (6 / 7 : ℝ) * Real.log (1 + t) ≤ Real.log r := hlog_r ▸ hs_ratio_lo
    have hr_exp : 1 + (6 / 7 : ℝ) * Real.log (1 + t) ≤ r := by
      linarith [Real.add_one_le_exp (Real.log r), Real.exp_log hr_pos]
    have hlo_t : (6 / 7 : ℝ) * ((32 / 39 : ℝ) * t) ≤ (6 / 7 : ℝ) * Real.log (1 + t) := by
      gcongr; exact hlog1t_bds.1
    have hfrac : 9 / (64 * (k : ℝ)) ≤ (6 / 7 : ℝ) * ((32 / 39 : ℝ) * t) := by
      dsimp [t]
      have hconst : (9 / 64 : ℝ) ≤ (6 / 7 : ℝ) * ((32 / 39 : ℝ) * (7 / 32 : ℝ)) := by norm_num
      calc 9 / (64 * (k : ℝ)) = (9 / 64 : ℝ) * (k : ℝ)⁻¹ := by ring
        _ ≤ ((6 / 7 : ℝ) * ((32 / 39 : ℝ) * (7 / 32 : ℝ))) * (k : ℝ)⁻¹ := by gcongr
        _ = (6 / 7 : ℝ) * ((32 / 39 : ℝ) * (7 / (32 * (k : ℝ)))) := by ring
    linarith
  have hfR_step : subdyadicGeom a b s (j + 1) = r * subdyadicGeom a b s j := by
    dsimp [subdyadicGeom, r]
    rw [show ((j + 1 : ℕ) : ℝ) / (s : ℝ) = (j : ℝ) / (s : ℝ) + (s : ℝ)⁻¹ by push_cast; ring,
      Real.rpow_add hbase_pos]
    ring
  obtain ⟨hMj_le, hMj_gt, hMj_a⟩ := subdyadic_geom_bounds hk ha1 hab hj.le
  obtain ⟨hMj1_le, hMj1_gt, _⟩ := subdyadic_geom_bounds hk ha1 hab (Nat.succ_le_of_lt hj)
  have hMj_pos : (0 : ℝ) < subdyadicPoint k a b j := by
    have : (a : ℝ) ≤ (subdyadicPoint k a b j : ℝ) := by exact_mod_cast hMj_a
    linarith
  have hfR_pos : 0 < subdyadicGeom a b s j := lt_of_lt_of_le hMj_pos hMj_le
  have hdiff_hi : (subdyadicPoint k a b (j + 1) : ℝ) - (subdyadicPoint k a b j : ℝ) ≤
      (7 / (32 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) + 2 := by
    have h1 := mul_le_mul hr_hi
      (by linarith : subdyadicGeom a b s j ≤ (subdyadicPoint k a b j : ℝ) + 1)
      hfR_pos.le (by positivity)
    have h2 : 7 / (32 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    rw [hfR_step] at hMj1_le; linarith
  have hdiff_lo : (9 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) - 1 ≤
      (subdyadicPoint k a b (j + 1) : ℝ) - (subdyadicPoint k a b j : ℝ) := by
    have h1 := mul_le_mul hr_lo hMj_le hMj_pos.le (by positivity)
    rw [hfR_step] at hMj1_gt; linarith
  have hM_64k : 64 * (k : ℝ) ≤ (subdyadicPoint k a b j : ℝ) := by
    have h1 : (64 : ℝ) * (k : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast ha
    have h2 : (a : ℝ) ≤ (subdyadicPoint k a b j : ℝ) := by exact_mod_cast hMj_a
    nlinarith
  have h64k_inv : (1 : ℝ) ≤ (1 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) := by
    rw [one_div_mul_eq_div, one_le_div (by positivity)]; exact hM_64k
  have hsub98 : (9 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) -
      (8 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) =
      (1 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) := by ring
  have hM_lt : subdyadicPoint k a b j < subdyadicPoint k a b (j + 1) := by
    have hpos8 : (0 : ℝ) < (8 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) := by positivity
    exact_mod_cast (sub_pos.mp (by linarith :
      (0 : ℝ) < (subdyadicPoint k a b (j + 1) : ℝ) - (subdyadicPoint k a b j : ℝ)))
  have heta_eq : subdyadicEta k a b j =
      ((subdyadicPoint k a b (j + 1) : ℝ) - (subdyadicPoint k a b j : ℝ)) /
        (subdyadicPoint k a b j : ℝ) := by
    dsimp [subdyadicEta]; rw [Nat.cast_sub hM_lt.le]
  refine ⟨?_, ?_, hM_lt⟩
  · rw [heta_eq, le_div_iff₀ hMj_pos]
    have hmul : (1 / (8 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) =
        (8 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) := by ring
    linarith
  · rw [heta_eq, div_le_iff₀ hMj_pos]
    have hmul : (1 / (4 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) =
        (7 / (32 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ) +
          2 * ((1 / (64 * (k : ℝ))) * (subdyadicPoint k a b j : ℝ)) := by ring
    linarith

private lemma subdyadicPoint_strictMonoOn {k a b : ℕ} (hk : 1 ≤ k) (ha : 64 * k ^ 2 ≤ a)
    (hab : 4 * a ≤ b) :
    StrictMonoOn (subdyadicPoint k a b) (Finset.range (subdyadicSteps k a b + 1)) := by
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction d with
  | zero => exact (subdyadicEta_bounds hk ha hab (by omega)).2.2
  | succ d ih =>
      exact (ih (by omega)).trans (subdyadicEta_bounds hk ha hab (by omega)).2.2

private lemma subdyadic_Icc_eq {k a b : ℕ} (hk : 1 ≤ k) (ha : 64 * k ^ 2 ≤ a) (hab : 4 * a ≤ b) :
    Finset.Icc a b =
      (Finset.range (subdyadicSteps k a b)).biUnion
        (fun j ↦ Finset.Ico (subdyadicPoint k a b j) (subdyadicPoint k a b (j + 1))) := by
  have ha1 : 1 ≤ a := by nlinarith
  have hs1 : 1 ≤ subdyadicSteps k a b := by have := subdyadicSteps_ge_seven hk ha1 hab; omega
  have hM0 := subdyadicPoint_zero k a b
  have hMs := subdyadicPoint_steps hk ha1 hab
  have hstrict := subdyadicPoint_strictMonoOn hk ha hab
  ext x; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hax, hxb⟩
    let S := (Finset.range (subdyadicSteps k a b)).filter (fun j ↦ subdyadicPoint k a b j ≤ x)
    have h0mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs1, by rwa [hM0]⟩
    let j₀ := S.max' ⟨0, h0mem⟩
    obtain ⟨hj₀_rng, hj₀_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0mem⟩)
    rw [Finset.mem_range] at hj₀_rng
    refine ⟨j₀, hj₀_rng, hj₀_le, ?_⟩
    by_cases hlast : j₀ + 1 = subdyadicSteps k a b
    · rw [hlast, hMs]; omega
    · by_contra! hge
      exact absurd (Finset.le_max' S (j₀ + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)) (by omega)
  · rintro ⟨j, hj, hlo, hhi⟩
    have ha_le : a ≤ subdyadicPoint k a b j := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
      · rw [hM0]
      · rw [← hM0]; exact (hstrict (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega)) hpos).le
    have hb_le : subdyadicPoint k a b (j + 1) ≤ b + 1 := by
      rw [← hMs]
      rcases eq_or_lt_of_le (by omega : j + 1 ≤ subdyadicSteps k a b) with hlast | hlt
      · rw [hlast]
      · exact (hstrict (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega)) hlt).le
    omega

private lemma subdyadic_pairwiseDisjoint {k a b : ℕ} (hk : 1 ≤ k) (ha : 64 * k ^ 2 ≤ a)
    (hab : 4 * a ≤ b) :
    (Finset.range (subdyadicSteps k a b) : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.Ico (subdyadicPoint k a b j) (subdyadicPoint k a b (j + 1))) := by
  have hstrict := subdyadicPoint_strictMonoOn hk ha hab
  have hle_of_lt : ∀ {u v : ℕ}, u < v → v < subdyadicSteps k a b →
      subdyadicPoint k a b (u + 1) ≤ subdyadicPoint k a b v := fun {u v} huv hv ↦ by
    rcases eq_or_lt_of_le (by omega : u + 1 ≤ v) with rfl | hlt2
    · exact le_rfl
    · exact (hstrict (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)) hlt2).le
  intro j₁ hj₁ j₂ hj₂ hne
  change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂; rw [Finset.mem_Ico] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hle_of_lt hlt hj₂; omega
  · have := hle_of_lt hlt hj₁; omega

/-- Properties of the geometric subdyadic partition of `[a, b]` (`1 ≤ k`, `64 * k ^ 2 ≤ a`,
`4 * a ≤ b`). -/
theorem subdyadic_interval_props {k a b : ℕ} (hk : 1 ≤ k) (ha : 64 * k ^ 2 ≤ a) (hab : 4 * a ≤ b) :
    1 ≤ subdyadicSteps k a b ∧
      subdyadicPoint k a b 0 = a ∧
      subdyadicPoint k a b (subdyadicSteps k a b) = b + 1 ∧
      StrictMonoOn (subdyadicPoint k a b) (Finset.range (subdyadicSteps k a b + 1)) ∧
      (∀ j < subdyadicSteps k a b,
        1 / (8 * (k : ℝ)) ≤ subdyadicEta k a b j ∧
          subdyadicEta k a b j ≤ 1 / (4 * (k : ℝ))) ∧
      (∀ j < subdyadicSteps k a b,
        ⌈(1 + subdyadicEta k a b j) * (subdyadicPoint k a b j : ℝ)⌉₊ =
          subdyadicPoint k a b (j + 1)) ∧
      (Finset.Icc a b =
        (Finset.range (subdyadicSteps k a b)).biUnion
          (fun j ↦ Finset.Ico (subdyadicPoint k a b j) (subdyadicPoint k a b (j + 1)))) ∧
      (Finset.range (subdyadicSteps k a b) : Set ℕ).PairwiseDisjoint
        (fun j ↦ Finset.Ico (subdyadicPoint k a b j) (subdyadicPoint k a b (j + 1))) := by
  have ha1 : 1 ≤ a := by nlinarith
  have hs1 : 1 ≤ subdyadicSteps k a b := by have := subdyadicSteps_ge_seven hk ha1 hab; omega
  refine ⟨hs1, subdyadicPoint_zero k a b, subdyadicPoint_steps hk ha1 hab,
    subdyadicPoint_strictMonoOn hk ha hab,
    fun j hj ↦ ⟨(subdyadicEta_bounds hk ha hab hj).1, (subdyadicEta_bounds hk ha hab hj).2.1⟩,
    fun j hj ↦ ?_, subdyadic_Icc_eq hk ha hab, subdyadic_pairwiseDisjoint hk ha hab⟩
  have hlt := (subdyadicEta_bounds hk ha hab hj).2.2
  have hM_pos : (0 : ℝ) < subdyadicPoint k a b j :=
    Nat.cast_pos.mpr (ha1.trans (subdyadic_geom_bounds hk ha1 hab hj.le).2.2)
  have heq : (1 + subdyadicEta k a b j) * (subdyadicPoint k a b j : ℝ) =
      (subdyadicPoint k a b (j + 1) : ℝ) := by
    dsimp [subdyadicEta]; rw [Nat.cast_sub hlt.le]; field_simp [hM_pos.ne']; ring
  rw [heq, Nat.ceil_natCast]

private lemma prod_one_add_inv_four_mul_lt_two (k : ℕ) (hk : 1 ≤ k) :
    (1 + 1 / (4 * (k : ℝ))) ^ k < 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (1 + 1 / (4 * (k : ℝ))) ^ k ≤ (Real.exp (1 / (4 * (k : ℝ)))) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (4 * (k : ℝ)))]) k
  have h2 : (Real.exp (1 / (4 * (k : ℝ)))) ^ k = Real.exp (1 / 4 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hk_pos.ne']
  linarith [exp_one_fourth_lt_two]

private lemma subdyadic_subblock_dyadic_and_disj {k : ℕ} {a b : Fin k → ℕ} (hk : 1 ≤ k)
    (ha : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab : ∀ ℓ, 4 * a ℓ ≤ b ℓ)
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    {j : Fin k → ℕ} (hj : ∀ ℓ, j ℓ < subdyadicSteps k (a ℓ) (b ℓ)) :
    almostPrimeSubblock a b j ⊆
      dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ)) ∧
    Pairwise (fun ℓ₁ ℓ₂ ↦
      Disjoint
        (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j ℓ₁) : ℝ)
          ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j ℓ₁)) *
            (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j ℓ₁) : ℝ)))
        (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j ℓ₂) : ℝ)
          ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j ℓ₂)) *
            (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j ℓ₂) : ℝ)))) := by
  have ha1 : ∀ ℓ, 1 ≤ a ℓ := fun ℓ ↦ by have := ha ℓ; nlinarith
  have hM_ge_a : ∀ ℓ, a ℓ ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) := fun ℓ ↦
    (subdyadic_geom_bounds hk (ha1 ℓ) (hab ℓ) (hj ℓ).le).2.2
  have hM1_le_b1 : ∀ ℓ, subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) ≤ b ℓ + 1 := fun ℓ ↦ by
    have hjℓ := hj ℓ
    rw [← subdyadicPoint_steps hk (ha1 ℓ) (hab ℓ)]
    rcases eq_or_lt_of_le (by omega : j ℓ + 1 ≤ subdyadicSteps k (a ℓ) (b ℓ)) with hlast | hlt
    · rw [hlast]
    · exact ((subdyadicPoint_strictMonoOn hk (ha ℓ) (hab ℓ))
        (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (Nat.lt_succ_self _)) hlt).le
  have hscaled_eq : ∀ ℓ,
      (1 + subdyadicEta k (a ℓ) (b ℓ) (j ℓ)) * (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) =
        (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) : ℝ) := fun ℓ ↦ by
    have hM_pos : (0 : ℝ) < subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) :=
      Nat.cast_pos.mpr ((ha1 ℓ).trans (hM_ge_a ℓ))
    have hlt := (subdyadicEta_bounds hk (ha ℓ) (hab ℓ) (hj ℓ)).2.2
    dsimp [subdyadicEta]; rw [Nat.cast_sub hlt.le]; field_simp [hM_pos.ne']; ring
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [almostPrimeSubblock_def, Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Fintype.mem_piFinset] at hp; rw [mem_dyadicInterval]
    have hsub_ico : ∀ ℓ, subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ≤ p ℓ ∧
        p ℓ < subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) := fun ℓ ↦ by
      have hmem := hp ℓ
      rw [subdyadicPrimeBlock_def, Finset.mem_filter, Finset.mem_Ico] at hmem; exact hmem.1
    have hlo : (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ)) ≤ ((∏ ℓ, p ℓ : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun ℓ _ ↦ (hsub_ico ℓ).1
    have hhi_each : ∀ ℓ, (p ℓ : ℝ) ≤ (1 + 1 / (4 * (k : ℝ))) *
        (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := fun ℓ ↦ by
      have hlt_real : (p ℓ : ℝ) < (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) : ℝ) := by
        exact_mod_cast (hsub_ico ℓ).2
      rw [← hscaled_eq ℓ] at hlt_real
      have heta_hi := (subdyadicEta_bounds hk (ha ℓ) (hab ℓ) (hj ℓ)).2.1
      have hM_nn : (0 : ℝ) ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) := Nat.cast_nonneg _
      nlinarith
    have hprod_hi : ((∏ ℓ, p ℓ : ℕ) : ℝ) ≤
        (1 + 1 / (4 * (k : ℝ))) ^ k * (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ)) := by
      rw [Nat.cast_prod]
      calc ∏ ℓ, (p ℓ : ℝ)
          ≤ ∏ ℓ, ((1 + 1 / (4 * (k : ℝ))) * (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun ℓ _ ↦ hhi_each ℓ)
        _ = (1 + 1 / (4 * (k : ℝ))) ^ k * ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hY_pos : 0 < ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) :=
      Finset.prod_pos fun ℓ _ ↦ Nat.cast_pos.mpr ((ha1 ℓ).trans (hM_ge_a ℓ))
    exact ⟨hlo, hprod_hi.trans_lt
      (mul_lt_mul_of_pos_right (prod_one_add_inv_four_mul_lt_two k hk) hY_pos)⟩
  · intro ℓ₁ ℓ₂ hne
    rw [hscaled_eq ℓ₁, hscaled_eq ℓ₂, Set.disjoint_left]
    intro y hy₁ hy₂
    have hy_int : ∀ ℓ, y ∈ Set.Ico (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ)
        (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) : ℝ) → ⌊y⌋₊ ∈ Set.Icc (a ℓ) (b ℓ) := fun ℓ hy ↦ by
      have hM_pos : (a ℓ : ℝ) ≤ y := (by exact_mod_cast hM_ge_a ℓ : (a ℓ : ℝ) ≤ _).trans hy.1
      have hlt : (⌊y⌋₊ : ℝ) < (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) : ℝ) :=
        (Nat.floor_le ((Nat.cast_nonneg (a ℓ)).trans hM_pos)).trans_lt hy.2
      have hnat : ⌊y⌋₊ < subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1) := by exact_mod_cast hlt
      have := hM1_le_b1 ℓ; exact ⟨Nat.le_floor hM_pos, by omega⟩
    exact Set.disjoint_left.mp (hdisj hne) (hy_int ℓ₁ hy₁) (hy_int ℓ₂ hy₂)

private lemma subdyadic_piFinset_part {k : ℕ} {a b : Fin k → ℕ} (hk : 1 ≤ k)
    (ha : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab : ∀ ℓ, 4 * a ℓ ≤ b ℓ) :
    (Fintype.piFinset fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)) =
      (Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ))).biUnion
        (fun j ↦ Fintype.piFinset fun ℓ ↦ subdyadicPrimeBlock k (a ℓ) (b ℓ) (j ℓ)) := by
  ext p
  simp only [Fintype.mem_piFinset, Finset.mem_biUnion, mem_primeIntervalSet,
    subdyadicPrimeBlock_def, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  constructor
  · intro hp
    have hex_j : ∀ ℓ, ∃ j < subdyadicSteps k (a ℓ) (b ℓ),
        (subdyadicPoint k (a ℓ) (b ℓ) j ≤ p ℓ ∧
          p ℓ < subdyadicPoint k (a ℓ) (b ℓ) (j + 1)) ∧ (p ℓ).Prime := fun ℓ ↦ by
      have hmem := (subdyadic_Icc_eq hk (ha ℓ) (hab ℓ)) ▸ Finset.mem_Icc.mpr ⟨(hp ℓ).1, (hp ℓ).2.1⟩
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, hj, hpj⟩ := hmem
      exact ⟨j, Finset.mem_range.mp hj, Finset.mem_Ico.mp hpj, (hp ℓ).2.2⟩
    choose j hj_lt hj_p using hex_j
    exact ⟨j, hj_lt, fun ℓ ↦ ⟨(hj_p ℓ).1, (hj_p ℓ).2⟩⟩
  · rintro ⟨j, hj_lt, hp⟩ ℓ
    have hIco_sub : Finset.Ico (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ))
        (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1)) ⊆ Finset.Icc (a ℓ) (b ℓ) := by
      rw [subdyadic_Icc_eq hk (ha ℓ) (hab ℓ)]
      exact Finset.subset_biUnion_of_mem
        (fun m ↦ Finset.Ico (subdyadicPoint k (a ℓ) (b ℓ) m)
          (subdyadicPoint k (a ℓ) (b ℓ) (m + 1))) (Finset.mem_range.mpr (hj_lt ℓ))
    have hmem := Finset.mem_Icc.mp (hIco_sub (Finset.mem_Ico.mpr (hp ℓ).1))
    exact ⟨hmem.1, hmem.2, (hp ℓ).2⟩

/-- Tuple-level subdyadic foliation properties for `almostPrimeSet a b` (`1 ≤ k`,
`64 * k ^ 2 ≤ a ℓ`, `4 * a ℓ ≤ b ℓ`, pairwise disjoint `Set.Icc (a ℓ) (b ℓ)`). -/
theorem subdyadic_tuple_props {k : ℕ} {a b : Fin k → ℕ} (hk : 1 ≤ k)
    (ha : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab : ∀ ℓ, 4 * a ℓ ≤ b ℓ)
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂)))) :
    let J : Finset (Fin k → ℕ) :=
      Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ))
    (∀ j ∈ J,
      (almostPrimeSubblock a b j ⊆
        dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ))) ∧
      Pairwise (fun ℓ₁ ℓ₂ ↦
        Disjoint
          (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j ℓ₁) : ℝ)
            ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j ℓ₁)) *
              (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j ℓ₁) : ℝ)))
          (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j ℓ₂) : ℝ)
            ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j ℓ₂)) *
              (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j ℓ₂) : ℝ))))) ∧
    (almostPrimeSet a b = J.biUnion (almostPrimeSubblock a b)) ∧
    (J : Set (Fin k → ℕ)).PairwiseDisjoint (almostPrimeSubblock a b) := by
  intro J
  have hJ_props : ∀ j ∈ J,
      (almostPrimeSubblock a b j ⊆
        dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ))) ∧
      Pairwise (fun ℓ₁ ℓ₂ ↦
        Disjoint
          (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j ℓ₁) : ℝ)
            ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j ℓ₁)) *
              (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j ℓ₁) : ℝ)))
          (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j ℓ₂) : ℝ)
            ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j ℓ₂)) *
              (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j ℓ₂) : ℝ)))) := fun j hj ↦
    subdyadic_subblock_dyadic_and_disj hk ha hab hdisj
      (fun ℓ ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hj ℓ))
  have hunion : almostPrimeSet a b = J.biUnion (almostPrimeSubblock a b) := by
    ext n
    simp only [almostPrimeSet_def, subdyadic_piFinset_part hk ha hab, Finset.mem_image,
      Finset.mem_biUnion, almostPrimeSubblock_def]
    exact ⟨fun ⟨p, ⟨j, hj, hp⟩, hpn⟩ ↦ ⟨j, hj, p, hp, hpn⟩,
      fun ⟨j, hj, p, hp, hpn⟩ ↦ ⟨p, ⟨j, hj, hp⟩, hpn⟩⟩
  have hdisj_blocks : (J : Set (Fin k → ℕ)).PairwiseDisjoint (almostPrimeSubblock a b) := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro n hn₁ hn₂
    rw [almostPrimeSubblock_def, Finset.mem_image] at hn₁ hn₂
    obtain ⟨p₁, hp₁, rfl⟩ := hn₁; obtain ⟨p₂, hp₂, hprod⟩ := hn₂
    have hsub_pi : ∀ j ∈ J,
        Fintype.piFinset (fun ℓ ↦ subdyadicPrimeBlock k (a ℓ) (b ℓ) (j ℓ)) ⊆
          Fintype.piFinset (fun ℓ ↦ primeIntervalSet (a ℓ) (b ℓ)) := by
      intro j hj p hp; rw [Fintype.mem_piFinset] at hp ⊢; intro ℓ
      have hjℓ := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj ℓ)
      have hpℓ := hp ℓ; rw [subdyadicPrimeBlock_def, Finset.mem_filter, Finset.mem_Ico] at hpℓ
      have hIco_sub : Finset.Ico (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ))
          (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ + 1)) ⊆ Finset.Icc (a ℓ) (b ℓ) := by
        rw [subdyadic_Icc_eq hk (ha ℓ) (hab ℓ)]
        exact Finset.subset_biUnion_of_mem
          (fun m ↦ Finset.Ico (subdyadicPoint k (a ℓ) (b ℓ) m)
            (subdyadicPoint k (a ℓ) (b ℓ) (m + 1))) (Finset.mem_range.mpr hjℓ)
      exact mem_primeIntervalSet.mpr
        ⟨(Finset.mem_Icc.mp (hIco_sub (Finset.mem_Ico.mpr hpℓ.1))).1,
          (Finset.mem_Icc.mp (hIco_sub (Finset.mem_Ico.mpr hpℓ.1))).2, hpℓ.2⟩
    have hp_eq := injOn_prod_piFinset_primeIntervalSet hdisj
      (hsub_pi j₁ hj₁ hp₁) (hsub_pi j₂ hj₂ hp₂) hprod.symm
    subst hp_eq; rw [Fintype.mem_piFinset] at hp₁ hp₂; apply hne; ext ℓ
    have hsub₁ := (Finset.mem_filter.mp (by have := hp₁ ℓ; rwa [subdyadicPrimeBlock_def] at this)).1
    have hsub₂ := (Finset.mem_filter.mp (by have := hp₂ ℓ; rwa [subdyadicPrimeBlock_def] at this)).1
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hj₁ hj₂
    by_contra hne_ℓ
    exact Finset.disjoint_left.mp
      (subdyadic_pairwiseDisjoint hk (ha ℓ) (hab ℓ) (hj₁ ℓ) (hj₂ ℓ) hne_ℓ) hsub₁ hsub₂
  exact ⟨hJ_props, hunion, hdisj_blocks⟩

private lemma logAvg_subblock_ge_of_nonneg {P₁ P₂ : Finset ℕ} {Y₁ Y₂ : ℝ}
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hsub₁ : P₁ ⊆ dyadicInterval Y₁) (hsub₂ : P₂ ⊆ dyadicInterval Y₂)
    (hne₁ : P₁.Nonempty) (hne₂ : P₂.Nonempty)
    {Φ : ℕ → ℕ → ℝ} (hΦ : ∀ p₁ p₂, 0 ≤ Φ p₁ p₂) :
    (1 / 4 : ℝ) * (logAvg P₁ (fun p₁ ↦ logAvg P₂ (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re ≤
      (unifAvg P₁ (fun p₁ ↦ unifAvg P₂ (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re := by
  have hc1_pos : (0 : ℝ) < P₁.card := Nat.cast_pos.mpr hne₁.card_pos
  have hc2_pos : (0 : ℝ) < P₂.card := Nat.cast_pos.mpr hne₂.card_pos
  have hS_pos : ∀ (P : Finset ℕ) (Y : ℝ), 0 < Y → P ⊆ dyadicInterval Y → P.Nonempty →
      0 < ∑ p ∈ P, ((p : ℝ)⁻¹) := fun P Y hY hsub hne ↦ Finset.sum_pos
    (fun p hp ↦ by have := lt_of_lt_of_le hY (mem_dyadicInterval.mp (hsub hp)).1; positivity) hne
  have hden_ge_fn : ∀ (P : Finset ℕ) (Y : ℝ), 0 < Y → P ⊆ dyadicInterval Y →
      (P.card : ℝ) / (2 * Y) ≤ ∑ p ∈ P, ((p : ℝ)⁻¹) := fun P Y hY hsub ↦ by
    calc (P.card : ℝ) / (2 * Y) = ∑ _p ∈ P, (2 * Y)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ p ∈ P, ((p : ℝ)⁻¹) := Finset.sum_le_sum fun p hp ↦
          inv_anti₀ (lt_of_lt_of_le hY (mem_dyadicInterval.mp (hsub hp)).1)
            (mem_dyadicInterval.mp (hsub hp)).2.le
  have hRHS :
      (unifAvg P₁ (fun p₁ ↦ unifAvg P₂ (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re =
        (∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, Φ p₁ p₂) / ((P₁.card : ℝ) * (P₂.card : ℝ)) := by
    have hrew : unifAvg P₁ (fun p₁ ↦ unifAvg P₂ (fun p₂ ↦ (Φ p₁ p₂ : ℂ))) =
        unifAvg P₁ (fun p₁ ↦ ((((P₂.card : ℝ)⁻¹ * ∑ p₂ ∈ P₂, Φ p₁ p₂ : ℝ)) : ℂ)) :=
      congrArg (unifAvg P₁) (funext fun p₁ ↦ unifAvg_ofReal P₂ _)
    rw [hrew, unifAvg_ofReal, Complex.ofReal_re, ← Finset.mul_sum]
    field_simp [hc1_pos.ne', hc2_pos.ne']
  rw [logAvg_double_ofReal_re, hRHS]
  have hnum_le :
      ∑ p₁ ∈ P₁, (∑ p₂ ∈ P₂, Φ p₁ p₂ / (p₂ : ℝ)) / (p₁ : ℝ) ≤
        (Y₁ * Y₂)⁻¹ * ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, Φ p₁ p₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
    have hp1_ge : Y₁ ≤ (p₁ : ℝ) := (mem_dyadicInterval.mp (hsub₁ hp₁)).1
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
    have hp2_ge : Y₂ ≤ (p₂ : ℝ) := (mem_dyadicInterval.mp (hsub₂ hp₂)).1
    calc (Φ p₁ p₂ / (p₂ : ℝ)) / (p₁ : ℝ) = Φ p₁ p₂ * ((p₁ : ℝ) * (p₂ : ℝ))⁻¹ := by ring
      _ ≤ Φ p₁ p₂ * (Y₁ * Y₂)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hY₁ hY₂)
          (mul_le_mul hp1_ge hp2_ge hY₂.le (lt_of_lt_of_le hY₁ hp1_ge).le)) (hΦ p₁ p₂)
      _ = (Y₁ * Y₂)⁻¹ * Φ p₁ p₂ := by ring
  have hden_ge : ((P₁.card : ℝ) * (P₂.card : ℝ)) / (4 * (Y₁ * Y₂)) ≤
      (∑ p₁ ∈ P₁, ((p₁ : ℝ)⁻¹)) * (∑ p₂ ∈ P₂, ((p₂ : ℝ)⁻¹)) := by
    calc ((P₁.card : ℝ) * (P₂.card : ℝ)) / (4 * (Y₁ * Y₂))
        = ((P₁.card : ℝ) / (2 * Y₁)) * ((P₂.card : ℝ) / (2 * Y₂)) := by ring
      _ ≤ _ := mul_le_mul (hden_ge_fn P₁ Y₁ hY₁ hsub₁) (hden_ge_fn P₂ Y₂ hY₂ hsub₂)
          (by positivity) (by positivity)
  have hden_prod_pos := mul_pos (hS_pos P₁ Y₁ hY₁ hsub₁ hne₁) (hS_pos P₂ Y₂ hY₂ hsub₂ hne₂)
  have hsum_nn : 0 ≤ ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, Φ p₁ p₂ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hΦ _ _
  calc (1 / 4 : ℝ) *
        ((∑ p₁ ∈ P₁, (∑ p₂ ∈ P₂, Φ p₁ p₂ / (p₂ : ℝ)) / (p₁ : ℝ)) /
          ((∑ p₁ ∈ P₁, ((p₁ : ℝ)⁻¹)) * (∑ p₂ ∈ P₂, ((p₂ : ℝ)⁻¹))))
      ≤ (1 / 4 : ℝ) *
          (((Y₁ * Y₂)⁻¹ * ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, Φ p₁ p₂) /
            (((P₁.card : ℝ) * (P₂.card : ℝ)) / (4 * (Y₁ * Y₂)))) := by gcongr
    _ = (∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂, Φ p₁ p₂) / ((P₁.card : ℝ) * (P₂.card : ℝ)) := by
        field_simp [hY₁.ne', hY₂.ne', hc1_pos.ne', hc2_pos.ne']

/-- Existence of a subdyadic almost-prime pair `(j₁, j₂)` localizing a double logarithmic
average of a non-negative function `Φ : ℕ → ℕ → ℝ` to a double uniform average on nonempty
dyadic subblocks `P₁' = almostPrimeSubblock a b j₁` and `P₂' = almostPrimeSubblock a b j₂` with
loss at most `1 / 4`. -/
theorem exists_subdyadic_almostPrime_pair {k : ℕ} {a b : Fin k → ℕ} (hk : 1 ≤ k)
    (ha : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab : ∀ ℓ, 4 * a ℓ ≤ b ℓ)
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (hne : (almostPrimeSet a b).Nonempty) {Φ : ℕ → ℕ → ℝ} (hΦ : ∀ p₁ p₂, 0 ≤ Φ p₁ p₂) :
    ∃ j₁ j₂ : Fin k → ℕ,
      (∀ ℓ, j₁ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) ∧
      (∀ ℓ, j₂ ℓ < subdyadicSteps k (a ℓ) (b ℓ)) ∧
      (almostPrimeSubblock a b j₁).Nonempty ∧
      (almostPrimeSubblock a b j₂).Nonempty ∧
      (almostPrimeSubblock a b j₁ ⊆
        dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₁ ℓ) : ℝ))) ∧
      (almostPrimeSubblock a b j₂ ⊆
        dyadicInterval (∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j₂ ℓ) : ℝ))) ∧
      Pairwise (fun ℓ₁ ℓ₂ ↦
        Disjoint
          (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₁ ℓ₁) : ℝ)
            ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j₁ ℓ₁)) *
              (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₁ ℓ₁) : ℝ)))
          (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₁ ℓ₂) : ℝ)
            ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j₁ ℓ₂)) *
              (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₁ ℓ₂) : ℝ)))) ∧
      Pairwise (fun ℓ₁ ℓ₂ ↦
        Disjoint
          (Set.Ico (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₂ ℓ₁) : ℝ)
            ((1 + subdyadicEta k (a ℓ₁) (b ℓ₁) (j₂ ℓ₁)) *
              (subdyadicPoint k (a ℓ₁) (b ℓ₁) (j₂ ℓ₁) : ℝ)))
          (Set.Ico (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₂ ℓ₂) : ℝ)
            ((1 + subdyadicEta k (a ℓ₂) (b ℓ₂) (j₂ ℓ₂)) *
              (subdyadicPoint k (a ℓ₂) (b ℓ₂) (j₂ ℓ₂) : ℝ)))) ∧
      (1 / 4 : ℝ) *
          (logAvg (almostPrimeSet a b) (fun p₁ ↦
            logAvg (almostPrimeSet a b) (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re ≤
        (unifAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
          unifAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re := by
  let J : Finset (Fin k → ℕ) := Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ))
  obtain ⟨hJ_props, hunion, hdisj_blocks⟩ := subdyadic_tuple_props hk ha hab hdisj
  let Jne : Finset (Fin k → ℕ) := J.filter (fun j ↦ (almostPrimeSubblock a b j).Nonempty)
  have hJne_ne : Jne.Nonempty := by
    obtain ⟨x, hx⟩ := hne; rw [hunion, Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hxj⟩ := hx; exact ⟨j, Finset.mem_filter.mpr ⟨hj, ⟨x, hxj⟩⟩⟩
  have hdisj_ne : (Jne : Set (Fin k → ℕ)).PairwiseDisjoint (almostPrimeSubblock a b) :=
    hdisj_blocks.subset (Finset.filter_subset _ J)
  have hunion_ne : almostPrimeSet a b = Jne.biUnion (almostPrimeSubblock a b) := by
    rw [hunion]; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Jne]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨j, ⟨hj, ⟨x, hxj⟩⟩, hxj⟩, fun ⟨j, ⟨hj, _⟩, hxj⟩ ↦ ⟨j, hj, hxj⟩⟩
  have ha1 : ∀ ℓ, 1 ≤ a ℓ := fun ℓ ↦ by have := ha ℓ; nlinarith
  have hY_pos_of : ∀ j ∈ J, 0 < ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := fun j hj ↦
    Finset.prod_pos fun ℓ _ ↦ Nat.cast_pos.mpr ((ha1 ℓ).trans (subdyadic_geom_bounds hk (ha1 ℓ)
      (hab ℓ) (Finset.mem_range.mp (Fintype.mem_piFinset.mp hj ℓ)).le).2.2)
  let W : (Fin k → ℕ) → ℝ := fun j ↦ ∑ p ∈ almostPrimeSubblock a b j, ((p : ℝ)⁻¹)
  have hW_pos : ∀ j ∈ Jne, 0 < W j := fun j hj ↦ by
    obtain ⟨hjJ, hne_j⟩ := Finset.mem_filter.mp hj
    exact Finset.sum_pos (fun p hp ↦ inv_pos.mpr (lt_of_lt_of_le (hY_pos_of j hjJ)
      (mem_dyadicInterval.mp ((hJ_props j hjJ).1 hp)).1)) hne_j
  let D : ℝ := ∑ p ∈ almostPrimeSet a b, ((p : ℝ)⁻¹)
  have hD_eq : D = ∑ j ∈ Jne, W j := by dsimp [D, W]; rw [hunion_ne, Finset.sum_biUnion hdisj_ne]
  have hD_pos : 0 < D := by rw [hD_eq]; exact Finset.sum_pos hW_pos hJne_ne
  let L : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun j₁ j₂ ↦
    (logAvg (almostPrimeSubblock a b j₁) (fun p₁ ↦
      logAvg (almostPrimeSubblock a b j₂) (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re
  let M_avg : ℝ := (logAvg (almostPrimeSet a b) (fun p₁ ↦
    logAvg (almostPrimeSet a b) (fun p₂ ↦ (Φ p₁ p₂ : ℂ)))).re
  have havg_eq : M_avg = (∑ j₁ ∈ Jne, ∑ j₂ ∈ Jne, (W j₁ * W j₂) * L j₁ j₂) / (D * D) := by
    dsimp [M_avg, L]; rw [logAvg_double_ofReal_re]; congr 1
    simp_rw [hunion_ne, Finset.sum_biUnion hdisj_ne]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    simp_rw [Finset.sum_div (s := Jne)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    rw [logAvg_double_ofReal_re]
    have hW1 : W j₁ ≠ 0 := (hW_pos j₁ hj₁).ne'; have hW2 : W j₂ ≠ 0 := (hW_pos j₂ hj₂).ne'
    dsimp only [W]
    exact (mul_div_cancel₀ _ (mul_ne_zero hW1 hW2)).symm
  have hDD_eq : D * D = ∑ j₁ ∈ Jne, ∑ j₂ ∈ Jne, W j₁ * W j₂ := by
    rw [hD_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
  have hex_pair : ∃ p ∈ Jne ×ˢ Jne, M_avg ≤ L p.1 p.2 := by
    by_contra! hlt
    have hstrict_sum :
        ∑ p ∈ Jne ×ˢ Jne, (W p.1 * W p.2) * L p.1 p.2 <
          ∑ p ∈ Jne ×ˢ Jne, (W p.1 * W p.2) * M_avg := by
      refine Finset.sum_lt_sum (fun p hp ↦ ?_) ⟨(hJne_ne.choose, hJne_ne.choose),
        Finset.mem_product.mpr ⟨hJne_ne.choose_spec, hJne_ne.choose_spec⟩, ?_⟩
      · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        exact mul_le_mul_of_nonneg_left (hlt p hp).le (mul_pos (hW_pos p.1 hp1) (hW_pos p.2 hp2)).le
      · exact mul_lt_mul_of_pos_left
          (hlt _ (Finset.mem_product.mpr ⟨hJne_ne.choose_spec, hJne_ne.choose_spec⟩))
          (mul_pos (hW_pos _ hJne_ne.choose_spec) (hW_pos _ hJne_ne.choose_spec))
    rw [Finset.sum_product, ← Finset.sum_mul, Finset.sum_product, ← hDD_eq] at hstrict_sum
    have hdiv : M_avg * (D * D) = ∑ j₁ ∈ Jne, ∑ j₂ ∈ Jne, (W j₁ * W j₂) * L j₁ j₂ := by
      rw [havg_eq, div_mul_cancel₀ _ (mul_pos hD_pos hD_pos).ne']
    linarith
  obtain ⟨⟨j₁, j₂⟩, hp_mem, hL_ge⟩ := hex_pair
  obtain ⟨hj₁_mem, hj₂_mem⟩ := Finset.mem_product.mp hp_mem
  obtain ⟨hj₁J, hj₁_ne⟩ := Finset.mem_filter.mp hj₁_mem
  obtain ⟨hj₂J, hj₂_ne⟩ := Finset.mem_filter.mp hj₂_mem
  refine ⟨j₁, j₂, fun ℓ ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hj₁J ℓ),
    fun ℓ ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hj₂J ℓ), hj₁_ne, hj₂_ne,
    (hJ_props j₁ hj₁J).1, (hJ_props j₂ hj₂J).1, (hJ_props j₁ hj₁J).2, (hJ_props j₂ hj₂J).2, ?_⟩
  exact (mul_le_mul_of_nonneg_left hL_ge (by norm_num)).trans (logAvg_subblock_ge_of_nonneg
    (hY_pos_of j₁ hj₁J) (hY_pos_of j₂ hj₂J) (hJ_props j₁ hj₁J).1 (hJ_props j₂ hj₂J).1
    hj₁_ne hj₂_ne hΦ)

end Papers.arxiv_2511_09365
