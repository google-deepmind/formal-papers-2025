module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09355.WLRealization
public import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Polynomial Multiset Encodings and Continuous MPNN Injectivity

This module builds the continuous polynomial message-passing infrastructure required to prove
the measurable-dataset MPNN universal approximation theorem (`thm:sol`) of Zhou, Wang, and Li
(`arXiv:2512.09355v1`, Section 3.3):

1. **Univariate power-sum multiset uniqueness (`multiset_eq_of_sum_pow_le_card`)**: two real
   multisets of cardinality `N` with equal power sums of orders `1 ≤ k ≤ N` are equal, via
   Newton's identities (`Multiset.mul_esymm_eq_sum`) and polynomial root recovery.
2. **Padded multivariate monomial multiset uniqueness (`multiset_vec_eq_of_sum_monom_eq`)**:
   finite multisets of nonzero vectors in `ℝ^d` of cardinality `≤ N` are uniquely determined by
   the sum of `monomLift`, using zero-padding, `Fintype.sum_pow`, and `exists_linear_injOn`.
3. **Continuous polynomial MPNN (`polyBipartiteMPNN`)**: explicit continuous polynomial
   `BipartiteMPNN (L + 1)` whose edge messages vanish at zero weight (`polyBipartiteMPNN_f_zero`,
   `polyBipartiteMPNN_g_zero`) and whose `(L + 1)`-layer readout tuple injects into the
   stabilized unanchored bipartite 1-WL invariant (`polyBipartiteMPNN_injective`).

## Source correspondence

Supports the measurable-dataset part of `thm:sol` (`main.tex:365-374`).
-/

public section

namespace Papers.arxiv_2512_09355

open NeuralNetwork

/-! ### Univariate Power-Sum Multiset Uniqueness -/

private lemma coeff_multiset_prod_X_sub_C (s : Multiset ℝ) :
    ∀ k : ℕ, k ≤ s.card →
      ((s.map fun a ↦ Polynomial.X - Polynomial.C a).prod).coeff (s.card - k) =
        (-1 : ℝ) ^ k * s.esymm k := by
  induction s using Multiset.induction_on with
  | empty => intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | cons a s ih =>
    intro k hk
    have hcard : (a ::ₘ s).card = s.card + 1 := Multiset.card_cons a s
    let P : Polynomial ℝ := (s.map fun x ↦ Polynomial.X - Polynomial.C x).prod
    have hP_deg : P.natDegree = s.card := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s
    have hprod : ((a ::ₘ s).map fun x ↦ Polynomial.X - Polynomial.C x).prod =
        (Polynomial.X - Polynomial.C a) * P := by rw [Multiset.map_cons, Multiset.prod_cons]
    rw [hcard, hprod]
    have hcoeff_succ : ∀ n : ℕ, ((Polynomial.X - Polynomial.C a) * P).coeff (n + 1) =
        P.coeff n - a * P.coeff (n + 1) := fun n ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, one_mul, Multiset.esymm_zero]
      rw [hcoeff_succ s.card]
      have hhi : P.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hlead := ih 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, pow_zero, one_mul, Multiset.esymm_zero] at hlead
      rw [hlead, hhi, mul_zero, sub_zero]
    | succ k' =>
      by_cases hlast : k' = s.card
      · subst hlast
        simp only [Nat.sub_self, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_C_mul, zero_sub, Multiset.esymm_cons]
        have he0 : s.esymm (s.card + 1) = 0 := Multiset.esymm_of_card_lt (by omega)
        have h0 := ih s.card le_rfl; rw [Nat.sub_self] at h0
        rw [h0, he0, zero_add, pow_succ]; ring
      · have hk'lt : k' < s.card := by rw [hcard] at hk; omega
        rw [show s.card + 1 - (k' + 1) = (s.card - (k' + 1)) + 1 by omega,
          hcoeff_succ (s.card - (k' + 1)),
          show s.card - (k' + 1) + 1 = s.card - k' by omega,
          ih (k' + 1) hk'lt, ih k' hk'lt.le, Multiset.esymm_cons, pow_succ]; ring

/-- Two multisets of real numbers of the same cardinality `N` are equal whenever their power sums
of orders `1 ≤ k ≤ N` agree. -/
theorem multiset_eq_of_sum_pow_le_card {s₁ s₂ : Multiset ℝ} {N : ℕ}
    (h₁ : s₁.card = N) (h₂ : s₂.card = N)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ N → (s₁.map (· ^ k)).sum = (s₂.map (· ^ k)).sum) :
    s₁ = s₂ := by
  have hesymm : ∀ k ≤ N, s₁.esymm k = s₂.esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero => simp
      | succ k' =>
        have hsum_eq :
            (∑ a ∈ Finset.antidiagonal (k' + 1) with a.1 < k' + 1,
                (-1 : ℝ) ^ a.1 * s₁.esymm a.1 * (s₁.map (· ^ a.2)).sum) =
              ∑ a ∈ Finset.antidiagonal (k' + 1) with a.1 < k' + 1,
                (-1 : ℝ) ^ a.1 * s₂.esymm a.1 * (s₂.map (· ^ a.2)).sum := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          rw [ih a.1 ha.2 (by omega), hp a.2 (by omega) (by omega)]
        have hmul : (((k' + 1 : ℕ) : ℝ)) * s₁.esymm (k' + 1) =
            (((k' + 1 : ℕ) : ℝ)) * s₂.esymm (k' + 1) := by
          rw [Multiset.mul_esymm_eq_sum s₁ (k' + 1), Multiset.mul_esymm_eq_sum s₂ (k' + 1),
            hsum_eq]
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')) hmul
  let P₁ : Polynomial ℝ := (s₁.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  let P₂ : Polynomial ℝ := (s₂.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  have hP_eq : P₁ = P₂ := by
    ext n
    by_cases hn : n ≤ N
    · have hc1 := coeff_multiset_prod_X_sub_C s₁ (N - n) (by omega)
      have hc2 := coeff_multiset_prod_X_sub_C s₂ (N - n) (by omega)
      have hsub1 : s₁.card - (N - n) = n := by omega
      have hsub2 : s₂.card - (N - n) = n := by omega
      rw [hsub1] at hc1; rw [hsub2] at hc2
      change P₁.coeff n = P₂.coeff n
      rw [hc1, hc2, hesymm (N - n) (Nat.sub_le N n)]
    · have hdeg1 : P₁.natDegree < n := by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, h₁]; omega
      have hdeg2 : P₂.natDegree < n := by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, h₂]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2]
  simpa only [P₁, P₂, Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hP_eq

/-! ### Padded Multivariate Monomial Multiset Uniqueness -/

/-- Exponent vectors `β : Fin d → Fin (N + 1)` of total degree `1 ≤ ∑ i, β i ≤ N`. -/
noncomputable def monomExps (d N : ℕ) : Finset (Fin d → Fin (N + 1)) := by
  classical
  exact Finset.univ.filter fun β ↦
    1 ≤ (∑ i : Fin d, (β i).val) ∧ (∑ i : Fin d, (β i).val) ≤ N

lemma monomExps_def (d N : ℕ) :
    monomExps d N = by
      classical
      exact Finset.univ.filter fun β : Fin d → Fin (N + 1) ↦
        1 ≤ (∑ i : Fin d, (β i).val) ∧ (∑ i : Fin d, (β i).val) ≤ N := by
  unfold monomExps; congr 1

@[simp, grind =]
lemma mem_monomExps_iff (d N : ℕ) (β : Fin d → Fin (N + 1)) :
    β ∈ monomExps d N ↔ 1 ≤ (∑ i : Fin d, (β i).val) ∧ (∑ i : Fin d, (β i).val) ≤ N := by
  classical
  unfold monomExps; simp

/-- Number of nontrivial multivariate monomial exponents of degree `1 ≤ deg ≤ N` in `d` vars. -/
noncomputable def monomDim (d N : ℕ) : ℕ := (monomExps d N).card

lemma monomDim_def (d N : ℕ) : monomDim d N = (monomExps d N).card := by unfold monomDim; rfl

/-- Vector of all monomials `∏ i, (v i) ^ (β i)` with total degree `1 ≤ ∑ i, β i ≤ N`. -/
noncomputable def monomLift {d N : ℕ} (v : Fin d → ℝ) : Fin (monomDim d N) → ℝ := fun idx ↦
  let β := ((monomExps d N).equivFin.symm (idx.cast (monomDim_def d N))).1
  ∏ i : Fin d, (v i) ^ ((β i).val)

lemma monomLift_def {d N : ℕ} (v : Fin d → ℝ) :
    monomLift (d := d) (N := N) v = fun idx ↦
      let β := ((monomExps d N).equivFin.symm (idx.cast (monomDim_def d N))).1
      ∏ i : Fin d, (v i) ^ ((β i).val) := by unfold monomLift; rfl

@[simp, grind =]
lemma monomLift_apply {d N : ℕ} (v : Fin d → ℝ) (idx : Fin (monomDim d N)) :
    monomLift (d := d) (N := N) v idx =
      ∏ i : Fin d, (v i) ^ ((((monomExps d N).equivFin.symm
        (idx.cast (monomDim_def d N))).1 i).val) := by unfold monomLift; rfl

/-- `monomLift` vanishes at the zero vector since every exponent has total degree `≥ 1`. -/
@[simp, grind =]
theorem monomLift_zero {d N : ℕ} : monomLift (d := d) (N := N) 0 = 0 := by
  ext idx; rw [monomLift_apply, Pi.zero_apply]
  let β := ((monomExps d N).equivFin.symm (idx.cast (monomDim_def d N))).1
  have hβ := ((mem_monomExps_iff d N β).mp
    ((monomExps d N).equivFin.symm (idx.cast (monomDim_def d N))).2).1
  have hex : ∃ i : Fin d, 1 ≤ (β i).val := by
    by_contra hnone; push Not at hnone
    have hsum0 : ∑ i : Fin d, (β i).val = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hnone i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow (Nat.ne_of_gt hi₀))

/-- `monomLift` is continuous on `Fin d → ℝ`. -/
theorem continuous_monomLift {d N : ℕ} : Continuous (monomLift (d := d) (N := N)) := by
  refine continuous_pi fun idx ↦ ?_
  simp only [monomLift_apply]
  exact continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow _

private lemma multiset_map_eq_of_rel_mem {α₁ α₂ β₁ β₂ : Type*}
    {s₁ : Multiset α₁} {s₂ : Multiset α₂}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₁} {g₁ : α₁ → β₂} {g₂ : α₂ → β₂}
    (hrel : ∀ a ∈ s₁, ∀ b ∈ s₂, f₁ a = f₂ b → g₁ a = g₂ b)
    (heq : s₁.map f₁ = s₂.map f₂) : s₁.map g₁ = s₂.map g₂ := by
  classical
  induction s₁ using Multiset.induction_on generalizing s₂ with
  | empty =>
    rw [Multiset.map_zero] at heq
    have h0 : s₂.map f₂ = 0 := heq.symm
    rw [Multiset.map_eq_zero] at h0; subst h0; simp
  | cons a s₁ ih =>
    rw [Multiset.map_cons] at heq
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp (heq ▸ Multiset.mem_cons_self _ _)
    obtain ⟨s₂', rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons, hfb, Multiset.cons_inj_right] at heq
    have hgab := hrel a (Multiset.mem_cons_self a s₁) b (Multiset.mem_cons_self b s₂') hfb.symm
    have hih := ih (fun x hx y hy hxy ↦
      hrel x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy) hxy) heq
    rw [Multiset.map_cons, Multiset.map_cons, hgab, hih]

private lemma prod_fin_eq_monomLift {d N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (f : Fin p → Fin d) :
    ∃ idx : Fin (monomDim d N), ∀ v : Fin d → ℝ,
      ∏ r : Fin p, v (f r) = monomLift (d := d) (N := N) v idx := by
  classical
  let c : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun r : Fin p ↦ f r = i).card
  have hc_le : ∀ i : Fin d, c i ≤ p := fun i ↦ by
    simpa [c] using Finset.card_le_univ (Finset.univ.filter fun r : Fin p ↦ f r = i)
  have hc_sum : ∑ i : Fin d, c i = p := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin d))) (f := f) fun r _ ↦ Finset.mem_univ (f r)
    simpa [c] using h.symm
  let β : Fin d → Fin (N + 1) := fun i ↦ ⟨c i, by have := hc_le i; omega⟩
  have hβ : β ∈ monomExps d N := by
    rw [mem_monomExps_iff]
    have hsum : ∑ i : Fin d, (β i).val = p := by simpa [β] using hc_sum
    omega
  refine ⟨((monomExps d N).equivFin ⟨β, hβ⟩).cast (monomDim_def d N).symm, fun v ↦ ?_⟩
  rw [monomLift_apply]
  have heq : (((monomExps d N).equivFin ⟨β, hβ⟩).cast (monomDim_def d N).symm).cast
      (monomDim_def d N) = (monomExps d N).equivFin ⟨β, hβ⟩ := by ext; rfl
  rw [heq, Equiv.symm_apply_apply]
  have hfib : ∏ r : Fin p, v (f r) =
      ∏ i : Fin d, ∏ _r ∈ Finset.univ.filter (fun r : Fin p ↦ f r = i), v i := by
    have h := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin d))) (g := f) (fun r _ ↦ Finset.mem_univ (f r))
      (fun r ↦ v (f r))
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hfib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Finset.prod_const]

private lemma sum_dot_pow_eq_linear_monomLift {d N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (u : Fin d → ℝ) (S : Multiset (Fin d → ℝ)) :
    ((S.map (u ⬝ᵥ ·)).map (· ^ p)).sum =
      ∑ f : Fin p → Fin d, (∏ r : Fin p, u (f r)) *
        (S.map (monomLift (d := d) (N := N))).sum
          (Classical.choose (prod_fin_eq_monomLift (d := d) (N := N) hp1 hpN f)) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons v S ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ih,
      Multiset.map_cons, Multiset.sum_cons]
    have hpow : (u ⬝ᵥ v) ^ p =
        ∑ f : Fin p → Fin d, (∏ r : Fin p, u (f r)) *
          monomLift (d := d) (N := N) v
            (Classical.choose (prod_fin_eq_monomLift (d := d) (N := N) hp1 hpN f)) := by
      rw [dotProduct, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib,
        Classical.choose_spec (prod_fin_eq_monomLift (d := d) (N := N) hp1 hpN f) v]
    rw [hpow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by simp only [Pi.add_apply]; ring

/-- Finite multisets of nonzero vectors in `ℝ^d` of cardinality `≤ N` are uniquely recovered
from the multiset sum of `monomLift`. -/
theorem multiset_vec_eq_of_sum_monom_eq {d N : ℕ} {S₁ S₂ : Multiset (Fin d → ℝ)}
    (hcard₁ : S₁.card ≤ N) (hcard₂ : S₂.card ≤ N)
    (hnz₁ : ∀ v ∈ S₁, v ≠ 0) (hnz₂ : ∀ v ∈ S₂, v ≠ 0)
    (heq : (S₁.map (monomLift (d := d) (N := N))).sum =
      (S₂.map (monomLift (d := d) (N := N))).sum) :
    S₁ = S₂ := by
  classical
  let S₁' : Multiset (Fin d → ℝ) := S₁ + Multiset.replicate (N - S₁.card) 0
  let S₂' : Multiset (Fin d → ℝ) := S₂ + Multiset.replicate (N - S₂.card) 0
  have hpad : ∀ (S : Multiset (Fin d → ℝ)) (k : ℕ),
      ((S + Multiset.replicate k 0).map (monomLift (d := d) (N := N))).sum =
        (S.map (monomLift (d := d) (N := N))).sum := fun S k ↦ by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, monomLift_zero,
      Multiset.sum_replicate, smul_zero, add_zero]
  have heq' : (S₁'.map (monomLift (d := d) (N := N))).sum =
      (S₂'.map (monomLift (d := d) (N := N))).sum := by rw [hpad, hpad, heq]
  have hdot_eq : ∀ u : Fin d → ℝ, S₁'.map (u ⬝ᵥ ·) = S₂'.map (u ⬝ᵥ ·) := fun u ↦ by
    refine multiset_eq_of_sum_pow_le_card (N := N)
      (by rw [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]; omega)
      (by rw [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]; omega)
      fun p hp1 hpN ↦ ?_
    rw [sum_dot_pow_eq_linear_monomLift hp1 hpN u S₁',
      sum_dot_pow_eq_linear_monomLift hp1 hpN u S₂', heq']
  let E : Finset (Fin d → ℝ) := S₁'.toFinset ∪ S₂'.toFinset
  obtain ⟨u, hu⟩ := NeuralNetwork.exists_linear_injOn E
  have hS'_eq : S₁' = S₂' := by
    simpa only [Multiset.map_id] using multiset_map_eq_of_rel_mem (g₁ := id) (g₂ := id)
      (fun v₁ hv₁ v₂ hv₂ h ↦ hu
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hv₁)))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hv₂)))
        (by simpa [dotProduct] using h)) (hdot_eq u)
  have hfilt := congrArg (Multiset.filter (· ≠ (0 : Fin d → ℝ))) hS'_eq
  have hfilt_eq : ∀ (S : Multiset (Fin d → ℝ)) (hnz : ∀ v ∈ S, v ≠ 0) (k : ℕ),
      (S + Multiset.replicate k 0).filter (· ≠ (0 : Fin d → ℝ)) = S := fun S hnz k ↦ by
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr hnz]
    rw [Multiset.filter_eq_nil.mpr (fun x hx ↦ by simp [Multiset.eq_of_mem_replicate hx]),
      add_zero]
  rwa [hfilt_eq S₁ hnz₁, hfilt_eq S₂ hnz₂] at hfilt

/-! ### Edge and Node Feature Lifts -/

/-- Lift an edge `(v, a)` into `ℝ^{d+1}` via `Fin.cons a (a • v)` (vanishes iff `a = 0`). -/
def edgeLift {d : ℕ} (v : Fin d → ℝ) (a : ℝ) : Fin (d + 1) → ℝ := Fin.cons a (a • v)

lemma edgeLift_def {d : ℕ} (v : Fin d → ℝ) (a : ℝ) :
    edgeLift v a = Fin.cons a (a • v) := by unfold edgeLift; rfl

@[simp, grind =]
lemma edgeLift_apply_zero {d : ℕ} (v : Fin d → ℝ) (a : ℝ) : edgeLift v a 0 = a := by
  unfold edgeLift; simp

@[simp, grind =]
lemma edgeLift_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) (a : ℝ) : edgeLift v a = 0 ↔ a = 0 := by
  constructor
  · intro h; simpa using congrFun h 0
  · rintro rfl; ext i; refine Fin.cases rfl (fun k ↦ by simp [edgeLift]) i

lemma edgeLift_inj_of_ne_zero {d : ℕ} {v₁ v₂ : Fin d → ℝ} {a₁ a₂ : ℝ}
    (ha : a₁ ≠ 0) (heq : edgeLift v₁ a₁ = edgeLift v₂ a₂) : v₁ = v₂ ∧ a₁ = a₂ := by
  have ha12 : a₁ = a₂ := by simpa using congrFun heq 0
  refine ⟨funext fun k ↦ ?_, ha12⟩
  have hk := congrFun heq k.succ
  simp only [edgeLift, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ha12] at hk
  exact mul_left_cancel₀ (ha12 ▸ ha) hk

theorem continuous_edgeLift {d : ℕ} :
    Continuous (fun p : (Fin d → ℝ) × ℝ ↦ edgeLift p.1 p.2) := by
  refine continuous_pi (Fin.cases (by simpa [edgeLift] using continuous_snd) fun k ↦ ?_)
  simp only [edgeLift, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
  exact continuous_snd.mul ((continuous_apply k).comp continuous_fst)

/-- Lift a node feature `v` into `ℝ^{d+1}` via `Fin.cons 1 v` (always nonzero and injective). -/
def nodeLift {d : ℕ} (v : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 v

lemma nodeLift_def {d : ℕ} (v : Fin d → ℝ) : nodeLift v = Fin.cons 1 v := by unfold nodeLift; rfl

@[simp]
lemma nodeLift_ne_zero {d : ℕ} (v : Fin d → ℝ) : nodeLift v ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp [nodeLift] at h0

lemma nodeLift_injective {d : ℕ} : Function.Injective (nodeLift (d := d)) := fun _ _ h ↦
  funext fun k ↦ by simpa [nodeLift] using congrFun h k.succ

theorem continuous_nodeLift {d : ℕ} : Continuous (nodeLift (d := d)) := by
  refine continuous_pi (Fin.cases (by simpa [nodeLift] using continuous_const) fun k ↦ ?_)
  simpa [nodeLift] using continuous_apply k

/-! ### Continuous Polynomial MPNN Realizing Injective Unanchored 1-WL Encodings -/

/-- Recursive pair `(dV_base l, dW_base l)` of layer dimensions prior to the final pooling step. -/
noncomputable def polyBaseDims (m n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 6)
  | l + 1 =>
    let prev := polyBaseDims m n l
    (prev.1 + monomDim (prev.2 + 1) n, prev.2 + monomDim (prev.1 + 1) m)

/-- Base constraint dimension at layer `l`. -/
noncomputable def polyBaseDV (m n l : ℕ) : ℕ := (polyBaseDims m n l).1

/-- Base variable dimension at layer `l`. -/
noncomputable def polyBaseDW (m n l : ℕ) : ℕ := (polyBaseDims m n l).2

lemma polyBaseDV_zero (m n : ℕ) : polyBaseDV m n 0 = 1 := by unfold polyBaseDV polyBaseDims; rfl

lemma polyBaseDW_zero (m n : ℕ) : polyBaseDW m n 0 = 6 := by unfold polyBaseDW polyBaseDims; rfl

lemma polyBaseDV_succ (m n l : ℕ) :
    polyBaseDV m n (l + 1) = polyBaseDV m n l + monomDim (polyBaseDW m n l + 1) n := by
  unfold polyBaseDV polyBaseDW; rw [polyBaseDims.eq_2]

lemma polyBaseDW_succ (m n l : ℕ) :
    polyBaseDW m n (l + 1) = polyBaseDW m n l + monomDim (polyBaseDV m n l + 1) m := by
  unfold polyBaseDV polyBaseDW; rw [polyBaseDims.eq_2]

/-- Constraint node dimension sequence for `polyBipartiteMPNN m n L`. -/
noncomputable def polyDV (m n L l : ℕ) : ℕ :=
  if l ≤ L then polyBaseDV m n l else monomDim (polyBaseDV m n L + 1) m

/-- Variable node dimension sequence for `polyBipartiteMPNN m n L`. -/
noncomputable def polyDW (m n L l : ℕ) : ℕ :=
  if l ≤ L then polyBaseDW m n l else polyBaseDW m n L + monomDim (polyBaseDW m n L + 1) n

/-- Variable-to-constraint message dimension sequence for `polyBipartiteMPNN m n L`. -/
noncomputable def polyMV (m n L l : ℕ) : ℕ :=
  if l < L then monomDim (polyBaseDW m n l + 1) n else 1

/-- Constraint-to-variable message dimension sequence for `polyBipartiteMPNN m n L`. -/
noncomputable def polyMW (m n L l : ℕ) : ℕ :=
  if l < L then monomDim (polyBaseDV m n l + 1) m else 1

lemma polyDV_zero (m n L : ℕ) : polyDV m n L 0 = 1 := by
  unfold polyDV; rw [ite_eq_left (Nat.zero_le L), polyBaseDV_zero]

lemma polyDW_zero (m n L : ℕ) : polyDW m n L 0 = 6 := by
  unfold polyDW; rw [ite_eq_left (Nat.zero_le L), polyBaseDW_zero]

lemma polyDV_of_le {m n L l : ℕ} (hl : l ≤ L) : polyDV m n L l = polyBaseDV m n l := by
  unfold polyDV; exact ite_eq_left hl

lemma polyDW_of_le {m n L l : ℕ} (hl : l ≤ L) : polyDW m n L l = polyBaseDW m n l := by
  unfold polyDW; exact ite_eq_left hl

lemma polyDV_of_eq {m n L l : ℕ} (heq : l = L) : polyDV m n L l = polyBaseDV m n L :=
  heq ▸ polyDV_of_le le_rfl

lemma polyDW_of_eq {m n L l : ℕ} (heq : l = L) : polyDW m n L l = polyBaseDW m n L :=
  heq ▸ polyDW_of_le le_rfl

lemma polyMV_of_lt {m n L l : ℕ} (hl : l < L) :
    polyMV m n L l = monomDim (polyBaseDW m n l + 1) n := by unfold polyMV; exact ite_eq_left hl

lemma polyMW_of_lt {m n L l : ℕ} (hl : l < L) :
    polyMW m n L l = monomDim (polyBaseDV m n l + 1) m := by unfold polyMW; exact ite_eq_left hl

lemma polyDV_succ_of_lt {m n L l : ℕ} (hl : l < L) :
    polyDV m n L (l + 1) = polyBaseDV m n l + monomDim (polyBaseDW m n l + 1) n := by
  rw [polyDV_of_le hl, polyBaseDV_succ]

lemma polyDW_succ_of_lt {m n L l : ℕ} (hl : l < L) :
    polyDW m n L (l + 1) = polyBaseDW m n l + monomDim (polyBaseDV m n l + 1) m := by
  rw [polyDW_of_le hl, polyBaseDW_succ]

lemma polyDV_succ_of_eq {m n L l : ℕ} (heq : l = L) :
    polyDV m n L (l + 1) = monomDim (polyBaseDV m n L + 1) m := by
  rw [heq]; unfold polyDV; exact ite_eq_right (Nat.not_succ_le_self L)

lemma polyDW_succ_of_eq {m n L l : ℕ} (heq : l = L) :
    polyDW m n L (l + 1) = polyBaseDW m n L + monomDim (polyBaseDW m n L + 1) n := by
  rw [heq]; unfold polyDW; exact ite_eq_right (Nat.not_succ_le_self L)

/-- Explicit `(L + 1)`-layer continuous polynomial MPNN whose readout tuple recovers the
stabilized unanchored bipartite 1-WL invariant `(consMultiset, varMultiset, varColor)`. -/
noncomputable def polyBipartiteMPNN (m n L : ℕ) :
    BipartiteMPNN (L + 1) (polyDV m n L) (polyDW m n L) (polyMV m n L) (polyMW m n L) 1 where
  p0 := castVec (polyDV_zero m n L)
  q0 := castVec (polyDW_zero m n L)
  p l s msg :=
    if hlt : l < L then
      castVec (polyDV_succ_of_lt hlt)
        (Fin.append (castVec (polyDV_of_le hlt.le).symm s)
          (castVec (polyMV_of_lt hlt).symm msg))
    else if heq : l = L then
      castVec (polyDV_succ_of_eq heq)
        (monomLift (d := polyBaseDV m n L + 1) (N := m)
          (nodeLift (castVec (polyDV_of_eq heq).symm s)))
    else 0
  q l t msg :=
    if hlt : l < L then
      castVec (polyDW_succ_of_lt hlt)
        (Fin.append (castVec (polyDW_of_le hlt.le).symm t)
          (castVec (polyMW_of_lt hlt).symm msg))
    else if heq : l = L then
      castVec (polyDW_succ_of_eq heq)
        (Fin.append (castVec (polyDW_of_eq heq).symm t)
          (monomLift (d := polyBaseDW m n L + 1) (N := n)
            (nodeLift (castVec (polyDW_of_eq heq).symm t))))
    else 0
  f l t a :=
    if hlt : l < L then
      castVec (polyMV_of_lt hlt)
        (monomLift (d := polyBaseDW m n l + 1) (N := n)
          (edgeLift (castVec (polyDW_of_le hlt.le).symm t) a))
    else 0
  g l s a :=
    if hlt : l < L then
      castVec (polyMW_of_lt hlt)
        (monomLift (d := polyBaseDV m n l + 1) (N := m)
          (edgeLift (castVec (polyDV_of_le hlt.le).symm s) a))
    else 0
  r _ _ _ := 0

lemma polyBipartiteMPNN_p0_def (m n L : ℕ) :
    (polyBipartiteMPNN m n L).p0 = castVec (polyDV_zero m n L) := by
  unfold polyBipartiteMPNN; rfl

lemma polyBipartiteMPNN_q0_def (m n L : ℕ) :
    (polyBipartiteMPNN m n L).q0 = castVec (polyDW_zero m n L) := by
  unfold polyBipartiteMPNN; rfl

lemma polyBipartiteMPNN_p_of_lt {m n L l : ℕ} (hlt : l < L)
    (s : Fin (polyDV m n L l) → ℝ) (msg : Fin (polyMV m n L l) → ℝ) :
    (polyBipartiteMPNN m n L).p l s msg =
      castVec (polyDV_succ_of_lt hlt)
        (Fin.append (castVec (polyDV_of_le hlt.le).symm s)
          (castVec (polyMV_of_lt hlt).symm msg)) := by
  unfold polyBipartiteMPNN; exact dite_eq_left hlt

lemma polyBipartiteMPNN_p_of_eq {m n L l : ℕ} (heq : l = L)
    (s : Fin (polyDV m n L l) → ℝ) (msg : Fin (polyMV m n L l) → ℝ) :
    (polyBipartiteMPNN m n L).p l s msg =
      castVec (polyDV_succ_of_eq heq)
        (monomLift (d := polyBaseDV m n L + 1) (N := m)
          (nodeLift (castVec (polyDV_of_eq heq).symm s))) := by
  have hnot : ¬ l < L := by omega
  unfold polyBipartiteMPNN; dsimp only; rw [dite_eq_right hnot, dite_eq_left heq]

lemma polyBipartiteMPNN_q_of_lt {m n L l : ℕ} (hlt : l < L)
    (t : Fin (polyDW m n L l) → ℝ) (msg : Fin (polyMW m n L l) → ℝ) :
    (polyBipartiteMPNN m n L).q l t msg =
      castVec (polyDW_succ_of_lt hlt)
        (Fin.append (castVec (polyDW_of_le hlt.le).symm t)
          (castVec (polyMW_of_lt hlt).symm msg)) := by
  unfold polyBipartiteMPNN; exact dite_eq_left hlt

lemma polyBipartiteMPNN_q_of_eq {m n L l : ℕ} (heq : l = L)
    (t : Fin (polyDW m n L l) → ℝ) (msg : Fin (polyMW m n L l) → ℝ) :
    (polyBipartiteMPNN m n L).q l t msg =
      castVec (polyDW_succ_of_eq heq)
        (Fin.append (castVec (polyDW_of_eq heq).symm t)
          (monomLift (d := polyBaseDW m n L + 1) (N := n)
            (nodeLift (castVec (polyDW_of_eq heq).symm t)))) := by
  have hnot : ¬ l < L := by omega
  unfold polyBipartiteMPNN; dsimp only; rw [dite_eq_right hnot, dite_eq_left heq]

lemma polyBipartiteMPNN_f_of_lt {m n L l : ℕ} (hlt : l < L)
    (t : Fin (polyDW m n L l) → ℝ) (a : ℝ) :
    (polyBipartiteMPNN m n L).f l t a =
      castVec (polyMV_of_lt hlt)
        (monomLift (d := polyBaseDW m n l + 1) (N := n)
          (edgeLift (castVec (polyDW_of_le hlt.le).symm t) a)) := by
  unfold polyBipartiteMPNN; exact dite_eq_left hlt

lemma polyBipartiteMPNN_g_of_lt {m n L l : ℕ} (hlt : l < L)
    (s : Fin (polyDV m n L l) → ℝ) (a : ℝ) :
    (polyBipartiteMPNN m n L).g l s a =
      castVec (polyMW_of_lt hlt)
        (monomLift (d := polyBaseDV m n l + 1) (N := m)
          (edgeLift (castVec (polyDV_of_le hlt.le).symm s) a)) := by
  unfold polyBipartiteMPNN; exact dite_eq_left hlt

@[simp, grind =]
theorem polyBipartiteMPNN_f_zero (m n L l : ℕ) (t : Fin (polyDW m n L l) → ℝ) :
    (polyBipartiteMPNN m n L).f l t 0 = 0 := by
  by_cases hlt : l < L
  · rw [polyBipartiteMPNN_f_of_lt hlt, (edgeLift_eq_zero_iff _ 0).mpr rfl, monomLift_zero,
      castVec_zero]
  · unfold polyBipartiteMPNN; exact dite_eq_right hlt

@[simp, grind =]
theorem polyBipartiteMPNN_g_zero (m n L l : ℕ) (s : Fin (polyDV m n L l) → ℝ) :
    (polyBipartiteMPNN m n L).g l s 0 = 0 := by
  by_cases hlt : l < L
  · rw [polyBipartiteMPNN_g_of_lt hlt, (edgeLift_eq_zero_iff _ 0).mpr rfl, monomLift_zero,
      castVec_zero]
  · unfold polyBipartiteMPNN; exact dite_eq_right hlt

private lemma continuous_fin_append {a b : ℕ} :
    Continuous (fun p : (Fin a → ℝ) × (Fin b → ℝ) ↦ Fin.append p.1 p.2) :=
  continuous_pi (Fin.addCases
    (fun i₁ ↦ by simp only [Fin.append_left]; exact (continuous_apply i₁).comp continuous_fst)
    (fun i₂ ↦ by simp only [Fin.append_right]; exact (continuous_apply i₂).comp continuous_snd))

theorem continuous_polyBipartiteMPNN_p0 (m n L : ℕ) :
    Continuous (polyBipartiteMPNN m n L).p0 := by
  rw [polyBipartiteMPNN_p0_def]; exact continuous_castVec _

theorem continuous_polyBipartiteMPNN_q0 (m n L : ℕ) :
    Continuous (polyBipartiteMPNN m n L).q0 := by
  rw [polyBipartiteMPNN_q0_def]; exact continuous_castVec _

theorem continuous_polyBipartiteMPNN_p (m n L l : ℕ) :
    Continuous (fun pr : (Fin (polyDV m n L l) → ℝ) × (Fin (polyMV m n L l) → ℝ) ↦
      (polyBipartiteMPNN m n L).p l pr.1 pr.2) := by
  by_cases hlt : l < L
  · simp_rw [polyBipartiteMPNN_p_of_lt hlt]
    exact (continuous_castVec _).comp (continuous_fin_append.comp
      (((continuous_castVec _).comp continuous_fst).prodMk
        ((continuous_castVec _).comp continuous_snd)))
  · by_cases heq : l = L
    · simp_rw [polyBipartiteMPNN_p_of_eq heq]
      exact (continuous_castVec _).comp (continuous_monomLift.comp
        (continuous_nodeLift.comp ((continuous_castVec _).comp continuous_fst)))
    · rw [show (fun pr : (Fin (polyDV m n L l) → ℝ) × (Fin (polyMV m n L l) → ℝ) ↦
          (polyBipartiteMPNN m n L).p l pr.1 pr.2) = fun _ ↦ 0 from funext fun _ ↦ by
        unfold polyBipartiteMPNN; dsimp only; rw [dite_eq_right hlt, dite_eq_right heq]]
      exact continuous_const

theorem continuous_polyBipartiteMPNN_q (m n L l : ℕ) :
    Continuous (fun pr : (Fin (polyDW m n L l) → ℝ) × (Fin (polyMW m n L l) → ℝ) ↦
      (polyBipartiteMPNN m n L).q l pr.1 pr.2) := by
  by_cases hlt : l < L
  · simp_rw [polyBipartiteMPNN_q_of_lt hlt]
    exact (continuous_castVec _).comp (continuous_fin_append.comp
      (((continuous_castVec _).comp continuous_fst).prodMk
        ((continuous_castVec _).comp continuous_snd)))
  · by_cases heq : l = L
    · simp_rw [polyBipartiteMPNN_q_of_eq heq]
      have hcast : Continuous (fun pr : (Fin (polyDW m n L l) → ℝ) ×
          (Fin (polyMW m n L l) → ℝ) ↦ castVec (polyDW_of_eq heq).symm pr.1) :=
        (continuous_castVec (polyDW_of_eq heq).symm).comp continuous_fst
      exact (continuous_castVec _).comp (continuous_fin_append.comp
        (hcast.prodMk (continuous_monomLift.comp (continuous_nodeLift.comp hcast))))
    · rw [show (fun pr : (Fin (polyDW m n L l) → ℝ) × (Fin (polyMW m n L l) → ℝ) ↦
          (polyBipartiteMPNN m n L).q l pr.1 pr.2) = fun _ ↦ 0 from funext fun _ ↦ by
        unfold polyBipartiteMPNN; dsimp only; rw [dite_eq_right hlt, dite_eq_right heq]]
      exact continuous_const

theorem continuous_polyBipartiteMPNN_f (m n L l : ℕ) :
    Continuous (fun pr : (Fin (polyDW m n L l) → ℝ) × ℝ ↦
      (polyBipartiteMPNN m n L).f l pr.1 pr.2) := by
  by_cases hlt : l < L
  · simp_rw [polyBipartiteMPNN_f_of_lt hlt]
    exact (continuous_castVec _).comp (continuous_monomLift.comp (continuous_edgeLift.comp
      (((continuous_castVec _).comp continuous_fst).prodMk continuous_snd)))
  · rw [show (fun pr : (Fin (polyDW m n L l) → ℝ) × ℝ ↦
        (polyBipartiteMPNN m n L).f l pr.1 pr.2) = fun _ ↦ 0 from funext fun _ ↦ by
      unfold polyBipartiteMPNN; exact dite_eq_right hlt]
    exact continuous_const

theorem continuous_polyBipartiteMPNN_g (m n L l : ℕ) :
    Continuous (fun pr : (Fin (polyDV m n L l) → ℝ) × ℝ ↦
      (polyBipartiteMPNN m n L).g l pr.1 pr.2) := by
  by_cases hlt : l < L
  · simp_rw [polyBipartiteMPNN_g_of_lt hlt]
    exact (continuous_castVec _).comp (continuous_monomLift.comp (continuous_edgeLift.comp
      (((continuous_castVec _).comp continuous_fst).prodMk continuous_snd)))
  · rw [show (fun pr : (Fin (polyDV m n L l) → ℝ) × ℝ ↦
        (polyBipartiteMPNN m n L).g l pr.1 pr.2) = fun _ ↦ 0 from funext fun _ ↦ by
      unfold polyBipartiteMPNN; exact dite_eq_right hlt]
    exact continuous_const

private lemma castVec_sum {a b : ℕ} (h : a = b) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin b → ℝ)) : ∑ i ∈ s, castVec h (f i) = castVec h (∑ i ∈ s, f i) := by
  subst h; simp

private lemma fin_append_sum {a b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin a → ℝ)) (g : ι → (Fin b → ℝ)) :
    ∑ i ∈ s, Fin.append (f i) (g i) = Fin.append (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  ext k; refine Fin.addCases (fun i₁ ↦ by simp) (fun i₂ ↦ by simp) k

private lemma fin_append_inj {a b : ℕ} {u₁ u₂ : Fin a → ℝ} {v₁ v₂ : Fin b → ℝ} :
    Fin.append u₁ v₁ = Fin.append u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg finLeft h, by simpa using congrArg finRight h⟩,
   fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩

private lemma sum_monomLift_edgeLift_iff {d N : ℕ} {α₁ α₂ β : Type*}
    {s₁ : Finset α₁} {s₂ : Finset α₂}
    {v₁ : α₁ → (Fin d → ℝ)} {v₂ : α₂ → (Fin d → ℝ)}
    {a₁ : α₁ → ℝ} {a₂ : α₂ → ℝ} {c₁ : α₁ → β} {c₂ : α₂ → β}
    (hs₁ : s₁.card ≤ N) (hs₂ : s₂.card ≤ N)
    (ha₁ : ∀ x ∈ s₁, a₁ x ≠ 0) (ha₂ : ∀ y ∈ s₂, a₂ y ≠ 0)
    (hiff : ∀ x y, v₁ x = v₂ y ↔ c₁ x = c₂ y) :
    ∑ x ∈ s₁, monomLift (d := d + 1) (N := N) (edgeLift (v₁ x) (a₁ x)) =
      ∑ y ∈ s₂, monomLift (d := d + 1) (N := N) (edgeLift (v₂ y) (a₂ y)) ↔
      s₁.val.map (fun x ↦ (c₁ x, a₁ x)) = s₂.val.map (fun y ↦ (c₂ y, a₂ y)) := by
  let S₁ := s₁.val.map fun x ↦ edgeLift (v₁ x) (a₁ x)
  let S₂ := s₂.val.map fun y ↦ edgeLift (v₂ y) (a₂ y)
  have hS_iff :
      (S₁.map (monomLift (d := d + 1) (N := N))).sum =
        (S₂.map (monomLift (d := d + 1) (N := N))).sum ↔ S₁ = S₂ := by
    refine ⟨fun heq ↦ multiset_vec_eq_of_sum_monom_eq (by simpa [S₁] using hs₁)
      (by simpa [S₂] using hs₂) ?_ ?_ heq, fun h ↦ by rw [h]⟩
    · intro w hw; obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hw
      rw [ne_eq, edgeLift_eq_zero_iff]; exact ha₁ x (Finset.mem_coe.mp hx)
    · intro w hw; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hw
      rw [ne_eq, edgeLift_eq_zero_iff]; exact ha₂ y (Finset.mem_coe.mp hy)
  have hsum₁ : (∑ x ∈ s₁, monomLift (d := d + 1) (N := N) (edgeLift (v₁ x) (a₁ x))) =
      (S₁.map (monomLift (d := d + 1) (N := N))).sum := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl
  have hsum₂ : (∑ y ∈ s₂, monomLift (d := d + 1) (N := N) (edgeLift (v₂ y) (a₂ y))) =
      (S₂.map (monomLift (d := d + 1) (N := N))).sum := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl
  rw [hsum₁, hsum₂, hS_iff]
  constructor
  · refine multiset_map_eq_of_rel_mem fun x hx y _ hedge ↦ ?_
    obtain ⟨hv, ha⟩ := edgeLift_inj_of_ne_zero (ha₁ x (Finset.mem_coe.mp hx)) hedge
    exact Prod.ext ((hiff x y).mp hv) ha
  · refine multiset_map_eq_of_rel_mem fun x _ y _ hp ↦ ?_
    obtain ⟨hc, ha⟩ := Prod.mk.inj hp
    rw [ha, (hiff x y).mpr hc]

private lemma sum_monomLift_nodeLift_eq_map {d N : ℕ} {α₁ α₂ β : Type*}
    {s₁ : Finset α₁} {s₂ : Finset α₂}
    {v₁ : α₁ → (Fin d → ℝ)} {v₂ : α₂ → (Fin d → ℝ)} {c₁ : α₁ → β} {c₂ : α₂ → β}
    (hs₁ : s₁.card ≤ N) (hs₂ : s₂.card ≤ N)
    (hiff : ∀ x y, v₁ x = v₂ y → c₁ x = c₂ y)
    (hsum : ∑ x ∈ s₁, monomLift (d := d + 1) (N := N) (nodeLift (v₁ x)) =
      ∑ y ∈ s₂, monomLift (d := d + 1) (N := N) (nodeLift (v₂ y))) :
    s₁.val.map c₁ = s₂.val.map c₂ := by
  let S₁ := s₁.val.map fun x ↦ nodeLift (v₁ x)
  let S₂ := s₂.val.map fun y ↦ nodeLift (v₂ y)
  have hS : S₁ = S₂ := by
    refine multiset_vec_eq_of_sum_monom_eq (by simpa [S₁] using hs₁) (by simpa [S₂] using hs₂)
      (fun w hw ↦ by obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hw; exact nodeLift_ne_zero _)
      (fun w hw ↦ by obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hw; exact nodeLift_ne_zero _) ?_
    simpa only [S₁, S₂, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hsum
  exact multiset_map_eq_of_rel_mem (fun x _ y _ hnode ↦ hiff x y (nodeLift_injective hnode)) hS

private lemma polyBipartiteMPNN_layerStates_iff_of_le {M N L m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : m₁ ≤ M) (hn₁ : n₁ ≤ N) (hm₂ : m₂ ≤ M) (hn₂ : n₂ ≤ N)
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) :
    ∀ l ≤ L,
      (∀ (i₁ : Fin m₁) (i₂ : Fin m₂),
        ((polyBipartiteMPNN M N L).layerStates P₁ l).1 i₁ =
          ((polyBipartiteMPNN M N L).layerStates P₂ l).1 i₂ ↔
        bipartiteConsColor P₁ l i₁ = bipartiteConsColor P₂ l i₂) ∧
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂),
        ((polyBipartiteMPNN M N L).layerStates P₁ l).2 j₁ =
          ((polyBipartiteMPNN M N L).layerStates P₂ l).2 j₂ ↔
        bipartiteVarColor P₁ l j₁ = bipartiteVarColor P₂ l j₂) := by
  intro l
  induction l with
  | zero =>
    intro _
    refine ⟨fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
    · simp only [BipartiteMPNN.layerStates_zero, polyBipartiteMPNN_p0_def,
        (castVec_injective _).eq_iff, bipartiteConsColor_zero]
      exact ⟨congrArg Sum.inl, fun h ↦ by injection h⟩
    · simp only [BipartiteMPNN.layerStates_zero, polyBipartiteMPNN_q0_def,
        (castVec_injective _).eq_iff, bipartiteVarColor_zero]
      exact ⟨congrArg Sum.inr, fun h ↦ by injection h⟩
  | succ l ih =>
    intro hl
    obtain ⟨ihV, ihW⟩ := ih (Nat.le_of_succ_le hl)
    have hlt : l < L := hl
    refine ⟨fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
    · simp only [BipartiteMPNN.layerStates_succ, polyBipartiteMPNN_p_of_lt hlt,
        (castVec_injective (polyDV_succ_of_lt hlt)).eq_iff, fin_append_inj,
        (castVec_injective (polyDV_of_le hlt.le).symm).eq_iff,
        (castVec_injective (polyMV_of_lt hlt).symm).eq_iff,
        polyBipartiteMPNN_f_of_lt hlt, castVec_sum,
        (castVec_injective (polyMV_of_lt hlt)).eq_iff, bipartiteConsColor_succ]
      refine Iff.trans (and_congr (ihV i₁ i₂) ?_)
        ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ Prod.mk.inj h⟩
      exact sum_monomLift_edgeLift_iff
        ((Finset.card_le_univ _).trans (by simpa using hn₁))
        ((Finset.card_le_univ _).trans (by simpa using hn₂))
        (fun j hj ↦ (StandardMILP.mem_varNeighbors_iff P₁ i₁ j).mp hj)
        (fun j hj ↦ (StandardMILP.mem_varNeighbors_iff P₂ i₂ j).mp hj)
        fun j₁ j₂ ↦ by rw [(castVec_injective (polyDW_of_le hlt.le).symm).eq_iff]; exact ihW j₁ j₂
    · simp only [BipartiteMPNN.layerStates_succ, polyBipartiteMPNN_q_of_lt hlt,
        (castVec_injective (polyDW_succ_of_lt hlt)).eq_iff, fin_append_inj,
        (castVec_injective (polyDW_of_le hlt.le).symm).eq_iff,
        (castVec_injective (polyMW_of_lt hlt).symm).eq_iff,
        polyBipartiteMPNN_g_of_lt hlt, castVec_sum,
        (castVec_injective (polyMW_of_lt hlt)).eq_iff, bipartiteVarColor_succ]
      refine Iff.trans (and_congr (ihW j₁ j₂) ?_)
        ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ Prod.mk.inj h⟩
      exact sum_monomLift_edgeLift_iff
        ((Finset.card_le_univ _).trans (by simpa using hm₁))
        ((Finset.card_le_univ _).trans (by simpa using hm₂))
        (fun i hi ↦ (StandardMILP.mem_consNeighbors_iff P₁ j₁ i).mp hi)
        (fun i hi ↦ (StandardMILP.mem_consNeighbors_iff P₂ j₂ i).mp hi)
        fun i₁ i₂ ↦ by rw [(castVec_injective (polyDV_of_le hlt.le).symm).eq_iff]; exact ihV i₁ i₂

/-- Heterogeneous-dimension injectivity of `polyBipartiteMPNN M N L`: equality of the
`(L + 1)`-layer readout tuple `(∑ s_i, ∑ t_{j'}, t_j)` for any two MILPs of dimensions
`m₁, m₂ ≤ M` and `n₁, n₂ ≤ N` implies equality of `(bipartiteConsMultiset, bipartiteVarMultiset,
bipartiteVarColor)` at round `L`. -/
theorem polyBipartiteMPNN_injective_of_le {M N L m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : m₁ ≤ M) (hn₁ : n₁ ≤ N) (hm₂ : m₂ ≤ M) (hn₂ : n₂ ≤ N)
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂} {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hVsum : ∑ i : Fin m₁, ((polyBipartiteMPNN M N L).layerStates P₁ (L + 1)).1 i =
      ∑ i : Fin m₂, ((polyBipartiteMPNN M N L).layerStates P₂ (L + 1)).1 i)
    (hWsum : ∑ j' : Fin n₁, ((polyBipartiteMPNN M N L).layerStates P₁ (L + 1)).2 j' =
      ∑ j' : Fin n₂, ((polyBipartiteMPNN M N L).layerStates P₂ (L + 1)).2 j')
    (hWj : ((polyBipartiteMPNN M N L).layerStates P₁ (L + 1)).2 j₁ =
      ((polyBipartiteMPNN M N L).layerStates P₂ (L + 1)).2 j₂) :
    bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L ∧
      bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L ∧
      bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₂ L j₂ := by
  obtain ⟨hV_iff, hW_iff⟩ := polyBipartiteMPNN_layerStates_iff_of_le hm₁ hn₁ hm₂ hn₂ P₁ P₂ L le_rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [BipartiteMPNN.layerStates_succ, polyBipartiteMPNN_p_of_eq rfl, castVec_sum,
      (castVec_injective (polyDV_succ_of_eq rfl)).eq_iff] at hVsum
    rw [bipartiteConsMultiset_def, bipartiteConsMultiset_def]
    exact sum_monomLift_nodeLift_eq_map (by simpa using hm₁) (by simpa using hm₂)
      (fun i₁ i₂ h ↦ (hV_iff i₁ i₂).mp ((castVec_injective (polyDV_of_eq rfl).symm) h)) hVsum
  · simp only [BipartiteMPNN.layerStates_succ, polyBipartiteMPNN_q_of_eq rfl, castVec_sum,
      (castVec_injective (polyDW_succ_of_eq rfl)).eq_iff, fin_append_sum, fin_append_inj] at hWsum
    rw [bipartiteVarMultiset_def, bipartiteVarMultiset_def]
    exact sum_monomLift_nodeLift_eq_map (by simpa using hn₁) (by simpa using hn₂)
      (fun j₁' j₂' h ↦ (hW_iff j₁' j₂').mp ((castVec_injective (polyDW_of_eq rfl).symm) h))
      hWsum.2
  · simp only [BipartiteMPNN.layerStates_succ, polyBipartiteMPNN_q_of_eq rfl,
      (castVec_injective (polyDW_succ_of_eq rfl)).eq_iff, fin_append_inj,
      (castVec_injective (polyDW_of_eq rfl).symm).eq_iff] at hWj
    exact (hW_iff j₁ j₂).mp hWj.1

/-- Equality of the `(L + 1)`-layer readout tuple `(∑ s_i, ∑ t_{j'}, t_j)` of
`polyBipartiteMPNN m n L` implies equality of `(bipartiteConsMultiset, bipartiteVarMultiset,
bipartiteVarColor)` at round `L`. -/
theorem polyBipartiteMPNN_injective {m n L : ℕ}
    {P₁ P₂ : StandardMILP m n} {j₁ j₂ : Fin n}
    (hVsum : ∑ i : Fin m, ((polyBipartiteMPNN m n L).layerStates P₁ (L + 1)).1 i =
      ∑ i : Fin m, ((polyBipartiteMPNN m n L).layerStates P₂ (L + 1)).1 i)
    (hWsum : ∑ j' : Fin n, ((polyBipartiteMPNN m n L).layerStates P₁ (L + 1)).2 j' =
      ∑ j' : Fin n, ((polyBipartiteMPNN m n L).layerStates P₂ (L + 1)).2 j')
    (hWj : ((polyBipartiteMPNN m n L).layerStates P₁ (L + 1)).2 j₁ =
      ((polyBipartiteMPNN m n L).layerStates P₂ (L + 1)).2 j₂) :
    bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L ∧
      bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L ∧
      bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₂ L j₂ :=
  polyBipartiteMPNN_injective_of_le le_rfl le_rfl le_rfl le_rfl hVsum hWsum hWj

end Papers.arxiv_2512_09355
