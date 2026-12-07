module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Papers.arxiv_2510_02727.Cardinality
public import Papers.arxiv_2510_02727.DegeneracyFormula
public import Papers.arxiv_2510_02727.MotzkinSpecialization
public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Papers.arxiv_2510_02727.MassLayers
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Occupation-Profile Continued Fraction and Degeneracy Expansion

Formalizes Section 8.2 and the second half of Appendix N
from `arXiv:2510.02727v2`:

- Height-translated excursion weights `occTailWeight` and full profile weight `occFullWeight`,
  with multivariate formal power series `occTailSeries` ($E_h(\mathbf{y}; t)$) and
  `occProfileSeries` ($F^+(\mathbf{y}; t)$).
- Functional equation `occTailSeries_eq`, algebraic
  resolvent identity `occTailSeries_eq_inverse`, infinite Jacobi
  continued-fraction representation `occProfileSeries_eq_cfLimit`,
  and coefficientwise stabilization of height-`b` truncations through degree `2 * b + 1`.
- Cardinality-tuple expansion `coeff_occProfileSeries_eq_sum_degeneracy` and exact monomial
  coefficient extraction
  `mvcoeff_coeff_occProfileSeries_eq_pathDegeneracy`.
- Specialization `y_h = 1` recovering `motzkinWalkSeries` and
  `motzkin_eq_sum_pathDegeneracy`, plus the explicit `[t^4] F^+(y; t)` check.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Occupation-Profile Weights and Generating Series -/

/-- Arrival-weighted excursion monomial $\prod_{d=1}^D y_{h + k_d}$ excluding the initial visit. -/
noncomputable def occTailWeight (R : Type*) [CommSemiring R] (h : ℕ) {D : ℕ}
    (p : TrinomialWalk D) : MvPolynomial ℕ R :=
  ∏ d : Fin D, MvPolynomial.X (h + (p.posProj d.succ).toNat)

/-- Full occupation-profile monomial $\prod_{d=0}^D y_{k_d}$ including the root visit. -/
noncomputable def occFullWeight (R : Type*) [CommSemiring R] {D : ℕ}
    (p : TrinomialWalk D) : MvPolynomial ℕ R :=
  ∏ d : Fin (D + 1), MvPolynomial.X (p.posProj d).toNat

/-- Restoring the root factor `y_0` converts `occTailWeight R 0 p` into `occFullWeight R p`. -/
theorem occFullWeight_eq_X_zero_mul (R : Type*) [CommSemiring R] {D : ℕ}
    (p : TrinomialWalk D) :
    occFullWeight R p = MvPolynomial.X 0 * occTailWeight R 0 p := by
  dsimp only [occFullWeight, occTailWeight]
  rw [Fin.prod_univ_succ, p.posProj_zero, Int.toNat_zero]
  congr 1
  exact Finset.prod_congr rfl fun d _ ↦ by rw [zero_add]

/-- Height-`h` translated excursion series $E_h(\mathbf{y}; t)$. -/
noncomputable def occTailSeries (R : Type*) [CommSemiring R] (h : ℕ) :
    PowerSeries (MvPolynomial ℕ R) :=
  PowerSeries.mk fun D ↦ ∑ p ∈ PosWalksAt D 0, occTailWeight R h p

/-- Degree-`D` coefficient of `occTailSeries R h`. -/
@[simp] theorem coeff_occTailSeries (R : Type*) [CommSemiring R] (h D : ℕ) :
    PowerSeries.coeff D (occTailSeries R h) =
      ∑ p ∈ PosWalksAt D 0, occTailWeight R h p :=
  PowerSeries.coeff_mk D _

/-- Full occupation-profile power series $F^+(\mathbf{y}; t) = y_0 E_0(\mathbf{y}; t)$. -/
noncomputable def occProfileSeries (R : Type*) [CommSemiring R] :
    PowerSeries (MvPolynomial ℕ R) :=
  PowerSeries.C (MvPolynomial.X 0) * occTailSeries R 0

/-- Degree-`D` coefficient of `occProfileSeries R` expressed as the path-weight sum of
`occFullWeight R p`. -/
@[simp] theorem coeff_occProfileSeries (R : Type*) [CommSemiring R] (D : ℕ) :
    PowerSeries.coeff D (occProfileSeries R) =
      ∑ p ∈ PosWalksAt D 0, occFullWeight R p := by
  rw [occProfileSeries, PowerSeries.coeff_C_mul, coeff_occTailSeries, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (occFullWeight_eq_X_zero_mul R p).symm

/-- Constant coefficient of `occTailSeries R h` equals `1`. -/
@[simp] theorem constantCoeff_occTailSeries (R : Type*) [CommSemiring R] (h : ℕ) :
    PowerSeries.constantCoeff (occTailSeries R h) = 1 := by
  have hPos0 : PosWalksAt 0 0 = {TrinomialWalk.ofSteps Fin.elim0} := by
    ext p; rw [Finset.mem_singleton, mem_PosWalksAt]
    constructor
    · rintro ⟨_, _⟩; apply TrinomialWalk.posProj_injective; ext d
      have hd : d = 0 := Fin.ext (by omega)
      rw [hd, TrinomialWalk.posProj_zero, TrinomialWalk.posProj_zero]
    · rintro rfl; refine ⟨by simp, fun d ↦ by
        have hd : d = 0 := Fin.ext (by omega); rw [hd, TrinomialWalk.posProj_zero]⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_occTailSeries, hPos0,
    Finset.sum_singleton, occTailWeight, Fintype.prod_empty]

/-- Constant coefficient of `occProfileSeries R` equals `y_0` (never `1`). -/
@[simp] theorem constantCoeff_occProfileSeries (R : Type*) [CommSemiring R] :
    PowerSeries.constantCoeff (occProfileSeries R) = MvPolynomial.X 0 := by
  rw [occProfileSeries, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_occTailSeries, mul_one]

/-- Every `occTailSeries R h` is a unit in `(MvPolynomial ℕ R)⟦X⟧`. -/
theorem isUnit_occTailSeries (R : Type*) [CommRing R] (h : ℕ) :
    IsUnit (occTailSeries R h) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_occTailSeries]; exact isUnit_one)

/-! ### First-Return Weight Splitting and Functional Equation for `E_h` -/

private theorem toNat_posProj_eq_prefixHeight {D : ℕ}
    (p : { p : TrinomialWalk D // p ∈ PosWalksAt D 0 }) (d : Fin (D + 1)) :
    (p.1.posProj d).toNat = (posWalksEquivMotzkinPath D p).1.prefixHeight d.1 := by
  have hpref := p.1.stepPrefixSum_stepInc d.1 (Nat.lt_succ_iff.mp d.2)
  have hcast := (posWalksEquivMotzkinPath D p).1.intCast_prefixHeight d.1
  change TrinomialWalk.stepPrefixSum p.1.stepInc d.1 = p.1.posProj d at hpref
  change ((posWalksEquivMotzkinPath D p).1.prefixHeight d.1 : ℤ) =
    TrinomialWalk.stepPrefixSum p.1.stepInc d.1 at hcast
  omega

private theorem occTailWeight_decomp_inl (R : Type*) [CommSemiring R] (h n : ℕ)
    (q : { p : TrinomialWalk (n + 1) // p ∈ PosWalksAt (n + 1) 0 }) :
    occTailWeight R h ((posWalksAtDecompEquiv n).symm (Sum.inl q)).1 =
      MvPolynomial.X h * occTailWeight R h q.1 := by
  let p := (posWalksAtDecompEquiv n).symm (Sum.inl q)
  set mq := (posWalksEquivMotzkinPath (n + 1) q).1
  have hm := posWalksAtDecompEquiv_symm_inl_path n q
  have hp_pos : ∀ d : Fin (n + 2), (p.1.posProj d.succ).toNat = mq.prefixHeight d.1 := fun d ↦ by
    rw [toNat_posProj_eq_prefixHeight p d.succ, hm, LukasiewiczPath.prefixHeight_cast,
      Fin.val_succ, add_comm d.1 1, LukasiewiczPath.prefixHeight_append_add]
  dsimp only [occTailWeight]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [hp_pos 0, Fin.val_zero, mq.prefixHeight_zero, add_zero]
  · refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [hp_pos d.succ, toNat_posProj_eq_prefixHeight q d.succ]

private theorem occTailWeight_decomp_inr (R : Type*) [CommSemiring R] (h n : ℕ) (r : Fin (n + 1))
    (q₁ : { p : TrinomialWalk r.1 // p ∈ PosWalksAt r.1 0 })
    (q₂ : { p : TrinomialWalk (n - r.1) // p ∈ PosWalksAt (n - r.1) 0 }) :
    occTailWeight R h ((posWalksAtDecompEquiv n).symm (Sum.inr ⟨r, q₁, q₂⟩)).1 =
      MvPolynomial.X h * MvPolynomial.X (h + 1) *
        occTailWeight R (h + 1) q₁.1 * occTailWeight R h q₂.1 := by
  let p := (posWalksAtDecompEquiv n).symm (Sum.inr ⟨r, q₁, q₂⟩)
  set m₁ := (posWalksEquivMotzkinPath r.1 q₁).1
  set m₂ := (posWalksEquivMotzkinPath (n - r.1) q₂).1
  have hm := posWalksAtDecompEquiv_symm_inr_path n r q₁ q₂
  have hp_left : ∀ k : ℕ, (hk : k ≤ r.1) →
      (p.1.posProj ⟨k + 1, by omega⟩).toNat = m₁.prefixHeight k + 1 := fun k hk ↦ by
    rw [toNat_posProj_eq_prefixHeight p ⟨k + 1, by omega⟩, hm, LukasiewiczPath.prefixHeight_cast,
      LukasiewiczPath.prefixHeight_append_of_le _ _ (by omega : k + 1 ≤ r.1 + 2),
      m₁.prefixHeight_nest_succ hk]
  have hp_ret : (p.1.posProj ⟨r.1 + 2, by omega⟩).toNat = 0 := by
    rw [toNat_posProj_eq_prefixHeight p ⟨r.1 + 2, by omega⟩, hm, LukasiewiczPath.prefixHeight_cast,
      LukasiewiczPath.prefixHeight_append_of_le _ _ le_rfl, LukasiewiczPath.prefixHeight_self]
  have hp_right : ∀ k : ℕ, (hk : k < n - r.1) →
      (p.1.posProj ⟨r.1 + 2 + (k + 1), by omega⟩).toNat = m₂.prefixHeight (k + 1) :=
    fun k hk ↦ by
      rw [toNat_posProj_eq_prefixHeight p ⟨r.1 + 2 + (k + 1), by omega⟩, hm,
        LukasiewiczPath.prefixHeight_cast, LukasiewiczPath.prefixHeight_append_add]
  conv_lhs => dsimp only [occTailWeight]
  have hsum : (r.1 + 1) + (n - r.1 + 1) = n + 2 := by omega
  rw [← Fintype.prod_equiv (finCongr hsum)
    (fun d : Fin ((r.1 + 1) + (n - r.1 + 1)) ↦
      (MvPolynomial.X (h + (p.1.posProj (finCongr hsum d).succ).toNat) : MvPolynomial ℕ R))
    (fun d : Fin (n + 2) ↦ MvPolynomial.X (h + (p.1.posProj d.succ).toNat))
    (fun _ ↦ rfl), Fin.prod_univ_add, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0_eq : (finCongr hsum (Fin.castAdd (n - r.1 + 1) 0)).succ = ⟨0 + 1, by omega⟩ :=
    Fin.ext rfl
  have hret_eq : (finCongr hsum (Fin.natAdd (r.1 + 1) 0)).succ = ⟨r.1 + 2, by omega⟩ :=
    Fin.ext (by simp)
  have hfirst_head :
      (MvPolynomial.X
        (h + (p.1.posProj (finCongr hsum (Fin.castAdd (n - r.1 + 1) 0)).succ).toNat) :
        MvPolynomial ℕ R) = MvPolynomial.X (h + 1) := by
    rw [h0_eq, hp_left 0 (Nat.zero_le _), m₁.prefixHeight_zero, zero_add]
  have hfirst_tail :
      (∏ s : Fin r.1, (MvPolynomial.X (h +
        (p.1.posProj (finCongr hsum (Fin.castAdd (n - r.1 + 1) s.succ)).succ).toNat) :
        MvPolynomial ℕ R)) = occTailWeight R (h + 1) q₁.1 := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hs_eq : (finCongr hsum (Fin.castAdd (n - r.1 + 1) s.succ)).succ =
        ⟨(s.1 + 1) + 1, by omega⟩ := Fin.ext (by simp)
    rw [hs_eq, hp_left (s.1 + 1) s.isLt, toNat_posProj_eq_prefixHeight q₁ s.succ]
    change MvPolynomial.X (h + (m₁.prefixHeight (s.1 + 1) + 1)) =
      MvPolynomial.X (h + 1 + m₁.prefixHeight s.succ.1)
    rw [Fin.val_succ, add_assoc, add_comm 1 (m₁.prefixHeight (s.1 + 1))]
  have hsec_head :
      (MvPolynomial.X (h + (p.1.posProj (finCongr hsum (Fin.natAdd (r.1 + 1) 0)).succ).toNat) :
        MvPolynomial ℕ R) = MvPolynomial.X h := by
    rw [hret_eq, hp_ret, add_zero]
  have hsec_tail :
      (∏ t : Fin (n - r.1), (MvPolynomial.X (h +
        (p.1.posProj (finCongr hsum (Fin.natAdd (r.1 + 1) t.succ)).succ).toNat) :
        MvPolynomial ℕ R)) = occTailWeight R h q₂.1 := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have ht_eq : (finCongr hsum (Fin.natAdd (r.1 + 1) t.succ)).succ =
        ⟨r.1 + 2 + (t.1 + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [ht_eq, hp_right t.1 t.isLt, toNat_posProj_eq_prefixHeight q₂ t.succ]
    rfl
  rw [hfirst_head, hfirst_tail, hsec_head, hsec_tail]
  ring

/-- Functional equation $E_h(\mathbf{y}; t) = 1 + t y_h E_h(\mathbf{y}; t) + t^2 y_h y_{h+1}
E_{h+1}(\mathbf{y}; t) E_h(\mathbf{y}; t)$. -/
theorem occTailSeries_eq (R : Type*) [CommSemiring R] (h : ℕ) :
    occTailSeries R h =
      1 + PowerSeries.C (MvPolynomial.X h) * PowerSeries.X * occTailSeries R h +
        PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2 *
          occTailSeries R (h + 1) * occTailSeries R h := by
  have hPos1 : PosWalksAt 1 0 = {TrinomialWalk.ofSteps (fun _ ↦ TriStep.stay)} := by
    ext p; rw [Finset.mem_singleton, mem_PosWalksAt]
    constructor
    · rintro ⟨hend, _⟩; apply TrinomialWalk.posProj_injective; ext d
      fin_cases d
      · simp
      · have h1 : p.posProj ⟨1, by omega⟩ = 0 := by
          rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, TrinomialWalk.posProj_last,
            hend]
        change p.posProj ⟨1, by omega⟩ =
          (TrinomialWalk.ofSteps fun _ ↦ TriStep.stay).posProj ⟨1, by omega⟩
        rw [h1, TrinomialWalk.posProj_ofSteps]
        change 0 = TrinomialWalk.stepPrefixSum (fun _ ↦ TriStep.stay) ((0 : Fin 1).1 + 1)
        rw [TrinomialWalk.stepPrefixSum_succ, Fin.val_zero, TrinomialWalk.stepPrefixSum_zero,
          zero_add, TriStep.stay_val]
    · rintro rfl; refine ⟨by simp, fun d ↦ ?_⟩
      fin_cases d
      · change 0 ≤ (TrinomialWalk.ofSteps (D := 1) fun _ ↦ TriStep.stay).posProj 0
        rw [TrinomialWalk.posProj_zero]
      · rw [TrinomialWalk.posProj_ofSteps]
        change 0 ≤ TrinomialWalk.stepPrefixSum (fun _ ↦ TriStep.stay) ((0 : Fin 1).1 + 1)
        rw [TrinomialWalk.stepPrefixSum_succ, Fin.val_zero, TrinomialWalk.stepPrefixSum_zero,
          zero_add, TriStep.stay_val]
  ext D : 1
  rcases D with _ | _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_occTailSeries]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_one, map_mul, map_pow,
      PowerSeries.constantCoeff_X, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
  · have hw1 : occTailWeight R h (TrinomialWalk.ofSteps (D := 1) fun _ ↦ TriStep.stay) =
        MvPolynomial.X h := by
      dsimp only [occTailWeight]
      rw [Fin.prod_univ_one, TrinomialWalk.posProj_ofSteps]
      change MvPolynomial.X
        (h + (TrinomialWalk.stepPrefixSum (fun _ ↦ TriStep.stay) ((0 : Fin 1).1 + 1)).toNat) = _
      rw [TrinomialWalk.stepPrefixSum_succ, Fin.val_zero, TrinomialWalk.stepPrefixSum_zero,
        zero_add, TriStep.stay_val, Int.toNat_zero, add_zero]
    rw [coeff_occTailSeries, hPos1, Finset.sum_singleton, hw1,
      show PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2 *
          occTailSeries R (h + 1) * occTailSeries R h =
        PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) *
          (PowerSeries.X ^ 2 * (occTailSeries R (h + 1) * occTailSeries R h)) by ring,
      map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero 0), zero_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_occTailSeries, mul_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega : ¬ 2 ≤ 0 + 1), mul_zero, add_zero]
  · rw [coeff_occTailSeries,
      ← Finset.sum_coe_sort (PosWalksAt (n + 2) 0) (fun p ↦ occTailWeight R h p),
      ← (Fintype.sum_equiv (posWalksAtDecompEquiv n).symm
        (fun x ↦ match x with
          | Sum.inl q => MvPolynomial.X h * occTailWeight R h q.1
          | Sum.inr ⟨_, q₁, q₂⟩ =>
              MvPolynomial.X h * MvPolynomial.X (h + 1) *
                occTailWeight R (h + 1) q₁.1 * occTailWeight R h q₂.1)
        (fun p ↦ occTailWeight R h p.1)
        (fun x ↦ by
          rcases x with q | ⟨r, q₁, q₂⟩
          · exact (occTailWeight_decomp_inl R h n q).symm
          · exact (occTailWeight_decomp_inr R h n r q₁ q₂).symm)),
      Fintype.sum_sum_type, Fintype.sum_sigma,
      Fin.sum_univ_eq_sum_range (fun r ↦ ∑ q : { p // p ∈ PosWalksAt r 0 } ×
        { p // p ∈ PosWalksAt (n - r) 0 },
        MvPolynomial.X h * MvPolynomial.X (h + 1) *
          occTailWeight R (h + 1) q.1.1 * occTailWeight R h q.2.1)]
    have hl : (∑ q : { p // p ∈ PosWalksAt (n + 1) 0 }, MvPolynomial.X h * occTailWeight R h q.1) =
        MvPolynomial.X h * PowerSeries.coeff (n + 1) (occTailSeries R h) := by
      rw [← Finset.mul_sum,
        Finset.sum_coe_sort (PosWalksAt (n + 1) 0) (fun p ↦ occTailWeight R h p),
        coeff_occTailSeries]
    have hr : (∑ r ∈ Finset.range (n + 1),
        ∑ q : { p // p ∈ PosWalksAt r 0 } × { p // p ∈ PosWalksAt (n - r) 0 },
          MvPolynomial.X h * MvPolynomial.X (h + 1) *
            occTailWeight R (h + 1) q.1.1 * occTailWeight R h q.2.1) =
        (MvPolynomial.X h * MvPolynomial.X (h + 1)) *
          ∑ r ∈ Finset.range (n + 1),
            PowerSeries.coeff r (occTailSeries R (h + 1)) *
              PowerSeries.coeff (n - r) (occTailSeries R h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [mul_assoc (MvPolynomial.X h * MvPolynomial.X (h + 1)), ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_coe_sort (PosWalksAt r 0) (fun p ↦ occTailWeight R (h + 1) p),
        Finset.sum_coe_sort (PosWalksAt (n - r) 0) (fun p ↦ occTailWeight R h p),
        coeff_occTailSeries]
    rw [hl, hr, show n + 1 + 1 = n + 2 from rfl,
      show PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2 *
          occTailSeries R (h + 1) * occTailSeries R h =
        PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) *
          (PowerSeries.X ^ 2 * (occTailSeries R (h + 1) * occTailSeries R h)) by ring,
      map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.add_one_ne_zero (n + 1)), zero_add,
      mul_assoc (PowerSeries.C (MvPolynomial.X h)), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul,
      PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (occTailSeries R (h + 1)) *
          PowerSeries.coeff y (occTailSeries R h))]

/-! ### Continued-Fraction Representation and Height-Truncation Stabilization -/

/-- Partial denominator `a_h = 1 - y_h t` of the occupation-profile J-fraction. -/
noncomputable def occCfDen (R : Type*) [CommRing R] (h : ℕ) : PowerSeries (MvPolynomial ℕ R) :=
  1 - PowerSeries.C (MvPolynomial.X h) * PowerSeries.X

/-- Partial numerator `b_h = - y_h y_{h+1} t^2` of the occupation-profile J-fraction. -/
noncomputable def occCfNum (R : Type*) [CommRing R] (h : ℕ) : PowerSeries (MvPolynomial ℕ R) :=
  -(PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2)

private theorem constantCoeff_occCfDen (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.constantCoeff (occCfDen R h) = 1 := by
  simp [occCfDen, PowerSeries.constantCoeff_X]

private theorem isUnit_constantCoeff_occCfDen (R : Type*) [CommRing R] (h : ℕ) :
    IsUnit (PowerSeries.constantCoeff (occCfDen R h)) := by
  rw [constantCoeff_occCfDen]; exact isUnit_one

private theorem coeff_occCfNum_lt_two (R : Type*) [CommRing R] (h : ℕ) :
    ∀ i < 2, PowerSeries.coeff i (occCfNum R h) = 0 := fun i hi ↦ by
  dsimp only [occCfNum]
  rw [map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    ite_eq_right (by omega : i ≠ 2), mul_zero, neg_zero]

private theorem constantCoeff_occCfNum (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.constantCoeff (occCfNum R h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_occCfNum_lt_two R h 0 (by omega)

/-- Resolved multiplicative identity `(1 - y_h t - y_h y_{h+1} t^2 E_{h+1}) E_h = 1` and
inverse characterization `E_h = (1 - y_h t - y_h y_{h+1} t^2 E_{h+1})⁻¹`. -/
theorem occTailSeries_eq_inverse (R : Type*) [CommRing R] (h : ℕ) :
    (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) * occTailSeries R h = 1 ∧
      occTailSeries R h =
        Ring.inverse (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) := by
  have hfe := occTailSeries_eq R h
  have hmul : (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) * occTailSeries R h = 1 := by
    calc (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) * occTailSeries R h
        = occTailSeries R h -
            (PowerSeries.C (MvPolynomial.X h) * PowerSeries.X * occTailSeries R h +
              PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2 *
                occTailSeries R (h + 1) * occTailSeries R h) := by
          dsimp only [occCfDen, occCfNum]; ring
      _ = 1 := by nth_rw 1 [hfe]; ring
  have hu : IsUnit (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) :=
    isUnit_iff_exists_inv.mpr ⟨_, hmul⟩
  refine ⟨hmul, ?_⟩
  calc occTailSeries R h
      = 1 * occTailSeries R h := (one_mul _).symm
    _ = (Ring.inverse (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) *
          (occCfDen R h + occCfNum R h * occTailSeries R (h + 1))) *
          occTailSeries R h := by
        rw [Ring.inverse_mul_cancel _ hu]
    _ = Ring.inverse (occCfDen R h + occCfNum R h * occTailSeries R (h + 1)) := by
        rw [mul_assoc, hmul, mul_one]

/-- **Occupation-profile J-fraction theorem**:
`E_h(y; t)` equals the inverse of the shifted formal continued fraction, and
`F^+(y; t) = y_0 / (1 - y_0 t - (y_0 y_1 t^2) / (1 - y_1 t - ...))`. -/
theorem occTailSeries_eq_inv_cfLimit_shift (R : Type*) [CommRing R] (h : ℕ) :
    occTailSeries R h =
      Ring.inverse (PowerSeries.cfLimit
        (fun j ↦ occCfDen R (h + j)) (fun j ↦ occCfNum R (h + j))) := by
  let g : ℕ → PowerSeries (MvPolynomial ℕ R) := fun k ↦ Ring.inverse (occTailSeries R k)
  have hg : ∀ k, g k = occCfDen R k + occCfNum R k * Ring.inverse (g (k + 1)) := fun k ↦ by
    have hmul := (occTailSeries_eq_inverse R k).1
    have hu := isUnit_occTailSeries R k
    have hinv_next : Ring.inverse (g (k + 1)) = occTailSeries R (k + 1) :=
      Ring.inverse_inverse (isUnit_occTailSeries R (k + 1))
    rw [hinv_next]
    calc g k = g k * 1 := (mul_one _).symm
      _ = g k * ((occCfDen R k + occCfNum R k * occTailSeries R (k + 1)) *
            occTailSeries R k) := by rw [hmul]
      _ = (occCfDen R k + occCfNum R k * occTailSeries R (k + 1)) *
            (occTailSeries R k * Ring.inverse (occTailSeries R k)) := by dsimp [g]; ring
      _ = occCfDen R k + occCfNum R k * occTailSeries R (k + 1) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
  have hcf := PowerSeries.eq_cfLimit_shift_of_shift (isUnit_constantCoeff_occCfDen R)
    (constantCoeff_occCfNum R) hg h
  rw [← hcf]
  exact (Ring.inverse_inverse (isUnit_occTailSeries R h)).symm

/-- Infinite Jacobi continued fraction for the full occupation-profile series
$F^+(\mathbf{y}; t)$. -/
theorem occProfileSeries_eq_cfLimit (R : Type*) [CommRing R] :
    occProfileSeries R =
      PowerSeries.C (MvPolynomial.X 0) *
        Ring.inverse (PowerSeries.cfLimit (occCfDen R) (occCfNum R)) := by
  have h0 := occTailSeries_eq_inv_cfLimit_shift R 0
  simp only [Nat.zero_add] at h0
  rw [occProfileSeries, h0]

private theorem le_order_ringInverse_sub {A : Type*} [CommRing A] {u v : PowerSeries A}
    (hu : IsUnit u) (hv : IsUnit v) {n : ℕ} (hord : (n : ℕ∞) ≤ (u - v).order) :
    (n : ℕ∞) ≤ (Ring.inverse u - Ring.inverse v).order := by
  have hdiff : Ring.inverse u - Ring.inverse v =
      (v - u) * Ring.inverse u * Ring.inverse v := by
    calc Ring.inverse u - Ring.inverse v
        = Ring.inverse u * (v * Ring.inverse v) - (u * Ring.inverse u) * Ring.inverse v := by
          rw [Ring.mul_inverse_cancel v hv, Ring.mul_inverse_cancel u hu, mul_one, one_mul]
      _ = (v - u) * Ring.inverse u * Ring.inverse v := by ring
  have hord' : (n : ℕ∞) ≤ (v - u).order := by
    rwa [← PowerSeries.order_neg, neg_sub] at hord
  rw [hdiff]
  exact hord'.trans ((le_self_add.trans (PowerSeries.le_order_mul _ _)).trans
    (le_self_add.trans (PowerSeries.le_order_mul _ _)))

/-- Height-`b` convergent truncation agrees with $F^+(\mathbf{y}; t)$ through degree `2 * b + 1`. -/
theorem coeff_occProfileSeries_eq_coeff_cfConv (R : Type*) [CommRing R] {b D : ℕ}
    (hD : D ≤ 2 * b + 1) :
    PowerSeries.coeff D (occProfileSeries R) =
      PowerSeries.coeff D (PowerSeries.C (MvPolynomial.X 0) *
        Ring.inverse (PowerSeries.cfConv (occCfDen R) (occCfNum R) b)) := by
  have ha := isUnit_constantCoeff_occCfDen R
  have hb := coeff_occCfNum_lt_two R
  have huL : IsUnit (PowerSeries.cfLimit (occCfDen R) (occCfNum R)) :=
    PowerSeries.isUnit_cfLimit (ha 0) (constantCoeff_occCfNum R 0)
  have huC : IsUnit (PowerSeries.cfConv (occCfDen R) (occCfNum R) b) :=
    PowerSeries.isUnit_cfConv (ha 0) (constantCoeff_occCfNum R 0) b
  have hord := le_order_ringInverse_sub huL huC
    (PowerSeries.le_order_cfLimit_sub_cfConv (r := 2) ha hb b)
  have hord' : ((2 * (b + 1) : ℕ) : ℕ∞) ≤
      (PowerSeries.C (MvPolynomial.X 0) *
          Ring.inverse (PowerSeries.cfLimit (occCfDen R) (occCfNum R)) -
        PowerSeries.C (MvPolynomial.X 0) *
          Ring.inverse (PowerSeries.cfConv (occCfDen R) (occCfNum R) b)).order := by
    rw [← mul_sub]
    exact hord.trans (le_add_self.trans (PowerSeries.le_order_mul _ _))
  have hsub := PowerSeries.nat_le_order_iff.mp hord' D (by omega)
  rw [map_sub, sub_eq_zero] at hsub
  rw [occProfileSeries_eq_cfLimit, hsub]

/-! ### Cardinality-Tuple Degeneracy Expansion and Exact Coefficient Extraction -/

/-- Visit-profile monomial $\prod_{h=0}^D y_h^{c_h}$ for `c : VisitCounts D 0`. -/
noncomputable def visitMonomial (R : Type*) [CommSemiring R] {D : ℕ}
    (c : VisitCounts D 0) : MvPolynomial ℕ R :=
  ∏ h ∈ Finset.range (D + 1), (MvPolynomial.X h : MvPolynomial ℕ R) ^ c (h : ℤ)

/-- Exponent vector `(h ↦ c h)` as a `Finsupp` for monomial coefficient extraction. -/
noncomputable def visitExponents (D : ℕ) (c : VisitCounts D 0) : ℕ →₀ ℕ :=
  ∑ h ∈ Finset.range (D + 1), Finsupp.single h (c (h : ℤ))

private theorem prod_X_pow_eq_monomial_finset (R : Type*) [CommSemiring R] (s : Finset ℕ)
    (f : ℕ → ℕ) :
    (∏ h ∈ s, (MvPolynomial.X h : MvPolynomial ℕ R) ^ f h) =
      MvPolynomial.monomial (∑ h ∈ s, Finsupp.single h (f h)) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- `visitMonomial R c` equals the canonical monomial
`MvPolynomial.monomial (visitExponents D c) 1`. -/
theorem visitMonomial_eq_monomial (R : Type*) [CommSemiring R] {D : ℕ} (c : VisitCounts D 0) :
    visitMonomial R c = MvPolynomial.monomial (visitExponents D c) (1 : R) :=
  prod_X_pow_eq_monomial_finset R (Finset.range (D + 1)) (fun h ↦ c (h : ℤ))

private theorem visitExponents_injective_on_posCardSet {D : ℕ} :
    Set.InjOn (visitExponents D) (PosCardSet D 0 : Set (VisitCounts D 0)) := by
  intro c₁ hc₁ c₂ hc₂ heq
  rw [VisitCounts.ext_iff_mem_cardRange]
  intro k hk
  rw [mem_cardRange, kPlus_def] at hk
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [(mem_PosCardSet_iff_neg_eq_zero.mp hc₁).2 k hk0,
      (mem_PosCardSet_iff_neg_eq_zero.mp hc₂).2 k hk0]
  · obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hlt : h < D + 1 := by omega
    have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f h) heq
    dsimp only [visitExponents] at h1
    simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range.mpr hlt, ↓reduceIte] at h1
    exact h1

private theorem occFullWeight_eq_visitMonomial {R : Type*} [CommSemiring R] {D : ℕ}
    {p : TrinomialWalk D} (hp : p ∈ PosWalksAt D 0) :
    occFullWeight R p = visitMonomial R (cardMap D 0 p) := by
  have hw : p ∈ WalksAt D 0 := mem_WalksAt.mpr (mem_PosWalksAt.mp hp).1
  have hmaps : ∀ d ∈ (Finset.univ : Finset (Fin (D + 1))),
      (p.posProj d).toNat ∈ Finset.range (D + 1) := fun d _ ↦ by
    have hmem := mem_cardRange_of_posProj_eq hw (d := d) rfl
    rw [mem_cardRange, le_kPlus_iff] at hmem
    exact Finset.mem_range.mpr (by omega)
  dsimp only [occFullWeight, visitMonomial]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps
    (fun d ↦ (MvPolynomial.X (p.posProj d).toNat : MvPolynomial ℕ R))]
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  have hcon : (∏ d ∈ Finset.univ.filter (fun d : Fin (D + 1) ↦ (p.posProj d).toNat = h),
      (MvPolynomial.X (p.posProj d).toNat : MvPolynomial ℕ R)) =
      (MvPolynomial.X h : MvPolynomial ℕ R) ^
        (Finset.univ.filter fun d : Fin (D + 1) ↦ (p.posProj d).toNat = h).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hcon, cardMap_apply_of_mem hw, visitCount_def]
  congr 2; ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnn := (mem_PosWalksAt.mp hp).2 d
  omega

/-- Cardinality-tuple expansion of `[t^D] F^+(y; t)` with `pathDegeneracy` multiplicities. -/
theorem coeff_occProfileSeries_eq_sum_degeneracy (R : Type*) [CommSemiring R] (D : ℕ) :
    PowerSeries.coeff D (occProfileSeries R) =
      ∑ c ∈ PosCardSet D 0, (pathDegeneracy c : MvPolynomial ℕ R) * visitMonomial R c := by
  have hmaps : ∀ p ∈ PosWalksAt D 0, cardMap D 0 p ∈ PosCardSet D 0 := fun p hp ↦ by
    rw [PosCardSet_eq_image_PosWalksAt]; exact Finset.mem_image_of_mem _ hp
  rw [coeff_occProfileSeries,
    Finset.sum_congr rfl (fun p hp ↦ occFullWeight_eq_visitMonomial hp),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ visitMonomial R (cardMap D 0 p))]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcon : (∑ p ∈ (PosWalksAt D 0).filter (fun p ↦ cardMap D 0 p = c),
      visitMonomial R (cardMap D 0 p)) =
      (((PosWalksAt D 0).filter (fun p ↦ cardMap D 0 p = c)).card : MvPolynomial ℕ R) *
        visitMonomial R c := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hcard : ((PosWalksAt D 0).filter (fun p ↦ cardMap D 0 p = c)).card =
      pathDegeneracy c := by
    rw [pathDegeneracy_def]; congr 1; ext p
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, hpc⟩ ↦ ⟨mem_WalksAt.mpr (mem_PosWalksAt.mp hp).1, hpc⟩,
      fun ⟨hw, hpc⟩ ↦ ⟨mem_PosWalksAt.mpr ⟨mem_WalksAt.mp hw, fun d ↦ ?_⟩, hpc⟩⟩
    by_contra hneg; push Not at hneg
    have h0 := (mem_PosCardSet_iff_neg_eq_zero.mp hc).2 (p.posProj d) hneg
    have hpos : 0 < visitCount (p.posProj d) p := visitCount_pos_iff.mpr ⟨d, rfl⟩
    rw [← hpc, cardMap_apply_of_mem hw] at h0; omega
  rw [hcon, hcard]

/-- Full formal series degeneracy expansion
$F^+(\mathbf{y}; t) = \sum_{D \ge 0} t^D \sum_{\hat c \in \mathcal{C}^+_{D,0}} \deg_1(\hat c; 0)
\prod_{h \ge 0} y_h^{c_h}$. -/
theorem occProfileSeries_eq_mk_degeneracy (R : Type*) [CommSemiring R] :
    occProfileSeries R = PowerSeries.mk fun D ↦
      ∑ c ∈ PosCardSet D 0, (pathDegeneracy c : MvPolynomial ℕ R) * visitMonomial R c := by
  ext D; rw [coeff_occProfileSeries_eq_sum_degeneracy, PowerSeries.coeff_mk]

/-- Exact monomial coefficient extraction `[t^D ∏ y_h^{c_h}] F^+(y; t) = deg_1(c; 0)`. -/
theorem mvcoeff_coeff_occProfileSeries_eq_pathDegeneracy (R : Type*) [CommSemiring R]
    {D : ℕ} {c : VisitCounts D 0} (hc : c ∈ PosCardSet D 0) :
    (PowerSeries.coeff D (occProfileSeries R)).coeff (visitExponents D c) =
      (pathDegeneracy c : R) := by
  rw [coeff_occProfileSeries_eq_sum_degeneracy, MvPolynomial.coeff_sum,
    Finset.sum_eq_single c
      (fun c' hc' hne ↦ by
        rw [visitMonomial_eq_monomial, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_monomial, ite_eq_right (fun heq ↦ hne
            (visitExponents_injective_on_posCardSet hc' hc heq)), mul_zero])
      (fun hnot ↦ absurd hc hnot)]
  rw [visitMonomial_eq_monomial, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]

/-! ### Specialization `y_h = 1` to `M(t)` and Exact `[t^4] F^+` Check -/

/-- Homomorphism specializing every height variable `y_h` to `1` in `R`. -/
noncomputable def evalOneHom (R : Type*) [CommSemiring R] : MvPolynomial ℕ R →+* R :=
  MvPolynomial.eval₂Hom (RingHom.id R) (fun _ ↦ 1)

/-- Setting every `y_h = 1` in `F^+(y; t)` recovers `motzkinWalkSeries R`. -/
theorem map_evalOne_occProfileSeries (R : Type*) [CommSemiring R] :
    (occProfileSeries R).map (evalOneHom R) = motzkinWalkSeries R := by
  ext D
  rw [PowerSeries.coeff_map, coeff_occProfileSeries, coeff_motzkinWalkSeries, map_sum]
  have h1 : ∀ p : TrinomialWalk D, evalOneHom R (occFullWeight R p) = 1 := fun p ↦ by
    dsimp only [occFullWeight, evalOneHom]
    rw [map_prod, Finset.prod_eq_one fun d _ ↦
      MvPolynomial.eval₂Hom_X' (RingHom.id R) (fun _ ↦ (1 : R)) (p.posProj d).toNat]
  rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Recovery of the Motzkin numbers by summing `pathDegeneracy` over `PosCardSet D 0`. -/
theorem motzkin_eq_sum_pathDegeneracy (D : ℕ) :
    Nat.motzkin D = ∑ c ∈ PosCardSet D 0, pathDegeneracy c := by
  have hc := congrArg (PowerSeries.coeff D) (map_evalOne_occProfileSeries ℕ)
  rw [PowerSeries.coeff_map, coeff_occProfileSeries_eq_sum_degeneracy, map_sum,
    coeff_motzkinWalkSeries, card_PosWalksAt_zero_eq_motzkin, Nat.cast_id] at hc
  have hterm : ∀ c : VisitCounts D 0,
      evalOneHom ℕ ((pathDegeneracy c : MvPolynomial ℕ ℕ) * visitMonomial ℕ c) =
        pathDegeneracy c := fun c ↦ by
    dsimp only [evalOneHom, visitMonomial]
    rw [map_mul, map_natCast, Nat.cast_id, map_prod,
      Finset.prod_eq_one fun h _ ↦ by
        rw [map_pow, MvPolynomial.eval₂Hom_X' (RingHom.id ℕ) (fun _ ↦ (1 : ℕ)) h, one_pow],
      mul_one]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c] at hc
  exact hc.symm

private theorem coeff_occTailSeries_one (R : Type*) [CommSemiring R] (h : ℕ) :
    PowerSeries.coeff 1 (occTailSeries R h) = MvPolynomial.X h := by
  have h1 := congrArg (PowerSeries.coeff 1) (occTailSeries_eq R h)
  rw [show PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2 *
        occTailSeries R (h + 1) * occTailSeries R h =
      PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) *
        (PowerSeries.X ^ 2 * (occTailSeries R (h + 1) * occTailSeries R h)) by ring,
    map_add, map_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_add,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_occTailSeries, mul_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by omega : ¬ 2 ≤ 1), mul_zero, add_zero] at h1
  exact h1

private theorem coeff_occTailSeries_add_two (R : Type*) [CommSemiring R] (h n : ℕ) :
    PowerSeries.coeff (n + 2) (occTailSeries R h) =
      MvPolynomial.X h * PowerSeries.coeff (n + 1) (occTailSeries R h) +
        MvPolynomial.X h * MvPolynomial.X (h + 1) *
          ∑ r ∈ Finset.range (n + 1),
            PowerSeries.coeff r (occTailSeries R (h + 1)) *
              PowerSeries.coeff (n - r) (occTailSeries R h) := by
  have h2 := congrArg (PowerSeries.coeff (n + 2)) (occTailSeries_eq R h)
  rw [show PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) * PowerSeries.X ^ 2 *
        occTailSeries R (h + 1) * occTailSeries R h =
      PowerSeries.C (MvPolynomial.X h * MvPolynomial.X (h + 1)) *
        (PowerSeries.X ^ 2 * (occTailSeries R (h + 1) * occTailSeries R h)) by ring,
    map_add, map_add, PowerSeries.coeff_one,
    ite_eq_right (Nat.add_one_ne_zero (n + 1)), zero_add,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x (occTailSeries R (h + 1)) *
        PowerSeries.coeff y (occTailSeries R h))] at h2
  exact h2

/-- Explicit Section 8.2 evaluation `[t^4] F^+(y; t)` alongside the 5 profiles in `PosCardSet 4 0`
and 9 walks in `PosWalksAt 4 0`. -/
theorem coeff_four_occProfileSeries_int :
    PowerSeries.coeff 4 (occProfileSeries ℤ) =
      MvPolynomial.X 0 ^ 5 + 3 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 +
        3 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ∧
      (PosCardSet 4 0).card = 5 ∧ (PosWalksAt 4 0).card = 9 := by
  have h0 : ∀ h : ℕ, PowerSeries.coeff 0 (occTailSeries ℤ h) = 1 := fun h ↦ by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_occTailSeries]
  have h1 : ∀ h : ℕ, PowerSeries.coeff 1 (occTailSeries ℤ h) = MvPolynomial.X h :=
    coeff_occTailSeries_one ℤ
  have h2 : ∀ h : ℕ, PowerSeries.coeff 2 (occTailSeries ℤ h) =
      MvPolynomial.X h ^ 2 + MvPolynomial.X h * MvPolynomial.X (h + 1) := fun h ↦ by
    rw [coeff_occTailSeries_add_two ℤ h 0, Finset.sum_range_one, Nat.sub_zero, h1, h0, h0]
    ring
  have h3 : PowerSeries.coeff 3 (occTailSeries ℤ 0) =
      MvPolynomial.X 0 ^ 3 + 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
    rw [coeff_occTailSeries_add_two ℤ 0 1, Finset.sum_range_succ, Finset.sum_range_one,
      h2 0, h0, h1, h1, h0]
    ring
  have h4 : PowerSeries.coeff 4 (occTailSeries ℤ 0) =
      MvPolynomial.X 0 ^ 4 + 3 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 +
        3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    rw [coeff_occTailSeries_add_two ℤ 0 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h3, h0, h1, h2 0, h1, h2 1, h0]
    ring
  have hF4 : PowerSeries.coeff 4 (occProfileSeries ℤ) =
      MvPolynomial.X 0 * PowerSeries.coeff 4 (occTailSeries ℤ 0) := by
    rw [occProfileSeries, PowerSeries.coeff_C_mul]
  rw [h4] at hF4
  refine ⟨by rw [hF4]; ring, ?_, ?_⟩
  · have hc := card_PosCardSet_eq_closed_form (D := 4) (kStar := 0) le_rfl (by decide)
    have hkp : kPlus 4 0 = 2 := by rw [kPlus_def]; decide
    have hb : betaTerm 4 0 = 1 := betaTerm_eq_one_iff.mpr (by decide)
    rw [hkp, hb] at hc
    rw [hc]; simp only [deltaEven_def, binomZ_def]; decide
  · rw [card_PosWalksAt_zero_eq_motzkin 4, Nat.motzkin_four]

end Papers.arxiv_2510_02727

end
