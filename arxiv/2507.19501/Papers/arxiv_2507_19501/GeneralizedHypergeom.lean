module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.Basic
public import Papers.arxiv_2507_19501.Calculus
public import Papers.arxiv_2507_19501.GammaBeta

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Dual-Valued Generalized Hypergeometric Function

This module formalizes Section 6 (`Dual valued generalized hypergeometric function`) of
Dwivedi and Cortés, *On the dual valued generalized hypergeometric function and its special cases*
(`arXiv:2507.19501v1`), defining `{}_pF_q(\widehat{a}_1, \dots, \widehat{a}_p;
\widehat{b}_1, \dots, \widehat{b}_q; \widehat{x})` on `DualNumber ℝ` (`ℝ[ε]`).

## Main declarations

* `Papers.«arxiv-2507.19501».dualHypergeomCoeff`, `Papers.«arxiv-2507.19501».dualHypergeom`:
  generalized dual hypergeometric series coefficients and sum `{}_pF_q`.
* `Papers.«arxiv-2507.19501».dualHypergeom_inl`,
  `Papers.«arxiv-2507.19501».dualHypergeom_realParams_eq_dualLift`: three dual forms
  (Eqs. (6.1)–(6.3)) and classical specialization when dual parts vanish.
* `Papers.«arxiv-2507.19501».dualHypergeom_absConv_of_le`,
  `Papers.«arxiv-2507.19501».dualHypergeom_absConv_of_eq_succ_of_lt`,
  `Papers.«arxiv-2507.19501».dualHypergeom_not_summable_of_eq_succ_of_gt`,
  `Papers.«arxiv-2507.19501».dualHypergeom_not_summable_of_gt_succ`,
  `Papers.«arxiv-2507.19501».dualHypergeom_absConv_unit_circle`: regions of convergence and
  Theorem 6.1 (with the sharp unit-circle threshold `\Re(\sum \widehat{b}_j - \sum \widehat{a}_i)
  > 1` when `x.snd ≠ 0`).
* `Papers.«arxiv-2507.19501».dualDeriv_dualHypergeom`,
  `Papers.«arxiv-2507.19501».iteratedDualDeriv_dualHypergeom`,
  `Papers.«arxiv-2507.19501».dualHypergeom_ode`: differential formulas (Eqs. (6.9)–(6.10)) and
  generalized dual hypergeometric differential equation (Eqs. (6.11)–(6.13)).
* `Papers.«arxiv-2507.19501».dualHypergeom_contig_up_up`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_up_down`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_U_of_lt`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_U_of_eq`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_U_of_eq_succ`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_W_of_le`,
  `Papers.«arxiv-2507.19501».dualHypergeom_contig_W_of_eq_succ`: all seven contiguous function
  relations (Eqs. (6.14)–(6.20)).
* `Papers.«arxiv-2507.19501».dualHypergeom_eq_integral_Ioo`,
  `Papers.«arxiv-2507.19501».dualHypergeom_eq_integral_Ioi`,
  `Papers.«arxiv-2507.19501».dualHypergeom_eq_integral_Ioi_scaled`: Theorem 6.2 Euler-type
  integral representations (Eqs. (6.21)–(6.23)).
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter MeasureTheory Polynomial
open scoped DualNumber Nat Topology BigOperators

/-! ### 1. Definitions, Jet Representation, and Three Dual Forms -/

/-- Classical generalized hypergeometric series coefficient
`(a₁)_k ⋯ (a_p)_k / ((b₁)_k ⋯ (b_q)_k · k!)`. -/
@[expose]
noncomputable def realHypergeomCoeff {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (k : ℕ) : ℝ :=
  (∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) /
    ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ))

theorem realHypergeomCoeff_def {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (k : ℕ) :
    realHypergeomCoeff a b k =
      (∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) /
        ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)) :=
  rfl

/-- Classical generalized hypergeometric series `{}_pF_q(a; b; x)`. -/
@[expose] noncomputable def realHypergeom {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, realHypergeomCoeff a b k * x ^ k

/-- Dual-valued generalized hypergeometric series coefficient (Eq. (6.3)). -/
@[expose] noncomputable def dualHypergeomCoeff {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (k : ℕ) : DualNumber ℝ :=
  (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) *
    ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ))⁻¹

theorem dualHypergeomCoeff_def {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (k : ℕ) :
    dualHypergeomCoeff a b k =
      (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) *
        ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ))⁻¹ :=
  rfl

/-- Dual-valued generalized hypergeometric function
`{}_pF_q(\widehat{a}_1, \dots, \widehat{a}_p; \widehat{b}_1, \dots, \widehat{b}_q; \widehat{x})`
(Eqs. (6.1)–(6.3)). -/
@[expose] noncomputable def dualHypergeom {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) : DualNumber ℝ :=
  inl (∑' k : ℕ, (dualHypergeomCoeff a b k * x ^ k).fst) +
    inr (∑' k : ℕ, (dualHypergeomCoeff a b k * x ^ k).snd)

@[simp]
theorem dualHypergeom_fst {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualHypergeom a b x).fst = ∑' k : ℕ, (dualHypergeomCoeff a b k * x ^ k).fst := by
  simp [dualHypergeom]

@[simp]
theorem dualHypergeom_snd {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualHypergeom a b x).snd = ∑' k : ℕ, (dualHypergeomCoeff a b k * x ^ k).snd := by
  simp [dualHypergeom]

/-- Componentwise absolute convergence of the dual hypergeometric series. -/
@[expose] def IsDualHypergeomAbsConv {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) : Prop :=
  Summable (fun k : ℕ ↦ ‖(dualHypergeomCoeff a b k * x ^ k).fst‖) ∧
    Summable (fun k : ℕ ↦ ‖(dualHypergeomCoeff a b k * x ^ k).snd‖)

theorem IsDualHypergeomAbsConv.hasSum_fst {p q : ℕ} {a : Fin p → DualNumber ℝ}
    {b : Fin q → DualNumber ℝ} {x : DualNumber ℝ} (h : IsDualHypergeomAbsConv a b x) :
    HasSum (fun k : ℕ ↦ (dualHypergeomCoeff a b k * x ^ k).fst) (dualHypergeom a b x).fst := by
  simpa only [dualHypergeom_fst] using h.1.of_norm.hasSum

theorem IsDualHypergeomAbsConv.hasSum_snd {p q : ℕ} {a : Fin p → DualNumber ℝ}
    {b : Fin q → DualNumber ℝ} {x : DualNumber ℝ} (h : IsDualHypergeomAbsConv a b x) :
    HasSum (fun k : ℕ ↦ (dualHypergeomCoeff a b k * x ^ k).snd) (dualHypergeom a b x).snd := by
  simpa only [dualHypergeom_snd] using h.2.of_norm.hasSum

@[simp]
theorem dualHypergeomCoeff_zero {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) : dualHypergeomCoeff a b 0 = 1 := by
  simp [dualHypergeomCoeff, inl_one]

/-- Evaluation at `x = 0`: `{}_pF_q(a; b; 0) = 1`. -/
@[simp]
theorem dualHypergeom_zero {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) : dualHypergeom a b 0 = 1 := by
  have h0 : ∀ k ≠ 0, dualHypergeomCoeff a b k * (0 : DualNumber ℝ) ^ k = 0 := fun k hk ↦ by
    rw [zero_pow hk, mul_zero]
  apply TrivSqZeroExt.ext
  · rw [dualHypergeom_fst, tsum_eq_single 0 (fun k hk ↦ by simp [h0 k hk])]
    simp
  · rw [dualHypergeom_snd, tsum_eq_single 0 (fun k hk ↦ by simp [h0 k hk])]
    simp

private noncomputable def dualJet (f : ℝ → ℝ) : DualNumber ℝ :=
  inl (f 0) + inr (deriv f 0)

private def jetParam (c : DualNumber ℝ) (t : ℝ) : ℝ :=
  c.fst + t * c.snd

private lemma dualJet_param (c : DualNumber ℝ) : dualJet (jetParam c) = c := by
  have hd : HasDerivAt (fun t : ℝ ↦ c.fst + t * c.snd) c.snd 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c.snd).const_add c.fst
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add]
    exact hd.deriv

private lemma dualJet_mul {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) :
    dualJet f * dualJet g = dualJet (fun t ↦ f t * g t) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet]
  · simp [dualJet, deriv_fun_mul hf hg]; ring

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t : ℝ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    DifferentiableAt ℝ (fun u ↦ ∏ i ∈ s, f i u) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u :=
      funext fun u ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u ↦ ∏ i ∈ s, f i u)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u :=
      funext fun u ↦ Finset.prod_insert ha
    rw [hfun, Finset.sum_insert ha]
    have hda := hf a (Finset.mem_insert_self a s)
    have hds := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have herase_a : (insert a s).erase a = s := Finset.erase_insert ha
    have hsum_s : (∑ i ∈ s, (∏ j ∈ (insert a s).erase i, f j t) * f' i) =
        f a t * ∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      have herase_i : (insert a s).erase i = insert a (s.erase i) :=
        Finset.erase_insert_of_ne hai
      have ha_not : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [herase_i, Finset.prod_insert ha_not]
      ring
    rw [herase_a, hsum_s, mul_comm _ (f' a)]
    exact hda.mul hds

private lemma dualJet_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) 0) :
    (∏ i ∈ s, dualJet (f i)) = dualJet (fun t ↦ ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> simp [dualJet]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      dualJet_mul (hf a (Finset.mem_insert_self a s))
        (differentiableAt_finset_prod s f 0 fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    refine congrArg dualJet (funext fun t ↦ (Finset.prod_insert (f := fun i ↦ f i t) ha).symm)

private lemma dualJet_inv {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    (dualJet g)⁻¹ = dualJet (fun t ↦ (g t)⁻¹) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet]
  · simp [dualJet, deriv_fun_inv'' hg hg0]
    field_simp [hg0]

private lemma dualJet_pow (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) (k : ℕ) :
    (dualJet f) ^ k = dualJet (fun t ↦ (f t) ^ k) := by
  induction k with
  | zero => apply TrivSqZeroExt.ext <;> simp [dualJet]
  | succ k ih =>
    rw [pow_succ, ih, dualJet_mul (DifferentiableAt.fun_pow hf k) hf]
    refine congrArg dualJet (funext fun t ↦ ?_)
    simp [pow_succ]

private lemma differentiable_eval_polynomial (P : ℝ[X]) :
    Differentiable ℝ (fun s : ℝ ↦ P.eval s) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n r =>
    simp [Polynomial.eval_monomial]

private lemma dualJet_ascPochhammer (c : DualNumber ℝ) (k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval c =
      dualJet (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ c.fst + t * c.snd) c.snd 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c.snd).const_add c.fst
  have hcomp : deriv (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) 0 =
      deriv (fun s ↦ (ascPochhammer ℝ k).eval s) c.fst * c.snd := by
    change deriv ((fun s ↦ (ascPochhammer ℝ k).eval s) ∘ (fun t : ℝ ↦ c.fst + t * c.snd)) 0 = _
    rw [deriv_comp 0 (differentiable_eval_polynomial _ _) hd.differentiableAt, hd.deriv]
    simp
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp [dualJet, hcomp, mul_comm]

private lemma differentiableAt_jetParam (c : DualNumber ℝ) (t : ℝ) :
    DifferentiableAt ℝ (jetParam c) t :=
  (differentiableAt_const _).add (differentiableAt_id.mul_const _)

private lemma dualHypergeomTerm_eq_dualJet {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (x : DualNumber ℝ) {k : ℕ}
    (hb : ∀ j : Fin q, ∀ m < k, (b j).fst ≠ -(m : ℝ)) :
    dualHypergeomCoeff a b k * x ^ k =
      dualJet (fun t ↦
        realHypergeomCoeff (fun i ↦ jetParam (a i) t) (fun j ↦ jetParam (b j) t) k *
          (jetParam x t) ^ k) := by
  have ha_diff : ∀ i : Fin p, DifferentiableAt ℝ
      (fun t ↦ (ascPochhammer ℝ k).eval (jetParam (a i) t)) 0 := fun i ↦
    (differentiable_eval_polynomial _ _).comp 0 (differentiableAt_jetParam (a i) 0)
  have hb_diff : ∀ j : Fin q, DifferentiableAt ℝ
      (fun t ↦ (ascPochhammer ℝ k).eval (jetParam (b j) t)) 0 := fun j ↦
    (differentiable_eval_polynomial _ _).comp 0 (differentiableAt_jetParam (b j) 0)
  have hnum : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (a i)) =
      dualJet (fun t ↦ ∏ i : Fin p, (ascPochhammer ℝ k).eval (jetParam (a i) t)) := by
    simp_rw [dualJet_ascPochhammer]
    exact dualJet_prod Finset.univ _ fun i _ ↦ ha_diff i
  have hden0 : ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j).fst) * (k ! : ℝ)) ≠ 0 := by
    refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨m, hmk, hm⟩
    exact hb j m hmk (by linarith)
  have hbprod_diff : DifferentiableAt ℝ
      (fun t ↦ (∏ j : Fin q, (ascPochhammer ℝ k).eval (jetParam (b j) t)) * (k ! : ℝ)) 0 :=
    (differentiableAt_finset_prod Finset.univ _ 0 fun j _ ↦ hb_diff j).mul
      (differentiableAt_const _)
  have hden : ((∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ))⁻¹ =
      dualJet (fun t ↦ ((∏ j : Fin q, (ascPochhammer ℝ k).eval (jetParam (b j) t)) *
        (k ! : ℝ))⁻¹) := by
    have h1 : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (b j)) * inl (k ! : ℝ) =
        dualJet (fun t ↦ (∏ j : Fin q, (ascPochhammer ℝ k).eval (jetParam (b j) t)) *
          (k ! : ℝ)) := by
      simp_rw [dualJet_ascPochhammer]
      rw [dualJet_prod Finset.univ _ fun j _ ↦ hb_diff j]
      have hfac : (inl (k ! : ℝ) : DualNumber ℝ) = dualJet (fun _ ↦ (k ! : ℝ)) := by
        apply TrivSqZeroExt.ext <;> simp [dualJet]
      rw [hfac, dualJet_mul (differentiableAt_finset_prod Finset.univ _ 0 fun j _ ↦ hb_diff j)
        (differentiableAt_const _)]
    rw [h1]
    exact dualJet_inv hbprod_diff (by simpa [jetParam] using hden0)
  have hxpow : x ^ k = dualJet (fun t ↦ (jetParam x t) ^ k) := by
    calc
      x ^ k = (dualJet (jetParam x)) ^ k := by rw [dualJet_param x]
      _ = dualJet (fun t ↦ (jetParam x t) ^ k) :=
            dualJet_pow (jetParam x) (differentiableAt_jetParam x 0) k
  rw [dualHypergeomCoeff, hnum, hden, hxpow,
    dualJet_mul (f := fun t ↦ ∏ i : Fin p, (ascPochhammer ℝ k).eval (jetParam (a i) t))
      (g := fun t ↦ ((∏ j : Fin q, (ascPochhammer ℝ k).eval (jetParam (b j) t)) * (k ! : ℝ))⁻¹)
      (differentiableAt_finset_prod Finset.univ _ 0 fun i _ ↦ ha_diff i)
      (hbprod_diff.inv (by simpa [jetParam] using hden0)),
    dualJet_mul
      (f := fun t ↦ (∏ i : Fin p, (ascPochhammer ℝ k).eval (jetParam (a i) t)) *
        ((∏ j : Fin q, (ascPochhammer ℝ k).eval (jetParam (b j) t)) * (k ! : ℝ))⁻¹)
      (g := fun t ↦ (jetParam x t) ^ k)
      ((differentiableAt_finset_prod Finset.univ _ 0 fun i _ ↦ ha_diff i).mul
        (hbprod_diff.inv (by simpa [jetParam] using hden0)))
      ((differentiableAt_jetParam x 0).pow k)]
  refine congrArg dualJet (funext fun t ↦ ?_)
  simp [realHypergeomCoeff, div_eq_mul_inv]

private lemma inl_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (inl (∏ i ∈ s, f i) : DualNumber ℝ) = ∏ i ∈ s, (inl (f i) : DualNumber ℝ) :=
  map_prod (TrivSqZeroExt.inlHom ℝ ℝ) f s

/-- Classical specialization (Eq. (6.4)): when all dual parts vanish, `{}_pF_q` reduces to the
classical real generalized hypergeometric series. -/
theorem dualHypergeom_inl {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (x : ℝ) :
    dualHypergeom (fun i ↦ inl (a i)) (fun j ↦ inl (b j)) (inl x) =
      inl (realHypergeom a b x) := by
  have hterm : ∀ k : ℕ,
      dualHypergeomCoeff (fun i ↦ inl (a i)) (fun j ↦ inl (b j)) k * (inl x : DualNumber ℝ) ^ k =
        inl (realHypergeomCoeff a b k * x ^ k) := by
    intro k
    have hnum : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (inl (a i))) =
        inl (∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) := by
      simp [dualAscPochhammer_eq_dualLift, dualLift_def, inl_finset_prod]
    have hden : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (inl (b j))) *
        inl (k ! : ℝ) = inl ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)) := by
      simp [dualAscPochhammer_eq_dualLift, dualLift_def, inl_finset_prod, inl_mul]
    have hxp : (inl x : DualNumber ℝ) ^ k = inl (x ^ k) := inl_pow x k
    rw [dualHypergeomCoeff, hnum, hden, hxp]
    apply TrivSqZeroExt.ext
    · simp [realHypergeomCoeff, div_eq_mul_inv]
    · simp
  apply TrivSqZeroExt.ext
  · simp_rw [dualHypergeom_fst, hterm, fst_inl, realHypergeom]
  · simp_rw [dualHypergeom_snd, hterm, snd_inl, tsum_zero]

/-- First dual form (Eq. (6.1)): real parameters `a, b` and dual variable `x` yield the
first-order Taylor lift `dualLift (realHypergeom a b) x`. -/
theorem dualHypergeom_realParams_eq_dualLift {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (x : DualNumber ℝ)
    (hderiv : HasDerivAt (realHypergeom a b)
      (∑' k : ℕ, realHypergeomCoeff a b k * ((k : ℝ) * x.fst ^ (k - 1))) x.fst) :
    dualHypergeom (fun i ↦ inl (a i)) (fun j ↦ inl (b j)) x =
      dualLift (realHypergeom a b) x := by
  have hterm : ∀ k : ℕ,
      dualHypergeomCoeff (fun i ↦ inl (a i)) (fun j ↦ inl (b j)) k * x ^ k =
        inl (realHypergeomCoeff a b k * x.fst ^ k) +
          inr (x.snd * (realHypergeomCoeff a b k * ((k : ℝ) * x.fst ^ (k - 1)))) := by
    intro k
    have hnum : (∏ i : Fin p, (ascPochhammer (DualNumber ℝ) k).eval (inl (a i))) =
        inl (∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)) := by
      simp [dualAscPochhammer_eq_dualLift, dualLift_def, inl_finset_prod]
    have hden : (∏ j : Fin q, (ascPochhammer (DualNumber ℝ) k).eval (inl (b j))) *
        inl (k ! : ℝ) = inl ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)) := by
      simp [dualAscPochhammer_eq_dualLift, dualLift_def, inl_finset_prod, inl_mul]
    rw [dualHypergeomCoeff, hnum, hden]
    apply TrivSqZeroExt.ext
    · simp [realHypergeomCoeff, div_eq_mul_inv]
    · simp [realHypergeomCoeff, div_eq_mul_inv]; ring
  apply TrivSqZeroExt.ext
  · simp_rw [dualHypergeom_fst, hterm, fst_add, fst_inl, fst_inr, add_zero]
    rw [dualLift_def, fst_add, fst_inl, fst_inr, add_zero, realHypergeom]
  · simp_rw [dualHypergeom_snd, hterm, snd_add, snd_inl, snd_inr, zero_add]
    rw [tsum_mul_left, ← hderiv.deriv, dualLift_def, snd_add, snd_inl, snd_inr, zero_add]

/-! ### 2. Regions of Convergence and Theorem 6.1 -/

private lemma ascPochhammer_eval_eq_prod (c : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval c = ∏ j ∈ Finset.range n, (c + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ m ihm => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ihm]

private lemma sum_Ico_log_diff {N k : ℕ} (hNk : N ≤ k) :
    (∑ r ∈ Finset.Ico N k, (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ))) =
      Real.log k - Real.log N := by
  induction k, hNk using Nat.le_induction with
  | base => simp
  | succ m hm ihm =>
    rw [Finset.sum_Ico_succ_top hm, ihm]
    ring

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Upper asymptotic Pochhammer bound `|(c)_k| ≤ C · (k - 1)! · k^c` for `k ≥ 1`. -/
theorem abs_ascPochhammer_le_factorial_mul_rpow (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 1,
      |(ascPochhammer ℝ k).eval c| ≤ C * ((k - 1)! : ℝ) * (k : ℝ) ^ c := by
  by_cases hneg : ∃ m : ℕ, c = -(m : ℝ)
  · obtain ⟨m, rfl⟩ := hneg
    let B : ℝ := Finset.sup' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
      fun k ↦ |(ascPochhammer ℝ k).eval (-(m : ℝ))| / (((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)))
    refine ⟨max B 0, le_max_right _ _, fun k hk ↦ ?_⟩
    by_cases hkm : k ≤ m
    · have hk_pos : (0 : ℝ) < ((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)) := by
        have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        positivity
      have hle : |(ascPochhammer ℝ k).eval (-(m : ℝ))| /
          (((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ))) ≤ max B 0 :=
        (Finset.le_sup' (f := fun n ↦ |(ascPochhammer ℝ n).eval (-(m : ℝ))| /
          (((n - 1)! : ℝ) * (n : ℝ) ^ (-(m : ℝ))))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))).trans (le_max_left _ _)
      rwa [div_le_iff₀ hk_pos, ← mul_assoc] at hle
    · push Not at hkm
      have h0 : (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 :=
        ascPochhammer_eval_neg_natCast_of_lt hkm
      rw [h0, abs_zero]
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity
  · push Not at hneg
    have hlim := (Real.GammaSeq_tendsto_Gamma c).norm
    have hΓ : ‖Real.Gamma c‖ ≠ 0 := norm_ne_zero_iff.mpr (Real.Gamma_ne_zero hneg)
    have hΓ_pos : 0 < ‖Real.Gamma c‖ := norm_pos_iff.mpr (Real.Gamma_ne_zero hneg)
    have hhalf : ‖Real.Gamma c‖ / 2 < ‖Real.Gamma c‖ := by linarith
    have hev : ∀ᶠ k : ℕ in atTop, ‖Real.Gamma c‖ / 2 ≤ ‖Real.GammaSeq c k‖ :=
      hlim.eventually (le_mem_nhds hhalf)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let M : ℕ := max (max N 1) (Nat.ceil (2 * |c|) + 1)
    let B : ℝ := Finset.sup' (Finset.Ico 1 (M + 1))
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le ((le_max_right _ _).trans
        (le_max_left _ _))⟩⟩
      fun k ↦ |(ascPochhammer ℝ k).eval c| / (((k - 1)! : ℝ) * (k : ℝ) ^ c)
    refine ⟨max (max B (4 / ‖Real.Gamma c‖)) 0, le_max_right _ _, fun k hk ↦ ?_⟩
    by_cases hkM : k ≤ M
    · have hk_pos : (0 : ℝ) < ((k - 1)! : ℝ) * (k : ℝ) ^ c := by
        have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        positivity
      have hle : |(ascPochhammer ℝ k).eval c| / (((k - 1)! : ℝ) * (k : ℝ) ^ c) ≤
          max (max B (4 / ‖Real.Gamma c‖)) 0 :=
        ((Finset.le_sup' (f := fun n ↦ |(ascPochhammer ℝ n).eval c| /
          (((n - 1)! : ℝ) * (n : ℝ) ^ c))
          (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_of_le hkM⟩)).trans
          (le_max_left _ _)).trans (le_max_left _ _)
      rwa [div_le_iff₀ hk_pos, ← mul_assoc] at hle
    · push Not at hkM
      have hkN : N ≤ k := ((le_max_left N 1).trans (le_max_left _ _)).trans hkM.le
      have hgk := hN k hkN
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hP_pos : 0 < |(ascPochhammer ℝ (k + 1)).eval c| := by
        rw [abs_pos, ne_eq, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, _, hj⟩
        exact hneg j (by linarith)
      have hseq_eq : ‖Real.GammaSeq c k‖ =
          ((k ! : ℝ) * (k : ℝ) ^ c) / |(ascPochhammer ℝ (k + 1)).eval c| := by
        have hfac_abs : |(k ! : ℝ)| = (k ! : ℝ) :=
          abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
        simp only [Real.GammaSeq, Real.norm_eq_abs, abs_div, abs_mul, hfac_abs,
          abs_of_pos (Real.rpow_pos_of_pos hk_pos c), ascPochhammer_eval_eq_prod,
          mul_comm ((k : ℝ) ^ c)]
      rw [hseq_eq, le_div_iff₀ hP_pos] at hgk
      have hsucc : |(ascPochhammer ℝ (k + 1)).eval c| =
          |(ascPochhammer ℝ k).eval c| * |c + (k : ℝ)| := by
        rw [ascPochhammer_succ_eval, abs_mul]
      have hck : (k : ℝ) / 2 ≤ |c + (k : ℝ)| := by
        have hM2 : 2 * |c| ≤ (k : ℝ) := by
          have h1 : (Nat.ceil (2 * |c|) + 1 : ℕ) ≤ k := (le_max_right _ _).trans hkM.le
          have h2 : 2 * |c| ≤ (Nat.ceil (2 * |c|) : ℝ) := Nat.le_ceil _
          have h3 : ((Nat.ceil (2 * |c|) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
          push_cast at h3; linarith
        have habs : (k : ℝ) - |c| ≤ |c + (k : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (k : ℝ) (-c)
          simpa [sub_neg_eq_add, add_comm] using this
        linarith
      have hfac_eq : (k ! : ℝ) * (k : ℝ) ^ c = (k : ℝ) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := by
        have hf : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
        rw [hf]; ring
      have hbound : (‖Real.Gamma c‖ / 4) * (k : ℝ) * |(ascPochhammer ℝ k).eval c| ≤
          (k : ℝ) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := by
        calc
          (‖Real.Gamma c‖ / 4) * (k : ℝ) * |(ascPochhammer ℝ k).eval c|
              = (‖Real.Gamma c‖ / 2) * (|(ascPochhammer ℝ k).eval c| * ((k : ℝ) / 2)) := by ring
          _ ≤ (‖Real.Gamma c‖ / 2) * |(ascPochhammer ℝ (k + 1)).eval c| := by
                rw [hsucc]; gcongr
          _ ≤ (k ! : ℝ) * (k : ℝ) ^ c := hgk
          _ = (k : ℝ) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := hfac_eq
      have hdiv_k : (‖Real.Gamma c‖ / 4) * |(ascPochhammer ℝ k).eval c| ≤
          ((k - 1)! : ℝ) * (k : ℝ) ^ c :=
        le_of_mul_le_mul_left (by linarith) hk_pos
      have hC_ge : 4 / ‖Real.Gamma c‖ ≤ max (max B (4 / ‖Real.Gamma c‖)) 0 :=
        (le_max_right _ _).trans (le_max_left _ _)
      have h1 : |(ascPochhammer ℝ k).eval c| ≤
          (4 / ‖Real.Gamma c‖) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (Real.Gamma_ne_zero hneg))]
        linarith
      calc
        |(ascPochhammer ℝ k).eval c|
            ≤ (4 / ‖Real.Gamma c‖) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := h1
        _ ≤ max (max B (4 / ‖Real.Gamma c‖)) 0 * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := by gcongr
        _ = max (max B (4 / ‖Real.Gamma c‖)) 0 * ((k - 1)! : ℝ) * (k : ℝ) ^ c := by ring

/-- Lower asymptotic Pochhammer bound `c₀ · (k - 1)! · k^c ≤ |(c)_k|` for `c ∉ -ℕ`. -/
theorem factorial_mul_rpow_le_abs_ascPochhammer {c : ℝ} (hc : ∀ m : ℕ, c ≠ -(m : ℝ)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k ≥ 1,
      c₀ * ((k - 1)! : ℝ) * (k : ℝ) ^ c ≤ |(ascPochhammer ℝ k).eval c| := by
  have hlim := (Real.GammaSeq_tendsto_Gamma c).norm
  have hΓ : ‖Real.Gamma c‖ ≠ 0 := norm_ne_zero_iff.mpr (Real.Gamma_ne_zero hc)
  have hΓ_pos : 0 < ‖Real.Gamma c‖ := norm_pos_iff.mpr (Real.Gamma_ne_zero hc)
  have hev : ∀ᶠ k : ℕ in atTop, ‖Real.GammaSeq c k‖ ≤ 2 * ‖Real.Gamma c‖ :=
    hlim.eventually (ge_mem_nhds (by linarith : ‖Real.Gamma c‖ < 2 * ‖Real.Gamma c‖))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let M : ℕ := max (max N 1) (Nat.ceil |c| + 1)
  let b_min : ℝ := Finset.inf' (Finset.Ico 1 (M + 1))
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le ((le_max_right _ _).trans
      (le_max_left _ _))⟩⟩
    fun k ↦ |(ascPochhammer ℝ k).eval c| / (((k - 1)! : ℝ) * (k : ℝ) ^ c)
  have hb_pos : 0 < b_min := by
    refine (Finset.lt_inf'_iff _).mpr fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < ((k - 1)! : ℝ) * (k : ℝ) ^ c := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity
    refine div_pos ?_ hk_pos
    rw [abs_pos, ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hc j (by linarith)
  refine ⟨min b_min (1 / (4 * ‖Real.Gamma c‖)), lt_min hb_pos (by positivity), fun k hk ↦ ?_⟩
  by_cases hkM : k ≤ M
  · have hk_pos : (0 : ℝ) < ((k - 1)! : ℝ) * (k : ℝ) ^ c := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity
    have hle : min b_min (1 / (4 * ‖Real.Gamma c‖)) ≤
        |(ascPochhammer ℝ k).eval c| / (((k - 1)! : ℝ) * (k : ℝ) ^ c) :=
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_of_le hkM⟩))
    rwa [le_div_iff₀ hk_pos, ← mul_assoc] at hle
  · push Not at hkM
    have hkN : N ≤ k := ((le_max_left N 1).trans (le_max_left _ _)).trans hkM.le
    have hgk := hN k hkN
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hP_pos : 0 < |(ascPochhammer ℝ (k + 1)).eval c| := by
      rw [abs_pos, ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hc j (by linarith)
    have hseq_eq : ‖Real.GammaSeq c k‖ =
        ((k ! : ℝ) * (k : ℝ) ^ c) / |(ascPochhammer ℝ (k + 1)).eval c| := by
      have hfac_abs : |(k ! : ℝ)| = (k ! : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
      simp only [Real.GammaSeq, Real.norm_eq_abs, abs_div, abs_mul, hfac_abs,
        abs_of_pos (Real.rpow_pos_of_pos hk_pos c), ascPochhammer_eval_eq_prod,
        mul_comm ((k : ℝ) ^ c)]
    rw [hseq_eq, div_le_iff₀ hP_pos] at hgk
    have hsucc : |(ascPochhammer ℝ (k + 1)).eval c| =
        |(ascPochhammer ℝ k).eval c| * |c + (k : ℝ)| := by
      rw [ascPochhammer_succ_eval, abs_mul]
    have hck : |c + (k : ℝ)| ≤ 2 * (k : ℝ) := by
      have hM2 : |c| ≤ (k : ℝ) := by
        have h1 : (Nat.ceil |c| + 1 : ℕ) ≤ k := (le_max_right _ _).trans hkM.le
        have h2 : |c| ≤ (Nat.ceil |c| : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil |c| + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h1
        push_cast at h3; linarith
      calc
        |c + (k : ℝ)| ≤ |c| + |(k : ℝ)| := abs_add_le _ _
        _ = |c| + (k : ℝ) := by rw [abs_of_pos hk_pos]
        _ ≤ 2 * (k : ℝ) := by linarith
    have hfac_eq : (k ! : ℝ) * (k : ℝ) ^ c = (k : ℝ) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := by
      have hf : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      rw [hf]; ring
    have hbound : (k : ℝ) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) ≤
        (k : ℝ) * (4 * ‖Real.Gamma c‖ * |(ascPochhammer ℝ k).eval c|) := by
      calc
        (k : ℝ) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) = (k ! : ℝ) * (k : ℝ) ^ c := hfac_eq.symm
        _ ≤ (2 * ‖Real.Gamma c‖) * |(ascPochhammer ℝ (k + 1)).eval c| := hgk
        _ = (2 * ‖Real.Gamma c‖) * (|(ascPochhammer ℝ k).eval c| * |c + (k : ℝ)|) := by
              rw [hsucc]
        _ ≤ (2 * ‖Real.Gamma c‖) * (|(ascPochhammer ℝ k).eval c| * (2 * (k : ℝ))) := by gcongr
        _ = (k : ℝ) * (4 * ‖Real.Gamma c‖ * |(ascPochhammer ℝ k).eval c|) := by ring
    have h1 : ((k - 1)! : ℝ) * (k : ℝ) ^ c ≤ 4 * ‖Real.Gamma c‖ * |(ascPochhammer ℝ k).eval c| :=
      le_of_mul_le_mul_left hbound hk_pos
    have hmin : min b_min (1 / (4 * ‖Real.Gamma c‖)) ≤ 1 / (4 * ‖Real.Gamma c‖) := min_le_right _ _
    calc
      min b_min (1 / (4 * ‖Real.Gamma c‖)) * ((k - 1)! : ℝ) * (k : ℝ) ^ c
          ≤ (1 / (4 * ‖Real.Gamma c‖)) * (((k - 1)! : ℝ) * (k : ℝ) ^ c) := by
            rw [mul_assoc]; gcongr
      _ ≤ |(ascPochhammer ℝ k).eval c| := by
            rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact h1

private lemma harmonic_sum_abs_le (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 1,
      (∑ r ∈ Finset.range k, |c + (r : ℝ)|⁻¹) ≤ C * (Real.log k + 1) := by
  let N : ℕ := Nat.ceil (2 * |c|) + 2
  let S₀ : ℝ := ∑ r ∈ Finset.range N, |c + (r : ℝ)|⁻¹
  refine ⟨S₀ + 2, by positivity, fun k hk ↦ ?_⟩
  have hlog_nonneg : 0 ≤ Real.log k := Real.log_nonneg (Nat.one_le_cast.mpr hk)
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  by_cases hkN : k ≤ N
  · have hsub : (∑ r ∈ Finset.range k, |c + (r : ℝ)|⁻¹) ≤ S₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN) fun _ _ _ ↦ by positivity
    have hlog1 : 1 ≤ Real.log k + 1 := by linarith
    nlinarith
  · push Not at hkN
    rw [← Finset.sum_range_add_sum_Ico _ hkN.le]
    have htail : (∑ r ∈ Finset.Ico N k, |c + (r : ℝ)|⁻¹) ≤ 2 * Real.log k := by
      have hterm : ∀ r ∈ Finset.Ico N k,
          |c + (r : ℝ)|⁻¹ ≤ 2 * (Real.log (r + 1 : ℝ) - Real.log (r : ℝ)) := by
        intro r hr
        obtain ⟨hrN, _⟩ := Finset.mem_Ico.mp hr
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
        have h2c : 2 * |c| + 1 ≤ (r : ℝ) := by
          have : 2 * |c| ≤ (Nat.ceil (2 * |c|) : ℝ) := Nat.le_ceil _
          have hnr : ((Nat.ceil (2 * |c|) + 2 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hrN
          push_cast at hnr; linarith
        have hcr : (r + 1 : ℝ) / 2 ≤ |c + (r : ℝ)| := by
          have h2 : (r : ℝ) - |c| ≤ |c + (r : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (r : ℝ) (-c)
            simpa [sub_neg_eq_add, add_comm] using this
          have h3 : (r + 1 : ℝ) / 2 ≤ (r : ℝ) - |c| := by linarith
          exact h3.trans h2
        have hpos1 : (0 : ℝ) < r + 1 := by positivity
        have hcr_pos : 0 < |c + (r : ℝ)| := lt_of_lt_of_le (by positivity) hcr
        have hinv : |c + (r : ℝ)|⁻¹ ≤ 2 * (r + 1 : ℝ)⁻¹ := by
          rw [← one_div, div_le_iff₀ hcr_pos]
          calc
            1 = 2 * ((r + 1 : ℝ) / 2) * (r + 1 : ℝ)⁻¹ := by
                  field_simp [hpos1.ne']
            _ ≤ 2 * |c + (r : ℝ)| * (r + 1 : ℝ)⁻¹ := by gcongr
            _ = 2 * (r + 1 : ℝ)⁻¹ * |c + (r : ℝ)| := by ring
        have hlog_step : (r + 1 : ℝ)⁻¹ ≤ Real.log (r + 1 : ℝ) - Real.log (r : ℝ) := by
          rw [← Real.log_div hpos1.ne' hr_pos.ne']
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos1 hr_pos)
          have heq : 1 - ((r + 1 : ℝ) / (r : ℝ))⁻¹ = (r + 1 : ℝ)⁻¹ := by
            field_simp [hr_pos.ne', hpos1.ne']; ring
          linarith
        linarith [hinv, hlog_step]
      calc
        (∑ r ∈ Finset.Ico N k, |c + (r : ℝ)|⁻¹)
            ≤ ∑ r ∈ Finset.Ico N k, 2 * (Real.log (r + 1 : ℝ) - Real.log (r : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = 2 * ∑ r ∈ Finset.Ico N k, (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) := by
              rw [← Finset.mul_sum]; refine congrArg (2 * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
              push_cast; rfl
        _ = 2 * (Real.log k - Real.log N) := by rw [sum_Ico_log_diff hkN.le]
        _ ≤ 2 * Real.log k := by
              have : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
              linarith
    nlinarith

private lemma abs_deriv_ascPochhammer_le (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 1,
      |deriv (fun t ↦ (ascPochhammer ℝ k).eval t) c| ≤
        C * ((k - 1)! : ℝ) * (k : ℝ) ^ c * (Real.log k + 1) := by
  have hprod_eq : ∀ k : ℕ, (fun t : ℝ ↦ (ascPochhammer ℝ k).eval t) =
      fun t : ℝ ↦ ∏ r ∈ Finset.range k, (t + (r : ℝ)) := by
    intro k; ext t; exact ascPochhammer_eval_eq_prod t k
  have hderiv_sum : ∀ k : ℕ, deriv (fun t ↦ (ascPochhammer ℝ k).eval t) c =
      ∑ r ∈ Finset.range k, ∏ s ∈ (Finset.range k).erase r, (c + (s : ℝ)) := by
    intro k; rw [hprod_eq k]
    have hd := hasDerivAt_finset_prod (Finset.range k) (fun r (t : ℝ) ↦ t + (r : ℝ))
      (fun _ ↦ (1 : ℝ)) c fun r _ ↦ (hasDerivAt_id c).add_const (r : ℝ)
    simpa using hd.deriv
  by_cases hneg : ∃ m : ℕ, c = -(m : ℝ)
  · obtain ⟨m, rfl⟩ := hneg
    let B : ℝ := Finset.sup' (Finset.Ico 1 (m + 2)) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      fun k ↦ |deriv (fun t ↦ (ascPochhammer ℝ k).eval t) (-(m : ℝ))| /
        (((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)) * (Real.log k + 1))
    let C : ℝ := max B ((m : ℝ) ^ m * ((m + 1 : ℝ) ^ m))
    refine ⟨C, (le_max_right _ _).trans' (by positivity), fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog1 : 1 ≤ Real.log k + 1 := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hk)]
    by_cases hkm : k ≤ m + 1
    · have hden : (0 : ℝ) < ((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)) * (Real.log k + 1) := by
        positivity
      have hle : |deriv (fun t ↦ (ascPochhammer ℝ k).eval t) (-(m : ℝ))| /
          (((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)) * (Real.log k + 1)) ≤ C :=
        (Finset.le_sup' (f := fun n ↦ |deriv (fun t ↦ (ascPochhammer ℝ n).eval t) (-(m : ℝ))| /
          (((n - 1)! : ℝ) * (n : ℝ) ^ (-(m : ℝ)) * (Real.log n + 1)))
          (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_of_le hkm⟩)).trans (le_max_left _ _)
      rwa [div_le_iff₀ hden, ← mul_assoc, ← mul_assoc] at hle
    · push Not at hkm
      rw [hderiv_sum k]
      have honly : (∑ r ∈ Finset.range k,
          ∏ s ∈ (Finset.range k).erase r, (-(m : ℝ) + (s : ℝ))) =
          ∏ s ∈ (Finset.range k).erase m, (-(m : ℝ) + (s : ℝ)) := by
        refine Finset.sum_eq_single m (fun r hr hrm ↦ ?_) (fun hm_not ↦ absurd
          (Finset.mem_range.mpr (by omega)) hm_not)
        rw [Finset.prod_eq_zero_iff]
        refine ⟨m, Finset.mem_erase.mpr ⟨hrm.symm, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        ring
      rw [honly]
      have hsplit : (Finset.range k).erase m =
          Finset.range m ∪ Finset.Ico (m + 1) k := by
        ext s; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico (m + 1) k) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2; omega
      rw [hsplit, Finset.prod_union hdisj, abs_mul]
      have hp1 : |∏ s ∈ Finset.range m, (-(m : ℝ) + (s : ℝ))| ≤ (m : ℝ) ^ m := by
        rw [Finset.abs_prod]
        calc
          ∏ s ∈ Finset.range m, |-(m : ℝ) + (s : ℝ)|
              ≤ ∏ _s ∈ Finset.range m, (m : ℝ) := by
                refine finset_prod_le_prod_of_nonneg (Finset.range m) _ _
                  (fun _ _ ↦ abs_nonneg _) fun s hs ↦ ?_
                have hs' : s < m := Finset.mem_range.mp hs
                rw [abs_of_nonpos (by have : (s : ℝ) ≤ m := Nat.cast_le.mpr hs'.le; linarith)]
                have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
                linarith
          _ = (m : ℝ) ^ m := by simp
      have hp2 : |∏ s ∈ Finset.Ico (m + 1) k, (-(m : ℝ) + (s : ℝ))| ≤
          ((k - 1 - m)! : ℝ) := by
        rw [Finset.abs_prod]
        have h1 : (∏ s ∈ Finset.Ico (m + 1) k, |-(m : ℝ) + (s : ℝ)|) =
            ∏ s ∈ Finset.Ico (m + 1) k, ((s - m : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hs1 : m + 1 ≤ s := (Finset.mem_Ico.mp hs).1
          have hpos_sm : (0 : ℝ) < -(m : ℝ) + (s : ℝ) := by
            have : ((m + 1 : ℕ) : ℝ) ≤ s := Nat.cast_le.mpr hs1
            push_cast at this; linarith
          rw [abs_of_pos hpos_sm, Nat.cast_sub (by omega)]
          ring
        rw [h1]
        have himg : Finset.Ico (m + 1) k =
            (Finset.range (k - 1 - m)).image (fun j ↦ j + m + 1) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hs; exact ⟨s - m - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [himg, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
        have hfac_eq : (∏ j ∈ Finset.range (k - 1 - m), ((j + m + 1 - m : ℕ) : ℝ)) =
            ((k - 1 - m)! : ℝ) := by
          have : ∀ d : ℕ, (∏ j ∈ Finset.range d, ((j + m + 1 - m : ℕ) : ℝ)) = (d ! : ℝ) := by
            intro d; induction d with
            | zero => simp
            | succ e ihe =>
              rw [Finset.prod_range_succ, ihe, Nat.factorial_succ, Nat.cast_mul]
              have : e + m + 1 - m = e + 1 := by omega
              rw [this]; ring
          exact this (k - 1 - m)
        rw [hfac_eq]
      have hfac_ratio : ((k - 1 - m)! : ℝ) * (k : ℝ) ^ m ≤
          ((k - 1)! : ℝ) * ((m + 1 : ℝ) ^ m) := by
        have hnat : ∀ n d : ℕ, d ! * (d + n + 1) ^ n ≤ (d + n)! * (n + 1) ^ n := by
          intro n; induction n with
          | zero => intro d; simp
          | succ n ihn =>
            intro d
            have hbase : (d + n + 2) * (n + 1) ≤ (d + n + 1) * (n + 2) := by nlinarith
            have hpow_le : (d + n + 2) ^ (n + 1) * (n + 1) ^ (n + 1) ≤
                (d + n + 1) ^ (n + 1) * (n + 2) ^ (n + 1) := by
              rw [← mul_pow, ← mul_pow]
              exact Nat.pow_le_pow_left hbase (n + 1)
            have hfac1 : (d + (n + 1))! = (d + n + 1) * (d + n)! := by
              have heq : d + (n + 1) = (d + n) + 1 := by omega
              rw [heq, Nat.factorial_succ]
            have hmul_pos : 0 < (n + 1) ^ (n + 1) := Nat.pow_pos (Nat.succ_pos n)
            refine Nat.le_of_mul_le_mul_right ?_ hmul_pos
            calc
              (d ! * (d + (n + 1) + 1) ^ (n + 1)) * (n + 1) ^ (n + 1)
                  = d ! * ((d + n + 2) ^ (n + 1) * (n + 1) ^ (n + 1)) := by ring
              _ ≤ d ! * ((d + n + 1) ^ (n + 1) * (n + 2) ^ (n + 1)) :=
                    Nat.mul_le_mul_left _ hpow_le
              _ = (d ! * (d + n + 1) ^ n) * (d + n + 1) * (n + 2) ^ (n + 1) := by
                    rw [pow_succ]; ring
              _ ≤ ((d + n)! * (n + 1) ^ n) * (d + n + 1) * (n + 2) ^ (n + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ihn d))
              _ = (((d + n + 1) * (d + n)!) * (n + 2) ^ (n + 1)) * (n + 1) ^ n := by ring
              _ ≤ ((d + (n + 1))! * (n + 2) ^ (n + 1)) * (n + 1) ^ (n + 1) := by
                    rw [hfac1]
                    exact Nat.mul_le_mul_left _
                      (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ n))
        have hnat_k : (k - 1 - m)! * k ^ m ≤ (k - 1)! * (m + 1) ^ m := by
          have hk1 : k - 1 - m + m + 1 = k := by omega
          have hk2 : k - 1 - m + m = k - 1 := by omega
          have h := hnat m (k - 1 - m)
          rwa [hk1, hk2] at h
        exact_mod_cast hnat_k
      have hrpow_neg : (k : ℝ) ^ (-(m : ℝ)) * (k : ℝ) ^ m = 1 := by
        rw [← Real.rpow_natCast (k : ℝ) m, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
      have hC_ge : (m : ℝ) ^ m * ((m + 1 : ℝ) ^ m) ≤ C := le_max_right _ _
      calc
        |∏ s ∈ Finset.range m, (-(m : ℝ) + (s : ℝ))| *
            |∏ s ∈ Finset.Ico (m + 1) k, (-(m : ℝ) + (s : ℝ))|
            ≤ (m : ℝ) ^ m * ((k - 1 - m)! : ℝ) := by gcongr
        _ = (m : ℝ) ^ m * (((k - 1 - m)! : ℝ) * (k : ℝ) ^ m) * (k : ℝ) ^ (-(m : ℝ)) := by
              rw [mul_assoc ((m : ℝ) ^ m), mul_assoc ((k - 1 - m)! : ℝ),
                mul_comm ((k : ℝ) ^ m), hrpow_neg, mul_one]
        _ ≤ (m : ℝ) ^ m * (((k - 1)! : ℝ) * ((m + 1 : ℝ) ^ m)) * (k : ℝ) ^ (-(m : ℝ)) := by
              gcongr
        _ = ((m : ℝ) ^ m * ((m + 1 : ℝ) ^ m)) * ((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)) * 1 := by
              ring
        _ ≤ C * ((k - 1)! : ℝ) * (k : ℝ) ^ (-(m : ℝ)) * (Real.log k + 1) := by gcongr
  · push Not at hneg
    obtain ⟨C₁, hC₁, hP⟩ := abs_ascPochhammer_le_factorial_mul_rpow c
    obtain ⟨C₂, hC₂, hH⟩ := harmonic_sum_abs_le c
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun k hk ↦ ?_⟩
    have hprod_ne : ∀ r ∈ Finset.range k, c + (r : ℝ) ≠ 0 := fun r _ h0 ↦ hneg r (by linarith)
    have hterm_eq : ∀ r ∈ Finset.range k,
        (∏ s ∈ (Finset.range k).erase r, (c + (s : ℝ))) =
          (ascPochhammer ℝ k).eval c * (c + (r : ℝ))⁻¹ := by
      intro r hr
      have hmul := Finset.mul_prod_erase (Finset.range k) (fun s ↦ c + (s : ℝ)) hr
      have hp : (∏ s ∈ Finset.range k, (c + (s : ℝ))) = (ascPochhammer ℝ k).eval c :=
        (congrFun (hprod_eq k) c).symm
      rw [hp] at hmul
      have hne := hprod_ne r hr
      calc
        ∏ s ∈ (Finset.range k).erase r, (c + (s : ℝ))
            = (c + (r : ℝ)) * (∏ s ∈ (Finset.range k).erase r, (c + (s : ℝ))) *
                (c + (r : ℝ))⁻¹ := by
              rw [mul_comm (c + (r : ℝ)), mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (ascPochhammer ℝ k).eval c * (c + (r : ℝ))⁻¹ := by rw [hmul]
    rw [hderiv_sum k]
    calc
      |∑ r ∈ Finset.range k, ∏ s ∈ (Finset.range k).erase r, (c + (s : ℝ))|
          ≤ ∑ r ∈ Finset.range k, |∏ s ∈ (Finset.range k).erase r, (c + (s : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.range k, |(ascPochhammer ℝ k).eval c| * |c + (r : ℝ)|⁻¹ := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [hterm_eq r hr, abs_mul, abs_inv]
      _ = |(ascPochhammer ℝ k).eval c| * ∑ r ∈ Finset.range k, |c + (r : ℝ)|⁻¹ := by
            rw [← Finset.mul_sum]
      _ ≤ (C₁ * ((k - 1)! : ℝ) * (k : ℝ) ^ c) * (C₂ * (Real.log k + 1)) := by
            gcongr
            · exact hP k hk
            · exact hH k hk
      _ = (C₁ * C₂) * ((k - 1)! : ℝ) * (k : ℝ) ^ c * (Real.log k + 1) := by ring

/-- Upper asymptotic bound on classical generalized hypergeometric coefficients. -/
theorem abs_realHypergeomCoeff_le {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (hb : ∀ j : Fin q, ∀ m : ℕ, b j ≠ -(m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 1,
      |realHypergeomCoeff a b k| ≤
        C * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) *
          (k : ℝ) ^ ((∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1) := by
  choose Ca hCa_nonneg hCa using fun i : Fin p ↦ abs_ascPochhammer_le_factorial_mul_rpow (a i)
  choose cb hcb_pos hcb using fun j : Fin q ↦ factorial_mul_rpow_le_abs_ascPochhammer (hb j)
  let C : ℝ := (∏ i : Fin p, Ca i) / (∏ j : Fin q, cb j)
  have hcb_prod_pos : 0 < ∏ j : Fin q, cb j := Finset.prod_pos fun j _ ↦ hcb_pos j
  set r : ℤ := (p : ℤ) - (q : ℤ) - 1
  set Δ : ℝ := (∑ i : Fin p, a i) - (∑ j : Fin q, b j) - 1
  refine ⟨C, div_nonneg (Finset.prod_nonneg fun i _ ↦ hCa_nonneg i) hcb_prod_pos.le, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((k - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum_le : |∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)| ≤
      (∏ i : Fin p, Ca i) * ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ i : Fin p, a i) := by
    rw [Finset.abs_prod]
    calc
      ∏ i : Fin p, |(ascPochhammer ℝ k).eval (a i)|
          ≤ ∏ i : Fin p, (Ca i * ((k - 1)! : ℝ) * (k : ℝ) ^ (a i)) :=
            finset_prod_le_prod_of_nonneg Finset.univ _ _
              (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hCa i k hk
      _ = (∏ i : Fin p, Ca i) * (∏ _i : Fin p, ((k - 1)! : ℝ)) *
            (∏ i : Fin p, (k : ℝ) ^ (a i)) := by
            simp only [Finset.prod_mul_distrib]
      _ = (∏ i : Fin p, Ca i) * ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ i : Fin p, a i) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_sum_of_pos hk_pos]
  have hden_ge : (∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ (q + 1) *
      (k : ℝ) ^ ((∑ j : Fin q, b j) + 1) ≤
      |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)| := by
    rw [abs_mul, Finset.abs_prod, abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)]
    have hq_ge : (∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b j) ≤
        ∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)| := by
      calc
        (∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b j)
            = ∏ j : Fin q, (cb j * ((k - 1)! : ℝ) * (k : ℝ) ^ (b j)) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← Real.rpow_sum_of_pos hk_pos]
        _ ≤ ∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)| :=
              finset_prod_le_prod_of_nonneg Finset.univ _ _
                (fun j _ ↦ mul_nonneg (mul_nonneg (hcb_pos j).le (Nat.cast_nonneg _))
                  (Real.rpow_nonneg hk_pos.le _))
                fun j _ ↦ hcb j k hk
    have hfac_k : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    rw [hfac_k, Real.rpow_add_one hk_pos.ne', pow_succ]
    calc
      (∏ j : Fin q, cb j) * (((k - 1)! : ℝ) ^ q * ((k - 1)! : ℝ)) *
          ((k : ℝ) ^ (∑ j : Fin q, b j) * (k : ℝ))
          = ((∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b j)) *
              ((k - 1)! : ℝ) * (k : ℝ) := by ring
      _ ≤ (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)|) * ((k - 1)! : ℝ) * (k : ℝ) := by
            gcongr
      _ = (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b j)|) * ((k : ℝ) * ((k - 1)! : ℝ)) := by
            ring
  have hden_pos : 0 < |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)| := by
    rw [abs_pos]; refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [Finset.prod_ne_zero_iff]; intro j _
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩; exact hb j m (by linarith)
  simp only [realHypergeomCoeff, abs_div]
  rw [div_le_iff₀ hden_pos]
  have hzpow : ((k - 1)! : ℝ) ^ r * ((k - 1)! : ℝ) ^ (q + 1) =
      ((k - 1)! : ℝ) ^ p := by
    dsimp only [r]
    rw [← zpow_natCast ((k - 1)! : ℝ) (q + 1), ← zpow_add₀ hfac_pos.ne', ← zpow_natCast]
    congr 1; push_cast; ring
  have hrpow : (k : ℝ) ^ Δ * (k : ℝ) ^ ((∑ j : Fin q, b j) + 1) =
      (k : ℝ) ^ (∑ i : Fin p, a i) := by
    dsimp only [Δ]; rw [← Real.rpow_add hk_pos]; congr 1; ring
  dsimp only [C]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcb_prod_pos]
  calc
    |∏ i : Fin p, (ascPochhammer ℝ k).eval (a i)| * (∏ j : Fin q, cb j)
        ≤ ((∏ i : Fin p, Ca i) * ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ i : Fin p, a i)) *
            (∏ j : Fin q, cb j) := by gcongr
    _ = ((∏ i : Fin p, Ca i) *
          (((k - 1)! : ℝ) ^ r * ((k - 1)! : ℝ) ^ (q + 1)) *
          ((k : ℝ) ^ Δ * (k : ℝ) ^ ((∑ j : Fin q, b j) + 1))) *
          (∏ j : Fin q, cb j) := by rw [hzpow, hrpow]
    _ = (∏ i : Fin p, Ca i) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ *
          ((∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ (q + 1) *
            (k : ℝ) ^ ((∑ j : Fin q, b j) + 1)) := by ring
    _ ≤ (∏ i : Fin p, Ca i) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ *
          |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b j)) * (k ! : ℝ)| := by
          gcongr
          have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ hCa_nonneg i
          positivity

/-- Upper asymptotic bound on the dual part of generalized hypergeometric series terms. -/
theorem abs_dualHypergeomTerm_snd_le {p q : ℕ} (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 1,
      |(dualHypergeomCoeff a b k * x ^ k).snd| ≤
        C * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) *
          (k : ℝ) ^ ((∑ i : Fin p, (a i).fst) - (∑ j : Fin q, (b j).fst) - 1) *
          (Real.log k + 1) *
          (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := by
  let a₁ : Fin p → ℝ := fun i ↦ (a i).fst
  let b₁ : Fin q → ℝ := fun j ↦ (b j).fst
  let Δ : ℝ := (∑ i : Fin p, a₁ i) - (∑ j : Fin q, b₁ j) - 1
  let r : ℤ := (p : ℤ) - (q : ℤ) - 1
  obtain ⟨C₀, hC₀, hcoeff⟩ := abs_realHypergeomCoeff_le a₁ b₁ hb
  choose Ca hCa_nonneg hCa using fun i : Fin p ↦ abs_ascPochhammer_le_factorial_mul_rpow (a₁ i)
  choose Da hDa_nonneg hDa using fun i : Fin p ↦ abs_deriv_ascPochhammer_le (a₁ i)
  choose cb hcb_pos hcb using fun j : Fin q ↦ factorial_mul_rpow_le_abs_ascPochhammer (hb j)
  choose Hb hHb_nonneg hHb using fun j : Fin q ↦ harmonic_sum_abs_le (b₁ j)
  let M : ℝ :=
    (∑ i : Fin p, |(a i).snd| * Da i *
      (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) / (∏ j : Fin q, cb j)) +
    (∑ j : Fin q, |(b j).snd| * Hb j * C₀) + |x.snd| * C₀
  have hcb_prod_pos : 0 < ∏ j : Fin q, cb j := Finset.prod_pos fun j _ ↦ hcb_pos j
  refine ⟨max M 0, le_max_right _ _, fun k hk ↦ ?_⟩
  rw [dualHypergeomTerm_eq_dualJet a b x fun j m _ ↦ hb j m]
  simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 ≤ Real.log k + 1 := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hk)]
  have hfac_pos : (0 : ℝ) < ((k - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let N_fn : ℝ → ℝ := fun t ↦ ∏ i : Fin p, (ascPochhammer ℝ k).eval (jetParam (a i) t)
  let D_fn : ℝ → ℝ := fun t ↦ ((∏ j : Fin q, (ascPochhammer ℝ k).eval (jetParam (b j) t)) *
    (k ! : ℝ))⁻¹
  let X_fn : ℝ → ℝ := fun t ↦ (jetParam x t) ^ k
  have hN_deriv : HasDerivAt N_fn
      (∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) 0 := by
    have hd := hasDerivAt_finset_prod Finset.univ
      (fun i (t : ℝ) ↦ (ascPochhammer ℝ k).eval (jetParam (a i) t))
      (fun i ↦ deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd) 0 fun i _ ↦ by
        have hcomp := ((differentiable_eval_polynomial (ascPochhammer ℝ k) _).hasDerivAt).comp
          (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul (a i).snd).const_add (a i).fst)
        convert hcomp using 1
        · ext t; simp [jetParam, mul_comm]
        · simp [a₁, mul_comm]
    simpa [N_fn, jetParam, a₁] using hd
  have hB_prod_ne : (∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ) ≠ 0 := by
    refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [Finset.prod_ne_zero_iff]; intro j _
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩; exact hb j m (by linarith)
  have hD_deriv : HasDerivAt D_fn
      (-(∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
        ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2) 0 := by
    have hdB := hasDerivAt_finset_prod Finset.univ
      (fun j (t : ℝ) ↦ (ascPochhammer ℝ k).eval (jetParam (b j) t))
      (fun j ↦ deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd) 0 fun j _ ↦ by
        have hcomp := ((differentiable_eval_polynomial (ascPochhammer ℝ k) _).hasDerivAt).comp
          (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul (b j).snd).const_add (b j).fst)
        convert hcomp using 1
        · ext t; simp [jetParam, mul_comm]
        · simp [b₁, mul_comm]
    have hinv := (hdB.mul_const (k ! : ℝ)).inv (by simpa [jetParam, b₁] using hB_prod_ne)
    convert hinv using 1
    simp only [jetParam, b₁, zero_mul, add_zero]; ring
  have hX_deriv : HasDerivAt X_fn ((k : ℝ) * x.fst ^ (k - 1) * x.snd) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ x.fst + t * x.snd) x.snd 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x.snd).const_add x.fst
    convert hd.fun_pow k using 1
    · rfl
    · ring
  have htot : deriv (fun t ↦ realHypergeomCoeff (fun i ↦ jetParam (a i) t)
      (fun j ↦ jetParam (b j) t) k * (jetParam x t) ^ k) 0 =
      ((∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) * D_fn 0 +
        N_fn 0 * (-(∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
          ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2)) * X_fn 0 +
      (N_fn 0 * D_fn 0) * ((k : ℝ) * x.fst ^ (k - 1) * x.snd) := by
    have hfun : (fun t ↦ realHypergeomCoeff (fun i ↦ jetParam (a i) t)
        (fun j ↦ jetParam (b j) t) k * (jetParam x t) ^ k) =
        fun t ↦ (N_fn t * D_fn t) * X_fn t := by
      ext t; simp [realHypergeomCoeff, N_fn, D_fn, X_fn, div_eq_mul_inv]
    rw [hfun]
    exact ((hN_deriv.mul hD_deriv).mul hX_deriv).deriv
  rw [htot]
  have hND0 : N_fn 0 * D_fn 0 = realHypergeomCoeff a₁ b₁ k := by
    simp [N_fn, D_fn, realHypergeomCoeff, jetParam, a₁, b₁, div_eq_mul_inv]
  have hX0 : X_fn 0 = x.fst ^ k := by simp [X_fn, jetParam]
  have hterm3 : |(N_fn 0 * D_fn 0) * ((k : ℝ) * x.fst ^ (k - 1) * x.snd)| ≤
      (|x.snd| * C₀) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
        (if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := by
    by_cases hxs : x.snd = 0
    · simp [hxs]
    · simp only [hxs, ↓reduceIte, hND0, abs_mul, abs_pow, abs_of_pos hk_pos]
      have hc := hcoeff k hk
      calc
        |realHypergeomCoeff a₁ b₁ k| * ((k : ℝ) * |x.fst| ^ (k - 1) * |x.snd|)
            ≤ (C₀ * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ) *
                ((k : ℝ) * |x.fst| ^ (k - 1) * |x.snd|) := by
              gcongr
        _ = (|x.snd| * C₀) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * 1 *
              ((k : ℝ) * |x.fst| ^ (k - 1)) := by ring
        _ ≤ (|x.snd| * C₀) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
              ((k : ℝ) * |x.fst| ^ (k - 1)) := by gcongr
  have hterm2 : |N_fn 0 * (-(∑ j : Fin q,
      (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
      ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2) * X_fn 0| ≤
      (∑ j : Fin q, |(b j).snd| * Hb j * C₀) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ *
        (Real.log k + 1) * |x.fst| ^ k := by
    have hprod_eq_b : (fun s : ℝ ↦ (ascPochhammer ℝ k).eval s) =
        fun s : ℝ ↦ ∏ m ∈ Finset.range k, (s + (m : ℝ)) :=
      funext fun s ↦ ascPochhammer_eval_eq_prod s k
    have hderiv_b : ∀ j : Fin q,
        deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) =
          (ascPochhammer ℝ k).eval (b₁ j) * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹ := by
      intro j; rw [hprod_eq_b]
      have hd := hasDerivAt_finset_prod (Finset.range k)
        (fun m (s : ℝ) ↦ s + (m : ℝ)) (fun _ ↦ (1 : ℝ)) (b₁ j) fun m _ ↦
          (hasDerivAt_id (b₁ j)).add_const (m : ℝ)
      rw [hd.deriv]
      have hne : ∀ m ∈ Finset.range k, b₁ j + (m : ℝ) ≠ 0 := fun m _ h0 ↦ hb j m (by linarith)
      have hterm : ∀ m ∈ Finset.range k,
          (∏ s ∈ (Finset.range k).erase m, (b₁ j + (s : ℝ))) =
            (∏ s ∈ Finset.range k, (b₁ j + (s : ℝ))) * (b₁ j + (m : ℝ))⁻¹ := by
        intro m hm
        have hmul := Finset.mul_prod_erase (Finset.range k) (fun s ↦ b₁ j + (s : ℝ)) hm
        rw [← hmul, mul_comm (b₁ j + (m : ℝ)), mul_assoc, mul_inv_cancel₀ (hne m hm), mul_one]
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [hterm m hm, mul_one], ← Finset.mul_sum,
        ascPochhammer_eval_eq_prod]
    have hsimp_j : ∀ j : Fin q,
        (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd) =
          (∏ j' : Fin q, (ascPochhammer ℝ k).eval (b₁ j')) *
            ((b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹) := by
      intro j
      rw [hderiv_b j, ← Finset.mul_prod_erase Finset.univ
        (fun j' ↦ (ascPochhammer ℝ k).eval (b₁ j')) (Finset.mem_univ j)]
      ring
    have hsum_b : (∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) =
        (∏ j' : Fin q, (ascPochhammer ℝ k).eval (b₁ j')) *
          (∑ j : Fin q, (b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹) := by
      simp_rw [hsimp_j, ← Finset.mul_sum]
    have hquot : N_fn 0 * (-(∑ j : Fin q,
        (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
        ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2) * X_fn 0 =
        -(realHypergeomCoeff a₁ b₁ k * x.fst ^ k *
          (∑ j : Fin q, (b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹)) := by
      rw [hsum_b]
      have hb_ne : (∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro j _
        rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, _, hm⟩; exact hb j m (by linarith)
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      simp only [N_fn, X_fn, jetParam, a₁, b₁, realHypergeomCoeff]
      field_simp [hb_ne, hk_ne]; ring_nf
    rw [hquot, abs_neg, abs_mul, abs_mul, abs_pow]
    have hsum_le : |∑ j : Fin q, (b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹| ≤
        (∑ j : Fin q, |(b j).snd| * Hb j) * (Real.log k + 1) := by
      calc
        |∑ j : Fin q, (b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹|
            ≤ ∑ j : Fin q, |(b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin q, |(b j).snd| * (Hb j * (Real.log k + 1)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              gcongr
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (by simpa only [abs_inv] using hHb j k hk)
        _ = (∑ j : Fin q, |(b j).snd| * Hb j) * (Real.log k + 1) := by
              simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
    have hc := hcoeff k hk
    calc
      |realHypergeomCoeff a₁ b₁ k| * |x.fst| ^ k *
          |∑ j : Fin q, (b j).snd * ∑ m ∈ Finset.range k, (b₁ j + (m : ℝ))⁻¹|
          ≤ (C₀ * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ) * |x.fst| ^ k *
              ((∑ j : Fin q, |(b j).snd| * Hb j) * (Real.log k + 1)) := by gcongr
      _ = (∑ j : Fin q, |(b j).snd| * Hb j * C₀) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ *
            (Real.log k + 1) * |x.fst| ^ k := by
            simp_rw [← Finset.sum_mul]; ring
  have hterm1 : |(∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
      (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) * D_fn 0 * X_fn 0| ≤
      (∑ i : Fin p, |(a i).snd| * Da i *
        (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) / (∏ j : Fin q, cb j)) *
        ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) * |x.fst| ^ k := by
    have hden_pos : 0 < |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)| := by
      rw [abs_pos]; exact hB_prod_ne
    have hden_ge : (∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ (q + 1) *
        (k : ℝ) ^ ((∑ j : Fin q, b₁ j) + 1) ≤
        |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)| := by
      rw [abs_mul, Finset.abs_prod, abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)]
      have hq_ge : (∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b₁ j) ≤
          ∏ j : Fin q, |(ascPochhammer ℝ k).eval (b₁ j)| := by
        calc
          (∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b₁ j)
              = ∏ j : Fin q, (cb j * ((k - 1)! : ℝ) * (k : ℝ) ^ (b₁ j)) := by
                simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                  Fintype.card_fin, ← Real.rpow_sum_of_pos hk_pos]
          _ ≤ ∏ j : Fin q, |(ascPochhammer ℝ k).eval (b₁ j)| :=
                finset_prod_le_prod_of_nonneg Finset.univ _ _
                  (fun j _ ↦ mul_nonneg (mul_nonneg (hcb_pos j).le (Nat.cast_nonneg _))
                    (Real.rpow_nonneg hk_pos.le _))
                  fun j _ ↦ hcb j k hk
      have hfac_k : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      rw [hfac_k, Real.rpow_add_one hk_pos.ne', pow_succ]
      calc
        (∏ j : Fin q, cb j) * (((k - 1)! : ℝ) ^ q * ((k - 1)! : ℝ)) *
            ((k : ℝ) ^ (∑ j : Fin q, b₁ j) * (k : ℝ))
            = ((∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ q * (k : ℝ) ^ (∑ j : Fin q, b₁ j)) *
                ((k - 1)! : ℝ) * (k : ℝ) := by ring
        _ ≤ (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b₁ j)|) * ((k - 1)! : ℝ) * (k : ℝ) := by
              gcongr
        _ = (∏ j : Fin q, |(ascPochhammer ℝ k).eval (b₁ j)|) * ((k : ℝ) * ((k - 1)! : ℝ)) := by
              ring
    have hi_le : ∀ i : Fin p,
        |(∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)| ≤
          (|(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
            ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ s : Fin p, a₁ s) * (Real.log k + 1) := by
      intro i
      rw [abs_mul, abs_mul, Finset.abs_prod]
      have hprod_other : (∏ i' ∈ Finset.univ.erase i, |(ascPochhammer ℝ k).eval (a₁ i')|) ≤
          (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) *
            ((k - 1)! : ℝ) ^ (p - 1) * (k : ℝ) ^ (∑ i' ∈ Finset.univ.erase i, a₁ i') := by
        calc
          ∏ i' ∈ Finset.univ.erase i, |(ascPochhammer ℝ k).eval (a₁ i')|
              ≤ ∏ i' ∈ Finset.univ.erase i,
                  (max (Ca i') 1 * ((k - 1)! : ℝ) * (k : ℝ) ^ (a₁ i')) := by
                refine finset_prod_le_prod_of_nonneg (Finset.univ.erase i) _ _
                  (fun _ _ ↦ abs_nonneg _) fun i' _ ↦ ?_
                have hCa_le : Ca i' ≤ max (Ca i') 1 := le_max_left _ _
                exact (hCa i' k hk).trans (by gcongr)
          _ = (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) *
                (∏ _i' ∈ Finset.univ.erase i, ((k - 1)! : ℝ)) *
                (∏ i' ∈ Finset.univ.erase i, (k : ℝ) ^ (a₁ i')) := by
                simp only [Finset.prod_mul_distrib]
          _ = (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) *
                ((k - 1)! : ℝ) ^ (p - 1) * (k : ℝ) ^ (∑ i' ∈ Finset.univ.erase i, a₁ i') := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hk_pos]
      have hp1 : 1 ≤ p := Fin.pos i
      have hfac_p : ((k - 1)! : ℝ) ^ (p - 1) * ((k - 1)! : ℝ) = ((k - 1)! : ℝ) ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      have hrpow_a : (k : ℝ) ^ (∑ i' ∈ Finset.univ.erase i, a₁ i') * (k : ℝ) ^ (a₁ i) =
          (k : ℝ) ^ (∑ s : Fin p, a₁ s) := by
        rw [← Real.rpow_add hk_pos, Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      calc
        (∏ i' ∈ Finset.univ.erase i, |(ascPochhammer ℝ k).eval (a₁ i')|) *
            (|deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i)| * |(a i).snd|)
            ≤ ((∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) *
                ((k - 1)! : ℝ) ^ (p - 1) * (k : ℝ) ^ (∑ i' ∈ Finset.univ.erase i, a₁ i')) *
                ((Da i * ((k - 1)! : ℝ) * (k : ℝ) ^ (a₁ i) * (Real.log k + 1)) * |(a i).snd|) := by
              gcongr
              exact hDa i k hk
        _ = (|(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
              (((k - 1)! : ℝ) ^ (p - 1) * ((k - 1)! : ℝ)) *
              ((k : ℝ) ^ (∑ i' ∈ Finset.univ.erase i, a₁ i') * (k : ℝ) ^ (a₁ i)) *
              (Real.log k + 1) := by ring
        _ = (|(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
              ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ s : Fin p, a₁ s) * (Real.log k + 1) := by
              rw [hfac_p, hrpow_a]
    have hsum_num : |∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)| ≤
        (∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
          ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ s : Fin p, a₁ s) * (Real.log k + 1) := by
      calc
        |∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
            (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)|
            ≤ ∑ i : Fin p, |(∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
                (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin p, (|(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
              ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ s : Fin p, a₁ s) * (Real.log k + 1) :=
              Finset.sum_le_sum fun i _ ↦ hi_le i
        _ = (∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
              ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ s : Fin p, a₁ s) * (Real.log k + 1) := by
              simp_rw [← Finset.sum_mul]
    have hzpow : ((k - 1)! : ℝ) ^ r * ((k - 1)! : ℝ) ^ (q + 1) = ((k - 1)! : ℝ) ^ p := by
      dsimp only [r]
      rw [← zpow_natCast ((k - 1)! : ℝ) (q + 1), ← zpow_add₀ hfac_pos.ne', ← zpow_natCast]
      congr 1; push_cast; ring
    have hrpow : (k : ℝ) ^ Δ * (k : ℝ) ^ ((∑ j : Fin q, b₁ j) + 1) =
        (k : ℝ) ^ (∑ s : Fin p, a₁ s) := by
      dsimp only [Δ]; rw [← Real.rpow_add hk_pos]; congr 1; ring
    have hD0_abs : |D_fn 0| = |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)|⁻¹ := by
      simp [D_fn, jetParam, b₁, abs_inv]
    rw [abs_mul, abs_mul, hD0_abs, hX0, abs_pow]
    have hdiv_step : |∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)| *
        |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)|⁻¹ ≤
        ((∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) /
          (∏ j : Fin q, cb j)) * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) := by
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff₀ hden_pos hcb_prod_pos]
      calc
        |∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
            (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)| *
            (∏ j : Fin q, cb j)
            ≤ ((∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
                ((k - 1)! : ℝ) ^ p * (k : ℝ) ^ (∑ s : Fin p, a₁ s) * (Real.log k + 1)) *
                (∏ j : Fin q, cb j) := by gcongr
        _ = (∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
              ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
              ((∏ j : Fin q, cb j) * ((k - 1)! : ℝ) ^ (q + 1) *
                (k : ℝ) ^ ((∑ j : Fin q, b₁ j) + 1)) := by
              rw [← hzpow, ← hrpow]; ring
        _ ≤ (∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) *
              ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
              |(∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)| :=
              mul_le_mul_of_nonneg_left hden_ge <| by
                refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
                · refine Finset.sum_nonneg fun i _ ↦ ?_
                  have := hDa_nonneg i
                  positivity
                · exact zpow_nonneg hfac_pos.le r
                · exact Real.rpow_nonneg hk_pos.le Δ
                · linarith
    have hsum_div : (∑ i : Fin p, |(a i).snd| * Da i *
        (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) / (∏ j : Fin q, cb j)) =
        (∑ i : Fin p, |(a i).snd| * Da i * (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1)) /
          (∏ j : Fin q, cb j) := by
      rw [Finset.sum_div]
    rw [hsum_div]
    gcongr
  have htri : |((∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
      (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) * D_fn 0 +
      N_fn 0 * (-(∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
        ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2)) * X_fn 0 +
      (N_fn 0 * D_fn 0) * ((k : ℝ) * x.fst ^ (k - 1) * x.snd)| ≤
      M * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
        (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := by
    have hsplit_add :
        ((∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) * D_fn 0 +
        N_fn 0 * (-(∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
          ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2)) * X_fn 0 +
        (N_fn 0 * D_fn 0) * ((k : ℝ) * x.fst ^ (k - 1) * x.snd) =
        ((∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) * D_fn 0 * X_fn 0) +
        (N_fn 0 * (-(∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
          ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2) * X_fn 0) +
        ((N_fn 0 * D_fn 0) * ((k : ℝ) * x.fst ^ (k - 1) * x.snd)) := by ring
    rw [hsplit_add]
    refine (abs_add_le _ _).trans <| (add_le_add_left (abs_add_le _ _) _).trans ?_
    dsimp only [M]
    have hA1 : 0 ≤ (∑ i : Fin p, |(a i).snd| * Da i *
        (∏ i' ∈ Finset.univ.erase i, max (Ca i') 1) / (∏ j : Fin q, cb j)) *
        ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
      · refine Finset.sum_nonneg fun i _ ↦ ?_
        have := hDa_nonneg i
        positivity
      · exact zpow_nonneg hfac_pos.le r
      · exact Real.rpow_nonneg hk_pos.le Δ
      · linarith
    have hA2 : 0 ≤ (∑ j : Fin q, |(b j).snd| * Hb j * C₀) *
        ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
      · refine Finset.sum_nonneg fun j _ ↦ ?_
        have := hHb_nonneg j
        positivity
      · exact zpow_nonneg hfac_pos.le r
      · exact Real.rpow_nonneg hk_pos.le Δ
      · linarith
    have hA3 : 0 ≤ (|x.snd| * C₀) *
        ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) ?_) ?_
      · exact zpow_nonneg hfac_pos.le r
      · exact Real.rpow_nonneg hk_pos.le Δ
      · linarith
    have hB : 0 ≤ (if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := by
      split_ifs <;> positivity
    have hXpow : 0 ≤ |x.fst| ^ k := pow_nonneg (abs_nonneg _) k
    nlinarith [hterm1, hterm2, hterm3]
  have hM_le : M ≤ max M 0 := le_max_left _ _
  calc
    |((∑ i : Fin p, (∏ i' ∈ Finset.univ.erase i, (ascPochhammer ℝ k).eval (a₁ i')) *
        (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (a₁ i) * (a i).snd)) * D_fn 0 +
        N_fn 0 * (-(∑ j : Fin q, (∏ j' ∈ Finset.univ.erase j, (ascPochhammer ℝ k).eval (b₁ j')) *
          (deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (b₁ j) * (b j).snd)) * (k ! : ℝ) /
          ((∏ j : Fin q, (ascPochhammer ℝ k).eval (b₁ j)) * (k ! : ℝ)) ^ 2)) * X_fn 0 +
        (N_fn 0 * D_fn 0) * ((k : ℝ) * x.fst ^ (k - 1) * x.snd)|
        ≤ M * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
            (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := htri
    _ ≤ max M 0 * ((k - 1)! : ℝ) ^ r * (k : ℝ) ^ Δ * (Real.log k + 1) *
          (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := by gcongr

/-- Summability of `((k - 1)!)⁻¹ · k^M · R^k` for all `M : ℝ` and `R ≥ 0`. -/
theorem summable_inv_factorial_mul_rpow_mul_pow (M : ℝ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦ ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ M * R ^ k) := by
  have hexp : Summable (fun k : ℕ ↦ (R + 1) ^ k / (k ! : ℝ)) := by
    simpa [div_eq_mul_inv, mul_comm] using Real.summable_pow_div_factorial (R + 1)
  let K : ℕ := Nat.ceil (max (M + 1) 0)
  have hMK : M + 1 ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ M * R ^ k‖ ≤
        (R + 1) * ((R + 1) ^ k / (k ! : ℝ)) := by
    have hR1_pos : (0 : ℝ) < R + 1 := by positivity
    have habs_lt : |R / (R + 1)| < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one hR1_pos]; linarith
    have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ K * (R / (R + 1)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one K habs_lt
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds zero_lt_one)] with k hk hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hfac_k : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have hrpow_le : (k : ℝ) * (k : ℝ) ^ M ≤ (k : ℝ) ^ K := by
      calc
        (k : ℝ) * (k : ℝ) ^ M = (k : ℝ) ^ (M + 1) := by
              rw [Real.rpow_add_one hk_pos.ne']; ring
        _ ≤ (k : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hMK
        _ = (k : ℝ) ^ K := Real.rpow_natCast (k : ℝ) K
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow_eq : R ^ k = (R / (R + 1)) ^ k * (R + 1) ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hR1_pos.ne')]
    rw [hpow_eq, hfac_k]
    calc
      ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ M * ((R / (R + 1)) ^ k * (R + 1) ^ k)
          = ((k - 1)! : ℝ)⁻¹ * (((k : ℝ) * (k : ℝ) ^ M) * (R / (R + 1)) ^ k) *
              (k : ℝ)⁻¹ * (R + 1) ^ k := by
            field_simp [hk_pos.ne']
      _ ≤ ((k - 1)! : ℝ)⁻¹ * ((k : ℝ) ^ K * (R / (R + 1)) ^ k) *
            (k : ℝ)⁻¹ * (R + 1) ^ k := by gcongr
      _ ≤ ((k - 1)! : ℝ)⁻¹ * 1 * (k : ℝ)⁻¹ * (R + 1) ^ k := by gcongr
      _ = 1 * ((R + 1) ^ k / ((k : ℝ) * ((k - 1)! : ℝ))) := by
            field_simp [hk_pos.ne']
      _ ≤ (R + 1) * ((R + 1) ^ k / ((k : ℝ) * ((k - 1)! : ℝ))) := by
            have : (1 : ℝ) ≤ R + 1 := by linarith
            gcongr
  exact Summable.of_norm_bounded_eventually_nat (hexp.mul_left (R + 1)) hev

/-- Region 1 (Section 6.1): when `p ≤ q`, `{}_pF_q(a; b; x)` converges absolutely for every
`x : DualNumber ℝ`. -/
theorem dualHypergeom_absConv_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → DualNumber ℝ)
    (b : Fin q → DualNumber ℝ) (hb : ∀ j : Fin q, ∀ m : ℕ, (b j).fst ≠ -(m : ℝ))
    (x : DualNumber ℝ) : IsDualHypergeomAbsConv a b x := by
  let a₁ : Fin p → ℝ := fun i ↦ (a i).fst
  let b₁ : Fin q → ℝ := fun j ↦ (b j).fst
  let Δ : ℝ := (∑ i : Fin p, a₁ i) - (∑ j : Fin q, b₁ j) - 1
  obtain ⟨C₁, _, hC₁⟩ := abs_realHypergeomCoeff_le a₁ b₁ hb
  obtain ⟨C₂, _, hC₂⟩ := abs_dualHypergeomTerm_snd_le a b hb x
  have hr_le : (p : ℤ) - (q : ℤ) - 1 ≤ -1 := by omega
  constructor
  · refine Summable.of_norm_bounded_eventually_nat
      ((summable_inv_factorial_mul_rpow_mul_pow Δ (|x.fst|) (abs_nonneg _)).mul_left C₁) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hjet := congrArg fst (dualHypergeomTerm_eq_dualJet a b x (k := k) fun j m _ ↦ hb j m)
    simp only [dualJet, fst_add, fst_inl, fst_inr, add_zero, jetParam, zero_mul] at hjet
    simp only [Real.norm_eq_abs, abs_abs]
    rw [hjet, abs_mul, abs_pow]
    have hfac_ge : (1 : ℝ) ≤ ((k - 1)! : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hzpow : ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) ≤ ((k - 1)! : ℝ)⁻¹ := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ hfac_ge hr_le
    calc
      |realHypergeomCoeff a₁ b₁ k| * |x.fst| ^ k
          ≤ (C₁ * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) * (k : ℝ) ^ Δ) * |x.fst| ^ k := by
            gcongr; exact hC₁ k hk
      _ ≤ (C₁ * ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ Δ) * |x.fst| ^ k := by gcongr
      _ = C₁ * (((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ Δ * |x.fst| ^ k) := by ring
  · let R : ℝ := |x.fst| + 1
    have hR1 : (1 : ℝ) ≤ R := by dsimp only [R]; linarith [abs_nonneg x.fst]
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_inv_factorial_mul_rpow_mul_pow (Δ + 2) R (by positivity)).mul_left
        (C₂ * (2 + |x.snd|) * 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hfac_ge : (1 : ℝ) ≤ ((k - 1)! : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have hzpow : ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) ≤ ((k - 1)! : ℝ)⁻¹ := by
      rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ hfac_ge hr_le
    have hlog_le : Real.log k + 1 ≤ 2 * (k : ℝ) := by
      have := Real.log_le_self hk_pos.le; linarith
    have hx_le : (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) ≤
        (2 + |x.snd|) * ((k : ℝ) * R ^ k) := by
      have hp1 : |x.fst| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) k
      have hp2 : |x.fst| ^ (k - 1) ≤ R ^ k :=
        (pow_le_pow_left₀ (abs_nonneg _) (by linarith) (k - 1)).trans
          (pow_le_pow_right₀ hR1 (Nat.sub_le k 1))
      have hRk_pos : (0 : ℝ) ≤ R ^ k := pow_nonneg (by linarith) k
      have hkr_pos : (0 : ℝ) < (k : ℝ) * R ^ k := mul_pos hk_pos (pow_pos (by linarith) k)
      have hp1' : |x.fst| ^ k ≤ (k : ℝ) * R ^ k := hp1.trans (le_mul_of_one_le_left hRk_pos h1_le_k)
      have hnonneg : (0 : ℝ) ≤ |x.snd| * ((k : ℝ) * R ^ k) := by positivity
      split_ifs with hxs
      · simp only [add_zero]
        nlinarith
      · have : (k : ℝ) * |x.fst| ^ (k - 1) ≤ (k : ℝ) * R ^ k := by gcongr
        nlinarith
    have hrpow : (k : ℝ) ^ Δ * (2 * (k : ℝ)) * (k : ℝ) = 2 * (k : ℝ) ^ (Δ + 2) := by
      rw [show Δ + 2 = (Δ + 1) + 1 by ring, Real.rpow_add_one hk_pos.ne',
        Real.rpow_add_one hk_pos.ne']
      ring
    simp only [Real.norm_eq_abs, abs_abs]
    calc
      |(dualHypergeomCoeff a b k * x ^ k).snd|
          ≤ C₂ * ((k - 1)! : ℝ) ^ ((p : ℤ) - (q : ℤ) - 1) * (k : ℝ) ^ Δ * (Real.log k + 1) *
              (|x.fst| ^ k + if x.snd = 0 then 0 else (k : ℝ) * |x.fst| ^ (k - 1)) := hC₂ k hk
      _ ≤ C₂ * ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ Δ * (2 * (k : ℝ)) *
            ((2 + |x.snd|) * ((k : ℝ) * R ^ k)) := by gcongr
      _ = (C₂ * (2 + |x.snd|) * 2) * (((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (Δ + 2) * R ^ k) := by
            calc
              C₂ * ((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ Δ * (2 * (k : ℝ)) *
                  ((2 + |x.snd|) * ((k : ℝ) * R ^ k))
                  = (C₂ * (2 + |x.snd|)) * (((k - 1)! : ℝ)⁻¹ *
                      ((k : ℝ) ^ Δ * (2 * (k : ℝ)) * (k : ℝ)) * R ^ k) := by ring
              _ = (C₂ * (2 + |x.snd|) * 2) *
                    (((k - 1)! : ℝ)⁻¹ * (k : ℝ) ^ (Δ + 2) * R ^ k) := by
                    rw [hrpow]; ring

end Papers.arxiv_2507_19501
