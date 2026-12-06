module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Fully personalized PageRank and algebraic methods to distribute a random
   walker", arXiv:2503.19927 (v1), https://arxiv.org/abs/2503.19927v1, DOI:
   https://doi.org/10.1007/s40314-025-03336-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier

/-!
# Lax's Simple-Eigenvalue Differentiability Theorem

Formalization of Lax's theorem on the differentiability of a simple eigenvalue and an associated
nonzero eigenvector of a differentiable matrix family (Theorem 4, `content_PRcontrol.tex:238-240`,
citing P. D. Lax, *Linear Algebra and Its Applications*, Theorem 8, p. 130).

## Main declarations

- `Papers.arxiv_2503_19927.lax_differentiable_simple_eigenvector`: pointwise differentiability
  at `t₀` of a continuous simple eigenvalue `a(t)` and an associated nonzero eigenvector `h(t)`
  in a neighborhood of `t₀`.
- `Papers.arxiv_2503_19927.lax_differentiableOn_simple_eigenvector`: neighborhood
  `DifferentiableOn` version on an open neighborhood `u ⊆ s` around `t₀`.

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 3.2,
  Theorem 4 (`content_PRcontrol.tex:238-240`).

## Formalization Notes

- `lax_differentiable_simple_eigenvector` and `lax_differentiableOn_simple_eigenvector` make
  explicit the continuous eigenvalue branch selection (`ContinuousAt a t₀` / `ContinuousOn a s`)
  implicit in Theorem 4 (`content_PRcontrol.tex:238-240`), preventing discontinuous jumps between
  distinct eigenvalue branches near `t₀`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset Filter Topology

public section

section LaxSimpleEigenvalue

private lemma tendsto_finset_sum' {ι α : Type*} {f : ι → α → ℝ} {l : Filter α}
    {c : ι → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum' {ι : Type*} {f : ι → ℝ → ℝ} {t₀ : ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) t₀ :=
  tendsto_finset_sum' s hf

private lemma continuousAt_finset_prod' {ι : Type*} {f : ι → ℝ → ℝ} {t₀ : ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finset_prod' {ι : Type*} {f : ι → ℝ → ℝ} {t₀ : ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t₀) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_coeff_finset_prod {ι : Type*} (s : Finset ι)
    (P : ι → ℝ → Polynomial ℝ) (t₀ : ℝ)
    (hP : ∀ i ∈ s, ∀ m : ℕ, DifferentiableAt ℝ (fun t ↦ (P i t).coeff m) t₀) :
    ∀ m : ℕ, DifferentiableAt ℝ (fun t ↦ (∏ i ∈ s, P i t).coeff m) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact differentiableAt_const _
  | insert a s ha ih =>
    intro m
    have hprod : (fun t ↦ (∏ i ∈ insert a s, P i t).coeff m) =
        fun t ↦ ∑ p ∈ Finset.antidiagonal m, (P a t).coeff p.1 * (∏ i ∈ s, P i t).coeff p.2 := by
      ext t
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hprod]
    refine DifferentiableAt.fun_sum fun p _ ↦ ?_
    exact (hP a (Finset.mem_insert_self a s) p.1).mul
      (ih (fun i hi k ↦ hP i (Finset.mem_insert_of_mem hi) k) p.2)

private lemma differentiableAt_charpoly_coeff {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA : DifferentiableAt ℝ A t₀) (m : ℕ) :
    DifferentiableAt ℝ (fun t ↦ (A t).charpoly.coeff m) t₀ := by
  have hperm : ∀ σ : Equiv.Perm n, ∀ k : ℕ,
      DifferentiableAt ℝ (fun t ↦ (∏ i : n, (A t).charmatrix (σ i) i).coeff k) t₀ := by
    intro σ k
    refine differentiableAt_coeff_finset_prod Finset.univ
      (fun i t ↦ (A t).charmatrix (σ i) i) t₀ (fun i _ r ↦ ?_) k
    have hentry : (fun t ↦ ((A t).charmatrix (σ i) i).coeff r) =
        fun t ↦ (if σ i = i then (Polynomial.X : Polynomial ℝ).coeff r else 0) -
          (if r = 0 then A t (σ i) i else 0) := by
      ext t
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Polynomial.coeff_sub,
        Polynomial.coeff_C]
      split_ifs <;> simp
    rw [hentry]
    refine (differentiableAt_const _).sub ?_
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]
      exact (differentiableAt_pi.mp (differentiableAt_pi.mp hA (σ i))) i
    · simp [hr, differentiableAt_const]
  have hcoeff_zsmul : ∀ (k : ℤ) (p : Polynomial ℝ),
      (k • p).coeff m = (k : ℝ) * p.coeff m := fun k p ↦ by
    rw [← Int.cast_smul_eq_zsmul ℝ, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hdet : (fun t ↦ (A t).charpoly.coeff m) =
      fun t ↦ ∑ σ : Equiv.Perm n,
        (Equiv.Perm.sign σ : ℝ) * (∏ i : n, (A t).charmatrix (σ i) i).coeff m := by
    ext t
    simp only [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, hcoeff_zsmul]
  rw [hdet]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul (hperm σ m)

private lemma adjugate_apply_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (j i₀ : n) :
    M.adjugate j i₀ = ∑ σ : Equiv.Perm n,
      (Equiv.Perm.sign σ : ℝ) * ∏ r : n, (M.updateRow i₀ (Pi.single j 1)) (σ r) r := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ zsmul_eq_mul _ _

private lemma continuousAt_adjugate_apply {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    (j i₀ : n) :
    ContinuousAt (fun t ↦ (M t).adjugate j i₀) t₀ := by
  have hadj : (fun t ↦ (M t).adjugate j i₀) =
      fun t ↦ ∑ σ : Equiv.Perm n,
        (Equiv.Perm.sign σ : ℝ) * ∏ r : n, ((M t).updateRow i₀ (Pi.single j 1)) (σ r) r := by
    ext t; exact adjugate_apply_eq_sum (M t) j i₀
  rw [hadj]
  refine continuousAt_finset_sum' Finset.univ fun σ _ ↦ continuousAt_const.mul ?_
  refine continuousAt_finset_prod' Finset.univ fun r _ ↦ ?_
  by_cases hrow : σ r = i₀
  · simp [Matrix.updateRow_apply, hrow, continuousAt_const]
  · simp [Matrix.updateRow_apply, hrow, hM]

private lemma differentiableAt_adjugate_apply {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hM : ∀ i j, DifferentiableAt ℝ (fun t ↦ M t i j) t₀)
    (j i₀ : n) :
    DifferentiableAt ℝ (fun t ↦ (M t).adjugate j i₀) t₀ := by
  have hadj : (fun t ↦ (M t).adjugate j i₀) =
      fun t ↦ ∑ σ : Equiv.Perm n,
        (Equiv.Perm.sign σ : ℝ) * ∏ r : n, ((M t).updateRow i₀ (Pi.single j 1)) (σ r) r := by
    ext t; exact adjugate_apply_eq_sum (M t) j i₀
  rw [hadj]
  refine DifferentiableAt.fun_sum fun σ _ ↦ (differentiableAt_const _).mul ?_
  refine differentiableAt_finset_prod' Finset.univ fun r _ ↦ ?_
  by_cases hrow : σ r = i₀
  · simp [Matrix.updateRow_apply, hrow, differentiableAt_const]
  · simp [Matrix.updateRow_apply, hrow, hM]

private lemma rootMultiplicity_eq_one_iff_deriv_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0)
    {r : ℝ} (hr : p.IsRoot r) :
    p.rootMultiplicity r = 1 ↔ p.derivative.eval r ≠ 0 := by
  constructor
  · intro hmult hzero
    have h2 : 2 ≤ p.rootMultiplicity r := by
      rw [Polynomial.le_rootMultiplicity_iff hp]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hdvd2 : (Polynomial.X - Polynomial.C r) ∣ p.derivative :=
        Polynomial.dvd_iff_isRoot.mpr hzero
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at hdvd2
      obtain ⟨q₂, hq₂⟩ :=
        (dvd_add_left (dvd_mul_right (Polynomial.X - Polynomial.C r) q.derivative)).mp hdvd2
      exact ⟨q₂, by rw [hq, hq₂]; ring⟩
    omega
  · intro hne
    have hge : 1 ≤ p.rootMultiplicity r :=
      (Polynomial.le_rootMultiplicity_iff hp).mpr (by simpa using Polynomial.dvd_iff_isRoot.mpr hr)
    have hlt : p.rootMultiplicity r < 2 := by
      by_contra! h2
      obtain ⟨q, hq⟩ := (Polynomial.le_rootMultiplicity_iff hp).mp h2
      apply hne
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp
    omega

private lemma eval_charpoly_eq_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℝ) :
    A.charpoly.eval r = (algebraMap ℝ (Matrix n n ℝ) r - A).det := by
  have hcm : (Polynomial.evalRingHom r).mapMatrix A.charmatrix =
      algebraMap ℝ (Matrix n n ℝ) r - A := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom r) A.charmatrix, hcm]

private lemma differentiableAt_simple_root {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ℝ → Matrix n n ℝ} {a : ℝ → ℝ} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) (ha_cont : ContinuousAt a t₀)
    (ha_root : ∀ᶠ t in nhds t₀, (A t).charpoly.IsRoot (a t))
    (ha_simple : (A t₀).charpoly.rootMultiplicity (a t₀) = 1) :
    DifferentiableAt ℝ a t₀ := by
  let N := Fintype.card n
  let c : ℕ → ℝ → ℝ := fun k t ↦ (A t).charpoly.coeff k
  have hc_diff : ∀ k : ℕ, DifferentiableAt ℝ (c k) t₀ := differentiableAt_charpoly_coeff hA
  have hdeg_le : ∀ t : ℝ, (A t).charpoly.natDegree < N + 1 := fun t ↦ by
    rw [Matrix.charpoly_natDegree_eq_dim]
    omega
  have ha_root₀ : (A t₀).charpoly.IsRoot (a t₀) := ha_root.self_of_nhds
  have hderiv_ne : (A t₀).charpoly.derivative.eval (a t₀) ≠ 0 :=
    (rootMultiplicity_eq_one_iff_deriv_ne_zero
      (Matrix.charpoly_monic (A t₀)).ne_zero ha_root₀).mp ha_simple
  let G : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range (N + 1),
      c k t₀ * ∑ i ∈ Finset.range k, a t ^ i * a t₀ ^ (k - 1 - i)
  let H : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range (N + 1), ((c k t - c k t₀) / (t - t₀)) * a t ^ k
  have hG_lim : Tendsto G (nhdsWithin t₀ {t₀}ᶜ)
      (nhds ((A t₀).charpoly.derivative.eval (a t₀))) := by
    have hcontG : ContinuousAt G t₀ := by
      refine continuousAt_finset_sum' _ fun k _ ↦ continuousAt_const.mul ?_
      refine continuousAt_finset_sum' _ fun i _ ↦ ?_
      exact (ha_cont.pow i).mul continuousAt_const
    have hGt₀ : G t₀ = (A t₀).charpoly.derivative.eval (a t₀) := by
      have hdeg_deriv : (A t₀).charpoly.derivative.natDegree < N := by
        have h1 : (A t₀).charpoly.natDegree < N + 1 := hdeg_le t₀
        have h2 := Polynomial.natDegree_derivative_le (A t₀).charpoly
        have hcard : 0 < Fintype.card n := Fintype.card_pos
        dsimp only [N] at h1 ⊢
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg_deriv]
      conv_lhs =>
        dsimp only [G]
        rw [Finset.sum_range_succ']
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_derivative]
      have hsum_i : ∑ i ∈ Finset.range (k + 1), a t₀ ^ i * a t₀ ^ (k - i) =
          (k + 1 : ℝ) * a t₀ ^ k := by
        have hterm : ∀ i ∈ Finset.range (k + 1), a t₀ ^ i * a t₀ ^ (k - i) = a t₀ ^ k := by
          intro i hi
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
      simp only [Nat.add_sub_cancel, hsum_i, c]
      ring
    rw [← hGt₀]
    exact hcontG.continuousWithinAt
  have hH_lim : Tendsto H (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (∑ k ∈ Finset.range (N + 1), deriv (c k) t₀ * a t₀ ^ k)) := by
    refine tendsto_finset_sum' _ fun k _ ↦ ?_
    have hslope : Tendsto (fun t ↦ (c k t - c k t₀) / (t - t₀))
        (nhdsWithin t₀ {t₀}ᶜ) (nhds (deriv (c k) t₀)) := by
      have h1 := hasDerivAt_iff_tendsto.mp (hc_diff k).hasDerivAt
      have hnorm : Tendsto (fun t ↦ ‖(c k t - c k t₀) / (t - t₀) - deriv (c k) t₀‖)
          (nhdsWithin t₀ {t₀}ᶜ) (nhds 0) := by
        refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
        have heq : (c k t - c k t₀) / (t - t₀) - deriv (c k) t₀ =
            (t - t₀)⁻¹ * (c k t - c k t₀ - (t - t₀) * deriv (c k) t₀) := by
          field_simp [hne]
        simp only [smul_eq_mul, Real.norm_eq_abs]
        rw [heq, abs_mul, abs_inv]
      have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      simpa using hsub.add_const (deriv (c k) t₀)
    exact hslope.mul (ha_cont.continuousWithinAt.pow k)
  have hG_ne : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, G t ≠ 0 :=
    hG_lim.eventually_ne hderiv_ne
  have hid : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, (a t - a t₀) / (t - t₀) = -H t / G t := by
    have hroot_nhds : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, (A t).charpoly.IsRoot (a t) :=
      nhdsWithin_le_nhds ha_root
    filter_upwards [hroot_nhds, hG_ne, self_mem_nhdsWithin] with t ht hGt hne
    have ht_sub : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
    have heval_t : (A t).charpoly.eval (a t) = 0 := ht
    have heval_t₀ : (A t₀).charpoly.eval (a t₀) = 0 := ha_root₀
    rw [Polynomial.eval_eq_sum_range' (hdeg_le t)] at heval_t
    rw [Polynomial.eval_eq_sum_range' (hdeg_le t₀)] at heval_t₀
    have hdiff : ∑ k ∈ Finset.range (N + 1),
        (c k t * a t ^ k - c k t₀ * a t₀ ^ k) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (heval_t.trans heval_t₀.symm)
    have halg : G t * (a t - a t₀) + H t * (t - t₀) = 0 := by
      have hterm : ∀ k ∈ Finset.range (N + 1),
          (c k t₀ * ∑ i ∈ Finset.range k, a t ^ i * a t₀ ^ (k - 1 - i)) * (a t - a t₀) +
            (((c k t - c k t₀) / (t - t₀)) * a t ^ k) * (t - t₀) =
          c k t * a t ^ k - c k t₀ * a t₀ ^ k := by
        intro k _
        have hgeom : (∑ i ∈ Finset.range k, a t ^ i * a t₀ ^ (k - 1 - i)) * (a t - a t₀) =
            a t ^ k - a t₀ ^ k :=
          geom_sum₂_mul (a t) (a t₀) k
        calc (c k t₀ * ∑ i ∈ Finset.range k, a t ^ i * a t₀ ^ (k - 1 - i)) * (a t - a t₀) +
              (((c k t - c k t₀) / (t - t₀)) * a t ^ k) * (t - t₀)
            = c k t₀ * ((∑ i ∈ Finset.range k, a t ^ i * a t₀ ^ (k - 1 - i)) * (a t - a t₀)) +
                ((c k t - c k t₀) / (t - t₀) * (t - t₀)) * a t ^ k := by ring
          _ = c k t₀ * (a t ^ k - a t₀ ^ k) + (c k t - c k t₀) * a t ^ k := by
                rw [hgeom, div_mul_cancel₀ _ ht_sub]
          _ = c k t * a t ^ k - c k t₀ * a t₀ ^ k := by ring
      calc G t * (a t - a t₀) + H t * (t - t₀)
          = ∑ k ∈ Finset.range (N + 1),
              ((c k t₀ * ∑ i ∈ Finset.range k, a t ^ i * a t₀ ^ (k - 1 - i)) * (a t - a t₀) +
                (((c k t - c k t₀) / (t - t₀)) * a t ^ k) * (t - t₀)) := by
              simp only [G, H, Finset.sum_mul, Finset.sum_add_distrib]
        _ = ∑ k ∈ Finset.range (N + 1), (c k t * a t ^ k - c k t₀ * a t₀ ^ k) :=
              Finset.sum_congr rfl hterm
        _ = 0 := hdiff
    rw [div_eq_iff ht_sub, div_mul_eq_mul_div, eq_div_iff hGt]
    linarith
  let L : ℝ := -(∑ k ∈ Finset.range (N + 1), deriv (c k) t₀ * a t₀ ^ k) /
    (A t₀).charpoly.derivative.eval (a t₀)
  have hlim_quot : Tendsto (fun t ↦ (a t - a t₀) / (t - t₀)) (nhdsWithin t₀ {t₀}ᶜ) (nhds L) :=
    ((hH_lim.neg).div hG_lim hderiv_ne).congr' (hid.mono fun _ h ↦ h.symm)
  have hnorm_nhds : Tendsto (fun t ↦ ‖t - t₀‖⁻¹ * ‖a t - a t₀ - (t - t₀) * L‖)
      (nhds t₀) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnorm_within : Tendsto (fun t ↦ ‖(a t - a t₀) / (t - t₀) - L‖)
        (nhdsWithin t₀ {t₀}ᶜ) (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hlim_quot.sub_const L)
    have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, ‖(a t - a t₀) / (t - t₀) - L‖ < ε := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hnorm_within) ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hteq : t = t₀
    · subst hteq; simp [hε]
    · have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hteq
      have heq : ‖t - t₀‖⁻¹ * ‖a t - a t₀ - (t - t₀) * L‖ = ‖(a t - a t₀) / (t - t₀) - L‖ := by
        have h1 : (a t - a t₀) / (t - t₀) - L =
            (t - t₀)⁻¹ * (a t - a t₀ - (t - t₀) * L) := by
          field_simp [hne]
        rw [h1, norm_mul, norm_inv]
      rw [heq]
      exact ht hteq
  exact (hasDerivAt_iff_tendsto.mpr (by simpa using hnorm_nhds)).differentiableAt

private lemma mulVec_adjugate_eq_of_isRoot {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℝ) (hr : A.charpoly.IsRoot r) (i₀ : n) :
    A *ᵥ (fun j ↦ (algebraMap ℝ (Matrix n n ℝ) r - A).adjugate j i₀) =
      r • (fun j ↦ (algebraMap ℝ (Matrix n n ℝ) r - A).adjugate j i₀) := by
  let M : Matrix n n ℝ := algebraMap ℝ (Matrix n n ℝ) r - A
  have hdet : M.det = 0 := (eval_charpoly_eq_det A r).symm.trans hr
  have hmul : M * M.adjugate = 0 := by
    rw [Matrix.mul_adjugate, hdet, zero_smul]
  ext k
  have hk := congrFun (congrFun hmul k) i₀
  change ∑ x : n, ((if k = x then r else 0) - A k x) * M.adjugate x i₀ = 0 at hk
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hk
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Lax's simple-eigenvalue differentiability theorem: if `A(t)` is
differentiable at `t₀` and `a(t)` is a continuous simple eigenvalue of `A(t)` near `t₀`, then
`a(t)` is differentiable at `t₀` and there exists a nonzero eigenvector `h(t)` of `A(t)`
for `a(t)` near `t₀` that is differentiable at `t₀`. -/
theorem lax_differentiable_simple_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : ℝ → Matrix n n ℝ} {a : ℝ → ℝ} {t₀ : ℝ}
    (hA : DifferentiableAt ℝ A t₀) (ha_cont : ContinuousAt a t₀)
    (ha_root : ∀ᶠ t in nhds t₀, (A t).charpoly.IsRoot (a t))
    (ha_simple : (A t₀).charpoly.rootMultiplicity (a t₀) = 1) :
    DifferentiableAt ℝ a t₀ ∧
      ∃ h : ℝ → (n → ℝ), DifferentiableAt ℝ h t₀ ∧ h t₀ ≠ 0 ∧
        ∀ᶠ t in nhds t₀, A t *ᵥ h t = a t • h t := by
  have ha_diff : DifferentiableAt ℝ a t₀ :=
    differentiableAt_simple_root hA ha_cont ha_root ha_simple
  let M : ℝ → Matrix n n ℝ := fun t ↦ algebraMap ℝ (Matrix n n ℝ) (a t) - A t
  have hM_diff : ∀ i j, DifferentiableAt ℝ (fun t ↦ M t i j) t₀ := by
    intro i j
    have ha_ij : DifferentiableAt ℝ (fun t ↦ algebraMap ℝ (Matrix n n ℝ) (a t) i j) t₀ := by
      by_cases hij : i = j
      · subst hij
        simpa [Algebra.algebraMap_eq_smul_one] using ha_diff
      · simp [Algebra.algebraMap_eq_smul_one, hij, differentiableAt_const]
    have hA_ij : DifferentiableAt ℝ (fun t ↦ A t i j) t₀ :=
      (differentiableAt_pi.mp (differentiableAt_pi.mp hA i)) j
    exact ha_ij.sub hA_ij
  have ha_root₀ : (A t₀).charpoly.IsRoot (a t₀) := ha_root.self_of_nhds
  have hderiv_ne : (A t₀).charpoly.derivative.eval (a t₀) ≠ 0 :=
    (rootMultiplicity_eq_one_iff_deriv_ne_zero
      (Matrix.charpoly_monic (A t₀)).ne_zero ha_root₀).mp ha_simple
  have htrace_ne : ∑ i : n, (M t₀).adjugate i i ≠ 0 := by
    have htr : (A t₀).charpoly.derivative.eval (a t₀) = ∑ i : n, (M t₀).adjugate i i :=
      Matrix.eval_derivative_charpoly (A t₀) (a t₀)
    exact htr ▸ hderiv_ne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero htrace_ne
  let h : ℝ → (n → ℝ) := fun t j ↦ (M t).adjugate j i₀
  refine ⟨ha_diff, h, differentiableAt_pi.mpr fun j ↦ differentiableAt_adjugate_apply hM_diff j i₀,
    fun hzero ↦ hi₀ (congrFun hzero i₀), ?_⟩
  filter_upwards [ha_root] with t ht
  exact mulVec_adjugate_eq_of_isRoot (A t) (a t) ht i₀

/-- Open-neighborhood version of Lax's simple-eigenvalue theorem: if `A` is
differentiable on an open set `s`, `a` is a continuous family of eigenvalues on `s`, and `a(t₀)` is
a simple eigenvalue of `A(t₀)` at `t₀ ∈ s`, then on an open neighborhood `u ⊆ s` of `t₀`, `a` is
differentiable on `u` and there is a nowhere-zero eigenvector family `h` differentiable on `u`. -/
theorem lax_differentiableOn_simple_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : ℝ → Matrix n n ℝ} {a : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (ht₀ : t₀ ∈ s) (hA : DifferentiableOn ℝ A s)
    (ha_cont : ContinuousOn a s) (ha_root : ∀ t ∈ s, (A t).charpoly.IsRoot (a t))
    (ha_simple : (A t₀).charpoly.rootMultiplicity (a t₀) = 1) :
    ∃ u ⊆ s, IsOpen u ∧ t₀ ∈ u ∧
      DifferentiableOn ℝ a u ∧
      ∃ h : ℝ → (n → ℝ), DifferentiableOn ℝ h u ∧ (∀ t ∈ u, h t ≠ 0) ∧
        ∀ t ∈ u, A t *ᵥ h t = a t • h t := by
  let M : ℝ → Matrix n n ℝ := fun t ↦ algebraMap ℝ (Matrix n n ℝ) (a t) - A t
  have ha_cont₀ : ContinuousAt a t₀ := ha_cont.continuousAt (hs.mem_nhds ht₀)
  have hA_cont₀ : ContinuousAt A t₀ :=
    (hA.continuousOn.continuousAt (hs.mem_nhds ht₀))
  have hM_cont₀ : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀ := by
    intro i j
    have ha_ij : ContinuousAt (fun t ↦ algebraMap ℝ (Matrix n n ℝ) (a t) i j) t₀ := by
      by_cases hij : i = j
      · subst hij
        simpa [Algebra.algebraMap_eq_smul_one] using ha_cont₀
      · simp [Algebra.algebraMap_eq_smul_one, hij, continuousAt_const]
    have hA_ij : ContinuousAt (fun t ↦ A t i j) t₀ :=
      (continuousAt_pi.mp (continuousAt_pi.mp hA_cont₀ i)) j
    exact ha_ij.sub hA_ij
  have ha_root₀ : (A t₀).charpoly.IsRoot (a t₀) := ha_root t₀ ht₀
  have hderiv_ne : (A t₀).charpoly.derivative.eval (a t₀) ≠ 0 :=
    (rootMultiplicity_eq_one_iff_deriv_ne_zero
      (Matrix.charpoly_monic (A t₀)).ne_zero ha_root₀).mp ha_simple
  have htrace_ne : ∑ i : n, (M t₀).adjugate i i ≠ 0 := by
    have htr : (A t₀).charpoly.derivative.eval (a t₀) = ∑ i : n, (M t₀).adjugate i i :=
      Matrix.eval_derivative_charpoly (A t₀) (a t₀)
    exact htr ▸ hderiv_ne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero htrace_ne
  have htrace_cont : ContinuousAt (fun t ↦ ∑ i : n, (M t).adjugate i i) t₀ :=
    continuousAt_finset_sum' Finset.univ fun i _ ↦ continuousAt_adjugate_apply hM_cont₀ i i
  have hdiag_cont : ContinuousAt (fun t ↦ (M t).adjugate i₀ i₀) t₀ :=
    continuousAt_adjugate_apply hM_cont₀ i₀ i₀
  have hs_ev : ∀ᶠ t in nhds t₀, t ∈ s := hs.mem_nhds ht₀
  have hev : ∀ᶠ t in nhds t₀,
      t ∈ s ∧ (∑ i : n, (M t).adjugate i i ≠ 0) ∧ (M t).adjugate i₀ i₀ ≠ 0 :=
    hs_ev.and ((htrace_cont.eventually_ne htrace_ne).and (hdiag_cont.eventually_ne hi₀))
  obtain ⟨u, hu_sub, hu_open, ht₀u⟩ := mem_nhds_iff.mp hev
  have hu_s : u ⊆ s := fun _ ht ↦ (hu_sub ht).1
  have ha_diff_at : ∀ t ∈ u, DifferentiableAt ℝ a t := fun t ht ↦ by
    have hts : t ∈ s := hu_s ht
    have hA_t : DifferentiableAt ℝ A t := hA.differentiableAt (hs.mem_nhds hts)
    have ha_cont_t : ContinuousAt a t := ha_cont.continuousAt (hs.mem_nhds hts)
    have ha_root_t : ∀ᶠ y in nhds t, (A y).charpoly.IsRoot (a y) := by
      filter_upwards [hs.mem_nhds hts] with y hy
      exact ha_root y hy
    have hderiv_t : (A t).charpoly.derivative.eval (a t) ≠ 0 := by
      rw [Matrix.eval_derivative_charpoly (A t) (a t)]
      exact (hu_sub ht).2.1
    have ha_simple_t : (A t).charpoly.rootMultiplicity (a t) = 1 :=
      (rootMultiplicity_eq_one_iff_deriv_ne_zero
        (Matrix.charpoly_monic (A t)).ne_zero (ha_root t hts)).mpr hderiv_t
    exact differentiableAt_simple_root hA_t ha_cont_t ha_root_t ha_simple_t
  let h : ℝ → (n → ℝ) := fun t j ↦ (M t).adjugate j i₀
  have hh_diff_at : ∀ t ∈ u, DifferentiableAt ℝ h t := fun t ht ↦ by
    have hA_t : DifferentiableAt ℝ A t := hA.differentiableAt (hs.mem_nhds (hu_s ht))
    refine differentiableAt_pi.mpr fun j ↦ differentiableAt_adjugate_apply (fun r c ↦ ?_) j i₀
    have ha_rc : DifferentiableAt ℝ (fun y ↦ algebraMap ℝ (Matrix n n ℝ) (a y) r c) t := by
      by_cases hrc : r = c
      · subst hrc
        simpa [Algebra.algebraMap_eq_smul_one] using ha_diff_at t ht
      · simp [Algebra.algebraMap_eq_smul_one, hrc, differentiableAt_const]
    exact ha_rc.sub ((differentiableAt_pi.mp (differentiableAt_pi.mp hA_t r)) c)
  refine ⟨u, hu_s, hu_open, ht₀u, fun t ht ↦ (ha_diff_at t ht).differentiableWithinAt,
    h, fun t ht ↦ (hh_diff_at t ht).differentiableWithinAt, fun t ht hzero ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hu_sub ht).2.2 (congrFun hzero i₀)
  · exact mulVec_adjugate_eq_of_isRoot (A t) (a t) (ha_root t (hu_s ht)) i₀

end LaxSimpleEigenvalue

end

end Papers.arxiv_2503_19927
