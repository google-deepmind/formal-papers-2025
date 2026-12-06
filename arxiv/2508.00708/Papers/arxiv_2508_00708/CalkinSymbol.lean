/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Papers.arxiv_2508_00708.CalkinCommutators

import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Gelfand Spectrum of $\mathcal{B}_{\mathcal{Q}}$ and Calkin Symbol Isomorphism

This module constructs the isometric $C^*$-algebra isomorphism
$\mathcal{B}_{\mathcal{Q}} \simeq C(\partial\mathbb{B}_d, \mathbb{C})$ from Theorem 2.3
(Eq. (4)) of Arya Gayathri Memana, *Szegő-Type Limit Theorem in the Drury-Arveson Space*
(`arXiv:2508.00708`), following W. Arveson (`\cite{MR1668582}`).

## Main declarations

* `Papers.arxiv_2508_00708.calkinToeplitzStarAlgEquiv`: isometric $C^*$-algebra isomorphism
  $\mathcal{B}_{\mathcal{Q}} \simeq C(\partial\mathbb{B}_d, \mathbb{C})$ sending $q(S_i) \mapsto
  z_i$.
* `Papers.arxiv_2508_00708.calkin_daShift_mem_calkinToeplitzSubalgebra`: membership of $q(S_i)$ in
  $\mathcal{B}_{\mathcal{Q}}$.
* `Papers.arxiv_2508_00708.calkinToeplitzStarAlgEquiv_calkinShift`: evaluation of the Gelfand
  isomorphism on each shift generator $q(S_i)$.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 2, Theorem 2.3 (Eq. (4), citing Arveson `\cite{MR1668582}`):
    `calkinToeplitzStarAlgEquiv`, `calkinToeplitzStarAlgEquiv_calkinShift`.
-/

public section

open Filter Finset Metric Set Submodule Topology
open scoped BigOperators CStarAlgebra ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2508_00708

instance instIsClosedCalkinToeplitzSubalgebra (d : ℕ) :
    IsClosed (calkinToeplitzSubalgebra d :
      Set (ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d))) := by
  rw [calkinToeplitzSubalgebra_def]
  exact (calkinShiftStarSubalgebra d).isClosed_topologicalClosure

@[nolint defsWithUnderscore]
noncomputable instance instCStarAlgebraCalkinToeplitzSubalgebra (d : ℕ) :
    CStarAlgebra (calkinToeplitzSubalgebra d) :=
  StarSubalgebra.cstarAlgebra (calkinToeplitzSubalgebra d)

/-- Surjectivity of the Calkin quotient homomorphism $q : \mathcal{B}(H_d^2) \to
\mathcal{Q}(H_d^2)$. -/
theorem exists_calkinStarAlgHom_eq {d : ℕ}
    (y : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) :
    ∃ A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d,
      ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) A = y := by
  obtain ⟨A, hA⟩ := ContinuousLinearMap.calkinMk_surjective y
  refine ⟨A, ?_⟩
  rw [ContinuousLinearMap.calkinStarAlgHom_apply]
  exact hA

/-- Continuity of the Calkin quotient homomorphism $q : \mathcal{B}(H_d^2) \to
\mathcal{Q}(H_d^2)$. -/
theorem continuous_calkinStarAlgHom (d : ℕ) :
    Continuous (ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)) := by
  refine AddMonoidHomClass.continuous_of_bound
    (ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)) 1 fun T => ?_
  rw [one_mul, ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.norm_calkinMk,
    ContinuousLinearMap.essentialNorm_eq_sInf_norm_add]
  exact csInf_le ⟨0, by rintro _ ⟨K, _, rfl⟩; exact norm_nonneg _⟩
    ⟨0, isCompactOperator_zero, by simp⟩

/-- Each generator $q(S_i)$ lies in `calkinToeplitzSubalgebra d`. -/
private noncomputable def calkinShiftElem (d : ℕ) (i : Fin d) : calkinToeplitzSubalgebra d :=
  ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShift i),
    by
      rw [mem_calkinToeplitzSubalgebra_iff, calkinShiftStarSubalgebra_def]
      exact subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)⟩

/-- Every $q(S^\alpha)$ lies in `calkinShiftStarSubalgebra d`. -/
theorem calkin_daShiftMulti_mem_calkinShiftStarSubalgebra {d : ℕ} (α : MultiIndex d) :
    ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShiftMulti α) ∈
      calkinShiftStarSubalgebra d := by
  have hpow_i :
      ∀ (i : Fin d) (n : ℕ),
        ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)
            (daShiftMulti (n • basisIndex i)) ∈
          calkinShiftStarSubalgebra d := by
    intro i n
    induction n with
    | zero => simp [daShiftMulti_zero, one_mem]
    | succ n ihn =>
      rw [succ_nsmul, daShiftMulti_add, map_mul, daShiftMulti_basisIndex]
      refine mul_mem ihn ?_
      rw [calkinShiftStarSubalgebra_def]
      exact StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩
  have hgen :
      ∀ m : Fin d →₀ ℕ,
        ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)
            (daShiftMulti (Finsupp.equivFunOnFinite m)) ∈
          calkinShiftStarSubalgebra d := by
    intro m
    induction m using Finsupp.induction with
    | zero =>
      have hz : (Finsupp.equivFunOnFinite (0 : Fin d →₀ ℕ) : MultiIndex d) = 0 := rfl
      rw [hz]
      simp [daShiftMulti_zero, one_mem]
    | single_add i n m _ _ ih =>
      have hsplit :
          (Finsupp.equivFunOnFinite (Finsupp.single i n + m) : MultiIndex d) =
            n • basisIndex i + Finsupp.equivFunOnFinite m := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [Finsupp.equivFunOnFinite_apply, basisIndex_self]
        · have hsing : (Finsupp.single i n : Fin d →₀ ℕ) j = 0 :=
            Finsupp.single_apply.trans (ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hj))
          simp [Finsupp.equivFunOnFinite_apply, basisIndex_of_ne hj, hsing]
      rw [hsplit, daShiftMulti_add, map_mul]
      exact mul_mem (hpow_i i n) ih
  simpa using hgen (Finsupp.equivFunOnFinite.symm α)

/-- Continuous joint-symbol map $\Phi : \Delta(\mathcal{B}_{\mathcal{Q}}) \to \partial\mathbb{B}_d$,
$\omega \mapsto (\omega(q(S_1)), \dots, \omega(q(S_d)))$. -/
private noncomputable def calkinCharacterToSphere (d : ℕ)
    (ω : WeakDual.characterSpace ℂ (calkinToeplitzSubalgebra d)) : ComplexBallBoundary d :=
  ⟨(WithLp.equiv 2 (Fin d → ℂ)).symm fun i => ω (calkinShiftElem d i), by
    rw [mem_sphere_zero_iff_norm]
    have hsq :
        ‖(WithLp.equiv 2 (Fin d → ℂ)).symm fun i => ω (calkinShiftElem d i)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm :
          ∀ i : Fin d,
            ‖((WithLp.equiv 2 (Fin d → ℂ)).symm fun j => ω (calkinShiftElem d j)) i‖ ^ 2 =
              Complex.re (ω (calkinShiftElem d i * star (calkinShiftElem d i))) := by
        intro i
        rw [map_mul, map_star, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
        rfl
      simp_rw [hterm, ← Complex.re_sum, ← map_sum]
      have hsum1 : ∑ i : Fin d, calkinShiftElem d i * star (calkinShiftElem d i) = 1 := by
        ext
        push_cast
        exact sum_calkin_daShift_mul_star_eq_one d
      rw [hsum1, map_one, Complex.one_re]
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin d → ℂ)).symm fun i => ω (calkinShiftElem d i))]⟩

private theorem continuous_calkinCharacterToSphere (d : ℕ) :
    Continuous (calkinCharacterToSphere d) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  exact map_continuous
    (WeakDual.gelfandTransform ℂ (calkinToeplitzSubalgebra d) (calkinShiftElem d i))

private theorem denseRange_calkinShiftStarSubalgebra (d : ℕ) :
    DenseRange (fun a : calkinShiftStarSubalgebra d =>
      (⟨a.1, (mem_calkinToeplitzSubalgebra_iff a.1).mpr (subset_closure a.2)⟩ :
        calkinToeplitzSubalgebra d)) := by
  rw [denseRange_iff_closure_range]
  ext y
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy_clos := (mem_calkinToeplitzSubalgebra_iff y.1).mp y.2
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp hy_clos ε hε
  exact ⟨⟨a, (mem_calkinToeplitzSubalgebra_iff a).mpr (subset_closure ha)⟩,
    ⟨⟨a, ha⟩, rfl⟩, hdist⟩

private theorem injective_calkinCharacterToSphere (d : ℕ) :
    Function.Injective (calkinCharacterToSphere d) := by
  intro ω₁ ω₂ h
  let f₁ : calkinToeplitzSubalgebra d →L[ℂ] ℂ := ω₁.1
  let f₂ : calkinToeplitzSubalgebra d →L[ℂ] ℂ := ω₂.1
  have hone1 : f₁ 1 = 1 := map_one ω₁
  have hone2 : f₂ 1 = 1 := map_one ω₂
  ext x
  change f₁ x = f₂ x
  have hgen :
      ∀ a ∈ calkinShiftStarSubalgebra d,
        ∀ ha : a ∈ calkinToeplitzSubalgebra d, f₁ ⟨a, ha⟩ = f₂ ⟨a, ha⟩ := by
    intro a ha
    rw [calkinShiftStarSubalgebra_def] at ha
    induction ha using StarAlgebra.adjoin_induction with
    | mem y hy =>
      intro _
      rcases hy with ⟨i, rfl⟩
      exact congr_arg (fun z : ComplexBallBoundary d => (z : EuclideanSpace ℂ (Fin d)) i) h
    | algebraMap c =>
      intro ha_c
      have hc : (⟨algebraMap ℂ _ c, ha_c⟩ : calkinToeplitzSubalgebra d) = c • 1 :=
        Subtype.ext (Algebra.algebraMap_eq_smul_one c)
      rw [hc]
      exact (map_smul ω₁ c 1).trans ((congr_arg (c • ·) (hone1.trans hone2.symm)).trans
        (map_smul ω₂ c 1).symm)
    | add u v hu hv ihu ihv =>
      intro ha_uv
      rw [← calkinShiftStarSubalgebra_def] at hu hv
      have hu_t : u ∈ calkinToeplitzSubalgebra d :=
        (mem_calkinToeplitzSubalgebra_iff u).mpr (subset_closure hu)
      have hv_t : v ∈ calkinToeplitzSubalgebra d :=
        (mem_calkinToeplitzSubalgebra_iff v).mpr (subset_closure hv)
      have hadd : (⟨u + v, ha_uv⟩ : calkinToeplitzSubalgebra d) = ⟨u, hu_t⟩ + ⟨v, hv_t⟩ :=
        Subtype.ext rfl
      rw [hadd, f₁.map_add, f₂.map_add, ihu hu_t, ihv hv_t]
    | mul u v hu hv ihu ihv =>
      intro ha_uv
      rw [← calkinShiftStarSubalgebra_def] at hu hv
      have hu_t : u ∈ calkinToeplitzSubalgebra d :=
        (mem_calkinToeplitzSubalgebra_iff u).mpr (subset_closure hu)
      have hv_t : v ∈ calkinToeplitzSubalgebra d :=
        (mem_calkinToeplitzSubalgebra_iff v).mpr (subset_closure hv)
      have hmul : (⟨u * v, ha_uv⟩ : calkinToeplitzSubalgebra d) = ⟨u, hu_t⟩ * ⟨v, hv_t⟩ :=
        Subtype.ext rfl
      rw [hmul]
      exact (map_mul ω₁ ⟨u, hu_t⟩ ⟨v, hv_t⟩).trans
        ((congr_arg₂ (· * ·) (ihu hu_t) (ihv hv_t)).trans
          (map_mul ω₂ ⟨u, hu_t⟩ ⟨v, hv_t⟩).symm)
    | star u hu ihu =>
      intro ha_u
      rw [← calkinShiftStarSubalgebra_def] at hu
      have hu_t : u ∈ calkinToeplitzSubalgebra d :=
        (mem_calkinToeplitzSubalgebra_iff u).mpr (subset_closure hu)
      have hstar : (⟨star u, ha_u⟩ : calkinToeplitzSubalgebra d) = star ⟨u, hu_t⟩ :=
        Subtype.ext rfl
      rw [hstar]
      exact (map_star ω₁ ⟨u, hu_t⟩).trans
        ((congr_arg star (ihu hu_t)).trans (map_star ω₂ ⟨u, hu_t⟩).symm)
  have heq_fun : (fun x : calkinToeplitzSubalgebra d => f₁ x) = (fun x => f₂ x) :=
    (denseRange_calkinShiftStarSubalgebra d).equalizer f₁.continuous f₂.continuous
      (funext fun a => hgen a.1 a.2 _)
  exact congr_fun heq_fun x

/-- Normal-ordered Calkin monomial $q(S^\alpha) q(S^\beta)^*$ in `calkinToeplitzSubalgebra d`. -/
@[nolint defsWithUnderscore]
noncomputable def calkinNormalMonomial (d : ℕ) (α β : MultiIndex d) :
    calkinToeplitzSubalgebra d :=
  ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)
      (daShiftMulti α * star (daShiftMulti β)),
    by
      rw [mem_calkinToeplitzSubalgebra_iff, map_mul, map_star]
      exact subset_closure (mul_mem (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra α)
        (star_mem (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra β)))⟩

theorem calkinNormalMonomial_val (d : ℕ) (α β : MultiIndex d) :
    (calkinNormalMonomial d α β :
        ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) =
      ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d)
        (daShiftMulti α * star (daShiftMulti β)) := by
  unfold calkinNormalMonomial; rfl

private theorem calkinNormalMonomial_zero_zero (d : ℕ) :
    calkinNormalMonomial d 0 0 = 1 := by
  ext
  simp [calkinNormalMonomial, daShiftMulti_zero]

private theorem calkinNormalMonomial_basisIndex_zero (d : ℕ) (i : Fin d) :
    calkinNormalMonomial d (basisIndex i) 0 = calkinShiftElem d i := by
  ext
  simp [calkinNormalMonomial, calkinShiftElem, daShiftMulti_basisIndex, daShiftMulti_zero]

private theorem star_calkinNormalMonomial (d : ℕ) (α β : MultiIndex d) :
    star (calkinNormalMonomial d α β) = calkinNormalMonomial d β α := by
  ext
  simp [calkinNormalMonomial, star_mul]

private theorem calkinNormalMonomial_mul (d : ℕ) (α₁ β₁ α₂ β₂ : MultiIndex d) :
    calkinNormalMonomial d α₁ β₁ * calkinNormalMonomial d α₂ β₂ =
      calkinNormalMonomial d (α₁ + α₂) (β₁ + β₂) := by
  let sA (α : MultiIndex d) : calkinToeplitzSubalgebra d :=
    ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShiftMulti α),
      (mem_calkinToeplitzSubalgebra_iff _).mpr
        (subset_closure (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra α))⟩
  have hnorm : ∀ α β : MultiIndex d, calkinNormalMonomial d α β = sA α * star (sA β) := by
    intro α β; ext; simp [calkinNormalMonomial, sA, map_mul, map_star]
  have hsA_add : ∀ α β : MultiIndex d, sA (α + β) = sA α * sA β := by
    intro α β; ext; simp [sA, daShiftMulti_add, map_mul]
  rw [hnorm, hnorm, hnorm, hsA_add, hsA_add, star_mul]
  have hc1 := calkinToeplitzSubalgebra_mul_comm d (star (sA β₁)) (sA α₂)
  have hc2 := calkinToeplitzSubalgebra_mul_comm d (star (sA β₁)) (star (sA β₂))
  calc
    sA α₁ * star (sA β₁) * (sA α₂ * star (sA β₂))
      = sA α₁ * (star (sA β₁) * sA α₂) * star (sA β₂) := by simp only [mul_assoc]
    _ = sA α₁ * (sA α₂ * star (sA β₁)) * star (sA β₂) := by rw [hc1]
    _ = sA α₁ * sA α₂ * (star (sA β₁) * star (sA β₂)) := by simp only [mul_assoc]
    _ = sA α₁ * sA α₂ * (star (sA β₂) * star (sA β₁)) := by rw [hc2]

/-- Every element of `calkinShiftStarSubalgebra d` is a finite linear combination of
normal-ordered Calkin monomials $q(S^\alpha) q(S^\beta)^*$. -/
theorem calkinShiftStarSubalgebra_le_span_normalMonomials (d : ℕ) :
    ∀ x : calkinToeplitzSubalgebra d,
      (x : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
        calkinShiftStarSubalgebra d →
      x ∈ Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
        calkinNormalMonomial d p.1 p.2) := by
  let M : Submodule ℂ (calkinToeplitzSubalgebra d) :=
    Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
      calkinNormalMonomial d p.1 p.2)
  let S : StarSubalgebra ℂ (calkinToeplitzSubalgebra d) :=
    { carrier := M
      one_mem' := by
        rw [← calkinNormalMonomial_zero_zero]
        exact Submodule.subset_span ⟨(0, 0), rfl⟩
      mul_mem' := by
        intro x y hx hy
        induction hx using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨⟨α₁, β₁⟩, rfl⟩
          induction hy using Submodule.span_induction with
          | mem v hv =>
            rcases hv with ⟨⟨α₂, β₂⟩, rfl⟩
            rw [calkinNormalMonomial_mul]
            exact Submodule.subset_span ⟨(α₁ + α₂, β₁ + β₂), rfl⟩
          | zero => simp
          | add v₁ v₂ _ _ ih1 ih2 => rw [mul_add]; exact M.add_mem ih1 ih2
          | smul c v _ ih => rw [mul_smul_comm]; exact M.smul_mem c ih
        | zero => simp
        | add u₁ u₂ _ _ ih1 ih2 => rw [add_mul]; exact M.add_mem ih1 ih2
        | smul c u _ ih => rw [smul_mul_assoc]; exact M.smul_mem c ih
      add_mem' := fun hx hy => M.add_mem hx hy
      zero_mem' := M.zero_mem
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, ← calkinNormalMonomial_zero_zero]
        exact M.smul_mem c (Submodule.subset_span ⟨(0, 0), rfl⟩)
      star_mem' := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨⟨α, β⟩, rfl⟩
          rw [star_calkinNormalMonomial]
          exact Submodule.subset_span ⟨(β, α), rfl⟩
        | zero => simp
        | add u₁ u₂ _ _ ih1 ih2 => rw [star_add]; exact M.add_mem ih1 ih2
        | smul c u _ ih => rw [star_smul]; exact M.smul_mem (star c) ih }
  have hle : calkinShiftStarSubalgebra d ≤ S.map (calkinToeplitzSubalgebra d).subtype := by
    rw [calkinShiftStarSubalgebra_def, StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨calkinShiftElem d i, ?_, rfl⟩
    change calkinShiftElem d i ∈ M
    rw [← calkinNormalMonomial_basisIndex_zero]
    exact Submodule.subset_span ⟨(basisIndex i, 0), rfl⟩
  intro x hx
  rcases hle hx with ⟨y, hy, hyx⟩
  have hxy : x = y := Subtype.ext hyx.symm
  rw [hxy]
  exact hy

private theorem exists_radial_limit_calkinShiftStarSubalgebra (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x : calkinToeplitzSubalgebra d)
    (hx : (x : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
      calkinShiftStarSubalgebra d) :
    ∃ c : ℂ, ∀ A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d,
      ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) A = x.1 →
      Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) (A (radialStateVec z r)))
        (𝓝[<] 1) (𝓝 c) := by
  have hx_span := calkinShiftStarSubalgebra_le_span_normalMonomials d x hx
  clear hx
  induction hx_span using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨⟨α, β⟩, rfl⟩
    refine ⟨sphereMonomial α z * sphereConjMonomial β z, fun A hA => ?_⟩
    have hK : A - daShiftMulti α * star (daShiftMulti β) ∈
        ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
      rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
        ← ContinuousLinearMap.calkinMk_eq_iff, ← ContinuousLinearMap.calkinStarAlgHom_apply,
        ← ContinuousLinearMap.calkinStarAlgHom_apply]
      exact hA
    have hK_lim :
        Tendsto
          (fun r : ℝ =>
            inner ℂ (radialStateVec z r)
              ((A - daShiftMulti α * star (daShiftMulti β)) (radialStateVec z r)))
          (𝓝[<] 1) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (tendsto_norm_compact_apply_radialStateVec z hK)
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      rw [norm_norm]
      calc
        ‖inner ℂ (radialStateVec z r)
            ((A - daShiftMulti α * star (daShiftMulti β)) (radialStateVec z r))‖
          ≤ ‖radialStateVec z r‖ *
              ‖(A - daShiftMulti α * star (daShiftMulti β)) (radialStateVec z r)‖ :=
            norm_inner_le_norm _ _
        _ = ‖(A - daShiftMulti α * star (daShiftMulti β)) (radialStateVec z r)‖ := by
            rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
    have hrew :
        (fun r : ℝ => inner ℂ (radialStateVec z r) (A (radialStateVec z r))) =
          fun r : ℝ =>
            inner ℂ (radialStateVec z r)
              ((A - daShiftMulti α * star (daShiftMulti β)) (radialStateVec z r)) +
            inner ℂ (radialStateVec z r)
              ((daShiftMulti α * star (daShiftMulti β)) (radialStateVec z r)) := by
      ext r
      rw [sub_apply, inner_sub_right, sub_add_cancel]
    rw [hrew, ← zero_add (sphereMonomial α z * sphereConjMonomial β z)]
    exact hK_lim.add (tendsto_inner_daShiftMulti_mul_star_radialStateVec z α β)
  | zero =>
    refine ⟨0, fun A hA => ?_⟩
    have hK : A ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
      rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
        ← ContinuousLinearMap.calkinMk_eq_zero_iff,
        ← ContinuousLinearMap.calkinStarAlgHom_apply]
      exact hA
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (tendsto_norm_compact_apply_radialStateVec z hK)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [norm_norm]
    calc
      ‖inner ℂ (radialStateVec z r) (A (radialStateVec z r))‖
        ≤ ‖radialStateVec z r‖ * ‖A (radialStateVec z r)‖ := norm_inner_le_norm _ _
      _ = ‖A (radialStateVec z r)‖ := by
          rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
  | add u v _ _ ihu ihv =>
    rcases ihu with ⟨cu, hcu⟩
    rcases ihv with ⟨cv, hcv⟩
    refine ⟨cu + cv, fun A hA => ?_⟩
    obtain ⟨Au, hAu⟩ := exists_calkinStarAlgHom_eq u.1
    obtain ⟨Av, hAv⟩ := exists_calkinStarAlgHom_eq v.1
    have hK : A - (Au + Av) ∈
        ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
      rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
        ← ContinuousLinearMap.calkinMk_eq_iff, ← ContinuousLinearMap.calkinStarAlgHom_apply,
        ← ContinuousLinearMap.calkinStarAlgHom_apply, map_add, hAu, hAv]
      exact hA
    have hK_lim :
        Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) ((A - (Au + Av)) (radialStateVec z r)))
          (𝓝[<] 1) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (tendsto_norm_compact_apply_radialStateVec z hK)
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      rw [norm_norm]
      calc
        ‖inner ℂ (radialStateVec z r) ((A - (Au + Av)) (radialStateVec z r))‖
          ≤ ‖radialStateVec z r‖ * ‖(A - (Au + Av)) (radialStateVec z r)‖ :=
            norm_inner_le_norm _ _
        _ = ‖(A - (Au + Av)) (radialStateVec z r)‖ := by
            rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
    have hrew :
        (fun r : ℝ => inner ℂ (radialStateVec z r) (A (radialStateVec z r))) =
          fun r : ℝ =>
            inner ℂ (radialStateVec z r) ((A - (Au + Av)) (radialStateVec z r)) +
            (inner ℂ (radialStateVec z r) (Au (radialStateVec z r)) +
              inner ℂ (radialStateVec z r) (Av (radialStateVec z r))) := by
      ext r
      rw [sub_apply, add_apply, inner_sub_right, inner_add_right, sub_add_cancel]
    rw [hrew, ← zero_add (cu + cv)]
    exact hK_lim.add ((hcu Au hAu).add (hcv Av hAv))
  | smul c u _ ihu =>
    rcases ihu with ⟨cu, hcu⟩
    refine ⟨c * cu, fun A hA => ?_⟩
    obtain ⟨Au, hAu⟩ := exists_calkinStarAlgHom_eq u.1
    have hK : A - c • Au ∈
        ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d) := by
      rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff,
        ← ContinuousLinearMap.calkinMk_eq_iff, ← ContinuousLinearMap.calkinStarAlgHom_apply,
        ← ContinuousLinearMap.calkinStarAlgHom_apply, map_smul, hAu]
      exact hA
    have hK_lim :
        Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) ((A - c • Au) (radialStateVec z r)))
          (𝓝[<] 1) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (tendsto_norm_compact_apply_radialStateVec z hK)
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      rw [norm_norm]
      calc
        ‖inner ℂ (radialStateVec z r) ((A - c • Au) (radialStateVec z r))‖
          ≤ ‖radialStateVec z r‖ * ‖(A - c • Au) (radialStateVec z r)‖ :=
            norm_inner_le_norm _ _
        _ = ‖(A - c • Au) (radialStateVec z r)‖ := by
            rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
    have hrew :
        (fun r : ℝ => inner ℂ (radialStateVec z r) (A (radialStateVec z r))) =
          fun r : ℝ =>
            inner ℂ (radialStateVec z r) ((A - c • Au) (radialStateVec z r)) +
            c * inner ℂ (radialStateVec z r) (Au (radialStateVec z r)) := by
      ext r
      rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, sub_add_cancel]
    rw [hrew, ← zero_add (c * cu)]
    exact hK_lim.add ((hcu Au hAu).const_mul c)

private noncomputable def calkinBoundaryEval (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x : calkinToeplitzSubalgebra d)
    (hx : (x : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
      calkinShiftStarSubalgebra d) : ℂ :=
  (exists_radial_limit_calkinShiftStarSubalgebra d z x hx).choose

private theorem calkinBoundaryEval_spec (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x : calkinToeplitzSubalgebra d)
    (hx : (x : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
      calkinShiftStarSubalgebra d)
    (A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hA : ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) A = x.1) :
    Tendsto (fun r : ℝ => inner ℂ (radialStateVec z r) (A (radialStateVec z r)))
      (𝓝[<] 1) (𝓝 (calkinBoundaryEval d z x hx)) :=
  (exists_radial_limit_calkinShiftStarSubalgebra d z x hx).choose_spec A hA

private noncomputable def calkinShiftSubalgebraInToeplitz (d : ℕ) :
    Submodule ℂ (calkinToeplitzSubalgebra d) where
  carrier := { x | (x : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d)) ∈
    calkinShiftStarSubalgebra d }
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem _
  smul_mem' c _ hx := Subalgebra.smul_mem _ hx c

private theorem calkinBoundaryEval_norm_le (d : ℕ) [NeZero d] (z : ComplexBallBoundary d)
    (x : calkinToeplitzSubalgebra d) (hx : x ∈ calkinShiftSubalgebraInToeplitz d) :
    ‖calkinBoundaryEval d z x hx‖ ≤ ‖x‖ := by
  change ‖calkinBoundaryEval d z x hx‖ ≤ ‖x.1‖
  have hle_lift :
      ∀ A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d,
        ContinuousLinearMap.calkinMk ℂ (DruryArvesonSpace d) A = x.1 →
        ‖calkinBoundaryEval d z x hx‖ ≤ ‖A‖ := by
    intro A hA
    have hA' : ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) A = x.1 := by
      rwa [ContinuousLinearMap.calkinStarAlgHom_apply]
    have hlim := (calkinBoundaryEval_spec d z x hx A hA').norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    calc
      ‖inner ℂ (radialStateVec z r) (A (radialStateVec z r))‖
        ≤ ‖radialStateVec z r‖ * ‖A (radialStateVec z r)‖ := norm_inner_le_norm _ _
      _ = ‖A (radialStateVec z r)‖ := by
          rw [norm_radialStateVec z hr.1.le hr.2, one_mul]
      _ ≤ ‖A‖ * ‖radialStateVec z r‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ := by
          rw [norm_radialStateVec z hr.1.le hr.2, mul_one]
  obtain ⟨A₀, hA₀⟩ := exists_calkinStarAlgHom_eq x.1
  rw [← hA₀, ContinuousLinearMap.calkinStarAlgHom_apply,
    ContinuousLinearMap.norm_calkinMk, ContinuousLinearMap.essentialNorm_eq_sInf_norm_add]
  refine le_csInf ⟨‖A₀‖, ⟨0, isCompactOperator_zero, by simp⟩⟩ ?_
  rintro _ ⟨K, hK_comp, rfl⟩
  refine hle_lift (A₀ + K) ?_
  rw [map_add, ContinuousLinearMap.calkinMk_eq_zero_iff.mpr hK_comp, add_zero,
    ← ContinuousLinearMap.calkinStarAlgHom_apply, hA₀]

private theorem calkinBoundaryEval_add (d : ℕ) [NeZero d] (z : ComplexBallBoundary d)
    (u v : calkinToeplitzSubalgebra d)
    (hu : u ∈ calkinShiftSubalgebraInToeplitz d)
    (hv : v ∈ calkinShiftSubalgebraInToeplitz d) :
    calkinBoundaryEval d z (u + v) (add_mem hu hv) =
      calkinBoundaryEval d z u hu + calkinBoundaryEval d z v hv := by
  let yu : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d) := u.1
  let yv : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d) := v.1
  obtain ⟨Au, hAu⟩ := exists_calkinStarAlgHom_eq yu
  obtain ⟨Av, hAv⟩ := exists_calkinStarAlgHom_eq yv
  have huv : ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (Au + Av) =
      (u + v).1 := by
    change ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (Au + Av) = yu + yv
    rw [map_add, hAu, hAv]
  have hsum := Filter.Tendsto.add
    (calkinBoundaryEval_spec d z u hu Au hAu)
    (calkinBoundaryEval_spec d z v hv Av hAv)
  exact tendsto_nhds_unique
    (calkinBoundaryEval_spec d z (u + v) (add_mem hu hv) (Au + Av) huv)
    (by simpa [add_apply, inner_add_right] using hsum)

private theorem calkinBoundaryEval_smul (d : ℕ) [NeZero d] (z : ComplexBallBoundary d)
    (c : ℂ) (u : calkinToeplitzSubalgebra d)
    (hu : u ∈ calkinShiftSubalgebraInToeplitz d) :
    calkinBoundaryEval d z (c • u) (Subalgebra.smul_mem _ hu c) =
      c * calkinBoundaryEval d z u hu := by
  let yu : ContinuousLinearMap.CalkinAlgebra ℂ (DruryArvesonSpace d) := u.1
  obtain ⟨Au, hAu⟩ := exists_calkinStarAlgHom_eq yu
  have hcu : ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (c • Au) =
      (c • u).1 := by
    change ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (c • Au) = c • yu
    rw [map_smul, hAu]
  exact tendsto_nhds_unique
    (calkinBoundaryEval_spec d z (c • u) (Subalgebra.smul_mem _ hu c) (c • Au) hcu)
    (by simpa [smul_apply, inner_smul_right] using
      (calkinBoundaryEval_spec d z u hu Au hAu).const_mul c)

private theorem denseRange_calkinShiftSubalgebraInToeplitz (d : ℕ) :
    DenseRange ((↑) : calkinShiftSubalgebraInToeplitz d → calkinToeplitzSubalgebra d) := by
  rw [denseRange_iff_closure_range]
  ext y
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy_clos := (mem_calkinToeplitzSubalgebra_iff y.1).mp y.2
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp hy_clos ε hε
  have ha_mem : a ∈ calkinToeplitzSubalgebra d :=
    (mem_calkinToeplitzSubalgebra_iff a).mpr (subset_closure ha)
  exact ⟨⟨a, ha_mem⟩, ⟨⟨⟨a, ha_mem⟩, ha⟩, rfl⟩, hdist⟩

private theorem calkinBoundaryEval_congr (d : ℕ) [NeZero d] (z : ComplexBallBoundary d)
    {u v : calkinToeplitzSubalgebra d} (h : u = v)
    (hu : u ∈ calkinShiftSubalgebraInToeplitz d)
    (hv : v ∈ calkinShiftSubalgebraInToeplitz d) :
    calkinBoundaryEval d z u hu = calkinBoundaryEval d z v hv := by
  subst h
  rfl

private theorem uniformContinuous_calkinBoundaryEval (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) :
    UniformContinuous (fun u : calkinShiftSubalgebraInToeplitz d =>
      calkinBoundaryEval d z u.1 u.2) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun {u v} huv => ?_⟩
  let d_uv : calkinShiftSubalgebraInToeplitz d := u - v
  have hd_mem : u.1 - v.1 ∈ calkinShiftSubalgebraInToeplitz d := d_uv.2
  have h1 := calkinBoundaryEval_add d z d_uv.1 v.1 d_uv.2 v.2
  have h2 := calkinBoundaryEval_congr d z (sub_add_cancel u.1 v.1)
    ((calkinShiftSubalgebraInToeplitz d).add_mem d_uv.2 v.2) u.2
  have hdiff :
      calkinBoundaryEval d z u.1 u.2 - calkinBoundaryEval d z v.1 v.2 =
        calkinBoundaryEval d z (u.1 - v.1) hd_mem := by
    have hsum_eq : calkinBoundaryEval d z u.1 u.2 =
        calkinBoundaryEval d z d_uv.1 d_uv.2 + calkinBoundaryEval d z v.1 v.2 :=
      h2.symm.trans h1
    exact sub_eq_of_eq_add hsum_eq
  rw [Complex.dist_eq, hdiff]
  calc
    ‖calkinBoundaryEval d z (u.1 - v.1) hd_mem‖
      ≤ ‖u.1 - v.1‖ := calkinBoundaryEval_norm_le d z (u.1 - v.1) hd_mem
    _ = dist u v := (dist_eq_norm u v).symm
    _ < ε := huv

private noncomputable def calkinBoundaryFun (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) : calkinToeplitzSubalgebra d → ℂ :=
  ((isUniformInducing_val
    (calkinShiftSubalgebraInToeplitz d : Set (calkinToeplitzSubalgebra d))).isDenseInducing
    (denseRange_calkinShiftSubalgebraInToeplitz d)).extend
    (fun u : calkinShiftSubalgebraInToeplitz d => calkinBoundaryEval d z u.1 u.2)

private theorem continuous_calkinBoundaryFun (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) : Continuous (calkinBoundaryFun d z) :=
  (uniformContinuous_uniformly_extend
    (isUniformInducing_val
      (calkinShiftSubalgebraInToeplitz d : Set (calkinToeplitzSubalgebra d)))
    (denseRange_calkinShiftSubalgebraInToeplitz d)
    (uniformContinuous_calkinBoundaryEval d z)).continuous

private theorem calkinBoundaryFun_apply_mem (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x : calkinToeplitzSubalgebra d)
    (hx : x ∈ calkinShiftSubalgebraInToeplitz d) :
    calkinBoundaryFun d z x = calkinBoundaryEval d z x hx :=
  IsDenseInducing.extend_eq
    ((isUniformInducing_val
      (calkinShiftSubalgebraInToeplitz d : Set (calkinToeplitzSubalgebra d))).isDenseInducing
      (denseRange_calkinShiftSubalgebraInToeplitz d))
    (uniformContinuous_calkinBoundaryEval d z).continuous ⟨x, hx⟩

private noncomputable def calkinBoundaryContinuousLinear (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) : calkinToeplitzSubalgebra d →L[ℂ] ℂ where
  toFun := calkinBoundaryFun d z
  map_add' x y := by
    have hprod_dense :
        DenseRange (fun p : calkinShiftSubalgebraInToeplitz d × calkinShiftSubalgebraInToeplitz d =>
          ((p.1 : calkinToeplitzSubalgebra d), (p.2 : calkinToeplitzSubalgebra d))) :=
      (denseRange_calkinShiftSubalgebraInToeplitz d).prodMap
        (denseRange_calkinShiftSubalgebraInToeplitz d)
    have hcont := continuous_calkinBoundaryFun d z
    have heq := hprod_dense.equalizer
      (hcont.comp (continuous_fst.add continuous_snd))
      ((hcont.comp continuous_fst).add (hcont.comp continuous_snd))
      (funext fun ⟨u, v⟩ => by
        change calkinBoundaryFun d z (u.1 + v.1) =
          calkinBoundaryFun d z u.1 + calkinBoundaryFun d z v.1
        have h_uv := calkinBoundaryFun_apply_mem d z (u.1 + v.1)
          ((calkinShiftSubalgebraInToeplitz d).add_mem u.2 v.2)
        have h_u := calkinBoundaryFun_apply_mem d z u.1 u.2
        have h_v := calkinBoundaryFun_apply_mem d z v.1 v.2
        exact h_uv.trans ((calkinBoundaryEval_add d z u.1 v.1 u.2 v.2).trans
          (congr_arg₂ (· + ·) h_u.symm h_v.symm)))
    exact congr_fun heq (x, y)
  map_smul' c x := by
    have hcont := continuous_calkinBoundaryFun d z
    have hsmul_cont : Continuous (fun y : calkinToeplitzSubalgebra d => c • y) := by
      have heq_fn : (fun y : calkinToeplitzSubalgebra d => c • y) =
          fun y => algebraMap ℂ (calkinToeplitzSubalgebra d) c * y :=
        funext fun y => Algebra.smul_def c y
      rw [heq_fn]
      exact continuous_const.mul continuous_id
    have heq := (denseRange_calkinShiftSubalgebraInToeplitz d).equalizer
      (hcont.comp hsmul_cont)
      (continuous_const.mul hcont)
      (funext fun u => by
        change calkinBoundaryFun d z (c • u.1) = c * calkinBoundaryFun d z u.1
        have h_cu := calkinBoundaryFun_apply_mem d z (c • u.1)
          ((calkinShiftSubalgebraInToeplitz d).smul_mem c u.2)
        have h_u := calkinBoundaryFun_apply_mem d z u.1 u.2
        exact h_cu.trans ((calkinBoundaryEval_smul d z c u.1 u.2).trans
          (congr_arg (c * ·) h_u.symm)))
    exact congr_fun heq x
  cont := continuous_calkinBoundaryFun d z

private theorem calkinBoundaryContinuousLinear_apply_mem (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x : calkinToeplitzSubalgebra d)
    (hx : x ∈ calkinShiftSubalgebraInToeplitz d) :
    calkinBoundaryContinuousLinear d z x = calkinBoundaryEval d z x hx :=
  calkinBoundaryFun_apply_mem d z x hx

private theorem span_calkinNormalMonomial_le_shiftSubalgebra (d : ℕ) :
    Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
      calkinNormalMonomial d p.1 p.2) ≤ calkinShiftSubalgebraInToeplitz d := by
  rw [Submodule.span_le]
  rintro _ ⟨⟨α, β⟩, rfl⟩
  change (calkinNormalMonomial d α β).1 ∈ calkinShiftStarSubalgebra d
  dsimp only [calkinNormalMonomial]
  rw [map_mul, map_star]
  exact mul_mem (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra α)
    (star_mem (calkin_daShiftMulti_mem_calkinShiftStarSubalgebra β))

private theorem calkinBoundaryEval_mul_span (d : ℕ) [NeZero d] (z : ComplexBallBoundary d)
    (a : calkinToeplitzSubalgebra d)
    (ha : a ∈ Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
      calkinNormalMonomial d p.1 p.2))
    (b : calkinToeplitzSubalgebra d)
    (hb : b ∈ Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
      calkinNormalMonomial d p.1 p.2)) :
    calkinBoundaryEval d z (a * b)
      ((calkinShiftStarSubalgebra d).mul_mem
        (span_calkinNormalMonomial_le_shiftSubalgebra d ha)
        (span_calkinNormalMonomial_le_shiftSubalgebra d hb)) =
      calkinBoundaryEval d z a (span_calkinNormalMonomial_le_shiftSubalgebra d ha) *
        calkinBoundaryEval d z b (span_calkinNormalMonomial_le_shiftSubalgebra d hb) := by
  let S₀ := calkinShiftSubalgebraInToeplitz d
  let T₀ := calkinShiftStarSubalgebra d
  let fL := calkinBoundaryContinuousLinear d z
  let hspan_le := span_calkinNormalMonomial_le_shiftSubalgebra d
  have hgen_mul :
      ∀ α₁ β₁ α₂ β₂ : MultiIndex d,
        calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * calkinNormalMonomial d α₂ β₂)
          (T₀.mul_mem (hspan_le (Submodule.subset_span ⟨(α₁, β₁), rfl⟩))
            (hspan_le (Submodule.subset_span ⟨(α₂, β₂), rfl⟩))) =
        calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁)
            (hspan_le (Submodule.subset_span ⟨(α₁, β₁), rfl⟩)) *
          calkinBoundaryEval d z (calkinNormalMonomial d α₂ β₂)
            (hspan_le (Submodule.subset_span ⟨(α₂, β₂), rfl⟩)) := by
    intro α₁ β₁ α₂ β₂
    have hm1 := hspan_le (Submodule.subset_span ⟨(α₁, β₁), rfl⟩)
    have hm2 := hspan_le (Submodule.subset_span ⟨(α₂, β₂), rfl⟩)
    have h1 := tendsto_nhds_unique
      (calkinBoundaryEval_spec d z (calkinNormalMonomial d α₁ β₁) hm1
        (daShiftMulti α₁ * star (daShiftMulti β₁)) rfl)
      (tendsto_inner_daShiftMulti_mul_star_radialStateVec z α₁ β₁)
    have h2 := tendsto_nhds_unique
      (calkinBoundaryEval_spec d z (calkinNormalMonomial d α₂ β₂) hm2
        (daShiftMulti α₂ * star (daShiftMulti β₂)) rfl)
      (tendsto_inner_daShiftMulti_mul_star_radialStateVec z α₂ β₂)
    have h12_eq := calkinNormalMonomial_mul d α₁ β₁ α₂ β₂
    have h12 := tendsto_nhds_unique
      (calkinBoundaryEval_spec d z
        (calkinNormalMonomial d α₁ β₁ * calkinNormalMonomial d α₂ β₂)
        (T₀.mul_mem hm1 hm2)
        (daShiftMulti (α₁ + α₂) * star (daShiftMulti (β₁ + β₂)))
        (by rw [h12_eq]; rfl))
      (tendsto_inner_daShiftMulti_mul_star_radialStateVec z (α₁ + α₂) (β₁ + β₂))
    rw [h1, h2, h12, sphereMonomial_add, sphereConjMonomial_apply, sphereConjMonomial_apply,
      sphereConjMonomial_apply, sphereMonomial_add]
    simp only [ContinuousMap.mul_apply, map_mul]
    ring
  induction ha using Submodule.span_induction with
  | mem u' hu' =>
    rcases hu' with ⟨⟨α₁, β₁⟩, rfl⟩
    induction hb using Submodule.span_induction with
    | mem v' hv' =>
      rcases hv' with ⟨⟨α₂, β₂⟩, rfl⟩
      exact hgen_mul α₁ β₁ α₂ β₂
    | zero =>
      have hm1 := hspan_le (Submodule.subset_span ⟨(α₁, β₁), rfl⟩)
      have h0 : calkinBoundaryEval d z (0 : calkinToeplitzSubalgebra d) T₀.zero_mem = 0 := by
        rw [← calkinBoundaryContinuousLinear_apply_mem d z 0 T₀.zero_mem]
        exact fL.map_zero
      have hm0 :
          calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * 0)
            (T₀.mul_mem hm1 T₀.zero_mem) = 0 := by
        rw [← calkinBoundaryContinuousLinear_apply_mem d z _ (T₀.mul_mem hm1 T₀.zero_mem),
          mul_zero]
        exact fL.map_zero
      calc
        calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * 0) _
          = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * 0)
              (T₀.mul_mem hm1 T₀.zero_mem) := rfl
        _ = 0 := hm0
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 * 0 := (mul_zero _).symm
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              calkinBoundaryEval d z 0 _ := by congr 1; exact h0.symm
    | add v₁ v₂ hv₁ hv₂ ih1 ih2 =>
      have hm1 := hspan_le (Submodule.subset_span ⟨(α₁, β₁), rfl⟩)
      have hadd_r :
          calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (v₁ + v₂))
              (T₀.mul_mem hm1 (T₀.add_mem (hspan_le hv₁) (hspan_le hv₂))) =
            calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * v₁)
                (T₀.mul_mem hm1 (hspan_le hv₁)) +
              calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * v₂)
                (T₀.mul_mem hm1 (hspan_le hv₂)) := by
        have h_eq :
            calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (v₁ + v₂))
              (T₀.mul_mem hm1 (T₀.add_mem (hspan_le hv₁) (hspan_le hv₂))) =
            calkinBoundaryEval d z
              (calkinNormalMonomial d α₁ β₁ * v₁ + calkinNormalMonomial d α₁ β₁ * v₂)
              (T₀.add_mem (T₀.mul_mem hm1 (hspan_le hv₁)) (T₀.mul_mem hm1 (hspan_le hv₂))) := by
          congr 1
          exact mul_add _ _ _
        rw [h_eq]
        exact calkinBoundaryEval_add d z _ _ _ _
      have hadd_v := calkinBoundaryEval_add d z v₁ v₂ (hspan_le hv₁) (hspan_le hv₂)
      calc
        calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (v₁ + v₂)) _
          = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (v₁ + v₂))
              (T₀.mul_mem hm1 (T₀.add_mem (hspan_le hv₁) (hspan_le hv₂))) := rfl
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * v₁)
              (T₀.mul_mem hm1 (hspan_le hv₁)) +
            calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * v₂)
              (T₀.mul_mem hm1 (hspan_le hv₂)) := hadd_r
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              calkinBoundaryEval d z v₁ (hspan_le hv₁) +
            calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              calkinBoundaryEval d z v₂ (hspan_le hv₂) := by rw [ih1, ih2]
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              (calkinBoundaryEval d z v₁ (hspan_le hv₁) +
               calkinBoundaryEval d z v₂ (hspan_le hv₂)) := (mul_add _ _ _).symm
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              calkinBoundaryEval d z (v₁ + v₂) _ := by congr 1; exact hadd_v.symm
    | smul c v' hv' ih =>
      have hm1 := hspan_le (Submodule.subset_span ⟨(α₁, β₁), rfl⟩)
      have hsmul_r :
          calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (c • v'))
              (T₀.mul_mem hm1 (S₀.smul_mem c (hspan_le hv'))) =
            c * calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * v')
              (T₀.mul_mem hm1 (hspan_le hv')) := by
        have h_eq :
            calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (c • v'))
              (T₀.mul_mem hm1 (S₀.smul_mem c (hspan_le hv'))) =
            calkinBoundaryEval d z (c • (calkinNormalMonomial d α₁ β₁ * v'))
              (S₀.smul_mem c (T₀.mul_mem hm1 (hspan_le hv'))) := by
          congr 1
          exact mul_smul_comm c _ _
        rw [h_eq]
        exact calkinBoundaryEval_smul d z c _ _
      have hsmul_v := calkinBoundaryEval_smul d z c v' (hspan_le hv')
      calc
        calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (c • v')) _
          = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * (c • v'))
              (T₀.mul_mem hm1 (S₀.smul_mem c (hspan_le hv'))) := rfl
        _ = c * calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁ * v')
              (T₀.mul_mem hm1 (hspan_le hv')) := hsmul_r
        _ = c * (calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              calkinBoundaryEval d z v' (hspan_le hv')) := by rw [ih]
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              (c * calkinBoundaryEval d z v' (hspan_le hv')) := by ring
        _ = calkinBoundaryEval d z (calkinNormalMonomial d α₁ β₁) hm1 *
              calkinBoundaryEval d z (c • v') _ := by congr 1; exact hsmul_v.symm
  | zero =>
    have h0 : calkinBoundaryEval d z (0 : calkinToeplitzSubalgebra d) T₀.zero_mem = 0 := by
      rw [← calkinBoundaryContinuousLinear_apply_mem d z 0 T₀.zero_mem]
      exact fL.map_zero
    have hm0 :
        calkinBoundaryEval d z (0 * b) (T₀.mul_mem T₀.zero_mem (hspan_le hb)) = 0 := by
      rw [← calkinBoundaryContinuousLinear_apply_mem d z _ (T₀.mul_mem T₀.zero_mem (hspan_le hb)),
        zero_mul]
      exact fL.map_zero
    calc
      calkinBoundaryEval d z (0 * b) _
        = calkinBoundaryEval d z (0 * b) (T₀.mul_mem T₀.zero_mem (hspan_le hb)) := rfl
      _ = 0 := hm0
      _ = 0 * calkinBoundaryEval d z b (hspan_le hb) := (zero_mul _).symm
      _ = calkinBoundaryEval d z 0 _ * calkinBoundaryEval d z b (hspan_le hb) := by
        congr 1; exact h0.symm
  | add u₁ u₂ hu₁ hu₂ ih1 ih2 =>
    have hadd_l :
        calkinBoundaryEval d z ((u₁ + u₂) * b)
            (T₀.mul_mem (T₀.add_mem (hspan_le hu₁) (hspan_le hu₂)) (hspan_le hb)) =
          calkinBoundaryEval d z (u₁ * b) (T₀.mul_mem (hspan_le hu₁) (hspan_le hb)) +
            calkinBoundaryEval d z (u₂ * b) (T₀.mul_mem (hspan_le hu₂) (hspan_le hb)) := by
      have h_eq :
          calkinBoundaryEval d z ((u₁ + u₂) * b)
            (T₀.mul_mem (T₀.add_mem (hspan_le hu₁) (hspan_le hu₂)) (hspan_le hb)) =
          calkinBoundaryEval d z (u₁ * b + u₂ * b)
            (T₀.add_mem (T₀.mul_mem (hspan_le hu₁) (hspan_le hb))
              (T₀.mul_mem (hspan_le hu₂) (hspan_le hb))) := by
        congr 1
        exact add_mul _ _ _
      rw [h_eq]
      exact calkinBoundaryEval_add d z _ _ _ _
    have hadd_u := calkinBoundaryEval_add d z u₁ u₂ (hspan_le hu₁) (hspan_le hu₂)
    calc
      calkinBoundaryEval d z ((u₁ + u₂) * b) _
        = calkinBoundaryEval d z ((u₁ + u₂) * b)
            (T₀.mul_mem (T₀.add_mem (hspan_le hu₁) (hspan_le hu₂)) (hspan_le hb)) := rfl
      _ = calkinBoundaryEval d z (u₁ * b) (T₀.mul_mem (hspan_le hu₁) (hspan_le hb)) +
          calkinBoundaryEval d z (u₂ * b) (T₀.mul_mem (hspan_le hu₂) (hspan_le hb)) := hadd_l
      _ = calkinBoundaryEval d z u₁ (hspan_le hu₁) * calkinBoundaryEval d z b (hspan_le hb) +
          calkinBoundaryEval d z u₂ (hspan_le hu₂) * calkinBoundaryEval d z b (hspan_le hb) := by
        rw [ih1, ih2]
      _ = (calkinBoundaryEval d z u₁ (hspan_le hu₁) +
           calkinBoundaryEval d z u₂ (hspan_le hu₂)) *
          calkinBoundaryEval d z b (hspan_le hb) := (add_mul _ _ _).symm
      _ = calkinBoundaryEval d z (u₁ + u₂) _ * calkinBoundaryEval d z b (hspan_le hb) := by
        congr 1; exact hadd_u.symm
  | smul c u' hu' ih =>
    have hsmul_l :
        calkinBoundaryEval d z ((c • u') * b)
            (T₀.mul_mem (S₀.smul_mem c (hspan_le hu')) (hspan_le hb)) =
          c * calkinBoundaryEval d z (u' * b) (T₀.mul_mem (hspan_le hu') (hspan_le hb)) := by
      have h_eq :
          calkinBoundaryEval d z ((c • u') * b)
            (T₀.mul_mem (S₀.smul_mem c (hspan_le hu')) (hspan_le hb)) =
          calkinBoundaryEval d z (c • (u' * b))
            (S₀.smul_mem c (T₀.mul_mem (hspan_le hu') (hspan_le hb))) := by
        congr 1
        exact smul_mul_assoc c _ _
      rw [h_eq]
      exact calkinBoundaryEval_smul d z c _ _
    have hsmul_u := calkinBoundaryEval_smul d z c u' (hspan_le hu')
    calc
      calkinBoundaryEval d z ((c • u') * b) _
        = calkinBoundaryEval d z ((c • u') * b)
            (T₀.mul_mem (S₀.smul_mem c (hspan_le hu')) (hspan_le hb)) := rfl
      _ = c * calkinBoundaryEval d z (u' * b) (T₀.mul_mem (hspan_le hu') (hspan_le hb)) := hsmul_l
      _ = c * (calkinBoundaryEval d z u' (hspan_le hu') *
            calkinBoundaryEval d z b (hspan_le hb)) := by rw [ih]
      _ = (c * calkinBoundaryEval d z u' (hspan_le hu')) *
            calkinBoundaryEval d z b (hspan_le hb) := by ring
      _ = calkinBoundaryEval d z (c • u') _ * calkinBoundaryEval d z b (hspan_le hb) := by
        congr 1; exact hsmul_u.symm

private theorem calkinBoundaryContinuousLinear_map_mul (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x y : calkinToeplitzSubalgebra d) :
    calkinBoundaryContinuousLinear d z (x * y) =
      calkinBoundaryContinuousLinear d z x * calkinBoundaryContinuousLinear d z y := by
  let S₀ := calkinShiftSubalgebraInToeplitz d
  let fL := calkinBoundaryContinuousLinear d z
  have hmul₀ : ∀ u v : S₀, fL ((u : calkinToeplitzSubalgebra d) * v) = fL u * fL v := by
    intro u v
    have h_uv := calkinBoundaryContinuousLinear_apply_mem d z
      ((u : calkinToeplitzSubalgebra d) * v)
      ((calkinShiftStarSubalgebra d).mul_mem u.2 v.2)
    have h_u := calkinBoundaryContinuousLinear_apply_mem d z u.1 u.2
    have h_v := calkinBoundaryContinuousLinear_apply_mem d z v.1 v.2
    exact h_uv.trans
      ((calkinBoundaryEval_mul_span d z u.1
        (calkinShiftStarSubalgebra_le_span_normalMonomials d u.1 u.2)
        v.1 (calkinShiftStarSubalgebra_le_span_normalMonomials d v.1 v.2)).trans
        (congr_arg₂ (· * ·) h_u.symm h_v.symm))
  have hprod_dense :=
    (denseRange_calkinShiftSubalgebraInToeplitz d).prodMap
      (denseRange_calkinShiftSubalgebraInToeplitz d)
  have heq_prod := hprod_dense.equalizer
    (fL.continuous.comp (continuous_fst.mul continuous_snd))
    ((fL.continuous.comp continuous_fst).mul (fL.continuous.comp continuous_snd))
    (funext fun ⟨u, v⟩ => hmul₀ u v)
  exact congr_fun heq_prod (x, y)

private theorem calkinBoundaryEval_star_span (d : ℕ) [NeZero d] (z : ComplexBallBoundary d)
    (w : calkinToeplitzSubalgebra d)
    (hw : w ∈ Submodule.span ℂ (Set.range fun p : MultiIndex d × MultiIndex d =>
      calkinNormalMonomial d p.1 p.2)) :
    calkinBoundaryEval d z (star w)
      ((calkinShiftStarSubalgebra d).star_mem'
        (span_calkinNormalMonomial_le_shiftSubalgebra d hw)) =
      star (calkinBoundaryEval d z w (span_calkinNormalMonomial_le_shiftSubalgebra d hw)) := by
  let S₀ := calkinShiftSubalgebraInToeplitz d
  let T₀ := calkinShiftStarSubalgebra d
  let fL := calkinBoundaryContinuousLinear d z
  let hspan_le := span_calkinNormalMonomial_le_shiftSubalgebra d
  induction hw using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨⟨α, β⟩, rfl⟩
    have hm_ab := hspan_le (Submodule.subset_span ⟨(α, β), rfl⟩)
    have hst_eq := star_calkinNormalMonomial d α β
    have h1 := tendsto_nhds_unique
      (calkinBoundaryEval_spec d z (calkinNormalMonomial d α β) hm_ab
        (daShiftMulti α * star (daShiftMulti β)) rfl)
      (tendsto_inner_daShiftMulti_mul_star_radialStateVec z α β)
    have h2 := tendsto_nhds_unique
      (calkinBoundaryEval_spec d z (star (calkinNormalMonomial d α β)) (T₀.star_mem' hm_ab)
        (daShiftMulti β * star (daShiftMulti α))
        (by rw [hst_eq]; rfl))
      (tendsto_inner_daShiftMulti_mul_star_radialStateVec z β α)
    rw [h1, h2]
    simp only [Complex.star_def, map_mul, sphereConjMonomial_apply, starRingEnd_self_apply]
    ring
  | zero =>
    have h0 : calkinBoundaryEval d z (0 : calkinToeplitzSubalgebra d) T₀.zero_mem = 0 := by
      rw [← calkinBoundaryContinuousLinear_apply_mem d z 0 T₀.zero_mem]
      exact fL.map_zero
    have hs0 :
        calkinBoundaryEval d z (star (0 : calkinToeplitzSubalgebra d))
          (T₀.star_mem' T₀.zero_mem) = 0 := by
      rw [← calkinBoundaryContinuousLinear_apply_mem d z _ (T₀.star_mem' T₀.zero_mem),
        star_zero]
      exact fL.map_zero
    calc
      calkinBoundaryEval d z (star (0 : calkinToeplitzSubalgebra d)) _
        = calkinBoundaryEval d z (star (0 : calkinToeplitzSubalgebra d))
            (T₀.star_mem' T₀.zero_mem) := rfl
      _ = 0 := hs0
      _ = star (0 : ℂ) := by simp
      _ = star (calkinBoundaryEval d z 0 _) := by congr 1; exact h0.symm
  | add v₁ v₂ hv₁ hv₂ ih1 ih2 =>
    have hs_add :
        calkinBoundaryEval d z (star (v₁ + v₂))
            (T₀.star_mem' (T₀.add_mem (hspan_le hv₁) (hspan_le hv₂))) =
          calkinBoundaryEval d z (star v₁) (T₀.star_mem' (hspan_le hv₁)) +
            calkinBoundaryEval d z (star v₂) (T₀.star_mem' (hspan_le hv₂)) := by
      have h_eq :
          calkinBoundaryEval d z (star (v₁ + v₂))
            (T₀.star_mem' (T₀.add_mem (hspan_le hv₁) (hspan_le hv₂))) =
          calkinBoundaryEval d z (star v₁ + star v₂)
            (T₀.add_mem (T₀.star_mem' (hspan_le hv₁)) (T₀.star_mem' (hspan_le hv₂))) := by
        congr 1
        exact star_add v₁ v₂
      rw [h_eq]
      exact calkinBoundaryEval_add d z (star v₁) (star v₂)
        (T₀.star_mem' (hspan_le hv₁)) (T₀.star_mem' (hspan_le hv₂))
    have hadd_v := calkinBoundaryEval_add d z v₁ v₂ (hspan_le hv₁) (hspan_le hv₂)
    calc
      calkinBoundaryEval d z (star (v₁ + v₂)) _
        = calkinBoundaryEval d z (star (v₁ + v₂))
            (T₀.star_mem' (T₀.add_mem (hspan_le hv₁) (hspan_le hv₂))) := rfl
      _ = calkinBoundaryEval d z (star v₁) (T₀.star_mem' (hspan_le hv₁)) +
          calkinBoundaryEval d z (star v₂) (T₀.star_mem' (hspan_le hv₂)) := hs_add
      _ = star (calkinBoundaryEval d z v₁ (hspan_le hv₁)) +
          star (calkinBoundaryEval d z v₂ (hspan_le hv₂)) := by rw [ih1, ih2]
      _ = star (calkinBoundaryEval d z v₁ (hspan_le hv₁) +
            calkinBoundaryEval d z v₂ (hspan_le hv₂)) := (star_add _ _).symm
      _ = star (calkinBoundaryEval d z (v₁ + v₂) _) := by congr 1; exact hadd_v.symm
  | smul c v hv ih =>
    have hs_smul :
        calkinBoundaryEval d z (star (c • v))
            (T₀.star_mem' (S₀.smul_mem c (hspan_le hv))) =
          star c * calkinBoundaryEval d z (star v) (T₀.star_mem' (hspan_le hv)) := by
      have h_eq :
          calkinBoundaryEval d z (star (c • v))
            (T₀.star_mem' (S₀.smul_mem c (hspan_le hv))) =
          calkinBoundaryEval d z (star c • star v)
            (Subalgebra.smul_mem _ (T₀.star_mem' (hspan_le hv)) (star c)) := by
        congr 1
        exact star_smul c v
      rw [h_eq]
      exact calkinBoundaryEval_smul d z (star c) (star v) (T₀.star_mem' (hspan_le hv))
    have hsmul_v := calkinBoundaryEval_smul d z c v (hspan_le hv)
    calc
      calkinBoundaryEval d z (star (c • v)) _
        = calkinBoundaryEval d z (star (c • v))
            (T₀.star_mem' (S₀.smul_mem c (hspan_le hv))) := rfl
      _ = star c * calkinBoundaryEval d z (star v) (T₀.star_mem' (hspan_le hv)) := hs_smul
      _ = star c * star (calkinBoundaryEval d z v (hspan_le hv)) := by rw [ih]
      _ = star (c * calkinBoundaryEval d z v (hspan_le hv)) := by rw [star_mul, mul_comm]
      _ = star (calkinBoundaryEval d z (c • v) _) := by congr 1; exact hsmul_v.symm

private theorem calkinBoundaryContinuousLinear_map_star (d : ℕ) [NeZero d]
    (z : ComplexBallBoundary d) (x : calkinToeplitzSubalgebra d) :
    calkinBoundaryContinuousLinear d z (star x) = star (calkinBoundaryContinuousLinear d z x) := by
  let S₀ := calkinShiftSubalgebraInToeplitz d
  let fL := calkinBoundaryContinuousLinear d z
  have hstar₀ : ∀ u : S₀, fL (star (u : calkinToeplitzSubalgebra d)) = star (fL u) := by
    intro u
    have h_su := calkinBoundaryContinuousLinear_apply_mem d z
      (star (u : calkinToeplitzSubalgebra d))
      ((calkinShiftStarSubalgebra d).star_mem' u.2)
    have h_u := calkinBoundaryContinuousLinear_apply_mem d z u.1 u.2
    exact h_su.trans ((calkinBoundaryEval_star_span d z u.1
      (calkinShiftStarSubalgebra_le_span_normalMonomials d u.1 u.2)).trans
      (congr_arg star h_u.symm))
  have heq_star := (denseRange_calkinShiftSubalgebraInToeplitz d).equalizer
    (fL.continuous.comp continuous_star)
    (continuous_star.comp fL.continuous)
    (funext fun u => hstar₀ u)
  exact congr_fun heq_star x

/-- Surjectivity of $\Phi : \Delta(\mathcal{B}_{\mathcal{Q}}) \to \partial\mathbb{B}_d$ via
radial boundary states at each $z \in \partial\mathbb{B}_d$. -/
private theorem surjective_calkinCharacterToSphere (d : ℕ) [NeZero d] :
    Function.Surjective (calkinCharacterToSphere d) := by
  intro z
  let fL := calkinBoundaryContinuousLinear d z
  have hfL_one : fL 1 = 1 := by
    rw [calkinBoundaryContinuousLinear_apply_mem d z 1
      (one_mem (calkinShiftStarSubalgebra d))]
    refine tendsto_nhds_unique
      (calkinBoundaryEval_spec d z 1 (one_mem (calkinShiftStarSubalgebra d)) 1 (map_one _)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_radialStateVec z hr.1.le hr.2]
    simp
  let ωz : WeakDual.characterSpace ℂ (calkinToeplitzSubalgebra d) :=
    ⟨fL,
      ⟨fun h0 => by
          have h1 : fL 1 = (0 : calkinToeplitzSubalgebra d →L[ℂ] ℂ) 1 :=
            DFunLike.congr_fun h0 1
          rw [hfL_one, zero_apply] at h1
          exact one_ne_zero h1,
        calkinBoundaryContinuousLinear_map_mul d z⟩⟩
  refine ⟨ωz, ?_⟩
  ext i
  change fL (calkinShiftElem d i) = (z : EuclideanSpace ℂ (Fin d)) i
  have hmem_shift : calkinShiftElem d i ∈ calkinShiftSubalgebraInToeplitz d := by
    change (calkinShiftElem d i).1 ∈ calkinShiftStarSubalgebra d
    rw [calkinShiftStarSubalgebra_def]
    exact StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩
  rw [calkinBoundaryContinuousLinear_apply_mem d z (calkinShiftElem d i) hmem_shift]
  exact tendsto_nhds_unique
    (calkinBoundaryEval_spec d z (calkinShiftElem d i) hmem_shift (daShift i) rfl)
    (by
      have h0 := tendsto_inner_daShiftMulti_mul_star_radialStateVec z (basisIndex i) 0
      simpa [daShiftMulti_basisIndex, daShiftMulti_zero, sphereMonomial_basisIndex,
        sphereMonomial_zero] using h0)

@[instance_reducible]
private noncomputable def commCStarAlgebraCalkinToeplitzSubalgebra (d : ℕ) :
    CommCStarAlgebra (calkinToeplitzSubalgebra d) :=
  let instCS : CStarAlgebra (calkinToeplitzSubalgebra d) :=
    StarSubalgebra.cstarAlgebra (calkinToeplitzSubalgebra d)
  { toNormedCommRing :=
      { instCS.toNormedRing with
        mul_comm := calkinToeplitzSubalgebra_mul_comm d }
    toStarRing := instCS.toStarRing
    toCompleteSpace := instCS.toCompleteSpace
    toCStarRing := instCS.toCStarRing
    toNormedAlgebra := instCS.toNormedAlgebra
    toStarModule := instCS.toStarModule }

/-- The joint-symbol homeomorphism
$\Delta(\mathcal{B}_{\mathcal{Q}}) \simeq_t \partial\mathbb{B}_d$. -/
private noncomputable def calkinCharacterToSphereHomeo (d : ℕ) [NeZero d] :
    WeakDual.characterSpace ℂ (calkinToeplitzSubalgebra d) ≃ₜ ComplexBallBoundary d :=
  let _ : CommCStarAlgebra (calkinToeplitzSubalgebra d) :=
    commCStarAlgebraCalkinToeplitzSubalgebra d
  (continuous_calkinCharacterToSphere d).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (calkinCharacterToSphere d)
      ⟨injective_calkinCharacterToSphere d, surjective_calkinCharacterToSphere d⟩)

private noncomputable def calkinToeplitzGelfandStarAlgHom (d : ℕ) :
    calkinToeplitzSubalgebra d →⋆ₐ[ℂ]
      C(WeakDual.characterSpace ℂ (calkinToeplitzSubalgebra d), ℂ) :=
  { WeakDual.gelfandTransform ℂ (calkinToeplitzSubalgebra d) with
    map_star' := fun x =>
      @gelfandTransform_map_star (calkinToeplitzSubalgebra d)
        (commCStarAlgebraCalkinToeplitzSubalgebra d) x }

private theorem bijective_calkinToeplitzGelfandStarAlgHom (d : ℕ) :
    Function.Bijective (calkinToeplitzGelfandStarAlgHom d) :=
  @gelfandTransform_bijective (calkinToeplitzSubalgebra d)
    (commCStarAlgebraCalkinToeplitzSubalgebra d)

/-- **Arveson's Theorem 2.3 (Eq. (4), Calkin identification)**:
For $d \ge 1$, the Calkin Toeplitz subalgebra $\mathcal{B}_{\mathcal{Q}} \cong
\mathcal{T}_d / \mathcal{K}(H_d^2)$ is isometrically $C^*$-isomorphic to
$C(\partial\mathbb{B}_d, \mathbb{C})$, sending $q(S_i) \mapsto z_i$. -/
@[nolint defsWithUnderscore]
noncomputable def calkinToeplitzStarAlgEquiv (d : ℕ) [NeZero d] :
    calkinToeplitzSubalgebra d ≃⋆ₐ[ℂ] C(ComplexBallBoundary d, ℂ) :=
  (StarAlgEquiv.ofBijective (calkinToeplitzGelfandStarAlgHom d)
    (bijective_calkinToeplitzGelfandStarAlgHom d)).trans
    ((calkinCharacterToSphereHomeo d).symm.compStarAlgEquiv' ℂ ℂ)

/-- The Calkin quotient image $q(S_i)$ of each Drury–Arveson shift belongs to
$\mathcal{B}_{\mathcal{Q}}$. -/
theorem calkin_daShift_mem_calkinToeplitzSubalgebra {d : ℕ} (i : Fin d) :
    ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShift i) ∈
      calkinToeplitzSubalgebra d := by
  rw [mem_calkinToeplitzSubalgebra_iff, calkinShiftStarSubalgebra_def]
  exact subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)

theorem calkinToeplitzStarAlgEquiv_calkinShift (d : ℕ) [NeZero d] (i : Fin d) :
    calkinToeplitzStarAlgEquiv d
      ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShift i),
        calkin_daShift_mem_calkinToeplitzSubalgebra i⟩ =
      sphereCoord i := by
  ext z
  rw [sphereCoord_apply]
  have hval :
      calkinToeplitzStarAlgEquiv d
        ⟨ContinuousLinearMap.calkinStarAlgHom (DruryArvesonSpace d) (daShift i),
          calkin_daShift_mem_calkinToeplitzSubalgebra i⟩ z =
        ((calkinCharacterToSphereHomeo d).symm z) (calkinShiftElem d i) := by
    unfold calkinToeplitzStarAlgEquiv
    simp only [StarAlgEquiv.trans_apply, Homeomorph.compStarAlgEquiv'_apply,
      ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply]
    rfl
  rw [hval]
  exact congr_arg (fun w : ComplexBallBoundary d => (w : EuclideanSpace ℂ (Fin d)) i)
    ((calkinCharacterToSphereHomeo d).apply_symm_apply z)

end Papers.arxiv_2508_00708
