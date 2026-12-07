module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Hicham Zoubeir,
   "Almost sure linear independence of absolutely continuous Hilbert space-valued random vectors
   with respect to a special class of Hilbert space probability measures", arXiv:2502.18908
   (dated 2025-10-05), https://arxiv.org/abs/2502.18908.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Product-Measure Negligibility of Affine Subspaces

Formalizes Appendices B and C of El Idrissi and Zoubeir (`arXiv:2502.18908`), together with a
counterexample to the literal wording in Appendix B (`article.tex`, line 309):

1. **Product-measure Fubini splitting (`measure_pi_finSucc_eq_map_snoc`)**: decomposes
   `Measure.pi (fun _ : Fin (k + 1) ↦ Q)` as the pushforward of `(Measure.pi ...) × Q` along
   `Fin.snoc`.
2. **Appendix B (`measure_pi_eq_zero_of_finiteDimensional_affineSubspace`)**: if `Q` is a
   `σ`-finite Borel measure on a real normed space `H` assigning measure zero to every
   finite-dimensional affine subspace of `H`, then for every `k ≥ 1`, `Q^{\otimes k}(A) = 0` for
   every finite-dimensional affine subspace `A` of `Fin k → H`.
3. **Appendix B erratum counterexample (`appendixB_literal_counterexample`)**: in `article.tex`
   line 309, the authors state the conclusion for *every strict* affine subspace `A` of `H^k`
   rather than *every finite-dimensional* affine subspace `A` of `H^k` (contradicting the
   section heading and proof). On `H = ℓ²(ℕ, ℝ)`, we construct an explicit Borel probability
   measure `Q` supported on a moment curve in a closed hyperplane `{x | x 0 = 0}`, prove
   `Q(F) = 0` for every finite-dimensional affine subspace `F` of `H`, and exhibit a strict
   affine subspace `A` of `Fin k → H` for every `k ≥ 1` with `Q^{\otimes k}(A) = 1`.
4. **Appendix C (`measure_pi_eq_zero_of_strict_affineSubspace`)**: if `Q` is a `σ`-finite Borel
   measure on a real normed space `H` assigning measure zero to every strict affine subspace of
   `H`, then for every `k ≥ 1`, `Q^{\otimes k}(A) = 0` for every strict affine subspace `A` of
   `Fin k → H` (without requiring a separate `MeasurableSet A` hypothesis; we also prove the
   general measurable-space version `measure_pi_eq_zero_of_strict_affineSubspace_of_measurable`
   and show via `measure_eq_zero_of_strict_affineSubspace_eq_zero` that `¬ FiniteDimensional ℝ H`
   forces `Q = 0`).

## Main declarations

- `Papers.arxiv_2502_18908.measure_pi_finSucc_eq_map_snoc`: Fubini decomposition of
  `Measure.pi (fun _ : Fin (k + 1) ↦ Q)`.
- `Papers.arxiv_2502_18908.measure_pi_eq_zero_of_finiteDimensional_affineSubspace`: repaired
  Appendix B theorem for finite-dimensional affine subspaces of `Fin k → H`.
- `Papers.arxiv_2502_18908.l2MomentVec` and `Papers.arxiv_2502_18908.l2MomentMeasure`:
  shifted moment curve and its Borel probability measure on `lp (fun _ : ℕ ↦ ℝ) 2`.
- `Papers.arxiv_2502_18908.l2MomentMeasure_affineSubspace_eq_zero`: `l2MomentMeasure shift`
  vanishes on every finite-dimensional affine subspace of `lp (fun _ : ℕ ↦ ℝ) 2`.
- `Papers.arxiv_2502_18908.appendixB_literal_counterexample`: counterexample to the literal
  strict-subspace claim at `article.tex` line 309.
- `Papers.arxiv_2502_18908.measure_pi_eq_zero_of_strict_affineSubspace_of_measurable`: abstract
  measurable-space version of Appendix C.
- `Papers.arxiv_2502_18908.measure_eq_zero_of_strict_affineSubspace_eq_zero`: in infinite
  dimensions, vanishing on all strict affine subspaces forces `Q = 0`.
- `Papers.arxiv_2502_18908.measure_pi_eq_zero_of_strict_affineSubspace`: Appendix C theorem on
  real normed Borel spaces without an explicit `MeasurableSet A` hypothesis.
-/

namespace Papers.arxiv_2502_18908

open scoped ENNReal

public section

section ProductFubini

open MeasureTheory

/-- Pair-to-tuple map `(x, y) ↦ Fin.snoc x y` from `(Fin k → H) × H` to `Fin (k + 1) → H`. -/
@[expose] def snocProd {H : Type*} {k : ℕ} (p : (Fin k → H) × H) : Fin (k + 1) → H :=
  Fin.snoc p.1 p.2

@[simp]
theorem snocProd_apply {H : Type*} {k : ℕ} (x : Fin k → H) (y : H) :
    snocProd (x, y) = Fin.snoc x y := rfl

@[fun_prop]
theorem measurable_snocProd {H : Type*} [MeasurableSpace H] {k : ℕ} :
    Measurable (@snocProd H k) := by
  unfold snocProd
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Fubini decomposition of the `(k + 1)`-fold product measure `Measure.pi (fun _ ↦ Q)` as the
pushforward of `(Measure.pi (fun _ : Fin k ↦ Q)).prod Q` along `snocProd`. -/
theorem measure_pi_finSucc_eq_map_snoc {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [SigmaFinite Q] (k : ℕ) :
    Measure.pi (fun _ : Fin (k + 1) ↦ Q) =
      ((Measure.pi (fun _ : Fin k ↦ Q)).prod Q).map snocProd := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre : snocProd ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Fin.init s)) ×ˢ (s (Fin.last k)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      snocProd, Fin.init]
    refine ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, by simpa using h (Fin.last k)⟩,
      fun ⟨hx, hy⟩ i ↦ Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hx j) i⟩
  rw [Measure.map_apply measurable_snocProd (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
  rfl

/-- Iterated outer-integral formula for measurable subsets of `Fin (k + 1) → H`. -/
theorem measure_pi_finSucc_apply {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [SigmaFinite Q] {k : ℕ} {S : Set (Fin (k + 1) → H)}
    (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin (k + 1) ↦ Q) S =
      ∫⁻ y : H, Measure.pi (fun _ : Fin k ↦ Q) {x : Fin k → H | Fin.snoc x y ∈ S} ∂Q := by
  rw [measure_pi_finSucc_eq_map_snoc, Measure.map_apply measurable_snocProd hS,
    Measure.prod_apply_symm (measurable_snocProd hS)]
  rfl

/-- Identification of the `1`-fold product measure `Measure.pi (fun _ : Fin 1 ↦ Q)` with the
pushforward of `Q` along the constant tuple map `x ↦ fun _ : Fin 1 ↦ x`. -/
theorem measure_pi_fin_one_eq_map {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [SigmaFinite Q] :
    Measure.pi (fun _ : Fin 1 ↦ Q) = Q.map (fun (x : H) (_ : Fin 1) ↦ x) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hpre : ((fun (x : H) (_ : Fin 1) ↦ x) ⁻¹' Set.univ.pi s) = s 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun h ↦ h 0, fun h i ↦ Fin.eq_zero i ▸ h⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Fin.prod_univ_one]

end ProductFubini

section AffineSlices

open MeasureTheory

/-- The affine map `x ↦ Fin.snoc x y` from `Fin k → H` to `Fin (k + 1) → H`. -/
private def snocRightAffineMap {H : Type*} [AddCommGroup H] [Module ℝ H] {k : ℕ} (y : H) :
    (Fin k → H) →ᵃ[ℝ] (Fin (k + 1) → H) where
  toFun x := Fin.snoc x y
  linear :=
    { toFun := fun x ↦ Fin.snoc x 0
      map_add' := fun x₁ x₂ ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun c x ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp }
  map_vadd' p v := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp

/-- The affine map `y ↦ Fin.snoc u y` from `H` to `Fin (k + 1) → H`. -/
private def snocLeftAffineMap {H : Type*} [AddCommGroup H] [Module ℝ H] {k : ℕ}
    (u : Fin k → H) : H →ᵃ[ℝ] (Fin (k + 1) → H) where
  toFun y := Fin.snoc u y
  linear :=
    { toFun := fun y ↦ Fin.snoc 0 y
      map_add' := fun y₁ y₂ ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun c y ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i <;> simp }
  map_vadd' p v := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma direction_comap_snocRight_le {H : Type*} [AddCommGroup H] [Module ℝ H]
    {k : ℕ} (A : AffineSubspace ℝ (Fin (k + 1) → H)) (y : H) :
    (A.comap (snocRightAffineMap y)).direction ≤
      A.direction.comap (@snocRightAffineMap H _ _ k (0 : H)).linear := by
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  have hne : ((A.comap (snocRightAffineMap y) : AffineSubspace ℝ (Fin k → H)) :
      Set (Fin k → H)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : A.comap (snocRightAffineMap y) = ⊥ :=
      AffineSubspace.coe_injective (by simpa using hemp)
    rw [hbot, AffineSubspace.direction_bot] at hv
    exact hv0 hv
  obtain ⟨pt, hpt⟩ := hne
  have h1 : snocRightAffineMap y (v +ᵥ pt) ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction hv hpt
  have h2 : snocRightAffineMap y pt ∈ A := hpt
  have hsub := AffineSubspace.vsub_mem_direction h1 h2
  have heq : snocRightAffineMap y (v +ᵥ pt) -ᵥ snocRightAffineMap y pt =
      (@snocRightAffineMap H _ _ k (0 : H)).linear v := by
    rw [AffineMap.map_vadd, vadd_vsub]
    rfl
  rwa [heq] at hsub

private lemma snocRightLinear_injective {H : Type*} [AddCommGroup H] [Module ℝ H] {k : ℕ} :
    Function.Injective (@snocRightAffineMap H _ _ k (0 : H)).linear := by
  intro x₁ x₂ h
  ext j
  have hj := congr_fun h j.castSucc
  simpa [snocRightAffineMap] using hj

/-- Any finite-dimensional affine subspace of `Fin k → H` is measurable in the product
`σ`-algebra `MeasurableSpace.pi` on any real normed space `H` with `[BorelSpace H]`, without
requiring second-countability of `H`. -/
private lemma measurableSet_of_finiteDimensional_affineSubspace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] {k : ℕ}
    (A : AffineSubspace ℝ (Fin k → H)) [FiniteDimensional ℝ A.direction] :
    MeasurableSet (A : Set (Fin k → H)) := by
  by_cases hne : (A : Set (Fin k → H)).Nonempty
  · obtain ⟨p, hp⟩ := hne
    let d : ℕ := Module.finrank ℝ A.direction
    let b : Module.Basis (Fin d) ℝ A.direction := Module.finBasis ℝ A.direction
    let coords : Set H := Set.range p ∪ ⋃ r : Fin d, Set.range (b r).1
    have hcoords_fin : coords.Finite :=
      (Set.finite_range p).union (Set.finite_iUnion fun r ↦ Set.finite_range (b r).1)
    let E₀ : Submodule ℝ H := Submodule.span ℝ coords
    have _ : FiniteDimensional ℝ E₀ := FiniteDimensional.span_of_finite ℝ hcoords_fin
    have hA_sub : ∀ x ∈ (A : Set (Fin k → H)), ∀ i : Fin k, x i ∈ E₀ := by
      intro x hx i
      have hv : x -ᵥ p ∈ A.direction := AffineSubspace.vsub_mem_direction hx hp
      have hrepr : (∑ r : Fin d, b.repr ⟨x -ᵥ p, hv⟩ r • (b r).1) = x - p := by
        have hval := congr_arg Subtype.val (b.sum_repr ⟨x -ᵥ p, hv⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul, vsub_eq_sub] using hval
      have hxi : x i = p i + ∑ r : Fin d, b.repr ⟨x -ᵥ p, hv⟩ r • (b r).1 i := by
        have hi : ∑ r : Fin d, b.repr ⟨x -ᵥ p, hv⟩ r • (b r).1 i = x i - p i := by
          simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hrepr i
        rw [hi]
        abel
      rw [hxi]
      refine E₀.add_mem (Submodule.subset_span (Or.inl ⟨i, rfl⟩)) ?_
      refine E₀.sum_mem fun r _ ↦ E₀.smul_mem _ ?_
      exact Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨r, i, rfl⟩))
    let m : ℕ := Module.finrank ℝ E₀
    let u : Module.Basis (Fin m) ℝ E₀ := Module.finBasis ℝ E₀
    have hex : ∀ j : Fin m, ∃ g : StrongDual ℝ H, ∀ y : E₀, g y = u.coord j y := by
      intro j
      let f : StrongDual ℝ E₀ :=
        { toLinearMap := u.coord j
          cont := (u.coord j).continuous_of_finiteDimensional }
      obtain ⟨g, hg, _⟩ := exists_extension_norm_eq E₀ f
      exact ⟨g, hg⟩
    choose g hg using hex
    let Φ : H →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun j ↦ (g j).toLinearMap
    have hΦ_cont : Continuous Φ := continuous_pi fun j ↦ (g j).continuous
    have hΦ_meas : Measurable Φ := hΦ_cont.measurable
    let Φ_pi : (Fin k → H) →ₗ[ℝ] (Fin k → Fin m → ℝ) :=
      LinearMap.pi fun i ↦ Φ.comp (LinearMap.proj i)
    have hΦ_pi_meas : Measurable Φ_pi :=
      measurable_pi_iff.mpr fun i ↦ hΦ_meas.comp (measurable_pi_apply i)
    let A' : AffineSubspace ℝ (Fin k → Fin m → ℝ) := A.map Φ_pi.toAffineMap
    have _ : FiniteDimensional ℝ A'.direction := by
      dsimp [A']
      rw [AffineSubspace.map_direction]
      exact inferInstanceAs (FiniteDimensional ℝ (A.direction.map Φ_pi))
    have hA'_meas : MeasurableSet (A' : Set (Fin k → Fin m → ℝ)) :=
      (AffineSubspace.isClosed_of_finiteDimensional A').measurableSet
    have hE₀_meas : MeasurableSet (E₀ : Set H) :=
      (Submodule.isClosed_of_finiteDimensional E₀).measurableSet
    have hpiE₀_meas : MeasurableSet (Set.univ.pi fun _ : Fin k ↦ (E₀ : Set H)) :=
      MeasurableSet.univ_pi fun _ ↦ hE₀_meas
    have hEq : (A : Set (Fin k → H)) =
        (Set.univ.pi fun _ : Fin k ↦ (E₀ : Set H)) ∩
          Φ_pi ⁻¹' (A' : Set (Fin k → Fin m → ℝ)) := by
      ext x
      refine ⟨fun hx ↦ ⟨fun i _ ↦ hA_sub x hx i, ⟨x, hx, rfl⟩⟩, ?_⟩
      rintro ⟨hxE, ⟨y, hyA, hyx⟩⟩
      have hxy : x = y := by
        ext i
        have hxi : x i ∈ E₀ := hxE i trivial
        have hyi : y i ∈ E₀ := hA_sub y hyA i
        have hcoord : ∀ j : Fin m, u.coord j ⟨x i, hxi⟩ = u.coord j ⟨y i, hyi⟩ := by
          intro j
          have hij : g j (y i) = g j (x i) := by
            simpa [Φ_pi, Φ] using congr_fun (congr_fun hyx i) j
          exact (hg j ⟨x i, hxi⟩).symm.trans (hij.symm.trans (hg j ⟨y i, hyi⟩))
        have hsub : (⟨x i, hxi⟩ : E₀) = ⟨y i, hyi⟩ := by
          rw [← u.sum_repr ⟨x i, hxi⟩, ← u.sum_repr ⟨y i, hyi⟩]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change u.coord j ⟨x i, hxi⟩ • u j = u.coord j ⟨y i, hyi⟩ • u j
          rw [hcoord j]
        exact congr_arg Subtype.val hsub
      rwa [hxy]
    rw [hEq]
    exact hpiE₀_meas.inter (hΦ_pi_meas hA'_meas)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact MeasurableSet.empty

/-- **Appendix B (repaired statement)** of `arXiv:2502.18908`: if `Q` is a `σ`-finite Borel
measure on a real normed space `H` assigning measure zero to every finite-dimensional affine
subspace of `H`, then for every `k ≥ 1` and every finite-dimensional affine subspace `A` of
`Fin k → H`, `(Measure.pi (fun _ : Fin k ↦ Q)) A = 0`. -/
theorem measure_pi_eq_zero_of_finiteDimensional_affineSubspace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (Q : Measure H) [SigmaFinite Q]
    (hQ : ∀ F : AffineSubspace ℝ H, FiniteDimensional ℝ F.direction → Q (F : Set H) = 0) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ A : AffineSubspace ℝ (Fin k → H),
      FiniteDimensional ℝ A.direction →
      Measure.pi (fun _ : Fin k ↦ Q) (A : Set (Fin k → H)) = 0
  | 0, hk, _, _ => by omega
  | 1, _, A, hA_fin => by
    rw [measure_pi_fin_one_eq_map]
    let constMap : H →ᵃ[ℝ] (Fin 1 → H) :=
      { toFun := fun (x : H) (_ : Fin 1) ↦ x
        linear := LinearMap.pi fun _ ↦ LinearMap.id
        map_vadd' := fun _ _ ↦ rfl }
    have hmeas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    let F : AffineSubspace ℝ H := A.comap constMap
    have hpre : ((fun (x : H) (_ : Fin 1) ↦ x) ⁻¹' (A : Set (Fin 1 → H))) = (F : Set H) := rfl
    rw [Measure.map_apply hmeas (measurableSet_of_finiteDimensional_affineSubspace A),
      hpre]
    have hF_dir : F.direction ≤ A.direction.comap constMap.linear := by
      intro v hv
      by_cases hv0 : v = 0
      · subst hv0; exact Submodule.zero_mem _
      have hne : ((F : AffineSubspace ℝ H) : Set H).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hbot : F = ⊥ := AffineSubspace.coe_injective (by simpa using hemp)
        rw [hbot, AffineSubspace.direction_bot] at hv
        exact hv0 hv
      obtain ⟨pt, hpt⟩ := hne
      have h1 : constMap (v +ᵥ pt) ∈ A := AffineSubspace.vadd_mem_of_mem_direction hv hpt
      have h2 : constMap pt ∈ A := hpt
      have hsub := AffineSubspace.vsub_mem_direction h1 h2
      rwa [AffineMap.map_vadd, vadd_vsub] at hsub
    have hinj : Function.Injective constMap.linear := fun x₁ x₂ h ↦ congr_fun h 0
    have hfinF : FiniteDimensional ℝ F.direction :=
      FiniteDimensional.of_injective
        ((constMap.linear.comp (Submodule.subtype F.direction)).codRestrict A.direction
          fun c ↦ hF_dir c.2)
        (fun a b hab ↦ Subtype.ext (hinj (congr_arg Subtype.val hab)))
    exact hQ F hfinF
  | k + 2, _, A, hA_fin => by
    rw [measure_pi_finSucc_apply Q (measurableSet_of_finiteDimensional_affineSubspace A)]
    have hslice : ∀ y : H,
        Measure.pi (fun _ : Fin (k + 1) ↦ Q)
          {x : Fin (k + 1) → H | Fin.snoc x y ∈ (A : Set (Fin (k + 2) → H))} = 0 := by
      intro y
      let B : AffineSubspace ℝ (Fin (k + 1) → H) := A.comap (snocRightAffineMap y)
      change Measure.pi (fun _ : Fin (k + 1) ↦ Q) (B : Set (Fin (k + 1) → H)) = 0
      have hfinB : FiniteDimensional ℝ B.direction :=
        FiniteDimensional.of_injective
          (((@snocRightAffineMap H _ _ (k + 1) (0 : H)).linear.comp
            (Submodule.subtype B.direction)).codRestrict
            A.direction fun c ↦ direction_comap_snocRight_le A y c.2)
          (fun a b hab ↦ Subtype.ext (snocRightLinear_injective (congr_arg Subtype.val hab)))
      exact measure_pi_eq_zero_of_finiteDimensional_affineSubspace Q hQ (by omega) B hfinB
    rw [lintegral_congr fun y ↦ hslice y]
    exact lintegral_zero

/-- **Appendix C (abstract measurable-space version)**: if `Q` is a `σ`-finite measure on a real
vector space `H` assigning measure zero to every strict affine subspace of `H`, then for every
`k ≥ 1` and every measurable strict affine subspace `A` of `Fin k → H`,
`(Measure.pi (fun _ : Fin k ↦ Q)) A = 0`. -/
theorem measure_pi_eq_zero_of_strict_affineSubspace_of_measurable
    {H : Type*} [AddCommGroup H] [Module ℝ H] [MeasurableSpace H]
    (Q : Measure H) [SigmaFinite Q]
    (hQ : ∀ F : AffineSubspace ℝ H, F ≠ ⊤ → Q (F : Set H) = 0) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ A : AffineSubspace ℝ (Fin k → H),
      MeasurableSet (A : Set (Fin k → H)) → A ≠ ⊤ →
      Measure.pi (fun _ : Fin k ↦ Q) (A : Set (Fin k → H)) = 0
  | 0, hk, _, _, _ => by omega
  | 1, _, A, hA_meas, hA_ne => by
    rw [measure_pi_fin_one_eq_map]
    let constMap : H →ᵃ[ℝ] (Fin 1 → H) :=
      { toFun := fun (x : H) (_ : Fin 1) ↦ x
        linear := LinearMap.pi fun _ ↦ LinearMap.id
        map_vadd' := fun _ _ ↦ rfl }
    have hmeas : Measurable (fun (x : H) (_ : Fin 1) ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    let F : AffineSubspace ℝ H := A.comap constMap
    have hpre : ((fun (x : H) (_ : Fin 1) ↦ x) ⁻¹' (A : Set (Fin 1 → H))) = (F : Set H) := rfl
    rw [Measure.map_apply hmeas hA_meas, hpre]
    have hF_ne : F ≠ ⊤ := by
      intro htop
      apply hA_ne
      rw [AffineSubspace.ext_iff, AffineSubspace.top_coe, Set.eq_univ_iff_forall]
      intro z
      have hz0 : z 0 ∈ F := by rw [htop]; trivial
      have heq : constMap (z 0) = z := funext fun i ↦ by
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        rfl
      rw [← heq]
      exact hz0
    exact hQ F hF_ne
  | k + 2, _, A, hA_meas, hA_ne => by
    rw [measure_pi_finSucc_apply Q hA_meas]
    let α : Set H := {y : H | A.comap (snocRightAffineMap y) = ⊤}
    have hspan_ne : affineSpan ℝ α ≠ ⊤ := by
      intro htop
      apply hA_ne
      rw [AffineSubspace.ext_iff, AffineSubspace.top_coe, Set.eq_univ_iff_forall]
      intro z
      have hsub : α ⊆ (A.comap (snocLeftAffineMap (Fin.init z)) : Set H) := by
        intro y hy
        have htop_y : A.comap (snocRightAffineMap y) = ⊤ := hy
        have hmem_y : Fin.init z ∈ A.comap (snocRightAffineMap y) := by rw [htop_y]; trivial
        exact hmem_y
      have hle : affineSpan ℝ α ≤ A.comap (snocLeftAffineMap (Fin.init z)) :=
        affineSpan_le_of_subset_coe hsub
      have hz_last : z (Fin.last (k + 1)) ∈ A.comap (snocLeftAffineMap (Fin.init z)) :=
        hle (by rw [htop]; trivial)
      change Fin.snoc (Fin.init z) (z (Fin.last (k + 1))) ∈ A at hz_last
      rwa [Fin.snoc_init_self] at hz_last
    have hα_null : Q α = 0 :=
      measure_mono_null (subset_affineSpan ℝ α) (hQ (affineSpan ℝ α) hspan_ne)
    have hae : ∀ᵐ y ∂Q,
        Measure.pi (fun _ : Fin (k + 1) ↦ Q) {x : Fin (k + 1) → H | Fin.snoc x y ∈ A} = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hα_null] with y hy
      have hy_ne : A.comap (snocRightAffineMap y) ≠ ⊤ := hy
      have hmeas_y : MeasurableSet ((A.comap (snocRightAffineMap y) :
          AffineSubspace ℝ (Fin (k + 1) → H)) : Set (Fin (k + 1) → H)) :=
        (measurable_snocProd.comp (measurable_id.prodMk measurable_const)) hA_meas
      exact measure_pi_eq_zero_of_strict_affineSubspace_of_measurable Q hQ (by omega)
        (A.comap (snocRightAffineMap y)) hmeas_y hy_ne
    exact lintegral_eq_zero_of_ae_eq_zero hae

/-- On any infinite-dimensional real vector space `H`, any measure `Q` vanishing on every strict
affine subspace of `H` must be the zero measure `Q = 0` (via a countable ascending union of
proper subspaces obtained by omitting tails of a countably infinite subset of a Hamel basis). -/
theorem measure_eq_zero_of_strict_affineSubspace_eq_zero
    {H : Type*} [AddCommGroup H] [Module ℝ H] [MeasurableSpace H]
    (hH : ¬ FiniteDimensional ℝ H)
    (Q : Measure H)
    (hQ : ∀ F : AffineSubspace ℝ H, F ≠ ⊤ → Q (F : Set H) = 0) :
    Q = 0 := by
  let b := Module.Basis.ofVectorSpace ℝ H
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) := by
    by_contra hnot
    have : Finite (Module.Basis.ofVectorSpaceIndex ℝ H) := not_infinite_iff_finite.mp hnot
    let : Fintype (Module.Basis.ofVectorSpaceIndex ℝ H) := Fintype.ofFinite _
    exact hH (Module.Finite.of_basis b)
  let f : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℝ H := Infinite.natEmbedding _
  let S : ℕ → Set (Module.Basis.ofVectorSpaceIndex ℝ H) :=
    fun n ↦ {i | ∀ m : ℕ, n ≤ m → i ≠ f m}
  let W : ℕ → Submodule ℝ H := fun n ↦ Submodule.span ℝ (b '' S n)
  have hW_ne : ∀ n : ℕ, (W n).toAffineSubspace ≠ ⊤ := by
    intro n htop
    have hmem : b (f n) ∈ W n := by
      change b (f n) ∈ (W n).toAffineSubspace
      rw [htop]
      trivial
    have hnot : b (f n) ∉ W n := by
      refine b.linearIndependent.notMem_span_image ?_
      intro hmemS
      exact hmemS n le_rfl rfl
    exact hnot hmem
  have hcover : (⋃ n : ℕ, (W n : Set H)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    let s := (b.repr x).support
    let t := s.preimage f (fun a _ c _ h ↦ f.injective h)
    let N : ℕ := t.sup id + 1
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem (W N) fun i hi ↦ Submodule.smul_mem (W N) _ ?_
    refine Submodule.subset_span ⟨i, ?_, rfl⟩
    intro m hm him
    have hfm : f m ∈ s := him ▸ hi
    have hm_mem : m ∈ t := Finset.mem_preimage.mpr hfm
    have hm_le : m ≤ t.sup id := Finset.le_sup (f := id) hm_mem
    omega
  have hQ_univ : Q Set.univ = 0 := by
    rw [← hcover]
    exact measure_iUnion_null fun n ↦ hQ (W n).toAffineSubspace (hW_ne n)
  exact Measure.measure_univ_eq_zero.mp hQ_univ

/-- **Appendix C** of `arXiv:2502.18908`: if `Q` is a `σ`-finite Borel measure on a real normed
space `H` assigning measure zero to every strict affine subspace of `H`, then for every `k ≥ 1`
and every strict affine subspace `A` of `Fin k → H`, `(Measure.pi (fun _ : Fin k ↦ Q)) A = 0`
(without any extra `MeasurableSet A` hypothesis). -/
theorem measure_pi_eq_zero_of_strict_affineSubspace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (Q : Measure H) [SigmaFinite Q]
    (hQ : ∀ F : AffineSubspace ℝ H, F ≠ ⊤ → Q (F : Set H) = 0) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ A : AffineSubspace ℝ (Fin k → H),
      A ≠ ⊤ →
      Measure.pi (fun _ : Fin k ↦ Q) (A : Set (Fin k → H)) = 0 := by
  intro k hk A hA_ne
  by_cases hH : FiniteDimensional ℝ H
  · have : FiniteDimensional ℝ H := hH
    have : FiniteDimensional ℝ (Fin k → H) := inferInstance
    have : FiniteDimensional ℝ A.direction := inferInstance
    exact measure_pi_eq_zero_of_strict_affineSubspace_of_measurable Q hQ hk A
      (measurableSet_of_finiteDimensional_affineSubspace A) hA_ne
  · have hQ0 : Q = 0 := measure_eq_zero_of_strict_affineSubspace_eq_zero hH Q hQ
    subst hQ0
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hpi_univ : Measure.pi (fun _ : Fin k ↦ (0 : Measure H)) Set.univ = 0 := by
      rw [Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp)
    exact measure_mono_null (Set.subset_univ _) hpi_univ

end AffineSlices

section AppendixBCounterexample

open MeasureTheory

/-- Raw coordinate sequence `(t / 2) ^ (n + 1 - shift)` for `n ≥ shift` (clamped to `t ∈ [0, 1]`)
and `0` for `n < shift`. -/
private noncomputable def l2MomentRaw (shift : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if n < shift then 0 else (min (max t 0) 1 / 2) ^ (n + 1 - shift)

private lemma l2MomentRaw_memℓp (shift : ℕ) (t : ℝ) : Memℓp (l2MomentRaw shift t) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  simp only [ENNReal.toReal_ofNat]
  have hgeom : Summable fun n : ℕ ↦ ((1 : ℝ) / 4) ^ (n + 1 - shift) := by
    rw [← summable_nat_add_iff shift]
    have h1 : Summable fun m : ℕ ↦ ((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ((1 : ℝ) / 4)
    refine h1.congr fun m ↦ ?_
    have hexp : m + shift + 1 - shift = m + 1 := by omega
    rw [hexp, pow_succ]
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n < shift
  · simp [l2MomentRaw, hn]
  · simp only [l2MomentRaw, hn, ↓reduceIte, Real.norm_eq_abs]
    have hu0 : 0 ≤ min (max t 0) 1 / 2 := by
      have : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
      linarith
    have hu1 : min (max t 0) 1 / 2 ≤ 1 / 2 := by
      have : min (max t 0) 1 ≤ 1 := min_le_right _ 1
      linarith
    rw [abs_of_nonneg (pow_nonneg hu0 _)]
    calc ((min (max t 0) 1 / 2) ^ (n + 1 - shift)) ^ (2 : ℝ)
        = ((min (max t 0) 1 / 2) ^ (n + 1 - shift)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ = ((min (max t 0) 1 / 2) ^ (2 : ℕ)) ^ (n + 1 - shift) := by
          rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((1 / 2 : ℝ) ^ (2 : ℕ)) ^ (n + 1 - shift) := by gcongr
      _ = ((1 : ℝ) / 4) ^ (n + 1 - shift) := by norm_num

/-- Shifted moment curve `t ↦ (0, ..., 0, t/2, (t/2)^2, ...)` in the infinite-dimensional real
Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2MomentVec (shift : ℕ) (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨l2MomentRaw shift t, l2MomentRaw_memℓp shift t⟩

@[simp]
theorem l2MomentVec_apply_lt {shift n : ℕ} (hn : n < shift) (t : ℝ) :
    l2MomentVec shift t n = 0 := by
  simp [l2MomentVec, l2MomentRaw, hn]

@[simp]
theorem l2MomentVec_apply_of_mem_Icc {shift : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    l2MomentVec shift t (shift + m) = (t / 2) ^ (m + 1) := by
  have hcl : min (max t 0) 1 = t := by rw [max_eq_left ht.1, min_eq_left ht.2]
  have hlt : ¬ shift + m < shift := Nat.not_lt.mpr (Nat.le_add_right shift m)
  have hexp : shift + m + 1 - shift = m + 1 := by omega
  simp [l2MomentVec, l2MomentRaw, hlt, hcl, hexp]

theorem continuous_l2MomentVec (shift : ℕ) : Continuous (l2MomentVec shift) := by
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let approx : ℕ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun N t ↦
    ∑ n ∈ Finset.range N, lp.single 2 n (l2MomentRaw shift t n)
  have hcont : ∀ N : ℕ, Continuous (approx N) := by
    intro N
    have hterm : ∀ n ∈ Finset.range N,
        Continuous fun t ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (l2MomentRaw shift t n) := by
      intro n _
      have hraw : Continuous (fun t ↦ l2MomentRaw shift t n) := by
        by_cases hn : n < shift
        · simp only [l2MomentRaw, hn, ↓reduceIte]
          exact continuous_const
        · simp only [l2MomentRaw, hn, ↓reduceIte]
          fun_prop
      exact (lp.singleContinuousLinearMap ℝ (E := fun _ : ℕ ↦ ℝ) (p := 2) n).continuous.comp hraw
    fun_prop
  have hunif : TendstoUniformly approx (l2MomentVec shift) Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hgeom_m : Summable fun m : ℕ ↦ ((1 : ℝ) / 4) ^ m :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let C : ℝ := ∑' m : ℕ, ((1 : ℝ) / 4) ^ m
    have htend : Filter.Tendsto (fun N : ℕ ↦ ((1 : ℝ) / 4) ^ (N + 1 - shift) * C)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) / 4) ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Filter.Tendsto (fun N : ℕ ↦ ((1 : ℝ) / 4) ^ (N + 1 - shift))
          Filter.atTop (nhds 0) := by
        rw [← Filter.tendsto_add_atTop_iff_nat shift]
        have h2 : Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) / 4) ^ m * ((1 : ℝ) / 4))
            Filter.atTop (nhds 0) := by
          simpa using h0.mul_const ((1 : ℝ) / 4)
        refine h2.congr fun m ↦ ?_
        have hexp : m + shift + 1 - shift = m + 1 := by omega
        rw [hexp, pow_succ]
      simpa using h1.mul_const C
    filter_upwards [Filter.eventually_ge_atTop (a := shift),
      (tendsto_order.mp htend).2 (ε ^ 2) (sq_pos_of_pos hε)] with N hN hsmall t
    rw [dist_comm, dist_eq_norm]
    have hdiff_apply : ∀ n : ℕ, (l2MomentVec shift t - approx N t) n =
        if n < N then 0 else l2MomentRaw shift t n := by
      intro n
      have hsum_ev : (approx N t) n =
          ∑ b ∈ Finset.range N, (lp.single (E := fun _ : ℕ ↦ ℝ) 2 b (l2MomentRaw shift t b)) n := by
        change (lp.coeFnAddMonoidHom (E := fun _ : ℕ ↦ ℝ) 2 (approx N t)) n = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [lp.coeFn_sub, Pi.sub_apply, hsum_ev]
      by_cases hn : n < N
      · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        rw [Finset.sum_eq_single n]
        · simp [lp.single_apply, hn, l2MomentVec]
        · intro b _ hb
          simp [lp.single_apply, Ne.symm hb]
        · intro hnot; exact absurd hmem hnot
      · have hzero : ∑ b ∈ Finset.range N,
            (lp.single (E := fun _ : ℕ ↦ ℝ) 2 b (l2MomentRaw shift t b)) n = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            have hne : n ≠ b :=
              ne_of_gt <| lt_of_lt_of_le
                (Finset.mem_range.mp hb) (Nat.not_lt.mp hn)
            simp [lp.single_apply, hne]
        rw [hzero, sub_zero]
        simp [hn, l2MomentVec]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hsum_sq : Summable fun n : ℕ ↦ ‖(l2MomentVec shift t - approx N t) n‖ ^ (2 : ℝ) := by
      simpa using (l2MomentVec shift t - approx N t).2.summable hp
    have hnorm_sq : ‖l2MomentVec shift t - approx N t‖ ^ (2 : ℝ) ≤
        ((1 : ℝ) / 4) ^ (N + 1 - shift) * C := by
      have htsum_eq : ‖l2MomentVec shift t - approx N t‖ ^ (2 : ℝ) =
          ∑' n : ℕ, ‖(l2MomentVec shift t - approx N t) n‖ ^ (2 : ℝ) := by
        simpa using lp.norm_rpow_eq_tsum hp (l2MomentVec shift t - approx N t)
      rw [htsum_eq, ← Summable.sum_add_tsum_nat_add N hsum_sq]
      have hhead : ∑ i ∈ Finset.range N, ‖(l2MomentVec shift t - approx N t) i‖ ^ (2 : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [hdiff_apply i, Finset.mem_range.mp hi]
      rw [hhead, zero_add]
      have htail_maj :
          Summable fun m : ℕ ↦ ((1 : ℝ) / 4) ^ (N + 1 - shift) * ((1 : ℝ) / 4) ^ m :=
        hgeom_m.mul_left _
      calc ∑' m : ℕ, ‖(l2MomentVec shift t - approx N t) (m + N)‖ ^ (2 : ℝ)
          ≤ ∑' m : ℕ,
              ((1 : ℝ) / 4) ^ (N + 1 - shift) * ((1 : ℝ) / 4) ^ m := by
            refine (hsum_sq.comp_injective (add_left_injective N)).tsum_le_tsum (fun m ↦ ?_)
              htail_maj
            have hge : ¬ m + N < N := Nat.not_lt.mpr (Nat.le_add_left N m)
            have hge_s : ¬ m + N < shift := Nat.not_lt.mpr (le_trans hN (Nat.le_add_left N m))
            rw [hdiff_apply (m + N)]
            simp only [hge, ↓reduceIte, l2MomentRaw, hge_s, Real.norm_eq_abs]
            have hu0 : 0 ≤ min (max t 0) 1 / 2 := by
              have : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
              linarith
            have hu1 : min (max t 0) 1 / 2 ≤ 1 / 2 := by
              have : min (max t 0) 1 ≤ 1 := min_le_right _ 1
              linarith
            rw [abs_of_nonneg (pow_nonneg hu0 _)]
            have hexp : m + N + 1 - shift = (N + 1 - shift) + m := by omega
            calc ((min (max t 0) 1 / 2) ^ (m + N + 1 - shift)) ^ (2 : ℝ)
                = ((min (max t 0) 1 / 2) ^ (m + N + 1 - shift)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
              _ = ((min (max t 0) 1 / 2) ^ (2 : ℕ)) ^ (m + N + 1 - shift) := by
                  rw [← pow_mul, mul_comm, pow_mul]
              _ ≤ ((1 / 2 : ℝ) ^ (2 : ℕ)) ^ (m + N + 1 - shift) := by gcongr
              _ = ((1 : ℝ) / 4) ^ ((N + 1 - shift) + m) := by rw [hexp]; norm_num
              _ = ((1 : ℝ) / 4) ^ (N + 1 - shift) * ((1 : ℝ) / 4) ^ m := pow_add _ _ _
        _ = ((1 : ℝ) / 4) ^ (N + 1 - shift) * C := tsum_mul_left
    have hlt_sq : ‖approx N t - l2MomentVec shift t‖ ^ (2 : ℕ) < ε ^ (2 : ℕ) := by
      rw [norm_sub_rev]
      have hnorm_nat : ‖l2MomentVec shift t - approx N t‖ ^ (2 : ℕ) ≤
          ((1 : ℝ) / 4) ^ (N + 1 - shift) * C := by
        simpa [Real.rpow_natCast] using hnorm_sq
      exact lt_of_le_of_lt hnorm_nat hsmall
    nlinarith [norm_nonneg (approx N t - l2MomentVec shift t)]
  exact hunif.continuous (Filter.Eventually.of_forall hcont).frequently

/-- Borel probability measure on `lp (fun _ : ℕ ↦ ℝ) 2` obtained by pushing forward the Lebesgue
measure on `[0, 1]` along the shifted moment curve `l2MomentVec shift`. -/
noncomputable def l2MomentMeasure (shift : ℕ) :
    @Measure (lp (fun _ : ℕ ↦ ℝ) 2) (borel (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  @Measure.map ℝ (lp (fun _ : ℕ ↦ ℝ) 2) _ (borel _) (l2MomentVec shift)
    (volume.restrict (Set.Icc (0 : ℝ) 1))

theorem l2MomentMeasure_eq_map (shift : ℕ) :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
    l2MomentMeasure shift =
      Measure.map (l2MomentVec shift) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by rfl

theorem isProbabilityMeasure_l2MomentMeasure (shift : ℕ) :
    @IsProbabilityMeasure _ (borel _) (l2MomentMeasure shift) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  refine ⟨?_⟩
  rw [l2MomentMeasure,
    Measure.map_apply (continuous_l2MomentVec shift).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]
  simp

/-- Existence of a nonzero linear functional vanishing on any proper subspace of `Fin n → ℝ`. -/
private lemma exists_nonzero_annihilator_fin {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (hW : Module.finrank ℝ W < n) :
    ∃ c : Fin n → ℝ, (∃ j₀ : Fin n, c j₀ ≠ 0) ∧
      ∀ y ∈ W, ∑ j : Fin n, c j * y j = 0 := by
  let m : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin m) ℝ W := Module.finBasis ℝ W
  let M : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i ↦ ∑ j : Fin n, ((b i : Fin n → ℝ) j) • LinearMap.proj j
  have hrank_sum := LinearMap.finrank_range_add_finrank_ker M
  have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hrange_le : Module.finrank ℝ (LinearMap.range M) ≤ m := by
    calc Module.finrank ℝ (LinearMap.range M)
        ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le (LinearMap.range M)
      _ = m := by simp
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M) := by omega
  have hker_ne_bot : LinearMap.ker M ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
  refine ⟨c, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    exact hc_ne (funext hall)
  · intro y hy
    have hy_repr := b.sum_repr ⟨y, hy⟩
    have hy_eq : y = ∑ i : Fin m, b.repr ⟨y, hy⟩ i • (b i : Fin n → ℝ) := by
      have hval : (⟨y, hy⟩ : W).1 = (∑ i : Fin m, b.repr ⟨y, hy⟩ i • b i : W).1 :=
        congr_arg Subtype.val hy_repr.symm
      rw [Submodule.coe_sum] at hval
      exact hval
    have hMc : ∀ i : Fin m, ∑ j : Fin n, c j * (b i : Fin n → ℝ) j = 0 := by
      intro i
      have hi := congr_fun (LinearMap.mem_ker.mp hc_mem) i
      simpa [M, mul_comm] using hi
    calc ∑ j : Fin n, c j * y j
        = ∑ j : Fin n, c j * (∑ i : Fin m, b.repr ⟨y, hy⟩ i * (b i : Fin n → ℝ) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [hy_eq]
          rw [Finset.sum_apply]
          simp
      _ = ∑ i : Fin m, b.repr ⟨y, hy⟩ i * (∑ j : Fin n, c j * (b i : Fin n → ℝ) j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [hMc]

/-- Helper with an opaque linear projection `proj : H →ₗ[ℝ] (Fin (d + 1) → ℝ)` so `whnf` never
unfolds `lp` when projecting `F.direction`. -/
private lemma l2MomentMeasure_affineSubspace_aux {H : Type*} [AddCommGroup H] [Module ℝ H]
    (d : ℕ) (γ : ℝ → H) (proj : H →ₗ[ℝ] (Fin (d + 1) → ℝ))
    (hγ_coord : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ j : Fin (d + 1),
      proj (γ t) j = (t / 2) ^ (j.val + 1))
    (F : AffineSubspace ℝ H) [FiniteDimensional ℝ F.direction]
    (hF_rank : Module.finrank ℝ F.direction ≤ d) :
    volume ((γ ⁻¹' (F : Set H)) ∩ Set.Icc (0 : ℝ) 1) = 0 := by
  by_cases hF_nonempty : (F : Set H).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hF_nonempty
    let W : Submodule ℝ (Fin (d + 1) → ℝ) := F.direction.map proj
    have hW_finrank : Module.finrank ℝ W < d + 1 :=
      lt_of_le_of_lt (Submodule.finrank_map_le proj F.direction) (Nat.lt_succ_of_le hF_rank)
    obtain ⟨c, ⟨j₀, hj₀⟩, hc_orth⟩ := exists_nonzero_annihilator_fin W hW_finrank
    let c₀ : ℝ := ∑ j : Fin (d + 1), c j * proj x₀ j
    let a : Fin (d + 1) → ℝ := fun j ↦ c j * (1 / 2 : ℝ) ^ (j.val + 1)
    let P : Polynomial ℝ :=
      - Polynomial.C c₀ + ∑ j : Fin (d + 1), Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hcoeff : P.coeff (j₀.val + 1) = 0 := by rw [hP0]; simp
      have hsum_coeff :
          (∑ j : Fin (d + 1), Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)).coeff (j₀.val + 1) =
          ∑ j : Fin (d + 1), (Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)).coeff (j₀.val + 1) :=
        map_sum (Polynomial.lcoeff ℝ (j₀.val + 1)) _ _
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_zero, zero_add,
        hsum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
      rw [Finset.sum_eq_single j₀] at hcoeff
      · simp only [↓reduceIte, a] at hcoeff
        exact mul_ne_zero hj₀ (pow_ne_zero _ (by norm_num)) hcoeff
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun hval ↦ absurd (Fin.ext (Nat.succ.inj hval.symm)) hj
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    have hsub_roots : (γ ⁻¹' (F : Set H)) ∩ Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | P.eval t = 0} := by
      intro t ⟨htF, htIcc⟩
      have hvsub : γ t -ᵥ x₀ ∈ F.direction := AffineSubspace.vsub_mem_direction htF hx₀
      have hmemW : proj (γ t -ᵥ x₀) ∈ W := Submodule.mem_map_of_mem hvsub
      have hlin := hc_orth (proj (γ t -ᵥ x₀)) hmemW
      have hproj_sub : proj (γ t -ᵥ x₀) = proj (γ t) - proj x₀ := by
        rw [vsub_eq_sub, map_sub]
      rw [hproj_sub] at hlin
      have hsum_eq : ∑ j : Fin (d + 1), c j * (proj (γ t) j) = c₀ := by
        have hsplit : ∑ j : Fin (d + 1), c j * (proj (γ t) - proj x₀) j =
            (∑ j : Fin (d + 1), c j * proj (γ t) j) - c₀ := by
          simp only [c₀, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith [hlin, hsplit]
      have heval_sum :
          (∑ j : Fin (d + 1), Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)).eval t =
          ∑ j : Fin (d + 1), (Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)).eval t :=
        map_sum (Polynomial.evalRingHom t) _ _
      simp only [Set.mem_ofPred_eq, P, Polynomial.eval_add, Polynomial.eval_neg,
        Polynomial.eval_C, heval_sum]
      have hrewrite :
          ∑ j : Fin (d + 1), (Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)).eval t =
          ∑ j : Fin (d + 1), c j * proj (γ t) j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          hγ_coord htIcc j, div_eq_mul_inv, mul_pow]
        simp only [a, one_div]
        ring
      linarith [hsum_eq, hrewrite]
    have hfin_roots : {t : ℝ | P.eval t = 0}.Finite :=
      P.roots.toFinset.finite_toSet.subset fun t ht ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ht)
    exact Set.Finite.measure_zero (hfin_roots.subset hsub_roots) volume
  · rw [Set.not_nonempty_iff_eq_empty] at hF_nonempty
    simp [hF_nonempty]

/-- Every finite-dimensional affine subspace of `lp (fun _ : ℕ ↦ ℝ) 2` has measure zero under
`l2MomentMeasure shift`. -/
theorem l2MomentMeasure_affineSubspace_eq_zero (shift : ℕ)
    (F : AffineSubspace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (hF : FiniteDimensional ℝ F.direction) :
    l2MomentMeasure shift (F : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have hclosed : IsClosed (F : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    AffineSubspace.isClosed_of_finiteDimensional F
  rw [l2MomentMeasure, Measure.map_apply (continuous_l2MomentVec shift).measurable
    hclosed.measurableSet,
    Measure.restrict_apply ((continuous_l2MomentVec shift).measurable hclosed.measurableSet)]
  let d : ℕ := Module.finrank ℝ F.direction
  let proj : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearMap.pi fun j ↦ lp.evalₗ (E := fun _ : ℕ ↦ ℝ) (p := 2) (shift + j.val)
  exact l2MomentMeasure_affineSubspace_aux d (l2MomentVec shift) proj
    (fun ht j ↦ l2MomentVec_apply_of_mem_Icc ht j.val) F le_rfl

/-- The real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional. -/
theorem infiniteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  have hli : LinearIndependent ℝ
      (fun j : Fin (d + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (1 : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hev : (lp.coeFnAddMonoidHom (E := fun _ : ℕ ↦ ℝ) 2
        (∑ j : Fin (d + 1), g j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.val (1 : ℝ))) i.val = 0 := by
      rw [hg]; rfl
    rw [map_sum, Finset.sum_apply] at hev
    rw [Finset.sum_eq_single i] at hev
    · simpa [lp.single_apply] using hev
    · intro b _ hb
      have hne : i.val ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
      simp [lp.single_apply, hne]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- **Counterexample to the literal wording of Appendix B (`article.tex`, line 309)**:
On the infinite-dimensional real Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2`, the Borel probability
measure `Q = l2MomentMeasure 1` assigns measure `0` to every finite-dimensional affine subspace of
`H`, yet for every `k ≥ 1` there exists a closed strict affine subspace `A` of `Fin k → H` with
`(Measure.pi (fun _ : Fin k ↦ Q)) A = 1` (in particular, `≠ 0`). -/
theorem appendixB_literal_counterexample {k : ℕ} (hk : 1 ≤ k) :
    let : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
    ∃ (Q : Measure (lp (fun _ : ℕ ↦ ℝ) 2))
      (A : AffineSubspace ℝ (Fin k → lp (fun _ : ℕ ↦ ℝ) 2)),
      IsProbabilityMeasure Q ∧
      (∀ F : AffineSubspace ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        FiniteDimensional ℝ F.direction → Q (F : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 0) ∧
      MeasurableSet (A : Set (Fin k → lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      A ≠ ⊤ ∧
      Measure.pi (fun _ : Fin k ↦ Q) (A : Set (Fin k → lp (fun _ : ℕ ↦ ℝ) 2)) = 1 := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel _
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have _ : IsProbabilityMeasure (l2MomentMeasure 1) := isProbabilityMeasure_l2MomentMeasure 1
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let i0 : Fin k := ⟨0, hk⟩
  let W0 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    LinearMap.ker (lp.evalₗ (E := fun _ : ℕ ↦ ℝ) (p := 2) 0)
  let A : AffineSubspace ℝ (Fin k → lp (fun _ : ℕ ↦ ℝ) 2) :=
    (LinearMap.ker ((lp.evalₗ (E := fun _ : ℕ ↦ ℝ) (p := 2) 0).comp
      (LinearMap.proj i0))).toAffineSubspace
  refine ⟨l2MomentMeasure 1, A, inferInstance, l2MomentMeasure_affineSubspace_eq_zero 1, ?_, ?_, ?_⟩
  · have hcoord0 : Measurable (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (p := 2) 0).continuous.measurable
    have hpreA : (A : Set (Fin k → lp (fun _ : ℕ ↦ ℝ) 2)) =
        (fun x : Fin k → lp (fun _ : ℕ ↦ ℝ) 2 ↦ (x i0) 0) ⁻¹' {0} := rfl
    rw [hpreA]
    exact (hcoord0.comp (measurable_pi_apply i0)) (measurableSet_singleton 0)
  · intro htop
    have hz : (fun _ : Fin k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) ∈ A := by
      rw [htop]; trivial
    change ((fun _ : Fin k ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) i0) 0 = 0 at hz
    simp at hz
  · have hW0_closed : IsClosed (W0 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
      isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) (p := 2) 0).continuous continuous_const
    have hQW0 : l2MomentMeasure 1 (W0 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 := by
      rw [l2MomentMeasure, Measure.map_apply (continuous_l2MomentVec 1).measurable
        hW0_closed.measurableSet]
      have hpre : l2MomentVec 1 ⁻¹' (W0 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = Set.univ := by
        ext t
        simp [W0]
      rw [hpre, Measure.restrict_apply_univ]
      simp
    have hsub : Set.univ.pi (fun _ : Fin k ↦ (W0 : Set (lp (fun _ : ℕ ↦ ℝ) 2))) ⊆
        (A : Set (Fin k → lp (fun _ : ℕ ↦ ℝ) 2)) := by
      intro x hx
      have hx0 : x i0 ∈ W0 := hx i0 trivial
      exact hx0
    refine le_antisymm (measure_mono (Set.subset_univ _) |>.trans (by simp)) ?_
    calc (1 : ℝ≥0∞)
        = ∏ _ : Fin k, l2MomentMeasure 1 (W0 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
          simp [hQW0]
      _ = Measure.pi (fun _ : Fin k ↦ l2MomentMeasure 1)
            (Set.univ.pi (fun _ : Fin k ↦ (W0 : Set (lp (fun _ : ℕ ↦ ℝ) 2)))) :=
          (Measure.pi_pi (fun _ : Fin k ↦ l2MomentMeasure 1) _).symm
      _ ≤ Measure.pi (fun _ : Fin k ↦ l2MomentMeasure 1)
            (A : Set (Fin k → lp (fun _ : ℕ ↦ ℝ) 2)) :=
          measure_mono hsub

end AppendixBCounterexample

section AppendixCWitness

open MeasureTheory

private example :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let A : AffineSubspace ℝ (Fin 2 → ℝ) :=
      (LinearMap.ker ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj 1)).toAffineSubspace
    IsProbabilityMeasure Q ∧ A ≠ ⊤ ∧
      Measure.pi (fun _ : Fin 2 ↦ Q) (A : Set (Fin 2 → ℝ)) = 0 := by
  intro Q A
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q]⟩
  have hQ_strict : ∀ F : AffineSubspace ℝ ℝ, F ≠ ⊤ → Q (F : Set ℝ) = 0 := by
    intro F hF_ne
    by_cases hne : (F : Set ℝ).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hdir : F.direction = ⊥ := by
        by_contra hbot
        have hne0 : Module.finrank ℝ F.direction ≠ 0 :=
          fun hz ↦ hbot (Submodule.finrank_eq_zero.mp hz)
        have hle : Module.finrank ℝ F.direction ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le F.direction
        have htop_dir : F.direction = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
        apply hF_ne
        rw [AffineSubspace.ext_iff, AffineSubspace.top_coe]
        exact Set.eq_univ_of_forall fun y ↦ by
          have hy : y -ᵥ x₀ ∈ F.direction := by rw [htop_dir]; trivial
          simpa using AffineSubspace.vadd_mem_of_mem_direction hy hx₀
      have hsub : (F : Set ℝ) ⊆ {x₀} := fun y hy ↦ by
        have hmem : y -ᵥ x₀ ∈ F.direction := AffineSubspace.vsub_mem_direction hy hx₀
        rw [hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
        simp [hmem]
      exact measure_mono_null hsub (by simp [Q])
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty]
  have hA_ne : A ≠ ⊤ := by
    intro htop
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ A := by rw [htop]; trivial
    simp [A] at hmem
  exact ⟨hQ_prob, hA_ne,
    measure_pi_eq_zero_of_strict_affineSubspace Q hQ_strict (by omega) A hA_ne⟩

end AppendixCWitness

end

end Papers.arxiv_2502_18908
