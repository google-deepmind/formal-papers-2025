module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.GroupTheory.FreeGroup.SchreierRank

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.ULift
import Mathlib.GroupTheory.Finiteness
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.Algebra.MonoidAlgebra.Augmentation

/-!
# Free Group Cohomology Trivialization and Schreier Kernel Rank Bridges

Provides free-group cohomology trivialization and Schreier kernel rank bridges for
`Papers.arxiv_2505_01826` under standard Lean axioms, built via a private Fox differential
calculus and length-$1$ projective resolution using `MonoidAlgebra.augmentation` from
`TauCeti.Algebra.MonoidAlgebra.Augmentation` and `PaperLib.GroupTheory.FreeGroup.SchreierRank`.

## Main declarations

* `freeGroup_exists_normalized_coboundary_ker_eq_one`: normalized $3$-cochain trivialization of
  the pullback of a normalized $4$-cocycle along $\rho : \mathrm{FreeGroup}\,\alpha \to Q$ whose
  restriction to $\ker(\rho)$ is identically $1$.
* `freeGroup_rank_ker_of_surjective_finite`: Schreier kernel rank formula
  $\mathrm{rank}(\ker \rho) = |Q|(n - 1) + 1$ for a surjection
  $\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ ($n \ge 1$) onto a finite group $Q$.
* `freeGroup_kerMulEquivFreeGroupFin`: free-group isomorphism
  $\ker(\rho) \simeq^* \mathrm{FreeGroup}(\mathrm{Fin}(|Q|(n - 1) + 1))$.
-/

public section

noncomputable section

universe u uM uQ uα

namespace Papers.arxiv_2505_01826

section FoxCalculus

private structure FoxSemidirect (α : Type*) where
  deriv : MonoidAlgebra ℤ (FreeGroup α)
  word : FreeGroup α

private lemma foxSemidirect_ext {α : Type*} {a b : FoxSemidirect α}
    (hd : a.deriv = b.deriv) (hw : a.word = b.word) : a = b := by
  cases a; cases b; congr

private instance instGroupFoxSemidirect {α : Type*} : Group (FoxSemidirect α) where
  one := ⟨0, 1⟩
  mul a b := ⟨a.deriv + MonoidAlgebra.of ℤ (FreeGroup α) a.word * b.deriv, a.word * b.word⟩
  inv a := ⟨-(MonoidAlgebra.of ℤ (FreeGroup α) a.word⁻¹ * a.deriv), a.word⁻¹⟩
  mul_assoc a b c := by
    refine foxSemidirect_ext ?_ (mul_assoc _ _ _)
    change (a.deriv + MonoidAlgebra.of ℤ (FreeGroup α) a.word * b.deriv) +
        MonoidAlgebra.of ℤ (FreeGroup α) (a.word * b.word) * c.deriv =
      a.deriv + MonoidAlgebra.of ℤ (FreeGroup α) a.word *
        (b.deriv + MonoidAlgebra.of ℤ (FreeGroup α) b.word * c.deriv)
    simp only [_root_.map_mul, mul_add, add_assoc, mul_assoc]
  one_mul a := foxSemidirect_ext
    (by change 0 + MonoidAlgebra.of ℤ (FreeGroup α) 1 * a.deriv = a.deriv
        simp only [_root_.map_one, one_mul, zero_add]) (one_mul _)
  mul_one a := foxSemidirect_ext
    (by change a.deriv + MonoidAlgebra.of ℤ (FreeGroup α) a.word * 0 = a.deriv; simp) (mul_one _)
  inv_mul_cancel a := foxSemidirect_ext (by
    change -(MonoidAlgebra.of ℤ (FreeGroup α) a.word⁻¹ * a.deriv) +
      MonoidAlgebra.of ℤ (FreeGroup α) a.word⁻¹ * a.deriv = 0; simp) (inv_mul_cancel _)

private def foxSemidirectWordHom {α : Type*} : FoxSemidirect α →* FreeGroup α where
  toFun := FoxSemidirect.word
  map_one' := rfl
  map_mul' _ _ := rfl

private def foxSemidirectLift {α : Type*} (i : α) : FreeGroup α →* FoxSemidirect α :=
  FreeGroup.lift fun j ↦ ⟨by classical exact if j = i then 1 else 0, FreeGroup.of j⟩

private lemma foxSemidirectLift_word {α : Type*} (i : α) (w : FreeGroup α) :
    (foxSemidirectLift i w).word = w :=
  DFunLike.congr_fun
    (FreeGroup.ext_hom (foxSemidirectWordHom.comp (foxSemidirectLift i))
      (MonoidHom.id (FreeGroup α)) fun _ ↦ by
        rw [MonoidHom.comp_apply, foxSemidirectLift, FreeGroup.lift_apply_of]; rfl) w

private def foxGroupDeriv {α : Type*} (i : α) (w : FreeGroup α) :
    MonoidAlgebra ℤ (FreeGroup α) :=
  (foxSemidirectLift i w).deriv

private lemma foxGroupDeriv_one {α : Type*} (i : α) : foxGroupDeriv i 1 = 0 := by
  rw [foxGroupDeriv, _root_.map_one]; rfl

private lemma foxGroupDeriv_of_self {α : Type*} (i : α) :
    foxGroupDeriv i (FreeGroup.of i) = 1 := by
  classical
  rw [foxGroupDeriv, foxSemidirectLift, FreeGroup.lift_apply_of]
  simp

private lemma foxGroupDeriv_of_ne {α : Type*} {i j : α} (h : j ≠ i) :
    foxGroupDeriv i (FreeGroup.of j) = 0 := by
  classical
  rw [foxGroupDeriv, foxSemidirectLift, FreeGroup.lift_apply_of]
  simp [h]

private lemma foxGroupDeriv_mul {α : Type*} (i : α) (h k : FreeGroup α) :
    foxGroupDeriv i (h * k) =
      foxGroupDeriv i h + MonoidAlgebra.of ℤ (FreeGroup α) h * foxGroupDeriv i k := by
  rw [foxGroupDeriv, _root_.map_mul]
  change (foxSemidirectLift i h).deriv + MonoidAlgebra.of ℤ (FreeGroup α)
    (foxSemidirectLift i h).word * (foxSemidirectLift i k).deriv = _
  rw [foxSemidirectLift_word]; rfl

private lemma foxGroupDeriv_inv {α : Type*} (i : α) (r : FreeGroup α) :
    foxGroupDeriv i r⁻¹ = -MonoidAlgebra.of ℤ (FreeGroup α) r⁻¹ * foxGroupDeriv i r := by
  rw [foxGroupDeriv, _root_.map_inv]
  change -(MonoidAlgebra.of ℤ (FreeGroup α) (foxSemidirectLift i r).word⁻¹ *
    (foxSemidirectLift i r).deriv) = _
  rw [foxSemidirectLift_word, neg_mul]; rfl

private lemma exists_finset_foxGroupDeriv_eq_zero {α : Type*} (w : FreeGroup α) :
    ∃ S : Finset α, ∀ j ∉ S, foxGroupDeriv j w = 0 := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, fun j _ ↦ foxGroupDeriv_one j⟩
  | of i => exact ⟨{i}, fun j hj ↦ foxGroupDeriv_of_ne (Finset.notMem_singleton.mp hj).symm⟩
  | inv_of i ih =>
    rcases ih with ⟨S, hS⟩
    exact ⟨S, fun j hj ↦ by rw [foxGroupDeriv_inv, hS j hj, mul_zero]⟩
  | mul u v ihu ihv =>
    rcases ihu with ⟨Su, hSu⟩; rcases ihv with ⟨Sv, hSv⟩
    refine ⟨Su ∪ Sv, fun j hj ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hj
    rw [foxGroupDeriv_mul, hSu j hj.1, hSv j hj.2, mul_zero, add_zero]

private lemma sum_foxGroupDeriv_mul_sub_one_of_subset {α : Type*} (r : FreeGroup α) (S : Finset α)
    (hS : ∀ j ∉ S, foxGroupDeriv j r = 0) :
    (∑ j ∈ S, foxGroupDeriv j r * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) =
      MonoidAlgebra.of ℤ (FreeGroup α) r - 1 := by
  classical
  revert S hS
  induction r using FreeGroup.induction_on with
  | one => intro S _; rw [_root_.map_one, sub_self]; simp [foxGroupDeriv_one]
  | of i =>
    intro S hS
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [foxGroupDeriv_of_ne hji.symm, zero_mul])
        (fun hi' ↦ (hi' hi).elim), foxGroupDeriv_of_self, one_mul]
    · exact absurd (hS i hi) (by rw [foxGroupDeriv_of_self]; exact one_ne_zero)
  | inv_of i ih =>
    intro S hS
    by_cases hi : i ∈ S
    · simp_rw [foxGroupDeriv_inv, mul_assoc, ← Finset.mul_sum]
      rw [ih S fun j hj ↦ foxGroupDeriv_of_ne (ne_of_mem_of_not_mem hi hj),
        mul_sub, neg_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, mul_one]; abel
    · have h := hS i hi
      rw [foxGroupDeriv_inv, foxGroupDeriv_of_self, mul_one, neg_eq_zero,
        MonoidAlgebra.of_apply] at h
      exact absurd (MonoidAlgebra.single_eq_zero.mp h) one_ne_zero
  | mul u v ihu ihv =>
    intro S hS
    obtain ⟨Su, hSu⟩ := exists_finset_foxGroupDeriv_eq_zero u
    obtain ⟨Sv, hSv⟩ := exists_finset_foxGroupDeriv_eq_zero v
    let T := S ∪ Su ∪ Sv
    have hST : S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
    have hSuT : Su ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
    have hSvT : Sv ⊆ T := Finset.subset_union_right
    rw [Finset.sum_subset hST fun j _ hjS ↦ by rw [hS j hjS, zero_mul]]
    simp_rw [foxGroupDeriv_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [ihu T fun j hj ↦ hSu j fun h ↦ hj (hSuT h),
      ihv T fun j hj ↦ hSv j fun h ↦ hj (hSvT h), mul_sub, ← _root_.map_mul, mul_one]; abel

end FoxCalculus

section Resolution

open CategoryTheory ZeroObject

private def intCastMonoidAlgebraHom (k α : Type u) [CommRing k] :
    MonoidAlgebra ℤ (FreeGroup α) →+* MonoidAlgebra k (FreeGroup α) :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (MonoidAlgebra k (FreeGroup α)))
    (MonoidAlgebra.of k (FreeGroup α)) fun z _ ↦ Int.cast_commute z _

private lemma intCastMonoidAlgebraHom_of {k α : Type u} [CommRing k] (w : FreeGroup α) :
    intCastMonoidAlgebraHom k α (MonoidAlgebra.of ℤ (FreeGroup α) w) =
      MonoidAlgebra.of k (FreeGroup α) w := by
  simp [intCastMonoidAlgebraHom, MonoidAlgebra.of_apply]

private def foxDerivK {k α : Type u} [CommRing k] (i : α) :
    MonoidAlgebra k (FreeGroup α) →ₗ[k] MonoidAlgebra k (FreeGroup α) :=
  (Finsupp.linearCombination k fun w : FreeGroup α ↦
      intCastMonoidAlgebraHom k α (foxGroupDeriv i w)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private lemma foxDerivK_mul_of_sub_one {k α : Type u} [CommRing k] [DecidableEq α] (i a : α)
    (u : MonoidAlgebra k (FreeGroup α)) :
    foxDerivK i (u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1)) =
      if a = i then u else 0 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy]; split_ifs <;> simp
  | single w c =>
    have hmul : MonoidAlgebra.single w c *
        (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) =
        MonoidAlgebra.single (w * FreeGroup.of a) c - MonoidAlgebra.single w c := by
      rw [mul_sub, mul_one, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]
    have hsing : ∀ x : FreeGroup α, foxDerivK i (MonoidAlgebra.single x c) =
        c • intCastMonoidAlgebraHom k α (foxGroupDeriv i x) := fun x ↦ by simp [foxDerivK]
    rw [hmul, map_sub, hsing, hsing, foxGroupDeriv_mul]
    split_ifs with h
    · subst h; rw [foxGroupDeriv_of_self, mul_one, map_add, intCastMonoidAlgebraHom_of, smul_add,
        add_sub_cancel_left, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul,
        mul_one]
    · rw [foxGroupDeriv_of_ne h, mul_zero, add_zero, sub_self]

private def resolutionAugmentation (k α : Type u) [CommRing k] :
    Rep.leftRegular k (FreeGroup α) ⟶ Rep.trivial k (FreeGroup α) k :=
  Rep.leftRegularHom (Rep.trivial k (FreeGroup α) k) (1 : k)

private lemma resolutionAugmentation_hom_single {k α : Type u} [CommRing k] (g : FreeGroup α)
    (r : k) : (resolutionAugmentation k α).hom (MonoidAlgebra.single g r) = r := by
  rw [resolutionAugmentation, Rep.leftRegularHom_hom_single, Rep.trivial_ρ_apply, smul_eq_mul,
    mul_one]

private def resolutionDiff (k α : Type u) [CommRing k] :
    Rep.free k (FreeGroup α) α ⟶ Rep.leftRegular k (FreeGroup α) :=
  Rep.freeLift k (FreeGroup α) (Rep.leftRegular k (FreeGroup α)) fun a ↦
    MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1

private lemma resolutionDiff_hom_single {k α : Type u} [CommRing k] (a : α)
    (u : MonoidAlgebra k (FreeGroup α)) :
    (resolutionDiff k α).hom (Finsupp.single a u) =
      u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.single_add, map_add, hx, hy, add_mul]
  | single g r =>
    rw [resolutionDiff, Rep.hom_ofHom, Representation.freeLift_single_single]
    change r • (Representation.ofMulAction k (FreeGroup α) (FreeGroup α) g
        (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1)) = _
    simp only [map_sub, MonoidAlgebra.of_apply, MonoidAlgebra.one_def,
      Representation.ofMulAction_single, smul_eq_mul, smul_sub, MonoidAlgebra.smul_single,
      mul_sub, MonoidAlgebra.single_mul_single, mul_one]

private lemma foxDerivK_resolutionDiff {k α : Type u} [CommRing k] (b : α)
    (c : Rep.free k (FreeGroup α) α) : foxDerivK b ((resolutionDiff k α).hom c) = c b := by
  classical
  have happ : (resolutionDiff k α).hom c =
      c.sum fun a u ↦ u * (MonoidAlgebra.of k (FreeGroup α) (FreeGroup.of a) - 1) := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, hx, hy, Finsupp.sum_add_index']
      · intro a; simp
      · intro a u₁ u₂; simp [add_mul]
    | single a u => rw [resolutionDiff_hom_single, Finsupp.sum_single_index (by simp)]
  rw [happ, Finsupp.sum, map_sum]
  by_cases hb : b ∈ c.support
  · rw [Finset.sum_eq_single b]
    · rw [foxDerivK_mul_of_sub_one, ite_eq_left_iff]; exact fun h ↦ absurd rfl h
    · intro a _ hab; rw [foxDerivK_mul_of_sub_one, ite_eq_right_iff]; exact fun h ↦ absurd h hab
    · intro hnb; exact absurd hb hnb
  · rw [Finsupp.notMem_support_iff.mp hb, Finset.sum_eq_zero]
    exact fun a ha ↦ by
      rw [foxDerivK_mul_of_sub_one, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ ha) hb

private lemma resolutionDiff_injective (k α : Type u) [CommRing k] :
    Function.Injective (resolutionDiff k α).hom := by
  intro c₁ c₂ h; refine Finsupp.ext fun b ↦ ?_
  have h1 := congrArg (foxDerivK b) h
  rwa [foxDerivK_resolutionDiff, foxDerivK_resolutionDiff] at h1

private lemma resolutionDiff_comp_resolutionAugmentation (k α : Type u) [CommRing k] :
    resolutionDiff k α ≫ resolutionAugmentation k α = 0 := by
  refine Rep.free_ext k (FreeGroup α) _ _ _ fun a ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (resolutionAugmentation k α).hom ((resolutionDiff k α).hom (Finsupp.single a 1)) = 0
  rw [resolutionDiff_hom_single, one_mul, map_sub, MonoidAlgebra.of_apply, MonoidAlgebra.one_def,
    resolutionAugmentation_hom_single, resolutionAugmentation_hom_single, sub_self]

private lemma exists_resolutionDiff_eq_sub_augmentation (k α : Type u) [CommRing k]
    (u : MonoidAlgebra k (FreeGroup α)) :
    ∃ c : Rep.free k (FreeGroup α) α,
      (resolutionDiff k α).hom c = u - MonoidAlgebra.augmentation k (FreeGroup α) u • 1 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨c₁, hc₁⟩; rcases hy with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, map_add, add_smul]; abel⟩
  | single w r =>
    obtain ⟨S, hS⟩ := exists_finset_foxGroupDeriv_eq_zero w
    let c := ∑ j ∈ S, Finsupp.single j (r • intCastMonoidAlgebraHom k α (foxGroupDeriv j w))
    refine ⟨c, ?_⟩
    have hsum : (resolutionDiff k α).hom c = r • intCastMonoidAlgebraHom k α
        (∑ j ∈ S, foxGroupDeriv j w * (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) := by
      dsimp only [c]
      rw [map_sum (resolutionDiff k α).hom, _root_.map_sum (intCastMonoidAlgebraHom k α),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [resolutionDiff_hom_single, _root_.map_mul, _root_.map_sub, _root_.map_one,
        intCastMonoidAlgebraHom_of, smul_mul_assoc]
    rw [hsum, sum_foxGroupDeriv_mul_sub_one_of_subset w S hS, _root_.map_sub, _root_.map_one,
      intCastMonoidAlgebraHom_of, smul_sub, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, MonoidAlgebra.augmentation_single]

private def resolutionComplex (k α : Type u) [CommRing k] :
    ChainComplex (Rep.{u} k (FreeGroup α)) ℕ :=
  ChainComplex.of
    (fun | 0 => Rep.leftRegular k (FreeGroup α) | 1 => Rep.free k (FreeGroup α) α | _ + 2 => 0)
    (fun | 0 => resolutionDiff k α | _ + 1 => 0)
    (fun n ↦ by rcases n with _ | _ <;> exact Limits.zero_comp)

private lemma resolutionComplex_d_one_zero (k α : Type u) [CommRing k] :
    (resolutionComplex k α).d 1 0 = resolutionDiff k α := by
  dsimp only [resolutionComplex]; exact ChainComplex.of_d _ _ 0

private def resolutionπ (k α : Type u) [CommRing k] :
    resolutionComplex k α ⟶
      (ChainComplex.single₀ (Rep.{u} k (FreeGroup α))).obj (Rep.trivial k (FreeGroup α) k) :=
  ((resolutionComplex k α).toSingle₀Equiv _).symm
    ⟨resolutionAugmentation k α, by
      rw [resolutionComplex_d_one_zero]; exact resolutionDiff_comp_resolutionAugmentation k α⟩

private lemma resolution_quasiIso (k α : Type u) [CommRing k] :
    QuasiIso (resolutionπ k α) where
  quasiIsoAt m := by
    rcases m with _ | _ | m
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      have hf0 : (resolutionπ k α).f 0 = resolutionAugmentation k α :=
        ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
      constructor
      · apply (forget₂ (Rep.{u} k (FreeGroup α)) (ModuleCat.{u} k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]; intro u hu
        let u₀ : MonoidAlgebra k (FreeGroup α) := u
        have hu' : (resolutionAugmentation k α).hom u₀ = 0 := by
          change ((resolutionπ k α).f 0).hom u = 0 at hu; rwa [hf0] at hu
        have heq : (resolutionAugmentation k α).hom u₀ =
            MonoidAlgebra.augmentation k (FreeGroup α) u₀ := by
          induction u₀ using MonoidAlgebra.induction_linear with
          | zero => simp
          | add x y hx hy => rw [map_add, map_add, hx, hy]
          | single g r => rw [resolutionAugmentation_hom_single, MonoidAlgebra.augmentation_single]
        have haug : MonoidAlgebra.augmentation k (FreeGroup α) u₀ = 0 := by
          rw [← heq]; exact hu'
        obtain ⟨c, hc⟩ := exists_resolutionDiff_eq_sub_augmentation k α u₀
        rw [haug, zero_smul, sub_zero] at hc
        refine ⟨c, ?_⟩; change ((resolutionComplex k α).d 1 0).hom c = u₀
        rwa [resolutionComplex_d_one_zero]
      · rw [Rep.epi_iff_surjective]; intro r; let rk : k := r
        refine ⟨MonoidAlgebra.single 1 rk, ?_⟩
        change ((resolutionπ k α).f 0).hom (MonoidAlgebra.single 1 rk) = rk
        rw [hf0]; exact resolutionAugmentation_hom_single 1 rk
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
      apply (forget₂ (Rep.{u} k (FreeGroup α)) (ModuleCat.{u} k)).reflects_exact_of_faithful
      rw [ShortComplex.moduleCat_exact_iff]; intro c hc
      have hc' : (resolutionDiff k α).hom c = 0 := by
        change ((resolutionComplex k α).d 1 0).hom c = 0 at hc
        rwa [resolutionComplex_d_one_zero] at hc
      exact ⟨0, by rw [resolutionDiff_injective k α (hc'.trans (map_zero _).symm), map_zero]; rfl⟩
    · rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..)]
      exact HomologicalComplex.ExactAt.of_isZero (Limits.isZero_zero _)

private lemma isFreeGroup_isZero_groupCohomology_add_two {k G : Type u} [CommRing k] [Group G]
    [IsFreeGroup G] (A : Rep.{u} k G) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 2)) := by
  let res (α : Type u) : ProjectiveResolution (Rep.trivial k (FreeGroup α) k) :=
    { complex := resolutionComplex k α
      projective
        | 0 => inferInstanceAs <| Projective (Rep.leftRegular k (FreeGroup α))
        | 1 => (inferInstance : Projective (Rep.free k (FreeGroup α) α))
        | _ + 2 => Limits.IsZero.projective (Limits.isZero_zero _)
      π := resolutionπ k α
      quasiIso := resolution_quasiIso k α }
  let e := IsFreeGroup.toFreeGroup G
  let B : Rep.{u} k (FreeGroup (IsFreeGroup.Generators G)) := Rep.res e.symm.toMonoidHom A
  have hzB : Limits.IsZero (groupCohomology B (n + 2)) := by
    refine Limits.IsZero.of_iso ?_ (groupCohomologyIso B (n + 2) (res _))
    rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
    refine ShortComplex.exact_of_isZero_X₂ _ ?_
    rw [Limits.IsZero.iff_id_eq_zero]
    ext (x : (res (IsFreeGroup.Generators G)).complex.X (n + 2) ⟶ B)
    have hzX : Limits.IsZero ((res (IsFreeGroup.Generators G)).complex.X (n + 2)) := by
      change Limits.IsZero ((resolutionComplex k (IsFreeGroup.Generators G)).X (n + 2))
      dsimp only [resolutionComplex]; exact Limits.isZero_zero _
    obtain rfl : x = 0 := hzX.eq_of_src _ _; rfl
  exact hzB.of_iso <| groupCohomology.mapIso (A := B) (B := A) e (LinearEquiv.refl k A.V)
    (fun g ↦ by ext x; simp [B]) (n + 2)

end Resolution

section FourCocycleTrivialization

open CategoryTheory

private def mulCoboundary₃ {G M : Type*} [Mul G] [CommGroup M] (η : G → G → M)
    (x y z : G) : M :=
  η y z * (η (x * y) z)⁻¹ * η x (y * z) * (η x y)⁻¹

private def mulCoboundary₄ {G M : Type*} [Mul G] [CommGroup M] (ω : G → G → G → M)
    (x y z w : G) : M :=
  ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z

private lemma mulCoboundary₄_mul {G M : Type*} [Mul G] [CommGroup M] (ω₁ ω₂ : G → G → G → M)
    (x y z w : G) :
    mulCoboundary₄ (fun a b c ↦ ω₁ a b c * ω₂ a b c) x y z w =
      mulCoboundary₄ ω₁ x y z w * mulCoboundary₄ ω₂ x y z w := by
  apply Additive.ofMul.injective; simp only [mulCoboundary₄, ofMul_mul, ofMul_inv]; abel

private lemma mulCoboundary₄_inv {G M : Type*} [Mul G] [CommGroup M] (ω : G → G → G → M)
    (x y z w : G) :
    mulCoboundary₄ (fun a b c ↦ (ω a b c)⁻¹) x y z w = (mulCoboundary₄ ω x y z w)⁻¹ := by
  apply Additive.ofMul.injective; simp only [mulCoboundary₄, ofMul_mul, ofMul_inv]; abel

private lemma mulCoboundary₄_mulCoboundary₃ {G M : Type*} [Semigroup G] [CommGroup M]
    (β : G → G → M) (x y z w : G) : mulCoboundary₄ (mulCoboundary₃ β) x y z w = 1 := by
  apply Additive.ofMul.injective
  simp only [mulCoboundary₄, mulCoboundary₃, mul_assoc, ofMul_mul, ofMul_inv, ofMul_one]; abel

private lemma mulCoboundary₃_normalized {G M : Type*} [Monoid G] [CommGroup M] {η : G → G → M}
    (h1L : ∀ y : G, η 1 y = 1) (h1R : ∀ x : G, η x 1 = 1) {x y z : G}
    (hxyz : x = 1 ∨ y = 1 ∨ z = 1) : mulCoboundary₃ η x y z = 1 := by
  rcases hxyz with rfl | rfl | rfl <;> simp [mulCoboundary₃, h1L, h1R]

private lemma exists_normalized_of_mulCoboundary₄_normalized {G M : Type*} [Monoid G] [CommGroup M]
    (ω₀ : G → G → G → M)
    (hnorm : ∀ x y z w : G, (x = 1 ∨ y = 1 ∨ z = 1 ∨ w = 1) → mulCoboundary₄ ω₀ x y z w = 1) :
    ∃ ω₁ : G → G → G → M,
      (∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω₁ x y z = 1) ∧
      (∀ x y z w : G, mulCoboundary₄ ω₁ x y z w = mulCoboundary₄ ω₀ x y z w) := by
  let β : G → G → M := fun x y ↦ ω₀ 1 1 y * (ω₀ x 1 1)⁻¹
  let ω₁ : G → G → G → M := fun x y z ↦ ω₀ x y z * (mulCoboundary₃ β x y z)⁻¹
  have h111 : ω₀ 1 1 1 = 1 := by
    have h := congrArg Additive.ofMul (hnorm 1 1 1 1 (Or.inl rfl))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, one_mul, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢; rw [← h]; abel
  have h1yz : ∀ y z : G, ω₀ 1 y z = ω₀ 1 1 (y * z) * (ω₀ 1 1 y)⁻¹ := fun y z ↦ by
    have h := congrArg Additive.ofMul (hnorm 1 1 y z (Or.inl rfl))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, one_mul, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    exact sub_eq_zero.mp (by rw [← h]; abel)
  have hx1z : ∀ x z : G, ω₀ x 1 z = ω₀ 1 1 z * ω₀ x 1 1 := fun x z ↦ by
    have h := congrArg Additive.ofMul (hnorm x 1 1 z (Or.inr (Or.inl rfl)))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, one_mul, mul_one, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    exact (sub_eq_zero.mp (by rw [← h]; abel)).symm
  have hxy1 : ∀ x y : G, ω₀ x y 1 = ω₀ (x * y) 1 1 * (ω₀ y 1 1)⁻¹ := fun x y ↦ by
    have h := congrArg Additive.ofMul (hnorm x y 1 1 (Or.inr (Or.inr (Or.inr rfl))))
    apply Additive.ofMul.injective
    simp only [mulCoboundary₄, mul_one, ofMul_mul, ofMul_inv, ofMul_one] at h ⊢
    exact sub_eq_zero.mp (by rw [← h]; abel)
  refine ⟨ω₁, ?_, fun x y z w ↦ ?_⟩
  · intro x y z hxyz; apply Additive.ofMul.injective
    rcases hxyz with rfl | rfl | rfl
    · simp only [ω₁, mulCoboundary₃, β, one_mul, h111, inv_one, mul_one, ofMul_mul, ofMul_inv,
        ofMul_one]; rw [h1yz y z]; simp only [ofMul_mul, ofMul_inv]; abel
    · simp only [ω₁, mulCoboundary₃, β, one_mul, mul_one, h111, inv_one, ofMul_mul, ofMul_inv,
        ofMul_one]; rw [hx1z x z]; simp only [ofMul_mul]; abel
    · simp only [ω₁, mulCoboundary₃, β, mul_one, h111, ofMul_mul, ofMul_inv, ofMul_one]
      rw [hxy1 x y]; simp only [ofMul_mul, ofMul_inv]; abel
  · rw [show ω₁ = fun a b c ↦ ω₀ a b c * (mulCoboundary₃ β a b c)⁻¹ from rfl,
      mulCoboundary₄_mul, mulCoboundary₄_inv, mulCoboundary₄_mulCoboundary₃, inv_one, mul_one]

private lemma d_trivial_two {k G M : Type u} [CommRing k] [Group G] [CommGroup M]
    [Module k (Additive M)] (f : (Fin 2 → G) → Additive M) (g : Fin 3 → G) :
    (inhomogeneousCochains.d (Rep.trivial k G (Additive M)) 2 f) g =
      f ![g 1, g 2] - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  rw [inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_three]
  have hs : (fun i : Fin 2 ↦ g i.succ) = ![g 1, g 2] := by ext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth (0 : Fin 3) (· * ·) g = ![g 0 * g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (1 : Fin 3) (· * ·) g = ![g 0, g 1 * g 2] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (2 : Fin 3) (· * ·) g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
  rw [hs, h0, h1, h2]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; abel

private lemma d_trivial_three {k G M : Type u} [CommRing k] [Group G] [CommGroup M]
    [Module k (Additive M)] (f : (Fin 3 → G) → Additive M) (g : Fin 4 → G) :
    (inhomogeneousCochains.d (Rep.trivial k G (Additive M)) 3 f) g =
      f ![g 1, g 2, g 3] - f ![g 0 * g 1, g 2, g 3] + f ![g 0, g 1 * g 2, g 3] -
        f ![g 0, g 1, g 2 * g 3] + f ![g 0, g 1, g 2] := by
  rw [inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_four]
  have hs : (fun i : Fin 3 ↦ g i.succ) = ![g 1, g 2, g 3] := by ext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth (0 : Fin 4) (· * ·) g = ![g 0 * g 1, g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (1 : Fin 4) (· * ·) g = ![g 0, g 1 * g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (2 : Fin 4) (· * ·) g = ![g 0, g 1, g 2 * g 3] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (3 : Fin 4) (· * ·) g = ![g 0, g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  rw [hs, h0, h1, h2, h3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num; abel

private lemma d_trivial_four {k G M : Type u} [CommRing k] [Group G] [CommGroup M]
    [Module k (Additive M)] (f : (Fin 4 → G) → Additive M) (g : Fin 5 → G) :
    (inhomogeneousCochains.d (Rep.trivial k G (Additive M)) 4 f) g =
      f ![g 1, g 2, g 3, g 4] - f ![g 0 * g 1, g 2, g 3, g 4] +
        f ![g 0, g 1 * g 2, g 3, g 4] - f ![g 0, g 1, g 2 * g 3, g 4] +
        f ![g 0, g 1, g 2, g 3 * g 4] - f ![g 0, g 1, g 2, g 3] := by
  rw [inhomogeneousCochains.d_hom_apply, Rep.trivial_ρ_apply, Fin.sum_univ_five]
  have hs : (fun i : Fin 4 ↦ g i.succ) = ![g 1, g 2, g 3, g 4] := by ext i; fin_cases i <;> rfl
  have h0 : Fin.contractNth (0 : Fin 5) (· * ·) g = ![g 0 * g 1, g 2, g 3, g 4] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (1 : Fin 5) (· * ·) g = ![g 0, g 1 * g 2, g 3, g 4] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (2 : Fin 5) (· * ·) g = ![g 0, g 1, g 2 * g 3, g 4] := by
    ext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (3 : Fin 5) (· * ·) g = ![g 0, g 1, g 2, g 3 * g 4] := by
    ext i; fin_cases i <;> rfl
  have h4 : Fin.contractNth (4 : Fin 5) (· * ·) g = ![g 0, g 1, g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  rw [hs, h0, h1, h2, h3, h4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl]
  norm_num; abel

private lemma exists_coboundary_of_isZero_groupCohomology {k G M : Type u} [CommRing k] [Group G]
    [CommGroup M] [Module k (Additive M)] (m : ℕ)
    (hz : Limits.IsZero (groupCohomology (Rep.trivial k G (Additive M)) (m + 1)))
    (f : (Fin (m + 1) → G) → Additive M)
    (hf : inhomogeneousCochains.d (Rep.trivial k G (Additive M)) (m + 1) f = 0) :
    ∃ b : (Fin m → G) → Additive M,
      inhomogeneousCochains.d (Rep.trivial k G (Additive M)) m b = f := by
  let A := Rep.trivial k G (Additive M)
  have hex : ((groupCohomology.inhomogeneousCochains A).sc' m (m + 1) (m + 2)).Exact :=
    (HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2)
      (CochainComplex.prev_nat_succ m) (by simp)).mp
      (((groupCohomology.inhomogeneousCochains A).exactAt_iff_isZero_homology (m + 1)).mpr hz)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨b, hb⟩ := hex f (by
    change (groupCohomology.inhomogeneousCochains A).d (m + 1) (m + 2) f = 0
    rwa [groupCohomology.inhomogeneousCochains.d_def])
  exact ⟨b, by
    change (groupCohomology.inhomogeneousCochains A).d m (m + 1) b = f at hb
    rwa [groupCohomology.inhomogeneousCochains.d_def] at hb⟩

private lemma exists_normalized_coboundary_ker_eq_one_sameUniv {G M : Type u} {Q : Type uQ}
    [Group G] [IsFreeGroup G] [Group Q] [CommGroup M] (ρ : G →* Q) (π : Q → Q → Q → Q → M)
    (hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1)
    (hπ_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄) :
    ∃ ω : G → G → G → M,
      (∀ x y z : G, (x = 1 ∨ y = 1 ∨ z = 1) → ω x y z = 1) ∧
      (∀ x y z w : G,
        ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z =
          π (ρ x) (ρ y) (ρ z) (ρ w)) ∧
      (∀ k₁ k₂ k₃ : ρ.ker, ω k₁ k₂ k₃ = 1) := by
  classical
  let downInt : ULift.{u} ℤ →+* ℤ :=
    { toFun := ULift.down, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let : Module (ULift.{u} ℤ) (Additive M) := Module.compHom (Additive M) downInt
  let f₄ : (Fin 4 → G) → Additive M := fun g ↦
    Additive.ofMul (π (ρ (g 0)) (ρ (g 1)) (ρ (g 2)) (ρ (g 3)))
  have hf₄ : inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) G (Additive M)) 4 f₄ = 0 := by
    funext g
    change (inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) G (Additive M)) 4 f₄) g = 0
    rw [d_trivial_four]
    have hfv : ∀ a b c d : G,
        f₄ ![a, b, c, d] = Additive.ofMul (π (ρ a) (ρ b) (ρ c) (ρ d)) := fun _ _ _ _ ↦ rfl
    rw [hfv, hfv, hfv, hfv, hfv, hfv]
    have hcoc := congrArg Additive.ofMul
      (hπ_cocycle (ρ (g 0)) (ρ (g 1)) (ρ (g 2)) (ρ (g 3)) (ρ (g 4)))
    simp only [map_mul, ofMul_mul] at hcoc ⊢
    rw [← sub_eq_zero] at hcoc; rw [← hcoc]; abel
  obtain ⟨b₃, hb₃⟩ := exists_coboundary_of_isZero_groupCohomology 3
    (isFreeGroup_isZero_groupCohomology_add_two (Rep.trivial (ULift.{u} ℤ) G (Additive M)) 2)
    f₄ hf₄
  let ω₀ : G → G → G → M := fun x y z ↦ Additive.toMul (b₃ ![x, y, z])
  have hω₀ : ∀ x y z w : G, mulCoboundary₄ ω₀ x y z w = π (ρ x) (ρ y) (ρ z) (ρ w) :=
    fun x y z w ↦ by
    have hev := congrFun hb₃ ![x, y, z, w]; rw [d_trivial_three] at hev
    apply Additive.ofMul.injective; simp only [mulCoboundary₄, ofMul_mul, ofMul_inv]
    have hbv : ∀ a b c : G, Additive.ofMul (ω₀ a b c) = b₃ ![a, b, c] := fun _ _ _ ↦ rfl
    have hfv : f₄ ![x, y, z, w] = Additive.ofMul (π (ρ x) (ρ y) (ρ z) (ρ w)) := rfl
    rw [hbv, hbv, hbv, hbv, hbv, ← hfv, ← hev]; abel
  have hω₀_norm : ∀ x y z w : G, (x = 1 ∨ y = 1 ∨ z = 1 ∨ w = 1) →
      mulCoboundary₄ ω₀ x y z w = 1 := fun x y z w hxyzw ↦ by
    rw [hω₀]; apply hπ_norm; rcases hxyzw with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨ω₁, hω₁_norm, hω₁_cob⟩ := exists_normalized_of_mulCoboundary₄_normalized ω₀ hω₀_norm
  let f₃ : (Fin 3 → ρ.ker) → Additive M := fun k ↦ Additive.ofMul (ω₁ (k 0) (k 1) (k 2))
  have hf₃ :
      inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) ρ.ker (Additive M)) 3 f₃ = 0 := by
    funext k
    change (inhomogeneousCochains.d (Rep.trivial (ULift.{u} ℤ) ρ.ker (Additive M)) 3 f₃) k = 0
    rw [d_trivial_three]
    have hfv : ∀ a b c : ρ.ker, f₃ ![a, b, c] = Additive.ofMul (ω₁ a b c) := fun _ _ _ ↦ rfl
    rw [hfv, hfv, hfv, hfv, hfv]
    have hk4 : mulCoboundary₄ ω₁ (k 0 : G) (k 1 : G) (k 2 : G) (k 3 : G) = 1 := by
      rw [hω₁_cob, hω₀]
      simp [MonoidHom.mem_ker.mp (k 0).2, MonoidHom.mem_ker.mp (k 1).2,
        MonoidHom.mem_ker.mp (k 2).2, MonoidHom.mem_ker.mp (k 3).2,
        hπ_norm 1 1 1 1 (Or.inl rfl)]
    have hk4' := congrArg Additive.ofMul hk4
    simp only [mulCoboundary₄, ofMul_mul, ofMul_inv, ofMul_one] at hk4'
    simp only [Subgroup.coe_mul]; rw [← hk4']; abel
  obtain ⟨b₂, hb₂⟩ := exists_coboundary_of_isZero_groupCohomology 2
    (isFreeGroup_isZero_groupCohomology_add_two (Rep.trivial (ULift.{u} ℤ) ρ.ker (Additive M)) 1)
    f₃ hf₃
  let η₀ : ρ.ker → ρ.ker → M := fun x y ↦ Additive.toMul (b₂ ![x, y])
  have hη₀ : ∀ k₁ k₂ k₃ : ρ.ker, mulCoboundary₃ η₀ k₁ k₂ k₃ = ω₁ k₁ k₂ k₃ := fun k₁ k₂ k₃ ↦ by
    have hev := congrFun hb₂ ![k₁, k₂, k₃]; rw [d_trivial_two] at hev
    apply Additive.ofMul.injective; simp only [mulCoboundary₃, ofMul_mul, ofMul_inv]
    have hbv : ∀ a b : ρ.ker, Additive.ofMul (η₀ a b) = b₂ ![a, b] := fun _ _ ↦ rfl
    have hfv : f₃ ![k₁, k₂, k₃] = Additive.ofMul (ω₁ k₁ k₂ k₃) := rfl
    rw [hbv, hbv, hbv, hbv, ← hfv, ← hev]; abel
  let η : ρ.ker → ρ.ker → M := fun x y ↦ η₀ x y * (η₀ 1 1)⁻¹
  have hη1L : ∀ y : ρ.ker, η 1 y = 1 := fun y ↦ by
    have h := hη₀ 1 1 y; simp only [OneMemClass.coe_one] at h
    rw [hω₁_norm 1 1 y (Or.inl rfl)] at h
    simp only [mulCoboundary₃, one_mul, mul_inv_cancel] at h; dsimp only [η]; rw [h]
  have hη1R : ∀ x : ρ.ker, η x 1 = 1 := fun x ↦ by
    have h := hη₀ x 1 1; simp only [OneMemClass.coe_one] at h
    rw [hω₁_norm x 1 1 (Or.inr (Or.inl rfl))] at h
    simp only [mulCoboundary₃, mul_one, inv_mul_cancel_right] at h
    dsimp only [η]; rw [mul_inv_eq_one]; exact (mul_inv_eq_one.mp h).symm
  have hη : ∀ k₁ k₂ k₃ : ρ.ker, mulCoboundary₃ η k₁ k₂ k₃ = ω₁ k₁ k₂ k₃ := fun k₁ k₂ k₃ ↦ by
    rw [← hη₀ k₁ k₂ k₃]; apply Additive.ofMul.injective
    simp only [mulCoboundary₃, η, ofMul_mul, ofMul_inv]; abel
  let ηt : G → G → M := fun x y ↦
    if hx : x ∈ ρ.ker then if hy : y ∈ ρ.ker then η ⟨x, hx⟩ ⟨y, hy⟩ else 1 else 1
  have hηt1L : ∀ y : G, ηt 1 y = 1 := fun y ↦ by
    dsimp only [ηt]; split_ifs with h1 hy
    · exact hη1L ⟨y, hy⟩
    · rfl
    · exact absurd ρ.ker.one_mem h1
  have hηt1R : ∀ x : G, ηt x 1 = 1 := fun x ↦ by
    dsimp only [ηt]; split_ifs with hx h1
    · exact hη1R ⟨x, hx⟩
    · exact absurd ρ.ker.one_mem h1
    · rfl
  let ω : G → G → G → M := fun x y z ↦ ω₁ x y z * (mulCoboundary₃ ηt x y z)⁻¹
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro x y z hxyz
    simp only [ω, hω₁_norm x y z hxyz, mulCoboundary₃_normalized hηt1L hηt1R hxyz, inv_one,
      mul_one]
  · intro x y z w
    change mulCoboundary₄ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w)
    rw [show ω = fun a b c ↦ ω₁ a b c * (mulCoboundary₃ ηt a b c)⁻¹ from rfl, mulCoboundary₄_mul,
      mulCoboundary₄_inv, mulCoboundary₄_mulCoboundary₃, inv_one, mul_one, hω₁_cob, hω₀]
  · intro k₁ k₂ k₃
    have hηt_ker : ∀ a b : ρ.ker, ηt (a : G) (b : G) = η a b := fun a b ↦ by
      dsimp only [ηt]; split_ifs with ha hb <;> [rfl; exact absurd b.2 hb; exact absurd a.2 ha]
    have hk : mulCoboundary₃ ηt k₁ k₂ k₃ = mulCoboundary₃ η k₁ k₂ k₃ := by
      simp only [mulCoboundary₃, ← Subgroup.coe_mul, hηt_ker]
    simp only [ω, hk, hη k₁ k₂ k₃, mul_inv_cancel]

/-- **Normalized $4$-Cocycle Trivialization with Trivial Kernel Restriction**: for any
homomorphism $\rho : \mathrm{FreeGroup}\,\alpha \to Q$, commutative group $M$, and normalized
$4$-cocycle $\pi : Q^4 \to M$, there exists a normalized $3$-cochain
$\omega : (\mathrm{FreeGroup}\,\alpha)^3 \to M$ whose coboundary is $\rho^*\pi$ and whose
restriction to $\ker(\rho)$ is identically $1$. -/
theorem freeGroup_exists_normalized_coboundary_ker_eq_one
    {α : Type uα} {M : Type uM} {Q : Type uQ} [Group Q] [CommGroup M]
    (ρ : FreeGroup α →* Q) (π : Q → Q → Q → Q → M)
    (hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q, (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π q₁ q₂ q₃ q₄ = 1)
    (hπ_cocycle : ∀ q₁ q₂ q₃ q₄ q₅ : Q,
      π q₂ q₃ q₄ q₅ * π q₁ (q₂ * q₃) q₄ q₅ * π q₁ q₂ q₃ (q₄ * q₅) =
        π (q₁ * q₂) q₃ q₄ q₅ * π q₁ q₂ (q₃ * q₄) q₅ * π q₁ q₂ q₃ q₄) :
    ∃ ω : FreeGroup α → FreeGroup α → FreeGroup α → M,
      (∀ x y z : FreeGroup α, (x = 1 ∨ y = 1 ∨ z = 1) → ω x y z = 1) ∧
      (∀ x y z w : FreeGroup α,
        ω y z w * (ω (x * y) z w)⁻¹ * ω x (y * z) w * (ω x y (z * w))⁻¹ * ω x y z =
          π (ρ x) (ρ y) (ρ z) (ρ w)) ∧
      (∀ k₁ k₂ k₃ : ρ.ker, ω k₁ k₂ k₃ = 1) := by
  let eG : ULift.{uM} (FreeGroup α) ≃* FreeGroup α :=
    { toEquiv := Equiv.ulift, map_mul' := fun _ _ ↦ rfl }
  let : IsFreeGroup (ULift.{uM} (FreeGroup α)) := IsFreeGroup.ofMulEquiv eG.symm
  let ρ' : ULift.{uM} (FreeGroup α) →* Q := ρ.comp eG.toMonoidHom
  let π' : Q → Q → Q → Q → ULift.{uα} M := fun a b c d ↦ ULift.up (π a b c d)
  obtain ⟨ω', hω'_norm, hω'_cob, hω'_ker⟩ := exists_normalized_coboundary_ker_eq_one_sameUniv ρ' π'
    (fun q₁ q₂ q₃ q₄ h ↦ ULift.ext (hπ_norm q₁ q₂ q₃ q₄ h))
    (fun q₁ q₂ q₃ q₄ q₅ ↦ ULift.ext (hπ_cocycle q₁ q₂ q₃ q₄ q₅))
  refine ⟨fun x y z ↦ (ω' (ULift.up x) (ULift.up y) (ULift.up z)).down, ?_, ?_, ?_⟩
  · rintro x y z (rfl | rfl | rfl)
    · exact congrArg ULift.down (hω'_norm 1 _ _ (Or.inl rfl))
    · exact congrArg ULift.down (hω'_norm _ 1 _ (Or.inr (Or.inl rfl)))
    · exact congrArg ULift.down (hω'_norm _ _ 1 (Or.inr (Or.inr rfl)))
  · intro x y z w
    exact congrArg ULift.down (hω'_cob (ULift.up x) (ULift.up y) (ULift.up z) (ULift.up w))
  · intro k₁ k₂ k₃
    exact congrArg ULift.down
      (hω'_ker ⟨ULift.up k₁.1, k₁.2⟩ ⟨ULift.up k₂.1, k₂.2⟩ ⟨ULift.up k₃.1, k₃.2⟩)

end FourCocycleTrivialization

section SchreierRankKernel

private lemma index_ker_of_surjective {α : Type*} {Q : Type*} [Group Q]
    (ρ : FreeGroup α →* Q) (hρ : Function.Surjective ρ) : ρ.ker.index = Nat.card Q := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective ρ hρ]
  exact Nat.card_congr (Equiv.Set.univ Q)

private lemma finiteIndex_ker_of_surjective {α : Type*} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup α →* Q) (hρ : Function.Surjective ρ) : ρ.ker.FiniteIndex :=
  ⟨by rw [index_ker_of_surjective ρ hρ]; exact Finite.card_pos.ne'⟩

/-- **Schreier Kernel Rank for Surjective Homomorphisms onto Finite Groups**: for a surjective
homomorphism $\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ onto a finite group $Q$ with
$1 \le n$, $\mathrm{rank}(\ker \rho) = |Q|(n - 1) + 1$. -/
theorem freeGroup_rank_ker_of_surjective_finite {n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ) (hn : 1 ≤ n) :
    Group.rank ρ.ker = Nat.card Q * (n - 1) + 1 := by
  have hfin : ρ.ker.FiniteIndex := finiteIndex_ker_of_surjective ρ hρ
  have hpos : 1 ≤ Group.rank (FreeGroup (Fin n)) := by
    rw [FreeGroup.rank_eq_card, Nat.card_fin]; exact hn
  rw [IsFreeGroup.rank_subgroup_eq_of_pos ρ.ker hpos, index_ker_of_surjective ρ hρ,
    FreeGroup.reducedRank_eq_card_sub_one, Nat.card_fin]

/-- **Free-Group Identification of $\ker(\rho)$**: for any surjective homomorphism
$\rho : \mathrm{FreeGroup}(\mathrm{Fin}\,n) \to Q$ onto a finite group $Q$ with $1 \le n$,
$\ker(\rho)$ is isomorphic to $\mathrm{FreeGroup}(\mathrm{Fin}(|Q|(n - 1) + 1))$. -/
theorem freeGroup_kerMulEquivFreeGroupFin {n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ) (hn : 1 ≤ n) :
    Nonempty (ρ.ker ≃* FreeGroup (Fin (Nat.card Q * (n - 1) + 1))) := by
  have hfin : ρ.ker.FiniteIndex := finiteIndex_ker_of_surjective ρ hρ
  have : Finite (IsFreeGroup.Generators ρ.ker) := IsFreeGroup.finite_generators
  have := Fintype.ofFinite (IsFreeGroup.Generators ρ.ker)
  have hcard : Fintype.card (IsFreeGroup.Generators ρ.ker) = Nat.card Q * (n - 1) + 1 := by
    rw [← Nat.card_eq_fintype_card, ← IsFreeGroup.rank_eq_card_generators ρ.ker]
    exact freeGroup_rank_ker_of_surjective_finite ρ hρ hn
  exact ⟨(IsFreeGroup.toFreeGroup ρ.ker).trans
    (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq hcard))⟩

end SchreierRankKernel

end Papers.arxiv_2505_01826
