module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.GrassmannCounting
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum and Eigenspace Multiplicities of the Grassmann Graph (Fact 2.1(3))

This module formalizes Fact 2.1(3) of Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`):
the exact eigenvalues `grassmannEigenvalue p n ℓ i` and eigenspace multiplicities
`grassmannMultiplicity p n i` of the Grassmann graph adjacency operator `grassmannAdjOp`, proved via
the incidence-operator commutator `D_{k+1} U_k - U_{k-1} D_k = ([n - k]_p - [k]_p) I`.

## Main definitions

* `Papers.«toc-v021a010».grassmannAdjOp`: adjacency operator on `G(V, ℓ)_F`.
* `Papers.«toc-v021a010».grassmannEigenvalue`, `Papers.«toc-v021a010».grassmannMultiplicity`.

## Main results

* `Papers.«toc-v021a010».finrank_eigenspace_grassmannAdjOp` and
  `Papers.«toc-v021a010».grassmannAdjOp_eigenvalue_mem` (Fact 2.1(3)).
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

/-! ### Fact 2.1(3): Spectrum and multiplicities of the Grassmann graph -/

/-- The real adjacency operator of the Grassmann graph `G(V, ℓ)_F`:
`(A f)(L) = ∑_{L' ∼ L} f(L')`. -/
noncomputable def grassmannAdjOp (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] [Fintype V] (ℓ : ℕ) :
    (GrassmannVertex F V ℓ → ℝ) →ₗ[ℝ] (GrassmannVertex F V ℓ → ℝ) where
  toFun f L :=
    ∑ L' ∈ @SimpleGraph.neighborFinset _ (grassmannGraph F V ℓ) L
      (@Subtype.fintype _ _
        (fun w => @SimpleGraph.neighborSet.memDecidable _ (grassmannGraph F V ℓ) L
          (fun _ _ => Classical.propDecidable _) w)
        inferInstance), f L'
  map_add' f g := by
    classical
    funext L
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    funext L
    simp [Finset.mul_sum]

/-- Pointwise evaluation of `grassmannAdjOp`: `(grassmannAdjOp F V ℓ f) L = ∑_{L' ∼ L} f L'`. -/
theorem grassmannAdjOp_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    (ℓ : ℕ) (f : GrassmannVertex F V ℓ → ℝ) (L : GrassmannVertex F V ℓ)
    [Fintype (GrassmannVertex F V ℓ)]
    [DecidablePred fun L' : GrassmannVertex F V ℓ => (grassmannGraph F V ℓ).Adj L L'] :
    grassmannAdjOp F V ℓ f L =
      ∑ L' : GrassmannVertex F V ℓ,
        if (grassmannGraph F V ℓ).Adj L L' then f L' else 0 := by
  classical
  dsimp only [grassmannAdjOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext L'
  simp [SimpleGraph.mem_neighborFinset]

/-- The `j`-th eigenvalue `λ_j = p ^ (j + 1) * [ℓ - j choose 1]_p * [n - ℓ - j choose 1]_p -
[j choose 1]_p` of the Grassmann graph `G(V, ℓ)_F` (Fact 2.1(3)). -/
@[expose] noncomputable def grassmannEigenvalue (p n ℓ j : ℕ) : ℝ :=
  (p : ℝ) ^ (j + 1) * qBinom p (ℓ - j) 1 * qBinom p (n - ℓ - j) 1 - qBinom p j 1

/-- The multiplicity `[n choose j]_p - [n choose j - 1]_p` of `λ_j` (Fact 2.1(3), with the
convention `[n choose -1]_p = 0` for `j = 0`). -/
@[expose] noncomputable def grassmannMultiplicity (p n j : ℕ) : ℝ :=
  qBinom p n j - if j = 0 then 0 else qBinom p n (j - 1)

/-- The upward containment incidence operator `U_k : ℝ^{G(V, k)} → ℝ^{G(V, k + 1)}`:
`(U_k f)(L) = ∑_{K ≤ L} f(K)`. -/
private noncomputable def upOp (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ) :
    (GrassmannVertex F V k → ℝ) →ₗ[ℝ] (GrassmannVertex F V (k + 1) → ℝ) where
  toFun f L :=
    ∑ K ∈ @Finset.filter (GrassmannVertex F V k) (fun K => K.1 ≤ L.1)
      (fun _ => Classical.propDecidable _) Finset.univ, f K
  map_add' f g := by classical funext L; simp [Finset.sum_add_distrib]
  map_smul' c f := by classical funext L; simp [Finset.mul_sum]

/-- The downward containment incidence operator `D_k : ℝ^{G(V, k)} → ℝ^{G(V, k - 1)}` for `k ≥ 1`,
and `0` for `k = 0`: `(D_{k+1} f)(K) = ∑_{L ≥ K} f(L)`. -/
private noncomputable def downOp (F V : Type*) [Field F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ) :
    (GrassmannVertex F V (k + 1) → ℝ) →ₗ[ℝ] (GrassmannVertex F V k → ℝ) where
  toFun f K :=
    ∑ L ∈ @Finset.filter (GrassmannVertex F V (k + 1)) (fun L => K.1 ≤ L.1)
      (fun _ => Classical.propDecidable _) Finset.univ, f L
  map_add' f g := by classical funext K; simp [Finset.sum_add_distrib]
  map_smul' c f := by classical funext K; simp [Finset.mul_sum]

/-- `downOp k` is the transpose (adjoint) of `upOp k` under the standard dot product. -/
private theorem sum_upOp_mul {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ)
    (f : GrassmannVertex F V k → ℝ) (g : GrassmannVertex F V (k + 1) → ℝ) :
    ∑ L : GrassmannVertex F V (k + 1), upOp F V k f L * g L =
      ∑ K : GrassmannVertex F V k, f K * downOp F V k g K := by
  classical
  simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  calc ∑ L, ∑ K ∈ Finset.univ.filter (fun K : GrassmannVertex F V k => K.1 ≤ L.1), f K * g L
      = ∑ L, ∑ K : GrassmannVertex F V k, if K.1 ≤ L.1 then f K * g L else 0 := by
          refine Finset.sum_congr rfl fun L _ => Finset.sum_filter ..
    _ = ∑ K : GrassmannVertex F V k, ∑ L, if K.1 ≤ L.1 then f K * g L else 0 := Finset.sum_comm
    _ = ∑ K : GrassmannVertex F V k,
          ∑ L ∈ Finset.univ.filter (fun L : GrassmannVertex F V (k + 1) => K.1 ≤ L.1),
            f K * g L := by
          refine Finset.sum_congr rfl fun K _ => (Finset.sum_filter ..).symm

/-- `U_{k-1} ∘ D_k = A_k + [k]_p · I` on `G(V, k)_F` (`k ≥ 1`). -/
private theorem upOp_comp_downOp {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ) :
    (upOp F V k).comp (downOp F V k) =
      grassmannAdjOp F V (k + 1) + (qNum (Fintype.card F) (k + 1) : ℝ) • LinearMap.id := by
  classical
  apply LinearMap.ext
  intro f
  funext L
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, upOp, downOp, grassmannAdjOp, LinearMap.coe_mk,
    AddHom.coe_mk]
  have h1 :
      ∑ K ∈ Finset.univ.filter (fun K : GrassmannVertex F V k => K.1 ≤ L.1),
        ∑ L' ∈ Finset.univ.filter (fun L' : GrassmannVertex F V (k + 1) => K.1 ≤ L'.1), f L' =
      ∑ L' : GrassmannVertex F V (k + 1),
        ((Finset.univ.filter fun K : GrassmannVertex F V k => K.1 ≤ L.1 ∧ K.1 ≤ L'.1).card : ℝ) *
          f L' := by
    calc _ = ∑ K : GrassmannVertex F V k, ∑ L' : GrassmannVertex F V (k + 1),
              if K.1 ≤ L.1 ∧ K.1 ≤ L'.1 then f L' else 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun K _ => ?_
                by_cases hKL : K.1 ≤ L.1
                · rw [ite_eq_left hKL, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun L' _ => by simp [hKL]
                · rw [ite_eq_right hKL]
                  exact (Finset.sum_eq_zero fun L' _ => by simp [hKL]).symm
      _ = ∑ L' : GrassmannVertex F V (k + 1), ∑ K : GrassmannVertex F V k,
            if K.1 ≤ L.1 ∧ K.1 ≤ L'.1 then f L' else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun L' _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  have hcoeff (L' : GrassmannVertex F V (k + 1)) :
      ((Finset.univ.filter fun K : GrassmannVertex F V k => K.1 ≤ L.1 ∧ K.1 ≤ L'.1).card : ℝ) =
        if L' = L then (qNum (Fintype.card F) (k + 1) : ℝ)
        else if (grassmannGraph F V (k + 1)).Adj L L' then 1 else 0 := by
    by_cases hEq : L' = L
    · rcases hEq with rfl
      rw [ite_eq_left rfl]
      have hfilt :
          (Finset.univ.filter fun K : GrassmannVertex F V k => K.1 ≤ L'.1 ∧ K.1 ≤ L'.1).card =
            Fintype.card (GrassmannVertex F L'.1 k) := by
        refine Finset.card_bij
          (fun K hK => ⟨K.1.comap L'.1.subtype, by
            have hle : K.1 ≤ L'.1 := (Finset.mem_filter.1 hK).2.1
            have heq : (K.1.comap L'.1.subtype).map L'.1.subtype = K.1 :=
              Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)
            rw [← finrank_map_of_injective (Submodule.injective_subtype L'.1), heq, K.2]⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun K₁ hK₁ K₂ hK₂ h => by
            have h1 := congrArg (fun x : GrassmannVertex F L'.1 k => x.1.map L'.1.subtype) h
            dsimp at h1
            rw [Submodule.map_comap_eq_of_le
                (by rw [Submodule.range_subtype]; exact (Finset.mem_filter.1 hK₁).2.1),
              Submodule.map_comap_eq_of_le
                (by rw [Submodule.range_subtype]; exact (Finset.mem_filter.1 hK₂).2.1)] at h1
            exact Subtype.ext h1)
          (fun K _ => ⟨⟨K.1.map L'.1.subtype, by
            rw [finrank_map_of_injective (Submodule.injective_subtype L'.1), K.2]⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self]
               rintro x ⟨y, _, rfl⟩; exact y.2,
            by ext x; simp⟩)
      rw [hfilt]
      have hhyp := card_grassmannVertex_hyperplane (F := F) (V := L'.1) (by rw [L'.2]; omega)
      rw [L'.2, Nat.add_sub_cancel] at hhyp
      exact_mod_cast hhyp
    · rw [ite_eq_right hEq]
      by_cases hadj : (grassmannGraph F V (k + 1)).Adj L L'
      · rw [ite_eq_left hadj]
        have hrk : Module.finrank F ↥(L.1 ⊓ L'.1) = k := by
          have := hadj; rw [grassmannGraph_adj] at this; omega
        have hsing :
            (Finset.univ.filter fun K : GrassmannVertex F V k => K.1 ≤ L.1 ∧ K.1 ≤ L'.1) =
              {⟨L.1 ⊓ L'.1, hrk⟩} := by
          ext K
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (le_inf h1 h2) (by rw [K.2, hrk]))
          · rintro rfl; exact ⟨inf_le_left, inf_le_right⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one]
      · rw [ite_eq_right hadj]
        have hempty :
            (Finset.univ.filter fun K : GrassmannVertex F V k => K.1 ≤ L.1 ∧ K.1 ≤ L'.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro K _ ⟨h1, h2⟩
          have hle : K.1 ≤ L.1 ⊓ L'.1 := le_inf h1 h2
          have hlt : L.1 ⊓ L'.1 < L.1 := by
            refine lt_of_le_of_ne inf_le_left fun heq => hEq (Subtype.ext ?_)
            exact (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right) (by rw [L.2, L'.2])).symm
          have hrk_lt : Module.finrank F ↥(L.1 ⊓ L'.1) < k + 1 := by
            have := Submodule.finrank_lt_finrank_of_lt hlt
            have hL2 := L.2
            omega
          have hrk_ge : k ≤ Module.finrank F ↥(L.1 ⊓ L'.1) := by
            have := Submodule.finrank_mono hle
            have hK2 := K.2
            omega
          exact hadj (by rw [grassmannGraph_adj]; omega)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
  simp_rw [hcoeff]
  have hsplit :
      ∑ L' : GrassmannVertex F V (k + 1),
        (if L' = L then (qNum (Fintype.card F) (k + 1) : ℝ)
         else if (grassmannGraph F V (k + 1)).Adj L L' then 1 else 0) * f L' =
      (qNum (Fintype.card F) (k + 1) : ℝ) * f L +
        ∑ L' ∈ (grassmannGraph F V (k + 1)).neighborFinset L, f L' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L), ite_eq_left rfl]
    congr 1
    have hfilt_eq : (Finset.univ.erase L).filter (fun L' => (grassmannGraph F V (k + 1)).Adj L L') =
        (grassmannGraph F V (k + 1)).neighborFinset L := by
      ext L'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.ne', h⟩⟩
    rw [← hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    have hne : L' ≠ L := (Finset.mem_erase.1 hL').1
    rw [ite_eq_right hne]
    by_cases hadj : (grassmannGraph F V (k + 1)).Adj L L'
    · rw [ite_eq_left hadj, ite_eq_left hadj, one_mul]
    · rw [ite_eq_right hadj, ite_eq_right hadj, zero_mul]
  linarith

/-- `D_{k+1} ∘ U_k = A_k + [n - k]_p · I` on `G(V, k)_F`. -/
private theorem downOp_comp_upOp {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ) :
    (downOp F V k).comp (upOp F V k) =
      grassmannAdjOp F V k +
        (qNum (Fintype.card F) (Module.finrank F V - k) : ℝ) • LinearMap.id := by
  classical
  apply LinearMap.ext
  intro f
  funext K
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, upOp, downOp, grassmannAdjOp, LinearMap.coe_mk,
    AddHom.coe_mk]
  have h1 :
      ∑ L ∈ Finset.univ.filter (fun L : GrassmannVertex F V (k + 1) => K.1 ≤ L.1),
        ∑ K' ∈ Finset.univ.filter (fun K' : GrassmannVertex F V k => K'.1 ≤ L.1), f K' =
      ∑ K' : GrassmannVertex F V k,
        ((Finset.univ.filter fun L : GrassmannVertex F V (k + 1) =>
          K.1 ≤ L.1 ∧ K'.1 ≤ L.1).card : ℝ) * f K' := by
    calc _ = ∑ L : GrassmannVertex F V (k + 1), ∑ K' : GrassmannVertex F V k,
              if K.1 ≤ L.1 ∧ K'.1 ≤ L.1 then f K' else 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun L _ => ?_
                by_cases hKL : K.1 ≤ L.1
                · rw [ite_eq_left hKL, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun K' _ => by simp [hKL]
                · rw [ite_eq_right hKL]
                  exact (Finset.sum_eq_zero fun K' _ => by simp [hKL]).symm
      _ = ∑ K' : GrassmannVertex F V k, ∑ L : GrassmannVertex F V (k + 1),
            if K.1 ≤ L.1 ∧ K'.1 ≤ L.1 then f K' else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun K' _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  have hcoeff (K' : GrassmannVertex F V k) :
      ((Finset.univ.filter fun L : GrassmannVertex F V (k + 1) =>
          K.1 ≤ L.1 ∧ K'.1 ≤ L.1).card : ℝ) =
        if K' = K then (qNum (Fintype.card F) (Module.finrank F V - k) : ℝ)
        else if (grassmannGraph F V k).Adj K K' then 1 else 0 := by
    by_cases hEq : K' = K
    · rcases hEq with rfl
      rw [ite_eq_left rfl]
      have hfilt :
          (Finset.univ.filter fun L : GrassmannVertex F V (k + 1) => K'.1 ≤ L.1 ∧ K'.1 ≤ L.1) =
            Finset.univ.filter fun L : GrassmannVertex F V (k + 1) => K'.1 ≤ L.1 := by
        ext L; simp
      rw [hfilt, card_zoomSet K'.1 K'.2 (Nat.le_succ k), show k + 1 - k = 1 by omega,
        card_grassmannVertex_one]
      have hquot : Module.finrank F (V ⧸ K'.1) = Module.finrank F V - k := by
        have := Submodule.finrank_quotient_add_finrank K'.1
        rw [K'.2] at this; omega
      rw [hquot]
    · rw [ite_eq_right hEq]
      by_cases hadj : (grassmannGraph F V k).Adj K K'
      · rw [ite_eq_left hadj]
        have hsup_rk : Module.finrank F ↥(K.1 ⊔ K'.1) = k + 1 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq K.1 K'.1
          have := hadj; rw [grassmannGraph_adj] at this
          rw [K.2, K'.2] at hmod; omega
        have hsing :
            (Finset.univ.filter fun L : GrassmannVertex F V (k + 1) => K.1 ≤ L.1 ∧ K'.1 ≤ L.1) =
              {⟨K.1 ⊔ K'.1, hsup_rk⟩} := by
          ext L
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩
            exact Subtype.ext
              (Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2) (by rw [hsup_rk, L.2])).symm
          · rintro rfl; exact ⟨le_sup_left, le_sup_right⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one]
      · rw [ite_eq_right hadj]
        have hempty :
            (Finset.univ.filter fun L : GrassmannVertex F V (k + 1) =>
              K.1 ≤ L.1 ∧ K'.1 ≤ L.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro L _ ⟨h1, h2⟩
          have hle : K.1 ⊔ K'.1 ≤ L.1 := sup_le h1 h2
          have hgt : K.1 < K.1 ⊔ K'.1 := by
            refine lt_of_le_of_ne le_sup_left fun heq => hEq (Subtype.ext ?_)
            have hK'le : K'.1 ≤ K.1 := heq ▸ le_sup_right
            exact Submodule.eq_of_le_of_finrank_eq hK'le (by rw [K'.2, K.2])
          have hrk_gt : k < Module.finrank F ↥(K.1 ⊔ K'.1) := by
            have := Submodule.finrank_lt_finrank_of_lt hgt
            have hK2 := K.2
            omega
          have hrk_le : Module.finrank F ↥(K.1 ⊔ K'.1) ≤ k + 1 := by
            have := Submodule.finrank_mono hle
            have hL2 := L.2
            omega
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq K.1 K'.1
          rw [K.2, K'.2] at hmod
          exact hadj (by rw [grassmannGraph_adj]; omega)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
  simp_rw [hcoeff]
  have hsplit :
      ∑ K' : GrassmannVertex F V k,
        (if K' = K then (qNum (Fintype.card F) (Module.finrank F V - k) : ℝ)
         else if (grassmannGraph F V k).Adj K K' then 1 else 0) * f K' =
      (qNum (Fintype.card F) (Module.finrank F V - k) : ℝ) * f K +
        ∑ K' ∈ (grassmannGraph F V k).neighborFinset K, f K' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K), ite_eq_left rfl]
    congr 1
    have hfilt_eq : (Finset.univ.erase K).filter (fun K' => (grassmannGraph F V k).Adj K K') =
        (grassmannGraph F V k).neighborFinset K := by
      ext K'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.ne', h⟩⟩
    rw [← hfilt_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun K' hK' => ?_
    have hne : K' ≠ K := (Finset.mem_erase.1 hK').1
    rw [ite_eq_right hne]
    by_cases hadj : (grassmannGraph F V k).Adj K K'
    · rw [ite_eq_left hadj, ite_eq_left hadj, one_mul]
    · rw [ite_eq_right hadj, ite_eq_right hadj, zero_mul]
  linarith

/-- Key incidence-operator commutator:
`D_{k+1} ∘ U_k - U_{k-1} ∘ D_k = ([n - k]_p - [k]_p) · I` on `G(V, k)_F` (`k ≥ 1`). -/
private theorem commutator_down_up {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ) :
    (downOp F V (k + 1)).comp (upOp F V (k + 1)) - (upOp F V k).comp (downOp F V k) =
      ((qNum (Fintype.card F) (Module.finrank F V - (k + 1)) : ℝ) -
        (qNum (Fintype.card F) (k + 1) : ℝ)) • LinearMap.id := by
  rw [downOp_comp_upOp, upOp_comp_downOp, sub_smul]
  abel

/-- For `2 * k < dim V`, the upward operator `U_k` is injective. -/
private theorem upOp_injective {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Fintype V] {k : ℕ}
    (hk : 2 * k < Module.finrank F V) :
    Function.Injective (upOp F V k) := by
  let _ := Fintype.ofFinite F
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  have hnorm : ∑ L : GrassmannVertex F V (k + 1), upOp F V k f L * upOp F V k f L = 0 := by
    simp [hf]
  rw [sum_upOp_mul] at hnorm
  cases k with
  | zero =>
    have hdu := congrArg (fun T => T f) (downOp_comp_upOp (F := F) (V := V) 0)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Nat.sub_zero] at hdu
    have hadj0 : grassmannAdjOp F V 0 f = 0 := by
      classical
      funext K
      simp only [grassmannAdjOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      refine Finset.sum_eq_zero fun K' hK' => ?_
      have := (SimpleGraph.mem_neighborFinset ..).1 hK'
      rw [grassmannGraph_adj] at this
      omega
    have hdu' : downOp F V 0 (upOp F V 0 f) =
        (qNum (Fintype.card F) (Module.finrank F V) : ℝ) • f := by
      simpa [hadj0] using hdu
    rw [hdu'] at hnorm
    have hqpos : (0 : ℝ) < qNum (Fintype.card F) (Module.finrank F V) := by
      have : 0 < qNum (Fintype.card F) (Module.finrank F V) := by
        simpa [qNum_zero] using
          qNum_strictMono (Nat.le_of_lt Fintype.one_lt_card) (by omega : 0 < Module.finrank F V)
      exact_mod_cast this
    have hsum0 : ∑ K : GrassmannVertex F V 0, f K ^ 2 = 0 := by
      have : (qNum (Fintype.card F) (Module.finrank F V) : ℝ) *
          ∑ K : GrassmannVertex F V 0, f K ^ 2 = 0 := by
        rw [Finset.mul_sum]
        convert hnorm using 2 with K
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.1 this).resolve_left hqpos.ne'
    funext K
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsum0 K
      (Finset.mem_univ K)
    exact sq_eq_zero_iff.1 this
  | succ m =>
    have hcomm := congrArg (fun T => T f) (commutator_down_up (F := F) (V := V) m)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
      at hcomm
    have hdu : downOp F V (m + 1) (upOp F V (m + 1) f) =
        upOp F V m (downOp F V m f) +
          ((qNum (Fintype.card F) (Module.finrank F V - (m + 1)) : ℝ) -
            (qNum (Fintype.card F) (m + 1) : ℝ)) • f := eq_add_of_sub_eq' hcomm
    rw [hdu] at hnorm
    have hexpand :
        ∑ K : GrassmannVertex F V (m + 1),
          f K * (upOp F V m (downOp F V m f) K +
            ((qNum (Fintype.card F) (Module.finrank F V - (m + 1)) : ℝ) -
              (qNum (Fintype.card F) (m + 1) : ℝ)) * f K) =
        (∑ J : GrassmannVertex F V m, downOp F V m f J ^ 2) +
          ((qNum (Fintype.card F) (Module.finrank F V - (m + 1)) : ℝ) -
            (qNum (Fintype.card F) (m + 1) : ℝ)) *
            ∑ K : GrassmannVertex F V (m + 1), f K ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · have := sum_upOp_mul m (downOp F V m f) f
        calc ∑ K, f K * upOp F V m (downOp F V m f) K
            = ∑ K, upOp F V m (downOp F V m f) K * f K := by
                refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ J, downOp F V m f J * downOp F V m f J := this
          _ = ∑ J, downOp F V m f J ^ 2 := by
                refine Finset.sum_congr rfl fun _ _ => (sq _).symm
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnorm
    rw [hexpand] at hnorm
    have hdiff_pos :
        (0 : ℝ) < (qNum (Fintype.card F) (Module.finrank F V - (m + 1)) : ℝ) -
          (qNum (Fintype.card F) (m + 1) : ℝ) := by
      have hlt : qNum (Fintype.card F) (m + 1) <
          qNum (Fintype.card F) (Module.finrank F V - (m + 1)) :=
        qNum_strictMono (Nat.le_of_lt Fintype.one_lt_card) (by omega)
      have : (qNum (Fintype.card F) (m + 1) : ℝ) <
          (qNum (Fintype.card F) (Module.finrank F V - (m + 1)) : ℝ) := by exact_mod_cast hlt
      linarith
    have hsq1 : 0 ≤ ∑ J : GrassmannVertex F V m, downOp F V m f J ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq2 : 0 ≤ ∑ K : GrassmannVertex F V (m + 1), f K ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum0 : ∑ K : GrassmannVertex F V (m + 1), f K ^ 2 = 0 := by nlinarith
    funext K
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsum0 K
      (Finset.mem_univ K)
    exact sq_eq_zero_iff.1 this

/-- Iterated upward operator `U_{j + r - 1} ∘ ⋯ ∘ U_j : ℝ^{G(V, j)} → ℝ^{G(V, j + r)}`. -/
private noncomputable def upIter (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (j : ℕ) :
    (r : ℕ) → (GrassmannVertex F V j → ℝ) →ₗ[ℝ] (GrassmannVertex F V (j + r) → ℝ)
  | 0 => LinearMap.id
  | r + 1 => (upOp F V (j + r)).comp (upIter F V j r)

private theorem upIter_injective {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {j r : ℕ}
    (h : 2 * (j + r) ≤ Module.finrank F V) :
    Function.Injective (upIter F V j r) := by
  induction r with
  | zero => exact Function.injective_id
  | succ m ih =>
    exact (upOp_injective (by omega)).comp (ih (by omega))

/-- Algebraic identity connecting the telescoping commutator sum to the paper's `λ_j` formula. -/
private theorem sum_commutator_eq_grassmannEigenvalue {p n ℓ j : ℕ} (hp : 1 < p)
    (hjℓ : j ≤ ℓ) (hℓn : ℓ + j ≤ n) :
    (∑ t ∈ Finset.range (ℓ - j),
      ((qNum p (n - (j + t)) : ℝ) - (qNum p (j + t) : ℝ))) - (qNum p ℓ : ℝ) =
      grassmannEigenvalue p n ℓ j := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hterm (t : ℕ) :
      (qNum p (n - (j + t)) : ℝ) - (qNum p (j + t) : ℝ) =
        ((p : ℝ) ^ (n - (j + t)) - (p : ℝ) ^ (j + t)) / ((p : ℝ) - 1) := by
    rw [qNum_cast_eq hp, qNum_cast_eq hp, ← sub_div]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  have hsum1 :
      ∑ t ∈ Finset.range (ℓ - j), ((p : ℝ) ^ (n - (j + t)) - (p : ℝ) ^ (j + t)) =
        ((p : ℝ) ^ (n - ℓ + 1) - (p : ℝ) ^ j) * (qNum p (ℓ - j) : ℝ) := by
    have hsplit :
        ∑ t ∈ Finset.range (ℓ - j), ((p : ℝ) ^ (n - (j + t)) - (p : ℝ) ^ (j + t)) =
          (∑ t ∈ Finset.range (ℓ - j), (p : ℝ) ^ (n - (j + t))) -
            (∑ t ∈ Finset.range (ℓ - j), (p : ℝ) ^ (j + t)) := Finset.sum_sub_distrib ..
    rw [hsplit]
    have hA : ∑ t ∈ Finset.range (ℓ - j), (p : ℝ) ^ (n - (j + t)) =
        (p : ℝ) ^ (n - ℓ + 1) * (qNum p (ℓ - j) : ℝ) := by
      have hrev :
          ∑ t ∈ Finset.range (ℓ - j), (p : ℝ) ^ (n - (j + t)) =
            ∑ s ∈ Finset.range (ℓ - j), (p : ℝ) ^ (n - ℓ + 1 + s) := by
        rw [← Finset.sum_range_reflect (fun s => (p : ℝ) ^ (n - ℓ + 1 + s)) (ℓ - j)]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' : t < ℓ - j := Finset.mem_range.1 ht
        congr 1
        omega
      rw [hrev, qNum_eq_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [pow_add, Nat.cast_pow]
    have hB : ∑ t ∈ Finset.range (ℓ - j), (p : ℝ) ^ (j + t) =
        (p : ℝ) ^ j * (qNum p (ℓ - j) : ℝ) := by
      rw [qNum_eq_sum, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by rw [pow_add, Nat.cast_pow]
    rw [hA, hB, sub_mul]
  rw [hsum1, grassmannEigenvalue, qBinom_one hp, qBinom_one hp, qBinom_one hp,
    qNum_cast_eq hp ℓ, qNum_cast_eq hp (n - ℓ - j), qNum_cast_eq hp j, qNum_cast_eq hp (ℓ - j)]
  have hexp1 : (p : ℝ) ^ (n - ℓ + 1) = (p : ℝ) ^ (j + 1) * (p : ℝ) ^ (n - ℓ - j) := by
    rw [← pow_add]; congr 1; omega
  have hexp2 : (p : ℝ) ^ ℓ = (p : ℝ) ^ j * (p : ℝ) ^ (ℓ - j) := by
    rw [← pow_add]; congr 1; omega
  field_simp [hp1_ne]
  rw [hexp1, hexp2, pow_succ]
  ring

/-- Action of `D_{j + r}` on `upIter j r v` for `v ∈ ker(D_j)` (`r ≥ 1`). -/
private theorem downOp_upIter_of_ker {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {j : ℕ}
    (v : GrassmannVertex F V j → ℝ)
    (hv : ∀ (m : ℕ) (h : j = m + 1), downOp F V m (h ▸ v) = 0) :
    ∀ r : ℕ,
      downOp F V (j + r) (upIter F V j (r + 1) v) =
        (∑ t ∈ Finset.range (r + 1),
          ((qNum (Fintype.card F) (Module.finrank F V - (j + t)) : ℝ) -
            (qNum (Fintype.card F) (j + t) : ℝ))) • upIter F V j r v := by
  intro r
  induction r with
  | zero =>
    simp only [Nat.add_zero, upIter, LinearMap.comp_apply, LinearMap.id_apply]
    cases j with
    | zero =>
      have hdu := congrArg (fun T => T v) (downOp_comp_upOp (F := F) (V := V) 0)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, Nat.sub_zero] at hdu
      have hadj0 : grassmannAdjOp F V 0 v = 0 := by
        classical
        funext K
        simp only [grassmannAdjOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        refine Finset.sum_eq_zero fun K' hK' => ?_
        have := (SimpleGraph.mem_neighborFinset ..).1 hK'
        rw [grassmannGraph_adj] at this; omega
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, qNum_zero,
        Nat.cast_zero, sub_zero]
      simpa [hadj0] using hdu
    | succ m =>
      have hcomm := congrArg (fun T => T v) (commutator_down_up (F := F) (V := V) m)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hcomm
      have hker : downOp F V m v = 0 := hv m rfl
      rw [hker, map_zero, sub_zero] at hcomm
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
      exact hcomm
  | succ m ih =>
    have hcomm := congrArg (fun T => T (upIter F V j (m + 1) v))
      (commutator_down_up (F := F) (V := V) (j + m))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hcomm
    have hstep :
        downOp F V (j + (m + 1)) (upIter F V j (m + 1 + 1) v) =
          upOp F V (j + m) (downOp F V (j + m) (upIter F V j (m + 1) v)) +
            ((qNum (Fintype.card F) (Module.finrank F V - (j + (m + 1))) : ℝ) -
              (qNum (Fintype.card F) (j + (m + 1)) : ℝ)) • upIter F V j (m + 1) v :=
      eq_add_of_sub_eq' hcomm
    rw [hstep, ih, map_smul]
    change _ • upIter F V j (m + 1) v + _ • upIter F V j (m + 1) v = _
    rw [← add_smul, ← Finset.sum_range_succ]

/-- For `v ∈ ker(D_j)` (`j ≤ ℓ`), `upIter j (ℓ - j) v` is an eigenvector of `grassmannAdjOp ℓ`
with eigenvalue `grassmannEigenvalue p n ℓ j`. -/
private theorem grassmannAdjOp_upIter_of_ker {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {ℓ j : ℕ}
    (h1 : 1 ≤ ℓ) (hjℓ : j ≤ ℓ) (hℓn : ℓ + j ≤ Module.finrank F V)
    (v : GrassmannVertex F V j → ℝ)
    (hv : ∀ (m : ℕ) (h : j = m + 1), downOp F V m (h ▸ v) = 0) :
    grassmannAdjOp F V ℓ (show GrassmannVertex F V ℓ → ℝ from
        (Nat.add_sub_of_le hjℓ) ▸ upIter F V j (ℓ - j) v) =
      grassmannEigenvalue (Fintype.card F) (Module.finrank F V) ℓ j •
        (show GrassmannVertex F V ℓ → ℝ from
          (Nat.add_sub_of_le hjℓ) ▸ upIter F V j (ℓ - j) v) := by
  cases ℓ with
  | zero => omega
  | succ k =>
    by_cases hjk : j = k + 1
    · subst hjk
      have hsub0 : k + 1 - (k + 1) = 0 := Nat.sub_self _
      have hud := congrArg (fun T => T v) (upOp_comp_downOp (F := F) (V := V) k)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hv k rfl, map_zero] at hud
      have hAw : grassmannAdjOp F V (k + 1) v =
          -(qNum (Fintype.card F) (k + 1) : ℝ) • v := by
        have := eq_sub_of_add_eq hud.symm
        simpa using this
      have hev := sum_commutator_eq_grassmannEigenvalue (p := Fintype.card F)
        (n := Module.finrank F V) (ℓ := k + 1) (j := k + 1) Fintype.one_lt_card le_rfl hℓn
      simp only [Nat.sub_self, Finset.sum_range_zero, zero_sub] at hev
      have hw : (show GrassmannVertex F V (k + 1) → ℝ from
          (Nat.add_sub_of_le (le_refl (k + 1))) ▸ upIter F V (k + 1) (k + 1 - (k + 1)) v) = v := by
        generalize_proofs hp
        revert hp
        rw [hsub0]
        intro hp
        rfl
      rw [hw, hAw, ← hev]
    · have hjle : j ≤ k := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjle
      have hsub : j + d + 1 - j = d + 1 := by omega
      have hdu := downOp_upIter_of_ker v hv d
      have hud := congrArg (fun T => T (upIter F V j (d + 1) v))
        (upOp_comp_downOp (F := F) (V := V) (j + d))
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hud
      have hAw : grassmannAdjOp F V (j + d + 1) (upIter F V j (d + 1) v) =
          upOp F V (j + d) (downOp F V (j + d) (upIter F V j (d + 1) v)) -
            (qNum (Fintype.card F) (j + d + 1) : ℝ) • upIter F V j (d + 1) v :=
        eq_sub_of_add_eq hud.symm
      rw [hdu, map_smul] at hAw
      have hup_eq : upOp F V (j + d) (upIter F V j d v) = upIter F V j (d + 1) v := rfl
      rw [hup_eq, ← sub_smul] at hAw
      have hev := sum_commutator_eq_grassmannEigenvalue (p := Fintype.card F)
        (n := Module.finrank F V) (ℓ := j + d + 1) (j := j) Fintype.one_lt_card hjℓ hℓn
      rw [hsub] at hev
      rw [hev] at hAw
      have hw : (show GrassmannVertex F V (j + d + 1) → ℝ from
          (Nat.add_sub_of_le hjℓ) ▸ upIter F V j (j + d + 1 - j) v) = upIter F V j (d + 1) v := by
        generalize_proofs hp
        revert hp
        rw [hsub]
        intro hp
        rfl
      rw [hw, hAw]

/-- The eigenvalues `λ_j` (`0 ≤ j ≤ ℓ`) are strictly decreasing when `2 * ℓ ≤ n`. -/
private theorem grassmannEigenvalue_strictAnti {p n ℓ : ℕ} (hp : 1 < p) (h2ℓ : 2 * ℓ ≤ n) :
    ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ ≤ ℓ →
      grassmannEigenvalue p n ℓ j₂ < grassmannEigenvalue p n ℓ j₁ := by
  have hstep : ∀ j < ℓ,
      grassmannEigenvalue p n ℓ (j + 1) < grassmannEigenvalue p n ℓ j := by
    intro j hj
    rw [← sum_commutator_eq_grassmannEigenvalue hp (by omega) (by omega),
      ← sum_commutator_eq_grassmannEigenvalue hp (by omega) (by omega)]
    have hr : ℓ - j = (ℓ - (j + 1)) + 1 := by omega
    rw [hr, Finset.sum_range_succ']
    have hshift :
        ∑ t ∈ Finset.range (ℓ - (j + 1)),
          ((qNum p (n - (j + (t + 1))) : ℝ) - (qNum p (j + (t + 1)) : ℝ)) =
        ∑ t ∈ Finset.range (ℓ - (j + 1)),
          ((qNum p (n - (j + 1 + t)) : ℝ) - (qNum p (j + 1 + t) : ℝ)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hidx : j + (t + 1) = j + 1 + t := by omega
      simp only [hidx]
    rw [hshift]
    have h0 : (qNum p j : ℝ) < (qNum p (n - j) : ℝ) := by
      exact_mod_cast qNum_strictMono (Nat.le_of_lt hp) (by omega : j < n - j)
    simp only [Nat.add_zero]
    linarith
  intro j₁ j₂ hlt hle
  induction hlt with
  | refl => exact hstep j₁ (by omega)
  | @step m hlt ih => exact lt_trans (hstep m (by omega)) (ih (by omega))

/-- For `2 * j ≤ n`, `ker(D_j)` has dimension `[n choose j]_p - [n choose j - 1]_p`
(and for `j = 0`, the whole space `W_0` has dimension `1 = [n choose 0]_p`). -/
private theorem finrank_ker_downOp {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {m : ℕ}
    (hm : 2 * (m + 1) ≤ Module.finrank F V) :
    (Module.finrank ℝ (LinearMap.ker (downOp F V m)) : ℝ) =
      grassmannMultiplicity (Fintype.card F) (Module.finrank F V) (m + 1) := by
  have hsurj : Function.Surjective (downOp F V m) := by
    have hinj := upOp_injective (F := F) (V := V) (k := m) (by omega)
    have hrange_top : LinearMap.range (downOp F V m) = ⊤ := by
      by_contra hne
      have hrk_lt : Module.finrank ℝ (LinearMap.range (downOp F V m)) <
          Module.finrank ℝ (GrassmannVertex F V m → ℝ) := by
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.2 hne)
        rwa [finrank_top] at this
      let dotMap : (GrassmannVertex F V m → ℝ) →ₗ[ℝ]
          Module.Dual ℝ (LinearMap.range (downOp F V m)) :=
        { toFun := fun f =>
            { toFun := fun g => ∑ K, f K * g.1 K
              map_add' := fun g₁ g₂ => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c g => by
                simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring }
          map_add' := fun f₁ f₂ => by ext g; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c f => by
            ext g; simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, RingHom.id_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker dotMap) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker dotMap
        have hle := Submodule.finrank_le (LinearMap.range dotMap)
        rw [Subspace.dual_finrank_eq] at hle
        omega
      obtain ⟨f, hfker, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := LinearMap.ker dotMap)
        (fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega)
      have horth : ∀ g : GrassmannVertex F V (m + 1) → ℝ,
          ∑ K, f K * downOp F V m g K = 0 := fun g => by
        have h0 := congrArg (fun φ => φ ⟨downOp F V m g, LinearMap.mem_range_self _ g⟩)
          (LinearMap.mem_ker.1 hfker)
        exact h0
      have hup0 : ∑ L, upOp F V m f L * upOp F V m f L = 0 := by
        rw [sum_upOp_mul]
        exact horth (upOp F V m f)
      have hup_zero : upOp F V m f = 0 := by
        funext L
        have hsq : ∑ L', upOp F V m f L' ^ 2 = 0 := by
          convert hup0 using 2 with L'; exact sq _
        exact sq_eq_zero_iff.1
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsq L (Finset.mem_univ L))
      exact hfne (hinj (by rw [hup_zero, map_zero]))
    exact LinearMap.range_eq_top.1 hrange_top
  have hrn := LinearMap.finrank_range_add_finrank_ker (downOp F V m)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrn
  have hcast : (Module.finrank ℝ (LinearMap.ker (downOp F V m)) : ℝ) =
      (Fintype.card (GrassmannVertex F V (m + 1)) : ℝ) -
        (Fintype.card (GrassmannVertex F V m) : ℝ) := by
    have : Fintype.card (GrassmannVertex F V m) ≤ Fintype.card (GrassmannVertex F V (m + 1)) := by
      omega
    have hnat : Module.finrank ℝ (LinearMap.ker (downOp F V m)) =
        Fintype.card (GrassmannVertex F V (m + 1)) - Fintype.card (GrassmannVertex F V m) := by
      omega
    rw [hnat, Nat.cast_sub this]
  rw [hcast, card_grassmannVertex (by omega), card_grassmannVertex (by omega),
    grassmannMultiplicity, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]

/-- Helper: finrank of an independent supremum of subspaces equals the sum of their finranks. -/
private theorem finrank_iSup_eq_sum_of_iSupIndep {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    (S : ι → Submodule ℝ M) (hS : iSupIndep S) :
    Module.finrank ℝ ↥(⨆ i : ι, S i) = ∑ i : ι, Module.finrank ℝ ↥(S i) := by
  classical
  suffices ∀ s : Finset ι,
      Module.finrank ℝ ↥(⨆ i ∈ s, S i) = ∑ i ∈ s, Module.finrank ℝ ↥(S i) by
    have htop : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i : ι, S i := by simp
    rw [← htop]
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hins : (⨆ i ∈ insert a t, S i) = S a ⊔ (⨆ i ∈ t, S i) := by
      apply le_antisymm
      · refine iSup₂_le fun i hi => ?_
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
      · exact sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a t) le_rfl)
          (iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl)
    rw [hins]
    have hdisj : Disjoint (S a) (⨆ i ∈ t, S i) := by
      refine (iSupIndep_def.1 hS a).mono_right ?_
      refine iSup₂_le fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      exact le_iSup₂_of_le i hne le_rfl
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ t, S i)
    rw [hdisj.eq_bot, finrank_bot, add_zero, ih] at hmod
    exact hmod

private def grassmannFunEquiv (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    {a b : ℕ} (h : a = b) : (GrassmannVertex F V a → ℝ) ≃ₗ[ℝ] (GrassmannVertex F V b → ℝ) := by
  subst h
  exact LinearEquiv.refl ℝ _

private theorem grassmannFunEquiv_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : ℕ} (h : a = b) (v : GrassmannVertex F V a → ℝ) :
    grassmannFunEquiv F V h v = h ▸ v := by
  subst h
  rfl

/-- **Fact 2.1(3)** (multiplicities): for `1 ≤ ℓ ≤ n / 2` and `0 ≤ j ≤ ℓ`, the `λ_j`-eigenspace
of the Grassmann graph `G(V, ℓ)_F` has exact dimension `[n choose j]_p - [n choose j - 1]_p`. -/
theorem finrank_eigenspace_grassmannAdjOp {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {ℓ j : ℕ}
    (h1 : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ Module.finrank F V) (hjℓ : j ≤ ℓ) :
    (Module.finrank ℝ (Module.End.eigenspace (grassmannAdjOp F V ℓ)
      (grassmannEigenvalue (Fintype.card F) (Module.finrank F V) ℓ j)) : ℝ) =
      grassmannMultiplicity (Fintype.card F) (Module.finrank F V) j := by
  set p := Fintype.card F
  set n := Module.finrank F V
  set A := grassmannAdjOp F V ℓ
  -- Lower bound on each eigenspace dimension `j₀ ≤ ℓ`
  have hge_nat (j₀ : ℕ) (hle : j₀ ≤ ℓ) :
      grassmannMultiplicity p n j₀ ≤
        (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j₀)) : ℝ) := by
    have heq_len : j₀ + (ℓ - j₀) = ℓ := Nat.add_sub_of_le hle
    let eCast := grassmannFunEquiv F V heq_len
    let lift : (GrassmannVertex F V j₀ → ℝ) →ₗ[ℝ] (GrassmannVertex F V ℓ → ℝ) :=
      eCast.toLinearMap.comp (upIter F V j₀ (ℓ - j₀))
    have hlift_inj : Function.Injective lift :=
      eCast.injective.comp (upIter_injective (F := F) (V := V) (j := j₀) (r := ℓ - j₀) (by omega))
    cases j₀ with
    | zero =>
      have hsub : LinearMap.range lift ≤ Module.End.eigenspace A (grassmannEigenvalue p n ℓ 0) := by
        rintro _ ⟨v, rfl⟩
        rw [Module.End.mem_eigenspace_iff]
        change A (eCast (upIter F V 0 (ℓ - 0) v)) =
          grassmannEigenvalue p n ℓ 0 • eCast (upIter F V 0 (ℓ - 0) v)
        rw [grassmannFunEquiv_apply]
        exact grassmannAdjOp_upIter_of_ker (F := F) (V := V) (ℓ := ℓ) (j := 0)
          h1 (Nat.zero_le ℓ) (by omega) v (fun _ h => by omega)
      have hrk : Module.finrank ℝ (LinearMap.range lift) = 1 := by
        rw [LinearMap.finrank_range_of_inj hlift_inj, Module.finrank_pi]
        have h0 := card_grassmannVertex (F := F) (V := V) (ℓ := 0) (Nat.zero_le n)
        rw [qBinom_zero] at h0
        exact_mod_cast h0
      have hmono : (1 : ℝ) ≤
          (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ 0)) : ℝ) := by
        exact_mod_cast hrk ▸ Submodule.finrank_mono hsub
      simpa [grassmannMultiplicity, qBinom_zero] using hmono
    | succ m =>
      have hsub : (LinearMap.ker (downOp F V m)).map lift ≤
          Module.End.eigenspace A (grassmannEigenvalue p n ℓ (m + 1)) := by
        rintro _ ⟨v, hv, rfl⟩
        rw [Module.End.mem_eigenspace_iff]
        change A (eCast (upIter F V (m + 1) (ℓ - (m + 1)) v)) =
          grassmannEigenvalue p n ℓ (m + 1) • eCast (upIter F V (m + 1) (ℓ - (m + 1)) v)
        rw [grassmannFunEquiv_apply]
        have hv' : ∀ (m' : ℕ) (h : m + 1 = m' + 1), downOp F V m' (h ▸ v) = 0 := by
          intro m' hm'
          have hmm : m' = m := by omega
          subst hmm
          exact LinearMap.mem_ker.1 hv
        exact grassmannAdjOp_upIter_of_ker (F := F) (V := V) (ℓ := ℓ) (j := m + 1)
          h1 hle (by omega) v hv'
      have hrk_map : (Module.finrank ℝ ↥((LinearMap.ker (downOp F V m)).map lift) : ℝ) =
          grassmannMultiplicity p n (m + 1) := by
        rw [finrank_map_of_injective hlift_inj]
        exact finrank_ker_downOp (F := F) (V := V) (m := m) (by omega)
      rw [← hrk_map]
      exact_mod_cast Submodule.finrank_mono hsub
  have hge (j' : Fin (ℓ + 1)) :
      grassmannMultiplicity p n j'.1 ≤
        (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) : ℝ) :=
    hge_nat j'.1 (Nat.lt_succ_iff.1 j'.2)
  -- Pairwise distinct eigenvalues ⇒ independent eigenspaces ⇒ sum of finranks ≤ dim W_ℓ
  have hinj_ev : Function.Injective (fun j' : Fin (ℓ + 1) => grassmannEigenvalue p n ℓ j'.1) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (grassmannEigenvalue_strictAnti Fintype.one_lt_card h2ℓ a.1 b.1 hlt
        (Nat.lt_succ_iff.1 b.2)).ne' hab
    · exact (grassmannEigenvalue_strictAnti Fintype.one_lt_card h2ℓ b.1 a.1 hgt
        (Nat.lt_succ_iff.1 a.2)).ne hab
  have hindep :
      iSupIndep (fun j' : Fin (ℓ + 1) =>
        Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) :=
    (Module.End.eigenspaces_iSupIndep A).comp hinj_ev
  have hsum_le :
      (∑ j' : Fin (ℓ + 1),
        (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) : ℝ)) ≤
      (Fintype.card (GrassmannVertex F V ℓ) : ℝ) := by
    have hnat : ∑ j' : Fin (ℓ + 1),
        Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) ≤
        Module.finrank ℝ (GrassmannVertex F V ℓ → ℝ) := by
      rw [← finrank_iSup_eq_sum_of_iSupIndep _ hindep]
      exact Submodule.finrank_le _
    rw [Module.finrank_pi] at hnat
    exact_mod_cast hnat
  -- Telescoping sum of multiplicities equals `[n choose ℓ]_p = |G(V, ℓ)_F|`.
  have htele :
      ∑ j' : Fin (ℓ + 1), grassmannMultiplicity p n j'.1 =
        (Fintype.card (GrassmannVertex F V ℓ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => grassmannMultiplicity p n k)]
    have ht : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), grassmannMultiplicity p n k = qBinom p n m := by
      intro m
      induction m with
      | zero => simp [grassmannMultiplicity]
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, grassmannMultiplicity, ite_eq_right (Nat.succ_ne_zero r),
          Nat.add_sub_cancel]
        ring
    rw [ht ℓ, card_grassmannVertex (by omega)]
  -- Since each term `≥ mult` and the sum `≤ ∑ mult`, every term equals `mult`!
  have hall_eq : ∀ j' : Fin (ℓ + 1),
      (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) : ℝ) =
        grassmannMultiplicity p n j'.1 := by
    intro j'
    have hdiff_le :
        ∑ i : Fin (ℓ + 1),
          ((Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ i.1)) : ℝ) -
            grassmannMultiplicity p n i.1) ≤ 0 := by
      rw [Finset.sum_sub_distrib, htele]; linarith
    have hdiff_nn : ∀ i : Fin (ℓ + 1),
        0 ≤ (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ i.1)) : ℝ) -
          grassmannMultiplicity p n i.1 := fun i => sub_nonneg.2 (hge i)
    have hsum0 :
        ∑ i : Fin (ℓ + 1),
          ((Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ i.1)) : ℝ) -
            grassmannMultiplicity p n i.1) = 0 :=
      le_antisymm hdiff_le (Finset.sum_nonneg fun i _ => hdiff_nn i)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hdiff_nn i)).1 hsum0 j'
      (Finset.mem_univ j')
    linarith
  exact hall_eq ⟨j, Nat.lt_succ_of_le hjℓ⟩

/-- **Fact 2.1(3)** (completeness of the spectrum): every real eigenvalue of `G(V, ℓ)_F`
(`1 ≤ ℓ ≤ n / 2`) equals `grassmannEigenvalue p n ℓ j` for some `j ≤ ℓ`. -/
theorem grassmannAdjOp_eigenvalue_mem {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ Module.finrank F V) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (grassmannAdjOp F V ℓ) μ) :
    ∃ j ≤ ℓ, μ = grassmannEigenvalue (Fintype.card F) (Module.finrank F V) ℓ j := by
  by_contra hnot
  push Not at hnot
  set p := Fintype.card F
  set n := Module.finrank F V
  set A := grassmannAdjOp F V ℓ
  -- The `ℓ + 1` eigenspaces already span the entire space `W_ℓ`.
  have hinj_ev : Function.Injective (fun j' : Fin (ℓ + 1) => grassmannEigenvalue p n ℓ j'.1) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (grassmannEigenvalue_strictAnti Fintype.one_lt_card h2ℓ a.1 b.1 hlt
        (Nat.lt_succ_iff.1 b.2)).ne' hab
    · exact (grassmannEigenvalue_strictAnti Fintype.one_lt_card h2ℓ b.1 a.1 hgt
        (Nat.lt_succ_iff.1 a.2)).ne hab
  have hindep :
      iSupIndep (fun j' : Fin (ℓ + 1) =>
        Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) :=
    (Module.End.eigenspaces_iSupIndep A).comp hinj_ev
  have hsum_eq :
      ∑ j' : Fin (ℓ + 1),
        Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) =
        Module.finrank ℝ (GrassmannVertex F V ℓ → ℝ) := by
    have hreal :
        (∑ j' : Fin (ℓ + 1),
          (Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) : ℝ)) =
        (Fintype.card (GrassmannVertex F V ℓ) : ℝ) := by
      have ht : ∀ m : ℕ,
          ∑ k ∈ Finset.range (m + 1), grassmannMultiplicity p n k = qBinom p n m := by
        intro m
        induction m with
        | zero => simp [grassmannMultiplicity]
        | succ r ih =>
          rw [Finset.sum_range_succ, ih, grassmannMultiplicity, ite_eq_right (Nat.succ_ne_zero r),
            Nat.add_sub_cancel]; ring
      calc _ = ∑ j' : Fin (ℓ + 1), grassmannMultiplicity p n j'.1 :=
              Finset.sum_congr rfl fun j' _ =>
                finrank_eigenspace_grassmannAdjOp h1 h2ℓ (Nat.lt_succ_iff.1 j'.2)
        _ = ∑ k ∈ Finset.range (ℓ + 1), grassmannMultiplicity p n k :=
              Fin.sum_univ_eq_sum_range (fun k => grassmannMultiplicity p n k) (ℓ + 1)
        _ = qBinom p n ℓ := ht ℓ
        _ = (Fintype.card (GrassmannVertex F V ℓ) : ℝ) := (card_grassmannVertex (by omega)).symm
    rw [Module.finrank_pi]
    exact_mod_cast hreal
  -- Adding `μ` gives `ℓ + 2` distinct eigenvalues, whose eigenspaces exceed `dim W_ℓ`!
  let ev : Option (Fin (ℓ + 1)) → ℝ := fun o =>
    match o with
    | none => μ
    | some j' => grassmannEigenvalue p n ℓ j'.1
  have hev_inj : Function.Injective ev := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j' => exact absurd hab (hnot j'.1 (Nat.lt_succ_iff.1 j'.2))
    | some j' =>
      cases b with
      | none => exact absurd hab.symm (hnot j'.1 (Nat.lt_succ_iff.1 j'.2))
      | some k' => exact congrArg some (hinj_ev hab)
  have hindep' : iSupIndep (fun o : Option (Fin (ℓ + 1)) => Module.End.eigenspace A (ev o)) :=
    (Module.End.eigenspaces_iSupIndep A).comp hev_inj
  have hle := Submodule.finrank_le (⨆ o : Option (Fin (ℓ + 1)), Module.End.eigenspace A (ev o))
  rw [finrank_iSup_eq_sum_of_iSupIndep _ hindep', Fintype.sum_option] at hle
  have hμ_pos : 0 < Module.finrank ℝ (Module.End.eigenspace A μ) := by
    rw [Module.End.HasEigenvalue] at hμ
    obtain ⟨v, hv, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p := Module.End.eigenspace A μ) hμ
    exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩
  change Module.finrank ℝ (Module.End.eigenspace A μ) +
      ∑ j' : Fin (ℓ + 1),
        Module.finrank ℝ (Module.End.eigenspace A (grassmannEigenvalue p n ℓ j'.1)) ≤ _ at hle
  omega


end Papers.toc_v021a010
