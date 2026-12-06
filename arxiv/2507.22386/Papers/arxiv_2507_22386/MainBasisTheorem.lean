module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2507_22386.QuotientBases
import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Main Basis Theorem, Maschke Splitting, and Avoidance Twins in `k[S_n]`

This module formalizes the Maschke unitality and direct-product decomposition (when `n!` is a unit
in `k`), the bases of `I_k` and `J_k`, the `k = 2` Catalan rank corollary, and the pattern-avoidance
twin bases from Sections 2.4, 2.6, and 2.7 of Darij Grinberg, *Rook sums in the symmetric group
algebra* (`arXiv:2507.22386`).

## Main declarations

* **Maschke unitality and direct product**: `exists_unity_of_proj_of_isUnit_factorial`,
  `idealToNonUnitalSubalgebra`, `subalgRingOfUnity`, `subalgAlgebraOfUnity`,
  `prodNonUnitalAlgEquivOfHasUnity`, `prodAlgEquivOfHasUnity`,
  `isCompl_and_prodEquiv_of_lAnn_of_hasUnity`, `isCompl_and_prodEquiv_of_quotientBasis`.
* **Main theorem (`thm.row.main` (c), (d), (g)) and corollaries (`cor.Nabla.span`,
  `cor.row.twin`)**: `idealIBasis`, `idealI_free`, `finrank_idealI`, `idealJBasis`, `idealJ_free`,
  `finrank_idealJ`, `row_main_splitting`, `idealI_two_eq_span_nabla`,
  `card_avInc_three_eq_catalan`, `finrank_idealI_two`, `idealIBasisTwin`, `idealJBasisTwin`,
  `quotientIdealIBasisTwin`, `quotientIdealJBasisTwin`.

## Source correspondence

* `rooksn.tex`:
  - `lem.maschke.unital` (`lines 4464–4517`), `lem.IxJ.gen` (`lines 4519–4599`),
    `lem.maschke.dirprod` (`lines 4601–4637`).
  - `thm.row.main` parts (c), (d), (g) (`lines 3099–3123`, `4650–4692`),
    `cor.Nabla.span` (`lines 3148–3163`, `4694–4723`), `cor.row.twin` (`lines 4771–4875`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators MonoidAlgebra

section MaschkeSplitting

/-- Lemma `lem.maschke.unital`: if `n!` is a unit in `k` and a two-sided ideal `I` of `k[S_n]`
admits a `k`-linear projection `π : k[S_n] →ₗ[k] I`, then `I` has a two-sided unity. -/
theorem exists_unity_of_proj_of_isUnit_factorial {k : Type*} [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k))
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (hIR : ∀ b a, b ∈ I → b * a ∈ I)
    (π : MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k] I)
    (hπ : ∀ x ∈ I, (π x : MonoidAlgebra k (Equiv.Perm (Fin n))) = x) :
    ∃ e ∈ I, ∀ u ∈ I, e * u = u ∧ u * e = u := by
  let invN : k := ((hn.unit⁻¹ : kˣ) : k)
  have hinvN : invN * (n.factorial : k) = 1 := by
    have h2 : invN * (hn.unit : k) = 1 := by
      change ((hn.unit⁻¹ : kˣ) : k) * (hn.unit : k) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact (congrArg (invN * ·) hn.unit_spec).symm.trans h2
  let avgL : MonoidAlgebra k (Equiv.Perm (Fin n)) → MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    fun a ↦ invN • ∑ σ : Equiv.Perm (Fin n),
      MonoidAlgebra.single σ (1 : k) * (π (MonoidAlgebra.single σ⁻¹ (1 : k) * a) :
        MonoidAlgebra k (Equiv.Perm (Fin n)))
  have havgL_mem : ∀ a, avgL a ∈ I := fun a ↦
    I.smul_mem invN (I.sum_mem fun σ _ ↦ hIL _ _ (π _).2)
  have havgL_proj : ∀ u ∈ I, avgL u = u := fun u hu ↦ by
    dsimp [avgL]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        MonoidAlgebra.single σ (1 : k) * (π (MonoidAlgebra.single σ⁻¹ (1 : k) * u) :
          MonoidAlgebra k (Equiv.Perm (Fin n))) = u := fun σ ↦ by
      rw [hπ _ (hIL _ _ hu), ← mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel,
        mul_one, ← MonoidAlgebra.one_def, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, hinvN, one_smul]
  have havgL_mul : ∀ (τ : Equiv.Perm (Fin n)) (a : MonoidAlgebra k (Equiv.Perm (Fin n))),
      avgL (MonoidAlgebra.single τ (1 : k) * a) = MonoidAlgebra.single τ (1 : k) * avgL a :=
    fun τ a ↦ by
      dsimp [avgL]
      rw [mul_smul_comm, Finset.mul_sum]
      refine congrArg (invN • ·) ?_
      refine Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ fun σ ↦ ?_
      simp only [Equiv.coe_mulLeft, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one,
        mul_inv_rev, inv_inv, mul_inv_cancel, one_mul]
  let avgR : MonoidAlgebra k (Equiv.Perm (Fin n)) → MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    fun a ↦ invN • ∑ σ : Equiv.Perm (Fin n),
      (π (a * MonoidAlgebra.single σ⁻¹ (1 : k)) : MonoidAlgebra k (Equiv.Perm (Fin n))) *
        MonoidAlgebra.single σ (1 : k)
  have havgR_mem : ∀ a, avgR a ∈ I := fun a ↦
    I.smul_mem invN (I.sum_mem fun σ _ ↦ hIR _ _ (π _).2)
  have havgR_proj : ∀ u ∈ I, avgR u = u := fun u hu ↦ by
    dsimp [avgR]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (π (u * MonoidAlgebra.single σ⁻¹ (1 : k)) : MonoidAlgebra k (Equiv.Perm (Fin n))) *
          MonoidAlgebra.single σ (1 : k) = u := fun σ ↦ by
      rw [hπ _ (hIR _ _ hu), mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel,
        mul_one, ← MonoidAlgebra.one_def, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, hinvN, one_smul]
  have havgR_mul : ∀ (a : MonoidAlgebra k (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n)),
      avgR (a * MonoidAlgebra.single τ (1 : k)) = avgR a * MonoidAlgebra.single τ (1 : k) :=
    fun a τ ↦ by
      dsimp [avgR]
      rw [smul_mul_assoc, Finset.sum_mul]
      refine congrArg (invN • ·) ?_
      refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ ?_
      simp only [Equiv.coe_mulRight, mul_assoc, MonoidAlgebra.single_mul_single, mul_one,
        mul_inv_rev, inv_inv, inv_mul_cancel]
  have havgL_add : ∀ a b, avgL (a + b) = avgL a + avgL b := fun a b ↦ by
    simp only [avgL, mul_add, map_add, Submodule.coe_add, Finset.sum_add_distrib, smul_add]
  have havgL_smul : ∀ (r : k) a, avgL (r • a) = r • avgL a := fun r a ↦ by
    simp only [avgL, mul_smul_comm, map_smul, SetLike.val_smul, Finset.smul_sum, smul_comm invN r]
  have havgR_add : ∀ a b, avgR (a + b) = avgR a + avgR b := fun a b ↦ by
    simp only [avgR, add_mul, map_add, Submodule.coe_add, Finset.sum_add_distrib, smul_add]
  have havgR_smul : ∀ (r : k) a, avgR (r • a) = r • avgR a := fun r a ↦ by
    simp only [avgR, smul_mul_assoc, map_smul, SetLike.val_smul, Finset.smul_sum, smul_comm invN r]
  have havgL_mul_all : ∀ a b, avgL (a * b) = a * avgL b := fun a b ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [avgL]
    | add _ _ hx hy => rw [add_mul, havgL_add, hx, hy, add_mul]
    | single τ r =>
      rw [show MonoidAlgebra.single τ r = r • MonoidAlgebra.single τ (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_mul_assoc, havgL_smul,
        havgL_mul, smul_mul_assoc]
  have havgR_mul_all : ∀ a b, avgR (a * b) = avgR a * b := fun a b ↦ by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp [avgR]
    | add _ _ hx hy => rw [mul_add, havgR_add, hx, hy, mul_add]
    | single τ r =>
      rw [show MonoidAlgebra.single τ r = r • MonoidAlgebra.single τ (1 : k) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], mul_smul_comm, havgR_smul,
        havgR_mul, mul_smul_comm]
  let eR : MonoidAlgebra k (Equiv.Perm (Fin n)) := avgL 1
  let eL : MonoidAlgebra k (Equiv.Perm (Fin n)) := avgR 1
  have heR_mem : eR ∈ I := havgL_mem 1
  have heL_mem : eL ∈ I := havgR_mem 1
  have hu_eR : ∀ u ∈ I, u * eR = u := fun u hu ↦ by
    calc
      u * eR = u * avgL 1 := rfl
      _ = avgL (u * 1) := (havgL_mul_all u 1).symm
      _ = avgL u := by rw [mul_one]
      _ = u := havgL_proj u hu
  have heL_u : ∀ u ∈ I, eL * u = u := fun u hu ↦ by
    calc
      eL * u = avgR 1 * u := rfl
      _ = avgR (1 * u) := (havgR_mul_all 1 u).symm
      _ = avgR u := by rw [one_mul]
      _ = u := havgR_proj u hu
  have heEq : eL = eR := (hu_eR eL heL_mem).symm.trans (heL_u eR heR_mem)
  refine ⟨eR, heR_mem, fun u hu ↦ ⟨?_, hu_eR u hu⟩⟩
  rw [← heEq]
  exact heL_u u hu

/-- Package a two-sided ideal as a `NonUnitalSubalgebra`. -/
@[expose]
def idealToNonUnitalSubalgebra {k : Type*} [CommRing k] {n : ℕ}
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) :
    NonUnitalSubalgebra k (MonoidAlgebra k (Equiv.Perm (Fin n))) where
  toSubmodule := I
  mul_mem' {_ _} _ hb := hIL _ _ hb

/-- Equip a `NonUnitalSubalgebra` that has a two-sided unity `e` with its canonical unital
`Ring` structure (`1 = e`), preserving the existing `NonUnitalRing` operations. -/
@[expose, instance_reducible]
noncomputable def subalgRingOfUnity {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (S : NonUnitalSubalgebra k A) (e : S) (he : ∀ x : S, e * x = x ∧ x * e = x) : Ring S :=
  let _ : One S := ⟨e⟩
  let _ : NatCast S := ⟨fun m ↦ (m : k) • e⟩
  let _ : IntCast S := ⟨fun z ↦ (z : k) • e⟩
  { (inferInstance : NonUnitalRing S) with
    one := e
    one_mul := fun x ↦ (he x).1
    mul_one := fun x ↦ (he x).2
    npow := npowRec
    npow_zero := fun _ ↦ rfl
    npow_succ := fun _ _ ↦ rfl
    natCast := fun m ↦ (m : k) • e
    natCast_zero := by change ((0 : ℕ) : k) • e = 0; simp
    natCast_succ := fun m ↦ by
      change ((m + 1 : ℕ) : k) • e = (m : k) • e + e
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    intCast := fun z ↦ (z : k) • e
    intCast_ofNat := fun m ↦ by change ((m : ℤ) : k) • e = (m : k) • e; simp
    intCast_negSucc := fun m ↦ by
      change (Int.negSucc m : k) • e = -(((m + 1 : ℕ) : k) • e)
      rw [Int.cast_negSucc, neg_smul] }

/-- Equip a `NonUnitalSubalgebra` that has a two-sided unity `e` with its canonical unital
`Algebra k` structure (`r ↦ r • e`), preserving the existing `SMul k S` action. -/
@[expose, instance_reducible]
noncomputable def subalgAlgebraOfUnity {k A : Type*} [CommRing k] [Ring A]
    [Algebra k A] (S : NonUnitalSubalgebra k A) (e : S)
    (he : ∀ x : S, e * x = x ∧ x * e = x) :
    let _ : Ring S := subalgRingOfUnity S e he
    Algebra k S :=
  let _ : Ring S := subalgRingOfUnity S e he
  { toSMul := inferInstance
    algebraMap :=
      { toFun := fun r ↦ r • e
        map_one' := one_smul k e
        map_mul' := fun r s ↦ Subtype.ext <| by
          change (r * s) • e.1 = (r • e.1) * (s • e.1)
          have hee : e.1 * e.1 = e.1 := congrArg Subtype.val (he e).1
          rw [smul_mul_smul_comm, hee]
        map_zero' := zero_smul k e
        map_add' := fun r s ↦ add_smul r s e }
    commutes' := fun r x ↦ by
      change (r • e) * x = x * (r • e)
      rw [smul_mul_assoc, mul_smul_comm, (he x).1, (he x).2]
    smul_def' := fun r x ↦ by
      change r • x = (r • e) * x
      rw [smul_mul_assoc, (he x).1] }

/-- Lemma `lem.IxJ.gen`: if `I, J` are mutually left-annihilating two-sided ideals and `I` has a
unity, then `k[S_n] ≃ I × J` as non-unital `k`-algebras. -/
noncomputable def prodNonUnitalAlgEquivOfHasUnity {k : Type*} [CommRing k] {n : ℕ}
    (I J : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (hIR : ∀ b a, b ∈ I → b * a ∈ I)
    (hJL : ∀ a b, b ∈ J → a * b ∈ J) (hJR : ∀ b a, b ∈ J → b * a ∈ J)
    (hI_ann : I = lAnn k (J : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (hJ_ann : J = lAnn k (I : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (eI : MonoidAlgebra k (Equiv.Perm (Fin n))) (heImem : eI ∈ I)
    (heI : ∀ u ∈ I, eI * u = u ∧ u * eI = u) :
    NonUnitalAlgEquiv k (MonoidAlgebra k (Equiv.Perm (Fin n)))
      (idealToNonUnitalSubalgebra I hIL × idealToNonUnitalSubalgebra J hJL) := by
  have hIJ : ∀ u ∈ I, ∀ v ∈ J, u * v = 0 := fun u hu v hv ↦ by
    have huL : u ∈ lAnn k (J : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := hI_ann ▸ hu
    exact mem_lAnn.mp huL v hv
  have hJI : ∀ v ∈ J, ∀ u ∈ I, v * u = 0 := fun v hv u hu ↦ by
    have hvL : v ∈ lAnn k (I : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := hJ_ann ▸ hv
    exact mem_lAnn.mp hvL u hu
  let eJ : MonoidAlgebra k (Equiv.Perm (Fin n)) := 1 - eI
  have heJmem : eJ ∈ J := by
    rw [hJ_ann, mem_lAnn]
    intro u hu
    rw [sub_mul, one_mul, (heI u hu).1, sub_self]
  have heJ : ∀ v ∈ J, eJ * v = v ∧ v * eJ = v := fun v hv ↦ by
    refine ⟨?_, ?_⟩
    · rw [sub_mul, one_mul, hIJ eI heImem v hv, sub_zero]
    · rw [mul_sub, mul_one, hJI v hv eI heImem, sub_zero]
  exact
    { toFun := fun a ↦ (⟨eI * a, hIR eI a heImem⟩, ⟨eJ * a, hJR eJ a heJmem⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun a b ↦ Prod.ext (Subtype.ext (mul_add _ _ _)) (Subtype.ext (mul_add _ _ _))
      map_smul' := fun r a ↦ Prod.ext (Subtype.ext (mul_smul_comm _ _ _))
        (Subtype.ext (mul_smul_comm _ _ _))
      map_mul' := fun a b ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change eI * (a * b) = (eI * a) * (eI * b)
          have h1 : (eI * a) * (eI * b) = eI * (a * (eI * b)) := by simp only [mul_assoc]
          have hzero : eI * (a * (eJ * b)) = 0 := by
            have ha' : eI * a ∈ I := hIR eI a heImem
            have hb' : eJ * b ∈ J := hJR eJ b heJmem
            rw [← mul_assoc]
            exact hIJ _ ha' _ hb'
          calc
            eI * (a * b) = eI * (a * (eI * b + eJ * b)) := by
              rw [← add_mul, show eI + eJ = 1 by simp [eJ], one_mul]
            _ = eI * (a * (eI * b)) + eI * (a * (eJ * b)) := by rw [mul_add, mul_add]
            _ = (eI * a) * (eI * b) + 0 := by rw [h1, hzero]
            _ = (eI * a) * (eI * b) := add_zero _
        · change eJ * (a * b) = (eJ * a) * (eJ * b)
          have hzero : eJ * (a * (eI * b)) = 0 := by
            have ha' : eJ * a ∈ J := hJR eJ a heJmem
            have hb' : eI * b ∈ I := hIR eI b heImem
            rw [← mul_assoc]
            exact hJI _ ha' _ hb'
          calc
            eJ * (a * b) = eJ * (a * (eI * b + eJ * b)) := by
              rw [← add_mul, show eI + eJ = 1 by simp [eJ], one_mul]
            _ = eJ * (a * (eI * b)) + eJ * (a * (eJ * b)) := by rw [mul_add, mul_add]
            _ = 0 + (eJ * a) * (eJ * b) := by rw [hzero, mul_assoc]
            _ = (eJ * a) * (eJ * b) := zero_add _
      left_inv := fun a ↦ by
        change eI * a + eJ * a = a
        rw [← add_mul, show eI + eJ = 1 by simp [eJ], one_mul]
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext <| by
          change eI * (p.1.1 + p.2.1) = p.1.1
          rw [mul_add, (heI p.1.1 p.1.2).1, hIJ eI heImem p.2.1 p.2.2, add_zero])
        (Subtype.ext <| by
          change eJ * (p.1.1 + p.2.1) = p.2.1
          rw [mul_add]
          have hz : eJ * p.1.1 = 0 := hJI eJ heJmem p.1.1 p.1.2
          have hv : eJ * p.2.1 = p.2.1 := (heJ p.2.1 p.2.2).1
          rw [hz, hv, zero_add]) }

/-- Upgrade `prodNonUnitalAlgEquivOfHasUnity` to a unital `k`-algebra isomorphism
`k[S_n] ≃ₐ[k] I × J` with respect to the unital `k`-algebra structures on `I` and `J` given by
their two-sided unities. -/
noncomputable def prodAlgEquivOfHasUnity {k : Type*} [CommRing k] {n : ℕ}
    (I J : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (hIR : ∀ b a, b ∈ I → b * a ∈ I)
    (hJL : ∀ a b, b ∈ J → a * b ∈ J) (hJR : ∀ b a, b ∈ J → b * a ∈ J)
    (hI_ann : I = lAnn k (J : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (hJ_ann : J = lAnn k (I : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (eI : idealToNonUnitalSubalgebra I hIL) (heI : ∀ u, eI * u = u ∧ u * eI = u)
    (eJ : idealToNonUnitalSubalgebra J hJL) (heJ : ∀ v, eJ * v = v ∧ v * eJ = v) :
    let _ := subalgRingOfUnity _ eI heI; let _ := subalgAlgebraOfUnity _ eI heI
    let _ := subalgRingOfUnity _ eJ heJ; let _ := subalgAlgebraOfUnity _ eJ heJ
    MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k]
      (idealToNonUnitalSubalgebra I hIL × idealToNonUnitalSubalgebra J hJL) :=
  let _ := subalgRingOfUnity _ eI heI; let _ := subalgAlgebraOfUnity _ eI heI
  let _ := subalgRingOfUnity _ eJ heJ; let _ := subalgAlgebraOfUnity _ eJ heJ
  let φ := prodNonUnitalAlgEquivOfHasUnity I J hIL hIR hJL hJR hI_ann hJ_ann eI.1 eI.2
    fun u hu ↦ by
      have h := heI ⟨u, hu⟩
      exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
  { toFun := φ
    invFun := φ.symm
    left_inv := φ.left_inv
    right_inv := φ.right_inv
    map_mul' := φ.map_mul'
    map_add' := φ.map_add'
    commutes' := fun r ↦ by
      change φ (algebraMap k _ r) = algebraMap k _ r
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      have hsm : φ (r • 1) = r • φ 1 := φ.map_smul' r 1
      rw [hsm]
      congr 1
      obtain ⟨a, ha⟩ := φ.toEquiv.surjective 1
      change φ a = 1 at ha
      calc
        φ 1 = φ 1 * 1 := (mul_one (φ 1)).symm
        _ = φ 1 * φ a := by rw [ha]
        _ = φ (1 * a) := (φ.map_mul' 1 a).symm
        _ = φ a := by rw [one_mul]
        _ = 1 := ha }

/-- Lemma `lem.IxJ.gen` (splitting, unities, and direct-product isomorphism). -/
theorem isCompl_and_prodEquiv_of_lAnn_of_hasUnity {k : Type*} [CommRing k] {n : ℕ}
    (I J : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (hIR : ∀ b a, b ∈ I → b * a ∈ I)
    (hJL : ∀ a b, b ∈ J → a * b ∈ J) (hJR : ∀ b a, b ∈ J → b * a ∈ J)
    (hI_ann : I = lAnn k (J : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (hJ_ann : J = lAnn k (I : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (hUnity : ∃ e ∈ I, ∀ u ∈ I, e * u = u ∧ u * e = u) :
    IsCompl I J ∧
      ∃ (eI : idealToNonUnitalSubalgebra I hIL) (eJ : idealToNonUnitalSubalgebra J hJL)
        (heI : ∀ u, eI * u = u ∧ u * eI = u) (heJ : ∀ v, eJ * v = v ∧ v * eJ = v),
        let _ := subalgRingOfUnity _ eI heI; let _ := subalgAlgebraOfUnity _ eI heI
        let _ := subalgRingOfUnity _ eJ heJ; let _ := subalgAlgebraOfUnity _ eJ heJ
        Nonempty (MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k]
          (idealToNonUnitalSubalgebra I hIL × idealToNonUnitalSubalgebra J hJL)) := by
  rcases hUnity with ⟨eI, heImem, heI⟩
  have hIJ : ∀ u ∈ I, ∀ v ∈ J, u * v = 0 := fun u hu v hv ↦
    mem_lAnn.mp (hI_ann ▸ hu) v hv
  have hJI : ∀ v ∈ J, ∀ u ∈ I, v * u = 0 := fun v hv u hu ↦
    mem_lAnn.mp (hJ_ann ▸ hv) u hu
  let eJ : MonoidAlgebra k (Equiv.Perm (Fin n)) := 1 - eI
  have heJmem : eJ ∈ J := by
    rw [hJ_ann, mem_lAnn]
    intro u hu
    rw [sub_mul, one_mul, (heI u hu).1, sub_self]
  have heJ : ∀ v ∈ J, eJ * v = v ∧ v * eJ = v := fun v hv ↦
    ⟨by rw [sub_mul, one_mul, hIJ eI heImem v hv, sub_zero],
      by rw [mul_sub, mul_one, hJI v hv eI heImem, sub_zero]⟩
  have hcompl : IsCompl I J := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun u ⟨huI, huJ⟩ ↦ ?_, eq_top_iff.mpr fun a _ ↦ ?_⟩
    · rw [Submodule.mem_bot, ← (heJ u huJ).2]
      exact hIJ u huI eJ heJmem
    · rw [show a = eI * a + eJ * a by rw [← add_mul, show eI + eJ = 1 by simp [eJ], one_mul]]
      exact Submodule.add_mem_sup (hIR eI a heImem) (hJR eJ a heJmem)
  let eI' : idealToNonUnitalSubalgebra I hIL := ⟨eI, heImem⟩
  let eJ' : idealToNonUnitalSubalgebra J hJL := ⟨eJ, heJmem⟩
  have heI' : ∀ u, eI' * u = u ∧ u * eI' = u := fun u ↦
    ⟨Subtype.ext (heI u.1 u.2).1, Subtype.ext (heI u.1 u.2).2⟩
  have heJ' : ∀ v, eJ' * v = v ∧ v * eJ' = v := fun v ↦
    ⟨Subtype.ext (heJ v.1 v.2).1, Subtype.ext (heJ v.1 v.2).2⟩
  exact ⟨hcompl, eI', eJ', heI', heJ',
    ⟨prodAlgEquivOfHasUnity I J hIL hIR hJL hJR hI_ann hJ_ann eI' heI' eJ' heJ'⟩⟩

/-- Lemma `lem.maschke.dirprod`: Maschke direct-product splitting from a quotient basis. -/
theorem isCompl_and_prodEquiv_of_quotientBasis {k : Type*} [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k))
    (I J : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (hIR : ∀ b a, b ∈ I → b * a ∈ I)
    (hJL : ∀ a b, b ∈ J → a * b ∈ J) (hJR : ∀ b a, b ∈ J → b * a ∈ J)
    (hI_ann : I = lAnn k (J : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    (hJ_ann : J = lAnn k (I : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))))
    {Jset : Set (Equiv.Perm (Fin n))}
    (bQ : Module.Basis Jset k (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I))
    (hbQ : ∀ j : Jset, bQ j = I.mkQ (MonoidAlgebra.single j.1 (1 : k))) :
    IsCompl I J ∧
      ∃ (eI : idealToNonUnitalSubalgebra I hIL) (eJ : idealToNonUnitalSubalgebra J hJL)
        (heI : ∀ u, eI * u = u ∧ u * eI = u) (heJ : ∀ v, eJ * v = v ∧ v * eJ = v),
        let _ := subalgRingOfUnity _ eI heI; let _ := subalgAlgebraOfUnity _ eI heI
        let _ := subalgRingOfUnity _ eJ heJ; let _ := subalgAlgebraOfUnity _ eJ heJ
        Nonempty (MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k]
          (idealToNonUnitalSubalgebra I hIL × idealToNonUnitalSubalgebra J hJL)) := by
  let b := MonoidAlgebra.basis (Equiv.Perm (Fin n)) k
  have hb : ∀ w, b w = MonoidAlgebra.single w (1 : k) := fun w ↦ by simp [b]
  obtain ⟨π, hπ⟩ := exists_linearProj_of_quotient_basis b disjoint_compl_right
    (Set.union_compl_self Jset) I bQ (fun j ↦ by rw [hb j.1, hbQ j])
  have hU := exists_unity_of_proj_of_isUnit_factorial hn I hIL hIR π hπ
  exact isCompl_and_prodEquiv_of_lAnn_of_hasUnity I J hIL hIR hJL hJR hI_ann hJ_ann hU

end MaschkeSplitting

section MainTheoremAndCorollaries

/-- Theorem `thm.row.main` part (c): `I_{k₀}` is a free `k`-module with basis indexed by
`Av_n(k₀ + 1)`. -/
noncomputable def idealIBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avInc n (k₀ + 1) } k (idealI k n k₀) :=
  let b := MonoidAlgebra.basis (Equiv.Perm (Fin n)) k
  let Jset : Set (Equiv.Perm (Fin n)) := { w | w ∉ avInc n (k₀ + 1) }
  let Kset : Set (Equiv.Perm (Fin n)) := { w | w ∈ avInc n (k₀ + 1) }
  let bQ : Module.Basis Jset k (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealI k n k₀) :=
    quotientIdealIBasis k n k₀
  have hdisj : Disjoint Jset Kset :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1 h2
  have hcov : Jset ∪ Kset = Set.univ :=
    Set.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      by_cases hw : w ∈ avInc n (k₀ + 1)
      · exact Or.inr hw
      · exact Or.inl hw⟩
  subBasisOfQuotientBasis b hdisj hcov (idealI k n k₀) bQ (fun j ↦
    (quotientIdealIBasis_apply k n k₀ j).trans rfl)

theorem idealI_free (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Free k (idealI k n k₀) :=
  Module.Free.of_basis (idealIBasis k n k₀)

theorem finrank_idealI (k : Type*) [CommRing k] [StrongRankCondition k] (n k₀ : ℕ) :
    Module.finrank k (idealI k n k₀) = (avInc n (k₀ + 1)).card := by
  rw [Module.finrank_eq_card_basis (idealIBasis k n k₀), Fintype.card_coe]

/-- Theorem `thm.row.main` part (d): `J_{k₀}` is a free `k`-module with basis indexed by
`S_n \ Av_n(k₀ + 1)`. -/
noncomputable def idealJBasis (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } k (idealJ k n k₀) :=
  let b := MonoidAlgebra.basis (Equiv.Perm (Fin n)) k
  let Jset : Set (Equiv.Perm (Fin n)) := { w | w ∈ avInc n (k₀ + 1) }
  let Kset : Set (Equiv.Perm (Fin n)) := { w | w ∉ avInc n (k₀ + 1) }
  let bQ : Module.Basis Jset k (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealJ k n k₀) :=
    quotientIdealJBasis k n k₀
  have hdisj : Disjoint Jset Kset :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2 h1
  have hcov : Jset ∪ Kset = Set.univ :=
    Set.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      by_cases hw : w ∈ avInc n (k₀ + 1)
      · exact Or.inl hw
      · exact Or.inr hw⟩
  subBasisOfQuotientBasis b hdisj hcov (idealJ k n k₀) bQ (fun j ↦
    (quotientIdealJBasis_apply k n k₀ j).trans rfl)

theorem idealJ_free (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Free k (idealJ k n k₀) :=
  Module.Free.of_basis (idealJBasis k n k₀)

theorem finrank_idealJ (k : Type*) [CommRing k] [StrongRankCondition k] (n k₀ : ℕ) :
    Module.finrank k (idealJ k n k₀) = (Finset.univ \ avInc n (k₀ + 1)).card := by
  rw [Module.finrank_eq_card_basis (idealJBasis k n k₀)]
  have hcard : Fintype.card { w : Equiv.Perm (Fin n) // w ∉ avInc n (k₀ + 1) } =
      (Finset.univ \ avInc n (k₀ + 1)).card := by
    rw [← Fintype.card_coe (Finset.univ \ avInc n (k₀ + 1))]
    refine Fintype.card_congr
      { toFun := fun w ↦ ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        invFun := fun w ↦ ⟨w.1, (Finset.mem_sdiff.mp w.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact hcard

/-- Theorem `thm.row.main` part (g): when `n!` is a unit in `k`, `k[S_n] = I_{k₀} ⊕ J_{k₀}`,
both `I_{k₀}` and `J_{k₀}` have unities, and `k[S_n] ≃ I_{k₀} × J_{k₀}` as `k`-algebras. -/
theorem row_main_splitting {k : Type*} [CommRing k] {n : ℕ} (hn : IsUnit ((n.factorial : ℕ) : k))
    (k₀ : ℕ) :
    IsCompl (idealI k n k₀) (idealJ k n k₀) ∧
      ∃ (eI : idealToNonUnitalSubalgebra (idealI k n k₀) (fun a _ hb ↦ mul_mem_idealI_left a hb))
        (eJ : idealToNonUnitalSubalgebra (idealJ k n k₀) (fun a _ hb ↦ mul_mem_idealJ_left a hb))
        (heI : ∀ u, eI * u = u ∧ u * eI = u) (heJ : ∀ v, eJ * v = v ∧ v * eJ = v),
        let _ := subalgRingOfUnity _ eI heI; let _ := subalgAlgebraOfUnity _ eI heI
        let _ := subalgRingOfUnity _ eJ heJ; let _ := subalgAlgebraOfUnity _ eJ heJ
        Nonempty (MonoidAlgebra k (Equiv.Perm (Fin n)) ≃ₐ[k]
          (idealToNonUnitalSubalgebra (idealI k n k₀) (fun a _ hb ↦ mul_mem_idealI_left a hb) ×
           idealToNonUnitalSubalgebra (idealJ k n k₀) (fun a _ hb ↦ mul_mem_idealJ_left a hb))) :=
  isCompl_and_prodEquiv_of_quotientBasis hn (idealI k n k₀) (idealJ k n k₀)
    (fun a _ hb ↦ mul_mem_idealI_left a hb)
    (fun _ b ha ↦ mul_mem_idealI_right b ha)
    (fun a _ hb ↦ mul_mem_idealJ_left a hb)
    (fun _ b ha ↦ mul_mem_idealJ_right b ha)
    (idealI_eq_lAnn_idealJ k n k₀) (idealJ_eq_lAnn_idealI k n k₀)
    (Jset := { w | w ∉ avInc n (k₀ + 1) })
    (quotientIdealIBasis k n k₀) (fun j ↦ quotientIdealIBasis_apply k n k₀ j)

private lemma setDecomp_two_eq_ofSubset {n : ℕ} (A : SetDecomp n 2) :
    A = SetDecomp.ofSubset (A.blocks 0) := by
  ext i x
  fin_cases i
  · simp [SetDecomp.blocks_ofSubset_zero]
  · simp only [Fin.mk_one, SetDecomp.blocks_ofSubset_one, Finset.mem_compl]
    have hdisj : Disjoint (A.blocks 0) (A.blocks 1) := A.pairwise_disjoint (by decide)
    constructor
    · intro hx h0; exact Finset.disjoint_right.mp hdisj hx h0
    · intro h0
      obtain ⟨j, hj, _⟩ := A.existsUnique_mem_blocks x
      fin_cases j
      · exact absurd hj h0
      · exact hj

/-- Corollary `cor.Nabla.span` part (a): `I_2` is the span of all rectangular rook sums
`∇_{B,A}`. -/
theorem idealI_two_eq_span_nabla (k : Type*) [CommRing k] (n : ℕ) :
    idealI k n 2 =
      Submodule.span k { x | ∃ A B : Finset (Fin n), x = nabla k B A } := by
  rw [idealI_eq_span_setDecomp_eq]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨A, B, rfl⟩
    have hA : A = SetDecomp.ofSubset (A.blocks 0) := setDecomp_two_eq_ofSubset A
    have hB : B = SetDecomp.ofSubset (B.blocks 0) := setDecomp_two_eq_ofSubset B
    rw [SetLike.mem_coe, hA, hB, rowNabla_ofSubset]
    exact Submodule.subset_span ⟨A.blocks 0, B.blocks 0, rfl⟩
  · rintro _ ⟨A, B, rfl⟩
    rw [SetLike.mem_coe, ← rowNabla_ofSubset]
    exact Submodule.subset_span ⟨SetDecomp.ofSubset A, SetDecomp.ofSubset B, rfl⟩

theorem mem_avInc_three_iff_avoids123 {n : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ avInc n 3 ↔ Equiv.Perm.Avoids123 w := by
  rw [mem_avInc, Equiv.Perm.avoids123_def]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨U, hU, hmono⟩
    let e := U.orderEmbOfFin hU
    refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide),
      hmono (U.orderEmbOfFin_mem hU 0) (U.orderEmbOfFin_mem hU 1) (e.strictMono (by decide)),
      hmono (U.orderEmbOfFin_mem hU 1) (U.orderEmbOfFin_mem hU 2) (e.strictMono (by decide))⟩
  · rintro ⟨i, j, k, hij, hjk, hwi, hwj⟩
    refine ⟨{i, j, k}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hjk.ne]
      · simp [hij.ne, (hij.trans hjk).ne]
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd hab (lt_irrefl _)
      · exact hwi
      · exact hwi.trans hwj
      · exact absurd hab (not_lt_of_gt hij)
      · exact absurd hab (lt_irrefl _)
      · exact hwj
      · exact absurd hab (not_lt_of_gt (hij.trans hjk))
      · exact absurd hab (not_lt_of_gt hjk)
      · exact absurd hab (lt_irrefl _)

/-- Corollary `cor.Nabla.span` part (b): `|Av_n(3)| = C_n` (Catalan number), so `I_2` is free of
rank `C_n`. -/
theorem card_avInc_three_eq_catalan (n : ℕ) : (avInc n 3).card = catalan n := by
  classical
  have heq : avInc n 3 = Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦
      Equiv.Perm.Avoids123 w := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_avInc_three_iff_avoids123
  rw [heq]
  exact Equiv.Perm.card_avoids123_eq_catalan n

theorem finrank_idealI_two (k : Type*) [CommRing k] [StrongRankCondition k] (n : ℕ) :
    Module.finrank k (idealI k n 2) = catalan n := by
  rw [finrank_idealI, card_avInc_three_eq_catalan]

/-- Corollary `cor.row.twin` part (a): `I_{k₀}` is free of rank `|Av'_n(k₀ + 1)|`. -/
noncomputable def idealIBasisTwin (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avDec n (k₀ + 1) } k (idealI k n k₀) :=
  (idealIBasis k n k₀).reindex
    { toFun := fun w ↦ ⟨revPerm n * w.1, mem_avInc_iff_revPerm_mul_mem_avDec.mp w.2⟩
      invFun := fun w ↦ ⟨revPerm n * w.1, mem_avDec_iff_revPerm_mul_mem_avInc.mp w.2⟩
      left_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc])
      right_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc]) }

theorem finrank_idealI_twin (k : Type*) [CommRing k] [StrongRankCondition k] (n k₀ : ℕ) :
    Module.finrank k (idealI k n k₀) = (avDec n (k₀ + 1)).card := by
  rw [Module.finrank_eq_card_basis (idealIBasisTwin k n k₀), Fintype.card_coe]

/-- Corollary `cor.row.twin` part (b): `J_{k₀}` is free of rank `|S_n \ Av'_n(k₀ + 1)|`. -/
noncomputable def idealJBasisTwin (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ avDec n (k₀ + 1) } k (idealJ k n k₀) :=
  (idealJBasis k n k₀).reindex
    { toFun := fun w ↦ ⟨revPerm n * w.1, fun h ↦
        w.2 (mem_avInc_iff_revPerm_mul_mem_avDec.mpr h)⟩
      invFun := fun w ↦ ⟨revPerm n * w.1, fun h ↦
        w.2 (mem_avDec_iff_revPerm_mul_mem_avInc.mpr h)⟩
      left_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc])
      right_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc]) }

theorem finrank_idealJ_twin (k : Type*) [CommRing k] [StrongRankCondition k] (n k₀ : ℕ) :
    Module.finrank k (idealJ k n k₀) = (Finset.univ \ avDec n (k₀ + 1)).card := by
  rw [Module.finrank_eq_card_basis (idealJBasisTwin k n k₀)]
  rw [← Fintype.card_coe (Finset.univ \ avDec n (k₀ + 1))]
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩⟩
      invFun := fun w ↦ ⟨w.1, (Finset.mem_sdiff.mp w.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Left multiplication by the longest permutation `revPerm n` on the quotient `k[S_n] ⧸ I`. -/
@[expose]
noncomputable def leftMulRevQuotientEquiv (k : Type*) [CommRing k] (n : ℕ)
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) :
    (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I) ≃ₗ[k]
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I) :=
  let f : MonoidAlgebra k (Equiv.Perm (Fin n)) →ₗ[k]
      MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I :=
    I.mkQ.comp (LinearMap.mulLeft k (MonoidAlgebra.single (revPerm n) (1 : k)))
  have hf : I ≤ LinearMap.ker f := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (hIL _ x hx)
  let qmap : (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I) →ₗ[k]
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ I) :=
    Submodule.liftQ I f hf
  { qmap with
    invFun := qmap
    left_inv := fun q ↦ by
      obtain ⟨a, rfl⟩ := I.mkQ_surjective q
      simp [qmap, f, ← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
    right_inv := fun q ↦ by
      obtain ⟨a, rfl⟩ := I.mkQ_surjective q
      simp [qmap, f, ← mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] }

@[simp]
theorem leftMulRevQuotientEquiv_mk (k : Type*) [CommRing k] (n : ℕ)
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    leftMulRevQuotientEquiv k n I hIL (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (MonoidAlgebra.single (revPerm n) (1 : k) * a) := rfl

theorem leftMulRevQuotientEquiv_mkQ (k : Type*) [CommRing k] (n : ℕ)
    (I : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))
    (hIL : ∀ a b, b ∈ I → a * b ∈ I) (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    leftMulRevQuotientEquiv k n I hIL (I.mkQ a) =
      I.mkQ (MonoidAlgebra.single (revPerm n) (1 : k) * a) := rfl

/-- Corollary `cor.row.twin` part (c): `k[S_n] ⧸ I_{k₀}` is free with basis
`(\overline{w})_{w ∉ Av'_n(k₀ + 1)}`. -/
noncomputable def quotientIdealIBasisTwin (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∉ avDec n (k₀ + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealI k n k₀) :=
  ((quotientIdealIBasis k n k₀).map
    (leftMulRevQuotientEquiv k n (idealI k n k₀) (fun a _ hb ↦ mul_mem_idealI_left a hb))).reindex
    { toFun := fun w ↦ ⟨revPerm n * w.1, fun h ↦
        w.2 (mem_avInc_iff_revPerm_mul_mem_avDec.mpr h)⟩
      invFun := fun w ↦ ⟨revPerm n * w.1, fun h ↦
        w.2 (mem_avDec_iff_revPerm_mul_mem_avInc.mpr h)⟩
      left_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc])
      right_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc]) }

@[simp]
theorem quotientIdealIBasisTwin_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∉ avDec n (k₀ + 1) }) :
    quotientIdealIBasisTwin k n k₀ w =
      (idealI k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)) := by
  rw [quotientIdealIBasisTwin, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change (leftMulRevQuotientEquiv k n (idealI k n k₀) _)
      (quotientIdealIBasis k n k₀ ⟨revPerm n * w.1, _⟩) = _
  rw [quotientIdealIBasis_apply, leftMulRevQuotientEquiv_mkQ, MonoidAlgebra.single_mul_single,
    ← mul_assoc, revPerm_mul_revPerm, one_mul, one_mul]

/-- Corollary `cor.row.twin` part (d): `k[S_n] ⧸ J_{k₀}` is free with basis
`(\overline{w})_{w ∈ Av'_n(k₀ + 1)}`. -/
noncomputable def quotientIdealJBasisTwin (k : Type*) [CommRing k] (n k₀ : ℕ) :
    Module.Basis { w : Equiv.Perm (Fin n) // w ∈ avDec n (k₀ + 1) } k
      (MonoidAlgebra k (Equiv.Perm (Fin n)) ⧸ idealJ k n k₀) :=
  ((quotientIdealJBasis k n k₀).map
    (leftMulRevQuotientEquiv k n (idealJ k n k₀) (fun a _ hb ↦ mul_mem_idealJ_left a hb))).reindex
    { toFun := fun w ↦ ⟨revPerm n * w.1, mem_avInc_iff_revPerm_mul_mem_avDec.mp w.2⟩
      invFun := fun w ↦ ⟨revPerm n * w.1, mem_avDec_iff_revPerm_mul_mem_avInc.mp w.2⟩
      left_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc])
      right_inv := fun w ↦ Subtype.ext (by simp [← mul_assoc]) }

@[simp]
theorem quotientIdealJBasisTwin_apply (k : Type*) [CommRing k] (n k₀ : ℕ)
    (w : { w : Equiv.Perm (Fin n) // w ∈ avDec n (k₀ + 1) }) :
    quotientIdealJBasisTwin k n k₀ w =
      (idealJ k n k₀).mkQ (MonoidAlgebra.single w.1 (1 : k)) := by
  rw [quotientIdealJBasisTwin, Module.Basis.reindex_apply, Module.Basis.map_apply]
  change (leftMulRevQuotientEquiv k n (idealJ k n k₀) _)
      (quotientIdealJBasis k n k₀ ⟨revPerm n * w.1, _⟩) = _
  rw [quotientIdealJBasis_apply, leftMulRevQuotientEquiv_mkQ, MonoidAlgebra.single_mul_single,
    ← mul_assoc, revPerm_mul_revPerm, one_mul, one_mul]

end MainTheoremAndCorollaries

end Papers.arxiv_2507_22386
