module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2507_22386.Basic
public import Papers.arxiv_2507_22386.ProductRule

/-!
# The $D$-Filtration and Triangularity Theorem for Rectangular Rook Sums

This module formalizes Sections 1.3 and 1.4 of Darij Grinberg, *Rook sums in the symmetric group
algebra* (`arXiv:2507.22386`), defining the $D$-filtration `ℱ_m` on `k[S_n]`, the integer
eigenvalue scalars `δ_{D,C,m}` and `δ̃_{D,B,m}`, and proving the triangularity theorems for linear
combinations of rectangular rook sums `∇_{D,α}`, `∇_{α,D}`, and subset rook sums `∇̃_{B,D}`.

## Main declarations

* **The $D$-filtration**: `dFiltration`, `dFiltration_def`, `tildeNabla_mem_dFiltration`,
  `dFiltration_mono`, `dFiltration_neg_eq_bot`, `dFiltration_neg_one_eq_bot`,
  `tildeNabla_empty_right`, `dFiltration_zero_eq_span`, `dFiltration_zero_eq_span_nabla`.
* **Structure constants and filtration action**: `deltaDCk`, `deltaDCk_def`,
  `nabla_sub_deltaDCk_mul_mem_dFiltration`.
* **Weighted combinations and antipode**: `nablaDAlpha`, `nablaDAlpha_def`, `nablaAlphaD`,
  `nablaAlphaD_def`, `deltaDAlpha`, `deltaDAlpha_def`, `antipode_nablaDAlpha`,
  `antipode_nablaAlphaD`, `nablaDAlpha_sub_deltaDAlpha_mul_mem_dFiltration`.
* **Annihilation and triangularity**: `commute_sub_smul_one`,
  `prod_range_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero`,
  `prod_Icc_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero`, `nablaDAlpha_mem_dFiltration`,
  `prod_nablaDAlpha_sub_deltaDAlpha_mul_nablaDAlpha`,
  `prod_nablaAlphaD_sub_deltaDAlpha_mul_nablaAlphaD`, `tildeDeltaDBk`, `tildeDeltaDBk_def`,
  `prod_tildeNabla_sub_tildeDeltaDBk_mul_tildeNabla`.

## Source correspondence

* `rooksn.tex`:
  - Section 1.3 (`lines 1168–1199`): `dFiltration`, `dFiltration_mono`, `dFiltration_neg_eq_bot`,
    `dFiltration_zero_eq_span`, `deltaDCk`.
  - Proposition `prop.Fk.1` (`lines 1203–1211`):
    `nabla_sub_deltaDCk_mul_mem_dFiltration`.
  - Definition `def.NabDalpha` (`lines 1336–1352`):
    `nablaDAlpha`, `deltaDAlpha`.
  - Proposition `prop.Fk.2` (`lines 1354–1364`):
    `nablaDAlpha_sub_deltaDAlpha_mul_mem_dFiltration`.
  - Proposition `prop.Fk.3` (`lines 1375–1385`):
    `prod_Icc_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero`,
    `prod_range_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero`.
  - Theorem `thm.NablaDal.triangular` (`lines 1409–1420`):
    `prod_nablaDAlpha_sub_deltaDAlpha_mul_nablaDAlpha`.
  - Theorem `thm.NablaDal.triangular2` (`lines 1445–1461`):
    `nablaAlphaD`, `antipode_nablaDAlpha`, `prod_nablaAlphaD_sub_deltaDAlpha_mul_nablaAlphaD`.
  - Corollary `cor.Nablatil.triangular` (`lines 1472–1486`):
    `tildeDeltaDBk`, `prod_tildeNabla_sub_tildeDeltaDBk_mul_tildeNabla`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators Function MonoidAlgebra

section DFiltrationDef

/-- The $D$-filtration subspace `ℱ_m = span_k { ∇̃_{D,C} | |C| ≤ m }` of `k[S_n]`. -/
@[expose]
noncomputable def dFiltration (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (m : ℤ) : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.span k { x | ∃ C : Finset (Fin n), (C.card : ℤ) ≤ m ∧ x = tildeNabla k D C }

theorem dFiltration_def (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n)) (m : ℤ) :
    dFiltration k D m =
      Submodule.span k { x | ∃ C : Finset (Fin n), (C.card : ℤ) ≤ m ∧ x = tildeNabla k D C } :=
  rfl

/-- Each generator `∇̃_{D,C}` with `|C| ≤ m` lies in `ℱ_m`. -/
theorem tildeNabla_mem_dFiltration {k : Type*} [CommRing k] {n : ℕ} (D C : Finset (Fin n))
    {m : ℤ} (hm : (C.card : ℤ) ≤ m) :
    tildeNabla k D C ∈ dFiltration k D m := by
  rw [dFiltration_def]
  exact Submodule.subset_span ⟨C, hm, rfl⟩

/-- The $D$-filtration is monotone: `m₁ ≤ m₂` implies `ℱ_{m₁} ≤ ℱ_{m₂}`. -/
theorem dFiltration_mono {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n))
    {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) :
    dFiltration k D m₁ ≤ dFiltration k D m₂ := by
  rw [dFiltration_def, dFiltration_def]
  refine Submodule.span_mono ?_
  rintro x ⟨C, hCm, rfl⟩
  exact ⟨C, hCm.trans h, rfl⟩

/-- For any negative index `m < 0`, `ℱ_m = ⊥`. -/
theorem dFiltration_neg_eq_bot {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n))
    {m : ℤ} (hm : m < 0) :
    dFiltration k D m = ⊥ := by
  rw [dFiltration_def]
  have hemp :
      ({ x : MonoidAlgebra k (Equiv.Perm (Fin n)) |
        ∃ C : Finset (Fin n), (C.card : ℤ) ≤ m ∧ x = tildeNabla k D C } :
        Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro C hC _
    omega
  rw [hemp, Submodule.span_empty]

@[simp]
theorem dFiltration_neg_one_eq_bot {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n)) :
    dFiltration k D (-1) = ⊥ :=
  dFiltration_neg_eq_bot D (by norm_num)

/-- `∇̃_{D,∅} = ∇_{∅,∅}` for every subset `D`. -/
theorem tildeNabla_empty_right {k : Type*} [Semiring k] {n : ℕ} (D : Finset (Fin n)) :
    tildeNabla k D ∅ = nabla k ∅ ∅ := by
  ext w
  simp [coeff_tildeNabla, coeff_nabla]

/-- The degree-zero piece `ℱ_0` is spanned by `∇̃_{D,∅}`. -/
theorem dFiltration_zero_eq_span {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n)) :
    dFiltration k D 0 = Submodule.span k {tildeNabla k D ∅} := by
  rw [dFiltration_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, hC, rfl⟩
    have hC0 : C.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hC0]
  · rintro rfl
    exact ⟨∅, by simp, rfl⟩

/-- The degree-zero piece `ℱ_0` is also spanned by `∇_{∅,∅}`. -/
theorem dFiltration_zero_eq_span_nabla {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n)) :
    dFiltration k D 0 = Submodule.span k {nabla k ∅ ∅} := by
  rw [dFiltration_zero_eq_span, tildeNabla_empty_right]

end DFiltrationDef

section FiltrationAction

/-- The integer scalar `δ_{D,C,m} = ∑_{B ⊆ D, |B| = m} ω_{B,C} (-1)^{m - |B ∩ C|} C(m, |B ∩ C|)`.
-/
@[expose]
def deltaDCk {n : ℕ} (D C : Finset (Fin n)) (m : ℕ) : ℤ :=
  ∑ B ∈ D.powersetCard m,
    (omegaBC B C : ℤ) * (Int.negOnePow ((m : ℤ) - (B ∩ C).card) : ℤ) *
      (m.choose (B ∩ C).card : ℤ)

theorem deltaDCk_def {n : ℕ} (D C : Finset (Fin n)) (m : ℕ) :
    deltaDCk D C m =
      ∑ B ∈ D.powersetCard m,
        (omegaBC B C : ℤ) * (Int.negOnePow ((m : ℤ) - (B ∩ C).card) : ℤ) *
          (m.choose (B ∩ C).card : ℤ) :=
  rfl

/-- Proposition `prop.Fk.1`: for `|C| = |D|` and `m : ℕ`, `(∇_{D,C} - δ_{D,C,m}) * ℱ_m ⊆ ℱ_{m-1}`.
-/
theorem nabla_sub_deltaDCk_mul_mem_dFiltration {k : Type*} [CommRing k] {n : ℕ}
    {D C : Finset (Fin n)} (hCD : C.card = D.card) (m : ℕ)
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} (hx : x ∈ dFiltration k D (m : ℤ)) :
    (nabla k D C - ((deltaDCk D C m : ℤ) : k) •
      (1 : MonoidAlgebra k (Equiv.Perm (Fin n)))) * x ∈ dFiltration k D ((m : ℤ) - 1) := by
  classical
  rw [dFiltration_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨A, hAm, rfl⟩
    have hAm' : A.card ≤ m := Int.ofNat_le.mp hAm
    let coeff : Finset (Fin n) → Finset (Fin n) → k := fun B V ↦
      (((omegaBC B C : ℤ) * (Int.negOnePow ((V.card : ℤ) - (B ∩ C).card) : ℤ) *
        (V.card.choose (B ∩ C).card : ℤ) : ℤ) : k)
    have hprod :
        nabla k D C * tildeNabla k D A =
          ∑ B ∈ D.powersetCard A.card,
            ∑ V ∈ A.powerset, coeff B V • tildeNabla k D V := by
      rw [tildeNabla_eq_sum_nabla D A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hAB : A.card = B.card := (Finset.mem_powersetCard.mp hB).2.symm
      rw [nabla_mul_nabla_eq_sum_tildeNabla hAB hCD, ← Nat.cast_smul_eq_nsmul k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul k, smul_smul]
      dsimp [coeff]
      congr 1
      push_cast
      ring
    have hsplit :
        nabla k D C * tildeNabla k D A =
          (∑ B ∈ D.powersetCard A.card, coeff B A) • tildeNabla k D A +
            ∑ B ∈ D.powersetCard A.card,
              ∑ V ∈ A.powerset.erase A, coeff B V • tildeNabla k D V := by
      rw [hprod, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      exact (Finset.add_sum_erase A.powerset (fun V ↦ coeff B V • tildeNabla k D V)
        (Finset.mem_powerset_self A)).symm
    have htail :
        (∑ B ∈ D.powersetCard A.card,
          ∑ V ∈ A.powerset.erase A, coeff B V • tildeNabla k D V) ∈
            dFiltration k D ((m : ℤ) - 1) := by
      refine Submodule.sum_mem _ fun B _ ↦ Submodule.sum_mem _ fun V hV ↦
        Submodule.smul_mem _ _ ?_
      have hVne : V ≠ A := (Finset.mem_erase.mp hV).1
      have hVA : V ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp hV).2
      have hVlt : V.card < A.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVA, hVne⟩)
      exact tildeNabla_mem_dFiltration D V (by omega)
    rw [sub_mul, smul_mul_assoc, one_mul, hsplit]
    rcases lt_or_eq_of_le hAm' with hlt | heq
    · have hAmem : tildeNabla k D A ∈ dFiltration k D ((m : ℤ) - 1) :=
        tildeNabla_mem_dFiltration D A (by omega)
      exact Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hAmem) htail)
        (Submodule.smul_mem _ _ hAmem)
    · have hdelta : (∑ B ∈ D.powersetCard A.card, coeff B A) = ((deltaDCk D C m : ℤ) : k) := by
        rw [deltaDCk_def, heq, Int.cast_sum]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        dsimp [coeff]
        rw [heq]
      rw [hdelta, add_sub_cancel_left]
      exact htail
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hy

end FiltrationAction

section WeightedSums

/-- Weighted sum `∇_{D,α} = ∑_{|C| = |D|} α_C ∇_{D,C}` in `k[S_n]`. -/
@[expose]
noncomputable def nablaDAlpha (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ C ∈ Finset.univ.powersetCard D.card, α C • nabla k D C

theorem nablaDAlpha_def (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) :
    nablaDAlpha k D α = ∑ C ∈ Finset.univ.powersetCard D.card, α C • nabla k D C :=
  rfl

/-- Reflected weighted sum `∇_{α,D} = ∑_{|C| = |D|} α_C ∇_{C,D}` in `k[S_n]`. -/
@[expose]
noncomputable def nablaAlphaD (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ C ∈ Finset.univ.powersetCard D.card, α C • nabla k C D

theorem nablaAlphaD_def (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) :
    nablaAlphaD k D α = ∑ C ∈ Finset.univ.powersetCard D.card, α C • nabla k C D :=
  rfl

/-- Weighted eigenvalue scalar `δ_{D,α,m} = ∑_{|C| = |D|} α_C δ_{D,C,m}` in `k`. -/
@[expose]
def deltaDAlpha (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) (m : ℕ) : k :=
  ∑ C ∈ Finset.univ.powersetCard D.card, α C * ((deltaDCk D C m : ℤ) : k)

theorem deltaDAlpha_def (k : Type*) [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) (m : ℕ) :
    deltaDAlpha k D α m =
      ∑ C ∈ Finset.univ.powersetCard D.card, α C * ((deltaDCk D C m : ℤ) : k) :=
  rfl

/-- The antipode sends `∇_{D,α}` to `∇_{α,D}`. -/
theorem antipode_nablaDAlpha {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) :
    antipode k n (nablaDAlpha k D α) = nablaAlphaD k D α := by
  rw [nablaDAlpha_def, nablaAlphaD_def, map_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [map_smul, antipode_nabla]

/-- The antipode sends `∇_{α,D}` to `∇_{D,α}`. -/
theorem antipode_nablaAlphaD {k : Type*} [CommRing k] {n : ℕ} (D : Finset (Fin n))
    (α : Finset (Fin n) → k) :
    antipode k n (nablaAlphaD k D α) = nablaDAlpha k D α := by
  rw [← antipode_nablaDAlpha, antipode_antipode]

/-- Proposition `prop.Fk.2`: for `m : ℕ`, `(∇_{D,α} - δ_{D,α,m}) * ℱ_m ⊆ ℱ_{m-1}`. -/
theorem nablaDAlpha_sub_deltaDAlpha_mul_mem_dFiltration {k : Type*} [CommRing k] {n : ℕ}
    (D : Finset (Fin n)) (α : Finset (Fin n) → k) (m : ℕ)
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} (hx : x ∈ dFiltration k D (m : ℤ)) :
    (nablaDAlpha k D α - deltaDAlpha k D α m •
      (1 : MonoidAlgebra k (Equiv.Perm (Fin n)))) * x ∈ dFiltration k D ((m : ℤ) - 1) := by
  have hexp :
      nablaDAlpha k D α - deltaDAlpha k D α m • (1 : MonoidAlgebra k (Equiv.Perm (Fin n))) =
        ∑ C ∈ Finset.univ.powersetCard D.card,
          α C • (nabla k D C - ((deltaDCk D C m : ℤ) : k) •
            (1 : MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
    rw [nablaDAlpha_def, deltaDAlpha_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [mul_smul, ← smul_sub]
  rw [hexp, Finset.sum_mul]
  refine Submodule.sum_mem _ fun C hC ↦ ?_
  rw [smul_mul_assoc]
  have hCD : C.card = D.card := (Finset.mem_powersetCard.mp hC).2
  exact Submodule.smul_mem _ _ (nabla_sub_deltaDCk_mul_mem_dFiltration hCD m hx)

end WeightedSums

section Triangularity

/-- Elements of the form `a - c • 1` in a `k`-algebra pairwise commute. -/
theorem commute_sub_smul_one {R : Type*} [Ring R] {k : Type*} [CommRing k] [Algebra k R]
    (a : R) (c₁ c₂ : k) :
    Commute (a - c₁ • (1 : R)) (a - c₂ • (1 : R)) := by
  have h1 : Commute a (c₂ • (1 : R)) := (Commute.one_right a).smul_right c₂
  have h2 : Commute (c₁ • (1 : R)) a := (Commute.one_left a).smul_left c₁
  have h3 : Commute (c₁ • (1 : R)) (c₂ • (1 : R)) :=
    ((Commute.one_right (1 : R)).smul_left c₁).smul_right c₂
  exact (Commute.refl a |>.sub_right h1).sub_left (h2.sub_right h3)

private lemma noncommProd_range_succ {R : Type*} [Monoid R] (f : ℕ → R)
    (hcomm : ∀ i j, Commute (f i) (f j)) (m : ℕ) :
    (Finset.range (m + 1)).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) =
      (Finset.range m).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) * f m := by
  have hnot : m ∉ Finset.range m := Finset.notMem_range_self
  have hcons : Finset.cons m (Finset.range m) hnot = Finset.range (m + 1) := by
    rw [Finset.cons_eq_insert, ← Finset.range_add_one]
  calc
    (Finset.range (m + 1)).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _)
      = (Finset.cons m (Finset.range m) hnot).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) :=
          Finset.noncommProd_congr hcons.symm (fun _ _ ↦ rfl) _
    _ = (Finset.range m).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) * f m :=
          Finset.noncommProd_cons' _ _ _ _ _

/-- Proposition `prop.Fk.3` (`ℕ` index form): for `m : ℕ` and `x ∈ ℱ_m`,
`(∏_{j=0}^m (∇_{D,α} - δ_{D,α,j})) * x = 0`. -/
theorem prod_range_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    (D : Finset (Fin n)) (α : Finset (Fin n) → k) (m : ℕ)
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} (hx : x ∈ dFiltration k D (m : ℤ)) :
    (Finset.range (m + 1)).noncommProd
        (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) * x = 0 := by
  induction m generalizing x with
  | zero =>
    rw [Finset.range_one, Finset.noncommProd_singleton]
    have hmem := nablaDAlpha_sub_deltaDAlpha_mul_mem_dFiltration D α 0 hx
    norm_num at hmem
    exact (Submodule.mem_bot k).mp hmem
  | succ m ih =>
    rw [noncommProd_range_succ (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j • 1)
      (fun _ _ ↦ commute_sub_smul_one _ _ _) (m + 1), mul_assoc]
    have hmem :
        (nablaDAlpha k D α - deltaDAlpha k D α (m + 1) •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n)))) * x ∈ dFiltration k D (m : ℤ) := by
      have h' := nablaDAlpha_sub_deltaDAlpha_mul_mem_dFiltration D α (m + 1) hx
      rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h'
    exact ih hmem

private lemma noncommProd_Icc_zero_natCast {R : Type*} [Monoid R] (f : ℕ → R)
    (hcomm : ∀ i j, Commute (f i) (f j)) (m : ℕ) :
    (Finset.Icc (0 : ℤ) (m : ℤ)).noncommProd (fun j ↦ f j.toNat)
        (fun _ _ _ _ _ ↦ hcomm _ _) =
      (Finset.range (m + 1)).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _) := by
  induction m with
  | zero =>
    have hIcc : Finset.Icc (0 : ℤ) (0 : ℕ) = {(0 : ℤ)} := by
      ext z
      simp only [Nat.cast_zero, Finset.mem_Icc, Finset.mem_singleton]
      omega
    calc
      (Finset.Icc (0 : ℤ) ((0 : ℕ) : ℤ)).noncommProd (fun j ↦ f j.toNat) _
        = ({(0 : ℤ)} : Finset ℤ).noncommProd (fun j ↦ f j.toNat) _ :=
            Finset.noncommProd_congr hIcc (fun _ _ ↦ rfl) _
      _ = f 0 := by rw [Finset.noncommProd_singleton]; rfl
      _ = (Finset.range (0 + 1)).noncommProd f _ := by
            rw [Finset.range_one, Finset.noncommProd_singleton]
  | succ m ih =>
    have hnotIcc : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (0 : ℤ) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hcons :
        Finset.cons ((m + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (m : ℤ)) hnotIcc =
          Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ) := by
      ext z
      simp only [Finset.mem_cons, Finset.mem_Icc]
      omega
    calc
      (Finset.Icc (0 : ℤ) ((m + 1 : ℕ) : ℤ)).noncommProd (fun j ↦ f j.toNat) _
        = (Finset.cons ((m + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (m : ℤ)) hnotIcc).noncommProd
            (fun j ↦ f j.toNat) _ :=
            Finset.noncommProd_congr hcons.symm (fun _ _ ↦ rfl) _
      _ = (Finset.Icc (0 : ℤ) (m : ℤ)).noncommProd (fun j ↦ f j.toNat) _ *
            f ((m + 1 : ℕ) : ℤ).toNat :=
            Finset.noncommProd_cons' _ _ _ _ _
      _ = (Finset.range (m + 1)).noncommProd f _ * f (m + 1) := by
            rw [ih, Int.toNat_natCast]
      _ = (Finset.range (m + 1 + 1)).noncommProd f _ :=
            (noncommProd_range_succ f hcomm (m + 1)).symm

/-- Proposition `prop.Fk.3` (`ℤ` index form): for `m ≥ -1` and `x ∈ ℱ_m`,
`(∏_{j=0}^m (∇_{D,α} - δ_{D,α,j})) * x = 0`. -/
theorem prod_Icc_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    (D : Finset (Fin n)) (α : Finset (Fin n) → k) {m : ℤ} (_hm : -1 ≤ m)
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} (hx : x ∈ dFiltration k D m) :
    (Finset.Icc (0 : ℤ) m).noncommProd
        (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j.toNat •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) * x = 0 := by
  by_cases hm0 : m < 0
  · have hIcc : Finset.Icc (0 : ℤ) m = ∅ := Finset.Icc_eq_empty (by omega)
    have hempty :
        (Finset.Icc (0 : ℤ) m).noncommProd
            (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j.toNat •
              (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
            (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) = 1 :=
      (Finset.noncommProd_congr hIcc (fun _ _ ↦ rfl) _).trans (Finset.noncommProd_empty _ _)
    rw [hempty, one_mul]
    rw [dFiltration_neg_eq_bot D hm0] at hx
    exact (Submodule.mem_bot k).mp hx
  · have hm_nonneg : 0 ≤ m := by omega
    obtain ⟨m₀, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
    rw [noncommProd_Icc_zero_natCast (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j • 1)
      (fun _ _ ↦ commute_sub_smul_one _ _ _)]
    exact prod_range_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero D α m₀ hx

/-- Every weighted rook sum `∇_{D,α}` lies in `ℱ_{|D|}`. -/
theorem nablaDAlpha_mem_dFiltration {k : Type*} [CommRing k] {n : ℕ}
    (D : Finset (Fin n)) (α : Finset (Fin n) → k) :
    nablaDAlpha k D α ∈ dFiltration k D (D.card : ℤ) := by
  rw [nablaDAlpha_def]
  refine Submodule.sum_mem _ fun C hC ↦ Submodule.smul_mem _ _ ?_
  have hCD : C.card = D.card := (Finset.mem_powersetCard.mp hC).2
  rw [nabla_eq_tildeNabla_of_card_eq hCD]
  exact tildeNabla_mem_dFiltration D C (by omega)

/-- Theorem `thm.NablaDal.triangular`:
`(∏_{j=0}^{|D|} (∇_{D,α} - δ_{D,α,j})) * ∇_{D,α} = 0`. -/
theorem prod_nablaDAlpha_sub_deltaDAlpha_mul_nablaDAlpha {k : Type*} [CommRing k] {n : ℕ}
    (D : Finset (Fin n)) (α : Finset (Fin n) → k) :
    (Finset.range (D.card + 1)).noncommProd
        (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) * nablaDAlpha k D α = 0 :=
  prod_range_nablaDAlpha_sub_deltaDAlpha_mul_eq_zero D α D.card (nablaDAlpha_mem_dFiltration D α)

private lemma antipode_noncommProd {k : Type*} [CommRing k] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra k (Equiv.Perm (Fin n))) (hcomm : ∀ i j, Commute (f i) (f j)) :
    antipode k n (s.noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _)) =
      s.noncommProd (fun i ↦ antipode k n (f i)) fun i _ j _ _ ↦ by
        change antipode k n (f i) * antipode k n (f j) =
          antipode k n (f j) * antipode k n (f i)
        rw [← antipode_mul, ← antipode_mul, (hcomm i j).eq] := by
  classical
  induction s using Finset.cons_induction_on with
  | empty =>
    calc
      antipode k n ((∅ : Finset ι).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _))
        = antipode k n 1 := by congr 1
      _ = 1 := antipode_one
      _ = (∅ : Finset ι).noncommProd (fun i ↦ antipode k n (f i)) _ :=
            (Finset.noncommProd_empty _ _).symm
  | cons a s ha ih =>
    have hcomm_anti : ∀ x ∈ s, Commute (antipode k n (f a)) (antipode k n (f x)) := by
      intro x _
      change antipode k n (f a) * antipode k n (f x) = antipode k n (f x) * antipode k n (f a)
      rw [← antipode_mul, ← antipode_mul, (hcomm a x).eq]
    calc
      antipode k n ((Finset.cons a s ha).noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _))
        = antipode k n (f a * s.noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _)) := by
            congr 1
            exact Finset.noncommProd_cons _ _ _ _ _
      _ = antipode k n (s.noncommProd f (fun _ _ _ _ _ ↦ hcomm _ _)) * antipode k n (f a) :=
            antipode_mul _ _
      _ = s.noncommProd (fun i ↦ antipode k n (f i)) _ * antipode k n (f a) := by rw [ih]
      _ = antipode k n (f a) * s.noncommProd (fun i ↦ antipode k n (f i)) _ :=
            (Finset.noncommProd_commute s (fun i ↦ antipode k n (f i)) _ _ hcomm_anti).eq.symm
      _ = (Finset.cons a s ha).noncommProd (fun i ↦ antipode k n (f i)) _ :=
            (Finset.noncommProd_cons s a (fun i ↦ antipode k n (f i)) ha _).symm

/-- Theorem `thm.NablaDal.triangular2`:
`(∏_{j=0}^{|D|} (∇_{α,D} - δ_{D,α,j})) * ∇_{α,D} = 0`. -/
theorem prod_nablaAlphaD_sub_deltaDAlpha_mul_nablaAlphaD {k : Type*} [CommRing k] {n : ℕ}
    (D : Finset (Fin n)) (α : Finset (Fin n) → k) :
    (Finset.range (D.card + 1)).noncommProd
        (fun j ↦ nablaAlphaD k D α - deltaDAlpha k D α j •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) * nablaAlphaD k D α = 0 := by
  have h := congrArg (antipode k n) (prod_nablaDAlpha_sub_deltaDAlpha_mul_nablaDAlpha D α)
  have hanti1 := antipode_noncommProd (k := k) (n := n) (Finset.range (D.card + 1))
    (fun j ↦ nablaDAlpha k D α - deltaDAlpha k D α j •
      (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
    (fun _ _ ↦ commute_sub_smul_one _ _ _)
  rw [map_zero, antipode_mul, antipode_nablaDAlpha, hanti1] at h
  have hanti2 :
      (Finset.range (D.card + 1)).noncommProd
          (fun j ↦ antipode k n (nablaDAlpha k D α - deltaDAlpha k D α j •
            (1 : MonoidAlgebra k (Equiv.Perm (Fin n)))))
          (fun i _ j _ _ ↦ by
            have hij' := commute_sub_smul_one (nablaDAlpha k D α)
              (deltaDAlpha k D α i) (deltaDAlpha k D α j)
            change antipode k n _ * antipode k n _ = antipode k n _ * antipode k n _
            rw [← antipode_mul, ← antipode_mul, hij'.eq]) =
        (Finset.range (D.card + 1)).noncommProd
          (fun j ↦ nablaAlphaD k D α - deltaDAlpha k D α j •
            (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
          (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) := by
    refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
    rw [map_sub, map_smul, antipode_nablaDAlpha, antipode_one]
  rw [hanti2] at h
  have hcomm_left :
      Commute (nablaAlphaD k D α)
        ((Finset.range (D.card + 1)).noncommProd
          (fun j ↦ nablaAlphaD k D α - deltaDAlpha k D α j •
            (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
          (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _)) := by
    refine Finset.noncommProd_commute _ _ _ _ fun j _ ↦ ?_
    exact (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)
  rwa [hcomm_left.eq] at h

/-- The integer scalar `δ̃_{D,B,m} = ∑_{C ⊆ B, |C| = |D|} δ_{D,C,m}`. -/
@[expose]
def tildeDeltaDBk {n : ℕ} (D B : Finset (Fin n)) (m : ℕ) : ℤ :=
  ∑ C ∈ B.powersetCard D.card, deltaDCk D C m

theorem tildeDeltaDBk_def {n : ℕ} (D B : Finset (Fin n)) (m : ℕ) :
    tildeDeltaDBk D B m = ∑ C ∈ B.powersetCard D.card, deltaDCk D C m :=
  rfl

/-- Corollary `cor.Nablatil.triangular`:
`(∏_{j=0}^{|D|} (∇̃_{B,D} - δ̃_{D,B,j})) * ∇̃_{B,D} = 0`. -/
theorem prod_tildeNabla_sub_tildeDeltaDBk_mul_tildeNabla {k : Type*} [CommRing k] {n : ℕ}
    (D B : Finset (Fin n)) :
    (Finset.range (D.card + 1)).noncommProd
        (fun j ↦ tildeNabla k B D - ((tildeDeltaDBk D B j : ℤ) : k) •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) * tildeNabla k B D = 0 := by
  classical
  let α : Finset (Fin n) → k := fun C ↦ if C ⊆ B then 1 else 0
  have hfilter :
      (Finset.univ.powersetCard D.card).filter (fun C ↦ C ⊆ B) = B.powersetCard D.card := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, true_and, Finset.subset_univ]
    tauto
  have hnabla : nablaAlphaD k D α = tildeNabla k B D := by
    rw [nablaAlphaD_def, tildeNabla_eq_sum_nabla B D]
    have hrw :
        (∑ C ∈ Finset.univ.powersetCard D.card, α C • nabla k C D) =
          ∑ C ∈ Finset.univ.powersetCard D.card,
            if C ⊆ B then nabla k C D else 0 := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      dsimp [α]
      split_ifs <;> simp
    rw [hrw, ← Finset.sum_filter, hfilter]
  have hdelta : ∀ j : ℕ, deltaDAlpha k D α j = ((tildeDeltaDBk D B j : ℤ) : k) := by
    intro j
    rw [deltaDAlpha_def, tildeDeltaDBk_def, Int.cast_sum]
    have hrw :
        (∑ C ∈ Finset.univ.powersetCard D.card, α C * ((deltaDCk D C j : ℤ) : k)) =
          ∑ C ∈ Finset.univ.powersetCard D.card,
            if C ⊆ B then ((deltaDCk D C j : ℤ) : k) else 0 := by
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      dsimp [α]
      split_ifs <;> simp
    rw [hrw, ← Finset.sum_filter, hfilter]
  have hmain := prod_nablaAlphaD_sub_deltaDAlpha_mul_nablaAlphaD (k := k) D α
  have hprod :
      (Finset.range (D.card + 1)).noncommProd
          (fun j ↦ nablaAlphaD k D α - deltaDAlpha k D α j •
            (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
          (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) =
        (Finset.range (D.card + 1)).noncommProd
          (fun j ↦ tildeNabla k B D - ((tildeDeltaDBk D B j : ℤ) : k) •
            (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
          (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) := by
    refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
    rw [hnabla, hdelta j]
  rwa [hprod, hnabla] at hmain

end Triangularity

section AvoidanceRookSums

/-- The avoidance rook sum `κ_{A,B} = ∇̃_{[n] \ B, A} = ∑_{w ∈ S_n, w(A) ∩ B = ∅} w` in `k[S_n]`
(`rooksn.tex` Section 1.5, lines 1530–1534). -/
@[expose]
noncomputable def kappa (k : Type*) [Semiring k] {n : ℕ} (A B : Finset (Fin n)) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  tildeNabla k Bᶜ A

theorem kappa_def (k : Type*) [Semiring k] {n : ℕ} (A B : Finset (Fin n)) :
    kappa k A B = tildeNabla k Bᶜ A :=
  rfl

@[simp]
theorem coeff_kappa {k : Type*} [Semiring k] {n : ℕ} (A B : Finset (Fin n))
    (w : Equiv.Perm (Fin n)) :
    (kappa k A B).coeff w = if Disjoint (A.image w) B then 1 else 0 := by
  simp [kappa_def, coeff_tildeNabla, Finset.subset_compl_iff_disjoint_right]

/-- Antipode symmetry (`rooksn.tex` lines 1553–1554): `S(κ_{A,B}) = κ_{B,A}`. -/
theorem antipode_kappa {k : Type*} [CommSemiring k] {n : ℕ} (A B : Finset (Fin n)) :
    antipode k n (kappa k A B) = kappa k B A := by
  rw [kappa_def, kappa_def, antipode_tildeNabla, compl_compl]

/-- Conjugation of `κ_{A,B}` by `u ∈ S_n` yields `κ_{u(A), u(B)}`. -/
theorem single_mul_kappa_mul_single_inv {k : Type*} [Semiring k] {n : ℕ}
    (u : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    MonoidAlgebra.single u (1 : k) * kappa k A B * MonoidAlgebra.single u⁻¹ (1 : k) =
      kappa k (A.image u) (B.image u) := by
  rw [kappa_def, kappa_def, single_mul_tildeNabla, tildeNabla_mul_single, inv_inv]
  have himg : Bᶜ.image u = (B.image u)ᶜ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzu⟩
      exact hx (u.injective hzu ▸ hz)
    · intro hy
      exact ⟨u⁻¹ y, fun hb ↦ hy ⟨u⁻¹ y, hb, by simp⟩, by simp⟩
  rw [himg]

/-- Any two subset pairs `(A₁, B₁)` and `(A₂, B₂)` of `Fin n` with the same triple of sizes
`(|A|, |B|, |A ∩ B|)` are simultaneously conjugate under some permutation `σ ∈ S_n`
(`rooksn.tex` lines 1540–1546). -/
theorem exists_perm_image_pair_of_card_eq {n : ℕ} {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hA : A₁.card = A₂.card) (hB : B₁.card = B₂.card)
    (hAB : (A₁ ∩ B₁).card = (A₂ ∩ B₂).card) :
    ∃ σ : Equiv.Perm (Fin n), A₁.image σ = A₂ ∧ B₁.image σ = B₂ := by
  classical
  have hsA : (A₁ \ B₁).card = (A₂ \ B₂).card := by
    have h1 := Finset.card_inter_add_card_sdiff A₁ B₁
    have h2 := Finset.card_inter_add_card_sdiff A₂ B₂
    omega
  have hsB : (B₁ \ A₁).card = (B₂ \ A₂).card := by
    have h1 := Finset.card_inter_add_card_sdiff B₁ A₁
    have h2 := Finset.card_inter_add_card_sdiff B₂ A₂
    rw [Finset.inter_comm B₁ A₁] at h1
    rw [Finset.inter_comm B₂ A₂] at h2
    omega
  have hu : (A₁ ∪ B₁).card = (A₂ ∪ B₂).card := by
    have h1 := Finset.card_union_add_card_inter A₁ B₁
    have h2 := Finset.card_union_add_card_inter A₂ B₂
    omega
  have hc : (A₁ ∪ B₁)ᶜ.card = (A₂ ∪ B₂)ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hu]
  let e1 : {x // x ∈ A₁ ∩ B₁} ≃ {x // x ∈ A₂ ∩ B₂} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAB])
  let e2 : {x // x ∈ A₁ \ B₁} ≃ {x // x ∈ A₂ \ B₂} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hsA])
  let e3 : {x // x ∈ B₁ \ A₁} ≃ {x // x ∈ B₂ \ A₂} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hsB])
  let e4 : {x // x ∈ (A₁ ∪ B₁)ᶜ} ≃ {x // x ∈ (A₂ ∪ B₂)ᶜ} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc])
  let fwd : Fin n → Fin n := fun x ↦
    if hxA : x ∈ A₁ then
      if hxB : x ∈ B₁ then (e1 ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).1
      else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩).1
    else
      if hxB : x ∈ B₁ then (e3 ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩).1
      else (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).1
  let bwd : Fin n → Fin n := fun y ↦
    if hyA : y ∈ A₂ then
      if hyB : y ∈ B₂ then (e1.symm ⟨y, Finset.mem_inter.mpr ⟨hyA, hyB⟩⟩).1
      else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyB⟩⟩).1
    else
      if hyB : y ∈ B₂ then (e3.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩⟩).1
      else (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).1
  have hleft : Function.LeftInverse bwd fwd := fun x ↦ by
    by_cases hxA : x ∈ A₁ <;> by_cases hxB : x ∈ B₁
    · have hp := Finset.mem_inter.mp (e1 ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).2
      simp [fwd, bwd, hxA, hxB, hp.1, hp.2]
    · have hp := Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩).2
      simp [fwd, bwd, hxA, hxB, hp.1, hp.2]
    · have hp := Finset.mem_sdiff.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩).2
      simp [fwd, bwd, hxA, hxB, hp.1, hp.2]
    · have hp : (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).1 ∉ A₂ ∪ B₂ :=
        Finset.mem_compl.mp (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).2
      have hpA : (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).1 ∉ A₂ :=
        fun h ↦ hp (Finset.mem_union.mpr (Or.inl h))
      have hpB : (e4 ⟨x, Finset.mem_compl.mpr (by simp [hxA, hxB])⟩).1 ∉ B₂ :=
        fun h ↦ hp (Finset.mem_union.mpr (Or.inr h))
      simp [fwd, bwd, hxA, hxB, hpA, hpB]
  have hright : Function.RightInverse bwd fwd := fun y ↦ by
    by_cases hyA : y ∈ A₂ <;> by_cases hyB : y ∈ B₂
    · have hp := Finset.mem_inter.mp (e1.symm ⟨y, Finset.mem_inter.mpr ⟨hyA, hyB⟩⟩).2
      simp [fwd, bwd, hyA, hyB, hp.1, hp.2]
    · have hp := Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyB⟩⟩).2
      simp [fwd, bwd, hyA, hyB, hp.1, hp.2]
    · have hp := Finset.mem_sdiff.mp (e3.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩⟩).2
      simp [fwd, bwd, hyA, hyB, hp.1, hp.2]
    · have hp : (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).1 ∉ A₁ ∪ B₁ :=
        Finset.mem_compl.mp (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).2
      have hpA : (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).1 ∉ A₁ :=
        fun h ↦ hp (Finset.mem_union.mpr (Or.inl h))
      have hpB : (e4.symm ⟨y, Finset.mem_compl.mpr (by simp [hyA, hyB])⟩).1 ∉ B₁ :=
        fun h ↦ hp (Finset.mem_union.mpr (Or.inr h))
      simp [fwd, bwd, hyA, hyB, hpA, hpB]
  let σ : Equiv.Perm (Fin n) := ⟨fwd, bwd, hleft, hright⟩
  refine ⟨σ, Finset.ext fun y ↦ ?_, Finset.ext fun y ↦ ?_⟩
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      by_cases hxB : x ∈ B₁
      · simpa [σ, fwd, hxA, hxB] using
          (Finset.mem_inter.mp (e1 ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).2).1
      · simpa [σ, fwd, hxA, hxB] using
          (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxB⟩⟩).2).1
    · intro hyA
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      by_cases hyB : y ∈ B₂
      · simpa [σ, bwd, hyA, hyB] using
          (Finset.mem_inter.mp (e1.symm ⟨y, Finset.mem_inter.mpr ⟨hyA, hyB⟩⟩).2).1
      · simpa [σ, bwd, hyA, hyB] using
          (Finset.mem_sdiff.mp (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyA, hyB⟩⟩).2).1
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      by_cases hxA : x ∈ A₁
      · simpa [σ, fwd, hxA, hxB] using
          (Finset.mem_inter.mp (e1 ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩).2).2
      · simpa [σ, fwd, hxA, hxB] using
          (Finset.mem_sdiff.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩).2).1
    · intro hyB
      refine ⟨σ⁻¹ y, ?_, by simp⟩
      by_cases hyA : y ∈ A₂
      · simpa [σ, bwd, hyA, hyB] using
          (Finset.mem_inter.mp (e1.symm ⟨y, Finset.mem_inter.mpr ⟨hyA, hyB⟩⟩).2).2
      · simpa [σ, bwd, hyA, hyB] using
          (Finset.mem_sdiff.mp (e3.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩⟩).2).1

/-- Pairs `(A₁, B₁)` and `(A₂, B₂)` agreeing in `(|A|, |B|, |A ∩ B|)` yield conjugate elements
`κ_{A₁, B₁}` and `κ_{A₂, B₂}` in `k[S_n]` (`rooksn.tex` lines 1540–1547). -/
theorem exists_conj_kappa_of_card_eq {k : Type*} [Semiring k] {n : ℕ}
    {A₁ B₁ A₂ B₂ : Finset (Fin n)} (hA : A₁.card = A₂.card) (hB : B₁.card = B₂.card)
    (hAB : (A₁ ∩ B₁).card = (A₂ ∩ B₂).card) :
    ∃ σ : Equiv.Perm (Fin n),
      MonoidAlgebra.single σ (1 : k) * kappa k A₁ B₁ * MonoidAlgebra.single σ⁻¹ (1 : k) =
        kappa k A₂ B₂ := by
  obtain ⟨σ, hσA, hσB⟩ := exists_perm_image_pair_of_card_eq hA hB hAB
  exact ⟨σ, by rw [single_mul_kappa_mul_single_inv, hσA, hσB]⟩

/-- Vanishing of `κ_{A,B}` when `n < |A| + |B|` (`rooksn.tex` line 1549). -/
theorem kappa_eq_zero_of_gt_card_add {k : Type*} [Semiring k] {n : ℕ}
    {A B : Finset (Fin n)} (h : n < A.card + B.card) :
    kappa k A B = 0 := by
  rw [kappa_def]
  refine tildeNabla_eq_zero_of_card_lt ?_
  have hle : B.card ≤ n := by simpa using Finset.card_le_univ B
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- Split annihilating polynomial of degree `|A| + 2` for `κ_{A,B}` (`rooksn.tex` lines 1534–1537,
via `cor.Nablatil.triangular`). -/
theorem prod_kappa_sub_tildeDeltaDBk_mul_kappa {k : Type*} [CommRing k] {n : ℕ}
    (A B : Finset (Fin n)) :
    (Finset.range (A.card + 1)).noncommProd
        (fun j ↦ kappa k A B - ((tildeDeltaDBk A Bᶜ j : ℤ) : k) •
          (1 : MonoidAlgebra k (Equiv.Perm (Fin n))))
        (fun _ _ _ _ _ ↦ commute_sub_smul_one _ _ _) * kappa k A B = 0 := by
  simpa only [kappa_def] using prod_tildeNabla_sub_tildeDeltaDBk_mul_tildeNabla (k := k) A Bᶜ

/-- Counterexample at `n = 3`, `A = {0}`, `B = {1, 2}` over `ℤ` to the prose claim in `rooksn.tex`
line 1549 that `κ_{a,b,c} = 0` when `b > a`: here `|A| = 1 < 2 = |B|`, `|A ∩ B| = 0`, and
`|A| + |B| = 3 ≤ 3`, yet both `κ_{A,B}` and `κ_{B,A}` are nonzero in `ℤ[S_3]` (`coeff 1 = 1`). -/
theorem counterexample_kappa_b_gt_a :
    let A : Finset (Fin 3) := {0}
    let B : Finset (Fin 3) := {1, 2}
    A.card < B.card ∧ A.card + B.card ≤ 3 ∧
      kappa ℤ A B ≠ 0 ∧ kappa ℤ B A ≠ 0 := by
  intro A B
  have hcard : A.card < B.card ∧ A.card + B.card ≤ 3 := by decide
  refine ⟨hcard.1, hcard.2, fun hAB ↦ ?_, fun hBA ↦ ?_⟩
  · have hc1 : (kappa ℤ A B).coeff 1 = 1 := by
      rw [coeff_kappa]
      decide
    rw [hAB, MonoidAlgebra.coeff_zero] at hc1
    exact zero_ne_one hc1
  · have hc1 : (kappa ℤ B A).coeff 1 = 1 := by
      rw [coeff_kappa]
      decide
    rw [hBA, MonoidAlgebra.coeff_zero] at hc1
    exact zero_ne_one hc1

end AvoidanceRookSums

end Papers.arxiv_2507_22386
