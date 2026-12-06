module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919, https://arxiv.org/abs/2509.03919, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2509_03919.WhenEmpty

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2509_03919.CyclicConnectivity
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple
import TauCeti.LinearAlgebra.Matrix.Commute
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Finite Non-Abelian Simple Groups with Empty Difference Graph

Section 7 (`\label{sec:simple-grp}`, lines 1098–1194) of S. Bera and P. J. Cameron, *"On the
difference of the intersection power graph and the power graph of a finite group"*
(`arXiv:2509.03919`), formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Dihedral difference graphs** (lines 1112–1121): `isIsolated_undeletedDiffGraph_dihedral_sr`,
   `dihedralRotationsDiffGraphIso`, `dihedralDiffGraphIso`, and
   `isEmpty_diffGraphVertex_dihedralGroup_iff`.
2. **Projective special linear groups $\mathrm{PSL}(2, q)$** (`\label{Prop:null-diff-simple-grp}`,
   lines 1123–1161, proved under standard Lean axioms): `isEmpty_diffGraphVertex_psl2_iff`,
   `isEmpty_diffGraphVertex_psl2_of_four_le_iff`,
   `isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam`, and
   `isEmpty_diffGraphVertex_psl2_iff_isCograph_powerGraph`.
3. **Suzuki groups $\mathrm{Sz}(q)$, counterexamples, and $\mathrm{PSL}(3, 4)$** (lines 1167–1188,
   proved under standard Lean axioms): `suzuki_elements_commute_of_sq_eq`,
   `not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup`,
   `not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup_one`,
   `nonempty_diffGraphVertex_suzukiGroup`, and `nonempty_diffGraphVertex_psl3_four`.
4. **Classification for finite non-abelian simple groups** (`\label{t:null-diff-graph-simple-grp}`,
   lines 1190–1193): `isEmpty_diffGraphVertex_of_isNonabelianSimple_iff` (via
   `Group.isCMMCographSimpleFamily_of_isCograph_powerGraph`), with non-abelian simple witnesses on
   $\mathrm{PSL}(2, 5)$, $\mathrm{PSL}(2, 7)$, and $\mathrm{PSL}(2, 23)$.

## Source correspondence (`Diff-R2_DM_-Unmarked.tex`)

- Lines 1112–1121: `isIsolated_undeletedDiffGraph_dihedral_sr`, `dihedralRotationsDiffGraphIso`,
  `dihedralDiffGraphIso`, `isEmpty_diffGraphVertex_dihedralGroup_iff`.
- Lines 1123–1161 (`\label{Prop:null-diff-simple-grp}` and Remark):
  `isEmpty_diffGraphVertex_psl2_iff`, `isEmpty_diffGraphVertex_psl2_of_four_le_iff`,
  `isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam`,
  `isEmpty_diffGraphVertex_psl2_iff_isCograph_powerGraph`.
- Lines 1167–1188: `suzuki_elements_commute_of_sq_eq`,
  `not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup`,
  `not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup_one`,
  `nonempty_diffGraphVertex_suzukiGroup`, `nonempty_diffGraphVertex_psl3_four`.
- Lines 1190–1193:
  `isEmpty_diffGraphVertex_of_isNonabelianSimple_iff`,
  `isNonabelianSimple_and_isEmpty_diffGraphVertex_psl2_five`,
  `isNonabelianSimple_and_isEmpty_diffGraphVertex_psl2_seven`,
  `isNonabelianSimple_and_nonempty_diffGraphVertex_psl2_twentyThree`.

## Formalization Notes

In Section 7 (lines 1168–1177 of `arXiv:2509.03919`), the proof for $\mathrm{Sz}(q)$
($q = 2^{2m+1} > 2$) asserts that order-$4$ elements $x, y$ in a Sylow $2$-subgroup with
$x^2 = y^2 = z \neq 1$ generate $Q_8$, so that $\mathrm{Sz}(q)$ contains $Q_8$. In fact, any
$x, y$ in `TauCeti.Suzuki.unipotentSubgroupOf m` with $x^2 = y^2 \neq 1$ commute
(`suzuki_elements_commute_of_sq_eq`), and by Sylow's theorem $\mathrm{Sz}(q)$ ($m \ge 1$, e.g.
$\mathrm{Sz}(8)$) has no subgroup isomorphic to $Q_8$
(`not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup`,
`not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup_one`). Distinct non-inverse order-$4$
elements $u(1, 0)$ and $u(1, \beta)$ ($\beta \notin \{0, 1\}$) with equal non-trivial square
$u(0, 1)$ are nonetheless directly adjacent in $\mathbb{D}(\mathrm{Sz}(q))$
(`nonempty_diffGraphVertex_suzukiGroup`).
-/

public section

namespace Papers.arxiv_2509_03919

/-! ### 1. Difference Graphs of Dihedral Groups -/

section Dihedral

/-- Every reflection `DihedralGroup.sr i` in `DihedralGroup n` has order `2`, hence is isolated in
`undeletedDiffGraph (DihedralGroup n)`. -/
theorem isIsolated_undeletedDiffGraph_dihedral_sr (n : ℕ) (i : ZMod n) :
    (undeletedDiffGraph (DihedralGroup n)).IsIsolated (DihedralGroup.sr i) := by
  have hsq : (DihedralGroup.sr i) ^ 2 = 1 := by
    rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
  exact isIsolated_undeletedDiffGraph_of_prime_orderOf
    ((orderOf_eq_prime hsq (TauCeti.dihedralSr_ne_one i)) ▸ Nat.prime_two)

private lemma mem_rotations_and_diffGraphVertex_of_mem_dihedral {n : ℕ} {g : DihedralGroup n}
    (hg : g ∈ diffGraphVertex (DihedralGroup n)) :
    ∃ x : diffGraphVertex (TauCeti.dihedralRotations n), (x.1 : DihedralGroup n) = g := by
  obtain ⟨h, hadj⟩ := mem_diffGraphVertex_iff_exists_adj.mp hg
  cases g with
  | sr i => exact (isIsolated_undeletedDiffGraph_dihedral_sr n i h hadj).elim
  | r i =>
    cases h with
    | sr j => exact (isIsolated_undeletedDiffGraph_dihedral_sr n j (.r i)
        ((undeletedDiffGraph (DihedralGroup n)).adj_symm hadj)).elim
    | r j =>
      exact ⟨⟨⟨.r i, TauCeti.r_mem_dihedralRotations i⟩, mem_diffGraphVertex_iff_exists_adj.mpr
        ⟨⟨.r j, TauCeti.r_mem_dihedralRotations j⟩,
          (subgroup_undeletedDiffGraph_adj_iff _).mpr hadj⟩⟩, rfl⟩

/-- The inclusion of `TauCeti.dihedralRotations n` into `DihedralGroup n` induces a graph
isomorphism on difference graphs. -/
noncomputable def dihedralRotationsDiffGraphIso (n : ℕ) :
    diffGraph (TauCeti.dihedralRotations n) ≃g diffGraph (DihedralGroup n) where
  toEquiv := Equiv.ofBijective (subgroupDiffGraphEmbedding (TauCeti.dihedralRotations n))
    ⟨(subgroupDiffGraphEmbedding (TauCeti.dihedralRotations n)).injective, fun v ↦ by
      obtain ⟨u, hu⟩ := mem_rotations_and_diffGraphVertex_of_mem_dihedral v.2
      exact ⟨u, Subtype.ext ((coe_subgroupDiffGraphEmbedding_apply _ u).trans hu)⟩⟩
  map_rel_iff' := (subgroupDiffGraphEmbedding (TauCeti.dihedralRotations n)).map_rel_iff

@[simp] theorem coe_dihedralRotationsDiffGraphIso_apply (n : ℕ)
    (u : diffGraphVertex (TauCeti.dihedralRotations n)) :
    (dihedralRotationsDiffGraphIso n u : DihedralGroup n) = (u.1 : DihedralGroup n) :=
  coe_subgroupDiffGraphEmbedding_apply (TauCeti.dihedralRotations n) u

/-- Canonical graph isomorphism between `diffGraph (Multiplicative (ZMod n))` and
`diffGraph (DihedralGroup n)`. -/
noncomputable def dihedralDiffGraphIso (n : ℕ) :
    diffGraph (Multiplicative (ZMod n)) ≃g diffGraph (DihedralGroup n) :=
  (diffGraphIso (TauCeti.dihedralRotationsMulEquiv n).symm).trans (dihedralRotationsDiffGraphIso n)

@[simp] theorem coe_dihedralDiffGraphIso_apply (n : ℕ)
    (u : diffGraphVertex (Multiplicative (ZMod n))) :
    (dihedralDiffGraphIso n u : DihedralGroup n) =
      DihedralGroup.r (Multiplicative.toAdd u.1) := by simp [dihedralDiffGraphIso]

/-- For `n ≥ 1` (`[NeZero n]`), `DihedralGroup n` has empty difference graph if and only if `n`
satisfies `Nat.IsPrimePowOrSemiprime`. -/
theorem isEmpty_diffGraphVertex_dihedralGroup_iff {n : ℕ} [NeZero n] :
    IsEmpty (diffGraphVertex (DihedralGroup n)) ↔ n.IsPrimePowOrSemiprime := by
  have _ : IsCyclic (Multiplicative (ZMod n)) := isAddCyclic_additive_iff.mp inferInstance
  rw [← (dihedralDiffGraphIso n).toEquiv.isEmpty_congr,
    isEmpty_diffGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Dihedral

/-! ### 2. Projective Special Linear Groups $\mathrm{PSL}(2, q)$ -/

section PSL2

private lemma natCard_center_sl2_galoisField {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k))) =
      Nat.gcd (p ^ k - 1) 2 := by
  have hk0 : k ≠ 0 := by omega
  let F := GaloisField p k
  by_cases hp2 : p = 2
  · subst hp2
    have hcenter : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ :=
      eq_bot_iff.mpr fun γ hγ ↦ by
        rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hγ with rfl | rfl
        exacts [Subgroup.mem_bot.mpr rfl,
          Subgroup.mem_bot.mpr (Subtype.ext (by ext i j; simp [CharTwo.neg_eq]))]
    have hodd : ¬ 2 ∣ 2 ^ k - 1 := by
      have := dvd_pow_self 2 hk0; have := Nat.le_self_pow hk0 2; omega
    rw [hcenter, Subgroup.card_bot,
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm.gcd_eq_one]
  · obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two hp2).pow (n := k)
    have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := fun h ↦ by
      have h00 : (-1 : F) = 1 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 0) h
      have h20 : ((2 : ℕ) : F) = 0 := by
        have hsum : (1 + 1 : F) = 0 := add_eq_zero_iff_neg_eq.mpr h00
        norm_num at hsum ⊢; exact hsum
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp
        ((CharP.cast_eq_zero_iff F p 2).mp h20)).resolve_left hp.out.ne_one)
    rw [Matrix.SpecialLinearGroup.card_center_eq_two hne, Nat.gcd_eq_right ⟨m, by omega⟩]

private lemma isCyclic_and_natCard_map_psl2 {F : Type*} [Field F]
    {S : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)} [IsCyclic S] (hneg : -1 ∈ S) :
    let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
    IsCyclic (S.map π) ∧
      Nat.card (S.map π) *
          Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) = Nat.card S := by
  let Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)
  let π := QuotientGroup.mk' Z
  let f : S →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := π.comp S.subtype
  have hrange : S.map π = f.range := by ext x; simp [f, MonoidHom.mem_range]
  have hZ_le : Z ≤ S := fun γ hγ ↦ by
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hγ with rfl | rfl
    exacts [one_mem S, hneg]
  let eKer : f.ker ≃ Z :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hmem : π x.1.1 = 1 := MonoidHom.mem_ker.mp x.2
        rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hmem⟩
      invFun := fun z ↦ ⟨⟨z.1, hZ_le z.2⟩, by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
          ← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, Nat.card_congr eKer,
    ← hrange] at hcard
  exact ⟨hrange ▸ isCyclic_of_surjective _ f.rangeRestrict_surjective, hcard.symm⟩

private def diagSL2 {R : Type*} [CommRing R] : Rˣ →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun u := ⟨Matrix.diagonal ![(u : R), ((u⁻¹ : Rˣ) : R)], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := Subtype.ext <| by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

private lemma coe_diagSL2_apply {R : Type*} [CommRing R] (u : Rˣ) (i j : Fin 2) :
    (diagSL2 u : Matrix (Fin 2) (Fin 2) R) i j =
      Matrix.diagonal ![(u : R), ((u⁻¹ : Rˣ) : R)] i j := rfl

private lemma exists_split_torus_psl2 {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ T : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)),
      IsCyclic T ∧ Nat.card T = (p ^ k - 1) / Nat.gcd (p ^ k - 1) 2 := by
  classical
  have hk0 : k ≠ 0 := by omega
  let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  have hinj : Function.Injective (diagSL2 (R := F)) := fun u v h ↦ Units.ext <| by
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F ↦ M.1 0 0) h
    simpa [coe_diagSL2_apply] using h00
  let S := (diagSL2 (R := F)).range
  have _ : IsCyclic S := isCyclic_of_surjective _ (diagSL2 (R := F)).rangeRestrict_surjective
  have hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ S :=
    ⟨-1, Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_diagSL2_apply]⟩
  have hcardS : Nat.card S = p ^ k - 1 := by
    rw [Nat.card_congr (Equiv.ofBijective _ ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
      (diagSL2 (R := F)).rangeRestrict_surjective⟩).symm, Nat.card_eq_fintype_card,
      Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p k hk0]
  obtain ⟨hcyc, hmul⟩ := isCyclic_and_natCard_map_psl2 hneg
  rw [natCard_center_sl2_galoisField hk, hcardS] at hmul
  exact ⟨S.map (QuotientGroup.mk' _), hcyc,
    (Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_right _ two_pos)).symm.trans
      (congrArg (· / _) hmul)⟩

private def matCentralizer {F : Type*} [Field F] (Z₀ : Matrix (Fin 2) (Fin 2) F) :
    Subring (Matrix (Fin 2) (Fin 2) F) where
  carrier := {M | Commute Z₀ M}
  mul_mem' ha hb := ha.mul_right hb
  one_mem' := Commute.one_right Z₀
  add_mem' ha hb := ha.add_right hb
  zero_mem' := Commute.zero_right Z₀
  neg_mem' ha := ha.neg_right

@[instance_reducible]
private def matCentralizerCommRing {F : Type*} [Field F] {Z₀ : Matrix (Fin 2) (Fin 2) F}
    (hZ₀ : Z₀ ∉ Set.range (Matrix.scalar (Fin 2))) : CommRing (matCentralizer Z₀) where
  __ := (matCentralizer Z₀).toRing
  mul_comm a b := Subtype.ext (TauCeti.commute_of_commute_fin_two hZ₀ a.2 b.2)

private lemma det_scalar_add_smul_fin_two {R : Type*} [CommRing R] (a b : R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.scalar (Fin 2) a + b • M).det = a ^ 2 + a * b * M.trace + b ^ 2 * M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [Matrix.scalar_apply]; ring

private lemma mul_scalar_add_smul_fin_two {R : Type*} [CommRing R] {Z₀ : Matrix (Fin 2) (Fin 2) R}
    (hdet : Z₀.det = 1) (a₁ b₁ a₂ b₂ : R) :
    (Matrix.scalar (Fin 2) a₁ + b₁ • Z₀) * (Matrix.scalar (Fin 2) a₂ + b₂ • Z₀) =
      Matrix.scalar (Fin 2) (a₁ * a₂ - b₁ * b₂) +
        (a₁ * b₂ + b₁ * a₂ + b₁ * b₂ * Z₀.trace) • Z₀ := by
  have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two Z₀
  rw [hdet, one_smul] at hch; ext i j
  have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) R ↦ A i j) hch
  fin_cases i <;> fin_cases j <;>
    (simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at hij ⊢;
      linear_combination (b₁ * b₂) * hij)

private noncomputable def matCentralizerCoordEquiv {F : Type*} [Field F]
    {Z₀ : Matrix (Fin 2) (Fin 2) F} (hZ₀ : Z₀ ∉ Set.range (Matrix.scalar (Fin 2))) :
    F × F ≃ matCentralizer Z₀ :=
  Equiv.ofBijective
    (fun p : F × F ↦ ⟨Matrix.scalar (Fin 2) p.1 + p.2 • Z₀,
      (TauCeti.commute_fin_two_iff hZ₀).mpr ⟨p.1, p.2, rfl⟩⟩) ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have heq : Matrix.scalar (Fin 2) a₁ + b₁ • Z₀ = Matrix.scalar (Fin 2) a₂ + b₂ • Z₀ :=
        congrArg Subtype.val h
      have hb : b₁ = b₂ := by
        by_contra hne
        have hsub : (b₁ - b₂) • Z₀ = Matrix.scalar (Fin 2) (a₂ - a₁) := by
          ext i j; have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M i j) heq
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply,
            Matrix.diagonal_apply, smul_eq_mul] at hij ⊢
          split_ifs at hij ⊢ <;> linear_combination hij
        refine hZ₀ ⟨(b₁ - b₂)⁻¹ * (a₂ - a₁), ?_⟩
        rw [← inv_smul_smul₀ (sub_ne_zero.mpr hne) Z₀, hsub]
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      subst hb
      have ha00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) (add_right_cancel heq)
      exact Prod.ext (by simpa [Matrix.scalar_apply] using ha00) rfl,
    fun ⟨M, hM⟩ ↦ by
      obtain ⟨a, b, rfl⟩ := (TauCeti.commute_fin_two_iff hZ₀).mp hM; exact ⟨(a, b), rfl⟩⟩

private lemma elliptic_centralizer_psl2 {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (Z : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k))
    (hZ₀ : (Z : Matrix (Fin 2) (Fin 2) (GaloisField p k)) ∉ Set.range (Matrix.scalar (Fin 2)))
    (hno_root : ∀ r : GaloisField p k,
      r ^ 2 - (Z : Matrix (Fin 2) (Fin 2) (GaloisField p k)).trace * r + 1 ≠ 0) :
    let C := Subgroup.centralizer ({Z} : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k)))
    let π := QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k)))
    IsCyclic (C.map π) ∧ Nat.card (C.map π) = (p ^ k + 1) / Nat.gcd (p ^ k - 1) 2 := by
  classical
  have hk0 : k ≠ 0 := by omega
  let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  let Z₀ : Matrix (Fin 2) (Fin 2) F := Z.1
  let K₂ := matCentralizer Z₀
  let _ : CommRing K₂ := matCentralizerCommRing hZ₀
  let scalarHom : F →+* K₂ :=
    { toFun := fun c ↦ ⟨Matrix.scalar (Fin 2) c, (Matrix.scalar_commute c (Commute.all c) Z₀).symm⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun c d ↦ Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun c d ↦ Subtype.ext (map_add _ c d) }
  let z₀ : K₂ := ⟨Z₀, Commute.refl Z₀⟩
  have hdecomp : ∀ m : K₂, ∃ a b : F, m = scalarHom a + scalarHom b * z₀ ∧
      m.1.det = a ^ 2 + a * b * Z₀.trace + b ^ 2 := fun m ↦ by
    obtain ⟨⟨a, b⟩, hab⟩ := (matCentralizerCoordEquiv hZ₀).surjective m
    have hv : m.1 = Matrix.scalar (Fin 2) a + b • Z₀ := congrArg Subtype.val hab.symm
    refine ⟨a, b, Subtype.ext ?_, by rw [hv, det_scalar_add_smul_fin_two, Z.prop, mul_one]⟩
    rw [hv]; ext i j; simp [scalarHom, z₀, Matrix.scalar_apply, Matrix.diagonal_mul]
  have hdet_ne : ∀ m : K₂, m ≠ 0 → m.1.det ≠ 0 := fun m hm hdet ↦ by
    obtain ⟨a, b, hm_eq, hd⟩ := hdecomp m
    rw [hd] at hdet
    by_cases hb : b = 0
    · subst hb; have ha : a = 0 := by simpa using hdet
      subst ha; exact hm (by simp [hm_eq])
    · refine hno_root (-a / b) ?_; field_simp; linear_combination hdet
  have _ : Nontrivial K₂ := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun x : K₂ ↦ x.1 0 0) h)⟩⟩
  have _ : NoZeroDivisors K₂ := ⟨fun {m n} hmn ↦ by
    by_contra hnot; push Not at hnot
    have h0 : (m.1 * n.1).det = 0 := by simp [show m.1 * n.1 = 0 from congrArg Subtype.val hmn]
    rw [Matrix.det_mul] at h0; exact mul_ne_zero (hdet_ne m hnot.1) (hdet_ne n hnot.2) h0⟩
  have _ : IsDomain K₂ := NoZeroDivisors.to_isDomain K₂
  let _ : Fintype K₂ := Fintype.ofEquiv (F × F) (matCentralizerCoordEquiv hZ₀)
  let mkUnit : ∀ m : K₂, m ≠ 0 → K₂ˣ := fun m hm ↦
    let U : (Matrix (Fin 2) (Fin 2) F)ˣ := Matrix.nonsingInvUnit m.1 (hdet_ne m hm).isUnit
    let Uinv : Matrix (Fin 2) (Fin 2) F := ↑U⁻¹
    have hmulR : m.1 * Uinv = 1 := U.mul_inv
    have hmulL : Uinv * m.1 = 1 := U.inv_mul
    have hinv : Commute Z₀ Uinv := by
      calc Z₀ * Uinv = Uinv * m.1 * Z₀ * Uinv := by rw [hmulL, one_mul]
        _ = Uinv * (m.1 * Z₀) * Uinv := by simp only [mul_assoc]
        _ = Uinv * (Z₀ * m.1) * Uinv := by rw [← m.2.eq]
        _ = Uinv * Z₀ * (m.1 * Uinv) := by simp only [mul_assoc]
        _ = Uinv * Z₀ := by rw [hmulR, mul_one]
    ⟨m, ⟨Uinv, hinv⟩, Subtype.ext hmulR, Subtype.ext hmulL⟩
  have hcardF : Fintype.card F = p ^ k :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card p k hk0)
  have hbij : Function.Bijective (fun u : K₂ˣ ↦ (⟨u.1, u.ne_zero⟩ : {m : K₂ // m ≠ 0})) :=
    ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h), fun ⟨m, hm⟩ ↦ ⟨mkUnit m hm, Subtype.ext rfl⟩⟩
  have hcardK₂ : Nat.card K₂ˣ = (p ^ k - 1) * (p ^ k + 1) := by
    have hK₂ : Fintype.card K₂ = (p ^ k) ^ 2 := by
      rw [Fintype.card_congr (matCentralizerCoordEquiv hZ₀).symm, Fintype.card_prod, hcardF, sq]
    have h1 : 1 ≤ Fintype.card K₂ := by rw [hK₂]; exact one_le_pow₀ (Nat.one_le_pow _ _ hp.out.pos)
    have hsub : Fintype.card {m : K₂ // m ≠ 0} = Fintype.card K₂ - 1 := by
      rw [Fintype.card_subtype_compl]; simp
    rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, hsub]
    zify [h1]; rw [hK₂]; push_cast; zify [Nat.one_le_pow k p hp.out.pos]; ring
  obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K₂ˣ)
  rw [hcardK₂] at hg_ord
  have _ : CharP K₂ p := ⟨fun n ↦ by
    rw [← map_natCast scalarHom]; exact ⟨fun h ↦ (CharP.cast_eq_zero_iff F p n).mp
      (scalarHom.injective (h.trans (map_zero scalarHom).symm)),
      fun h ↦ by rw [(CharP.cast_eq_zero_iff F p n).mpr h, map_zero]⟩⟩
  have hscalar_pow : ∀ c : F, scalarHom c ^ (p ^ k) = scalarHom c := fun c ↦ by
    rw [← map_pow, ← hcardF, FiniteField.pow_card]
  have hz₀_ch : z₀ ^ 2 + 1 = scalarHom Z₀.trace * z₀ := Subtype.ext <| by
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two Z₀
    rw [Z.prop, one_smul] at hch; ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M i j) hch
    simp only [z₀, scalarHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Subring.coe_add,
      Subring.coe_mul, Subring.coe_pow, OneMemClass.coe_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_mul, smul_eq_mul] at hij ⊢
    linear_combination hij
  have hz₀_q_ch : (z₀ ^ (p ^ k)) ^ 2 + 1 = scalarHom Z₀.trace * (z₀ ^ (p ^ k)) := by
    have hpow := congrArg (· ^ (p ^ k)) hz₀_ch
    rw [add_pow_char_pow, one_pow, mul_pow, hscalar_pow, ← pow_mul, mul_comm 2 (p ^ k),
      pow_mul] at hpow; exact hpow
  have hpm1_pos : 0 < p ^ k - 1 := by have := le_trans hp.out.two_le (Nat.le_self_pow hk0 p); omega
  have hz₀_ne_q : z₀ ^ (p ^ k) ≠ z₀ := fun hzq ↦ by
    obtain ⟨a, b, hg_eq, -⟩ := hdecomp (g : K₂)
    have hg_pow : g ^ (p ^ k) = g := Units.ext <| by
      change (g : K₂) ^ (p ^ k) = (g : K₂)
      rw [hg_eq, add_pow_char_pow, mul_pow, hscalar_pow, hscalar_pow, hzq]
    have hg1 : g ^ (p ^ k - 1) = 1 := mul_right_cancel (b := g) <| by
      rw [← pow_succ, show p ^ k - 1 + 1 = p ^ k by omega, hg_pow, one_mul]
    have hle := orderOf_le_of_pow_eq_one hpm1_pos hg1
    rw [hg_ord] at hle
    have h2 : 2 ≤ p ^ k + 1 := by have := hp.out.two_le; have := Nat.le_self_pow hk0 p; omega
    nlinarith
  have hz₀_q : z₀ ^ (p ^ k) + z₀ = scalarHom Z₀.trace := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (z₀ ^ (p ^ k) - z₀) * (z₀ ^ (p ^ k) + z₀ - scalarHom Z₀.trace) = 0 by
      linear_combination hz₀_q_ch - hz₀_ch)).resolve_left (sub_ne_zero.mpr hz₀_ne_q)
  have hnorm_pow : ∀ m : K₂, m ^ (p ^ k + 1) = scalarHom m.1.det := fun m ↦ by
    obtain ⟨a, b, hm_eq, hdet_m⟩ := hdecomp m
    have hm_q : m ^ (p ^ k) = scalarHom a + scalarHom b * (scalarHom Z₀.trace - z₀) := by
      rw [hm_eq, add_pow_char_pow, mul_pow, hscalar_pow, hscalar_pow]
      linear_combination (scalarHom b) * hz₀_q
    rw [hdet_m, pow_add, pow_one, hm_q, hm_eq, map_add, map_add, map_pow, map_pow, map_mul, map_mul]
    linear_combination -(scalarHom b ^ 2) * hz₀_ch
  let normKer : Subgroup K₂ˣ := (powMonoidHom (p ^ k + 1)).ker
  let C := Subgroup.centralizer ({Z} : Set (Matrix.SpecialLinearGroup (Fin 2) F))
  let eKerC : normKer ≃* C :=
    { toFun := fun u ↦ ⟨⟨(u.1 : K₂).1, scalarHom.injective <| by
        rw [← hnorm_pow, show (u.1 : K₂) ^ (p ^ k + 1) = 1 from
          congrArg Units.val (MonoidHom.mem_ker.mp u.2), map_one]⟩,
        Subgroup.mem_centralizer_iff.mpr fun γ hγ ↦ by
          rw [Set.mem_singleton_iff.mp hγ]; exact Subtype.ext (u.1 : K₂).2⟩
      invFun := fun M ↦ ⟨mkUnit ⟨M.1.1, congrArg Subtype.val
          (Subgroup.mem_centralizer_iff.mp M.2 Z rfl)⟩
          (fun h0 ↦ zero_ne_one <|
            ((congrArg (fun x : K₂ ↦ x.1.det) h0).trans Matrix.det_zero).symm.trans M.1.2),
        MonoidHom.mem_ker.mpr <| Units.ext <| by
          change (⟨M.1.1, _⟩ : K₂) ^ (p ^ k + 1) = 1; rw [hnorm_pow, M.1.2, map_one]⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext (Subtype.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  let g₀ : K₂ˣ := g ^ (p ^ k - 1)
  have hg₀_ord : orderOf g₀ = p ^ k + 1 := by
    rw [orderOf_pow' g hpm1_pos.ne', hg_ord,
      Nat.gcd_eq_right (dvd_mul_right (p ^ k - 1) (p ^ k + 1)),
      Nat.mul_div_cancel_left _ hpm1_pos]
  have hle_ker : Subgroup.zpowers g₀ ≤ normKer := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    change (g ^ (p ^ k - 1)) ^ (p ^ k + 1) = 1; rw [← pow_mul, ← hg_ord, pow_orderOf_eq_one]
  have hcard_le : Nat.card normKer ≤ Nat.card (Subgroup.zpowers g₀) := by
    let _ : Fintype K₂ˣ := Fintype.ofFinite K₂ˣ
    rw [Nat.card_zpowers, hg₀_ord, Nat.card_eq_fintype_card]
    have hsub : (Finset.univ : Finset normKer).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        Finset.univ.filter (fun u : K₂ˣ ↦ u ^ (p ^ k + 1) = 1) := fun u hu ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, MonoidHom.mem_ker.mp x.2⟩
    exact (Finset.card_map _).symm.trans_le
      ((Finset.card_le_card hsub).trans (IsCyclic.card_pow_eq_one_le (by omega)))
  have hker_eq : normKer = Subgroup.zpowers g₀ :=
    (Subgroup.eq_of_le_of_card_ge hle_ker hcard_le).symm
  have hcardC : Nat.card C = p ^ k + 1 := by
    rw [← Nat.card_congr eKerC.toEquiv, hker_eq, Nat.card_zpowers, hg₀_ord]
  have _ : IsCyclic C := isCyclic_of_surjective eKerC eKerC.surjective
  have hnegC : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ C :=
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ Commute.neg_right (Commute.one_right Z)
  obtain ⟨hcyc, hmul⟩ := isCyclic_and_natCard_map_psl2 hnegC
  rw [natCard_center_sl2_galoisField hk, hcardC] at hmul
  exact ⟨hcyc, (Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_right _ two_pos)).symm.trans
    (congrArg (· / _) hmul)⟩

private lemma exists_nonsplit_torus_psl2 {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    ∃ T : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)),
      IsCyclic T ∧ Nat.card T = (p ^ k + 1) / Nat.gcd (p ^ k - 1) 2 := by
  classical
  let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  have hnot_surj : ¬ Function.Surjective (fun u : Fˣ ↦ (u : F) + ((u⁻¹ : Fˣ) : F)) := fun hs ↦ by
    have hle := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_units] at hle; have := Fintype.card_pos (α := F); omega
  rw [Function.Surjective] at hnot_surj; push Not at hnot_surj
  obtain ⟨t, ht⟩ := hnot_surj
  have hno_root : ∀ r : F, r ^ 2 - t * r + 1 ≠ 0 := fun r hr ↦ by
    by_cases hr0 : r = 0
    · subst hr0; norm_num at hr
    · refine ht (Units.mk0 r hr0) ?_; change r + r⁻¹ = t; field_simp; linear_combination hr
  let Z : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 0 else -1)
      else (if j = 0 then 1 else t), by simp [Matrix.det_fin_two]⟩
  have hZ₀ : (Z : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [TauCeti.mem_range_scalar_fin_two_iff]; rintro ⟨-, h10, -⟩; exact one_ne_zero h10
  have htr : (Z : Matrix (Fin 2) (Fin 2) F).trace = t := by simp [Z, Matrix.trace_fin_two]
  obtain ⟨hcyc, hcard⟩ := elliptic_centralizer_psl2 hk Z hZ₀ (htr ▸ hno_root)
  exact ⟨_, hcyc, hcard⟩

private lemma hyperbolic_centralizer_psl2 {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (Z : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k))
    (hZ₀ : (Z : Matrix (Fin 2) (Fin 2) (GaloisField p k)) ∉ Set.range (Matrix.scalar (Fin 2)))
    {r : GaloisField p k}
    (hr : r ^ 2 - (Z : Matrix (Fin 2) (Fin 2) (GaloisField p k)).trace * r + 1 = 0)
    (hr_ne : r ≠ r⁻¹) :
    let C := Subgroup.centralizer ({Z} : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k)))
    let π := QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k)))
    IsCyclic (C.map π) ∧ Nat.card (C.map π) ∣ (p ^ k - 1) / Nat.gcd (p ^ k - 1) 2 := by
  classical
  have hk0 : k ≠ 0 := by omega
  let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  let Z₀ : Matrix (Fin 2) (Fin 2) F := Z.1
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have htr : Z₀.trace = r + r⁻¹ := by field_simp; linear_combination -hr
  have hprod_det : ∀ a b : F,
      (Matrix.scalar (Fin 2) a + b • Z₀).det = (a + b * r) * (a + b * r⁻¹) := fun a b ↦ by
    rw [det_scalar_add_smul_fin_two, Z.prop, mul_one, htr]
    linear_combination -b ^ 2 * (mul_inv_cancel₀ hr0)
  let C := Subgroup.centralizer ({Z} : Set (Matrix.SpecialLinearGroup (Fin 2) F))
  let coord : C → F × F := fun M ↦ (matCentralizerCoordEquiv hZ₀).symm
    ⟨M.1.1, congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp M.2 Z rfl)⟩
  have hcoord_spec : ∀ M : C,
      M.1.1 = Matrix.scalar (Fin 2) (coord M).1 + (coord M).2 • Z₀ := fun M ↦
    (congrArg Subtype.val ((matCentralizerCoordEquiv hZ₀).apply_symm_apply
      ⟨M.1.1, congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp M.2 Z rfl)⟩)).symm
  have hdet_coord : ∀ M : C,
      ((coord M).1 + (coord M).2 * r) * ((coord M).1 + (coord M).2 * r⁻¹) = 1 := fun M ↦ by
    rw [← hprod_det, ← hcoord_spec, M.1.prop]
  let φ : C →* Fˣ :=
    { toFun := fun M ↦ Units.mk0 ((coord M).1 + (coord M).2 * r)
        (left_ne_zero_of_mul_eq_one (hdet_coord M))
      map_one' := Units.ext <| by
        have h1 : coord 1 = (1, 0) := (matCentralizerCoordEquiv hZ₀).injective <| by
          rw [(matCentralizerCoordEquiv hZ₀).apply_symm_apply]
          exact Subtype.ext (by simp [matCentralizerCoordEquiv])
        simp [h1]
      map_mul' := fun M₁ M₂ ↦ Units.ext <| by
        change (coord (M₁ * M₂)).1 + (coord (M₁ * M₂)).2 * r =
          ((coord M₁).1 + (coord M₁).2 * r) * ((coord M₂).1 + (coord M₂).2 * r)
        have hpair : coord (M₁ * M₂) =
            ((coord M₁).1 * (coord M₂).1 - (coord M₁).2 * (coord M₂).2,
              (coord M₁).1 * (coord M₂).2 + (coord M₁).2 * (coord M₂).1 +
                (coord M₁).2 * (coord M₂).2 * Z₀.trace) := by
          apply (matCentralizerCoordEquiv hZ₀).injective
          rw [(matCentralizerCoordEquiv hZ₀).apply_symm_apply]; apply Subtype.ext
          change M₁.1.1 * M₂.1.1 = _; rw [hcoord_spec M₁, hcoord_spec M₂]
          exact mul_scalar_add_smul_fin_two Z.prop _ _ _ _
        rw [hpair, htr]; linear_combination ((coord M₁).2 * (coord M₂).2) * (inv_mul_cancel₀ hr0) }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro M hM
    have h1 : (coord M).1 + (coord M).2 * r = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hM)
    have h2 : (coord M).1 + (coord M).2 * r⁻¹ = 1 := by
      have hd := hdet_coord M; rw [h1, one_mul] at hd; exact hd
    have hb0 : (coord M).2 = 0 := (mul_eq_zero.mp
      (show (coord M).2 * (r - r⁻¹) = 0 by linear_combination h1 - h2)).resolve_right
      (sub_ne_zero.mpr hr_ne)
    have ha1 : (coord M).1 = 1 := by rw [hb0, zero_mul, add_zero] at h1; exact h1
    exact Subtype.ext (Subtype.ext
      (by rw [hcoord_spec M, ha1, hb0, zero_smul, add_zero, map_one]; rfl))
  let eRange : C ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun x y h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have _ : IsCyclic C := isCyclic_of_surjective eRange.symm eRange.symm.surjective
  have hdvd_units : Nat.card C ∣ p ^ k - 1 := by
    rw [Nat.card_congr eRange.toEquiv]; have hdvd := φ.range.card_subgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card p k hk0] at hdvd
  have hnegC : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ∈ C :=
    Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ Commute.neg_right (Commute.one_right Z)
  obtain ⟨hcyc, hmul⟩ := isCyclic_and_natCard_map_psl2 hnegC
  rw [natCard_center_sl2_galoisField hk] at hmul
  refine ⟨hcyc, Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_right (p ^ k - 1) two_pos) ?_⟩
  rw [hmul, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]; exact hdvd_units

private lemma parabolic_commute_pow_char_eq_one {p k : ℕ} [hp : Fact p.Prime]
    (Z M : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k))
    (hZ₀ : (Z : Matrix (Fin 2) (Fin 2) (GaloisField p k)) ∉ Set.range (Matrix.scalar (Fin 2)))
    {r : GaloisField p k}
    (hr : r ^ 2 - (Z : Matrix (Fin 2) (Fin 2) (GaloisField p k)).trace * r + 1 = 0)
    (hr_eq : r = r⁻¹) (hcomm : Commute Z M) :
    (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) ^ p = 1 := by
  let F := GaloisField p k; let Z₀ : Matrix (Fin 2) (Fin 2) F := Z.1
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have hr2 : r ^ 2 = 1 := by rw [sq, ← mul_inv_cancel₀ hr0]; congr 1
  have htr : Z₀.trace = 2 * r := sub_eq_zero.mp <| (mul_eq_zero.mp
    (show (Z₀.trace - 2 * r) * r = 0 by linear_combination -hr2 - hr)).resolve_right hr0
  let W : Matrix (Fin 2) (Fin 2) F := Z₀ - Matrix.scalar (Fin 2) r
  have hW_sq : W ^ 2 = 0 := by
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two Z₀
    rw [Z.prop, one_smul, htr] at hch; ext i j
    have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A i j) hch
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, sq, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne, Matrix.scalar_apply, Matrix.diagonal_apply_eq, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.diagonal_apply_ne, sub_zero, one_ne_zero, Matrix.zero_apply,
        W] at hij ⊢
       first | linear_combination hij | linear_combination hij + hr2)
  obtain ⟨a, b, hab⟩ := (TauCeti.commute_fin_two_iff hZ₀).mp (congrArg Subtype.val hcomm)
  set c := a + b * r
  have hM_eq : M.1 = Matrix.scalar (Fin 2) c + b • W := by
    rw [hab]; ext i j; simp [c, W, Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  have hc2 : c ^ 2 = 1 := by
    have htrW : W.trace = 0 := by
      simp only [Matrix.scalar_apply, Matrix.trace_sub, Matrix.trace_fin_two, Fin.isValue,
        Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, W]
      rw [← Matrix.trace_fin_two, htr]; ring
    have hdetW : W.det = 0 := by
      have h := det_scalar_add_smul_fin_two (-r) 1 Z₀
      have hw : Matrix.scalar (Fin 2) (-r) + (1 : F) • Z₀ = W := by
        ext i j; simp [W, Matrix.scalar_apply, sub_eq_add_neg, add_comm]
      rw [hw, Z.prop, htr] at h; linear_combination h - hr2
    have hdet := congrArg Matrix.det hM_eq
    rw [M.prop, det_scalar_add_smul_fin_two, htrW, hdetW] at hdet; linear_combination -hdet
  have hpow_m : ∀ m : ℕ, (Matrix.scalar (Fin 2) c + b • W) ^ (m + 1) =
      Matrix.scalar (Fin 2) (c ^ (m + 1)) + (((m + 1 : ℕ) : F) * c ^ m * b) • W := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, add_mul, mul_add, mul_add, ← map_mul, ← pow_succ,
        show Matrix.scalar (Fin 2) (c ^ (m + 1)) * (b • W) = (c ^ (m + 1) * b) • W by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul, mul_assoc],
        show (((m + 1 : ℕ) : F) * c ^ m * b) • W * Matrix.scalar (Fin 2) c =
            (((m + 1 : ℕ) : F) * c ^ (m + 1) * b) • W by
          ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, pow_succ]; ring,
        smul_mul_smul_comm, ← sq, hW_sq, smul_zero, add_zero, add_assoc, ← add_smul]
      congr 2; push_cast; ring
  have hMp := hpow_m (p - 1)
  rw [Nat.sub_add_cancel hp.out.pos, CharP.cast_eq_zero F p, zero_mul, zero_mul, zero_smul,
    add_zero, ← hM_eq] at hMp
  have hcp_sq : (c ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm p 2, pow_mul, hc2, one_pow]
  change ((M ^ p : Matrix.SpecialLinearGroup (Fin 2) F) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
    ((1 : Matrix.SpecialLinearGroup (Fin 2) F) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  rcases sq_eq_one_iff.mp hcp_sq with hcp1 | hcp_neg1
  · exact Or.inl (Subtype.ext (by rw [Matrix.SpecialLinearGroup.coe_pow, hMp, hcp1, map_one]; rfl))
  · refine Or.inr (Subtype.ext ?_); ext i j
    change (1 : Matrix.SpecialLinearGroup (Fin 2) F).1 i j =
      -(M ^ p : Matrix.SpecialLinearGroup (Fin 2) F).1 i j
    rw [Matrix.SpecialLinearGroup.coe_pow, hMp, hcp_neg1]
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

/-- For any prime `p` and `k ≥ 1`, `diffGraph (PSL(2, GaloisField p k))` is empty if and only if
both `(p ^ k - 1) / d` and `(p ^ k + 1) / d` (`d = Nat.gcd (p ^ k - 1) 2`) satisfy
`Nat.IsPrimePowOrSemiprime`. -/
theorem isEmpty_diffGraphVertex_psl2_iff {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) :
    IsEmpty (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ↔
      ((p ^ k - 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime ∧
        ((p ^ k + 1) / Nat.gcd (p ^ k - 1) 2).IsPrimePowOrSemiprime := by
  classical
  let F := GaloisField p k
  let PSL2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
  refine ⟨fun hemp ↦ ?_, fun ⟨hminus, hplus⟩ ↦ ?_⟩
  · obtain ⟨T₁, _, hcard₁⟩ := exists_split_torus_psl2 (p := p) hk
    obtain ⟨T₂, _, hcard₂⟩ := exists_nonsplit_torus_psl2 (p := p) hk
    exact ⟨hcard₁ ▸ (isEmpty_diffGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime T₁).mp
        (isEmpty_diffGraphVertex_subgroup_of_isEmpty T₁ hemp),
      hcard₂ ▸ (isEmpty_diffGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime T₂).mp
        (isEmpty_diffGraphVertex_subgroup_of_isEmpty T₂ hemp)⟩
  · rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated]
    intro x y hadj
    have hx1 : x ≠ 1 := (ne_one_of_undeletedDiffGraph_adj hadj).1
    obtain ⟨z, hz_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (undeletedDiffGraph_adj.mp hadj).1
    have hz1 : (z : PSL2) ≠ 1 := Subtype.coe_ne_coe.mpr hz_ne
    obtain ⟨X, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨Y, rfl⟩ := QuotientGroup.mk'_surjective _ y
    obtain ⟨Z, hZ_mk⟩ := QuotientGroup.mk'_surjective _ (z : PSL2)
    have hZ₀ : (Z : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rintro ⟨c, hc⟩
      have hc2 : c ^ 2 = 1 := by
        have hdet := congrArg Matrix.det hc
        rw [Z.prop, Matrix.det_fin_two] at hdet
        simp only [Fin.isValue, Matrix.scalar_apply, Matrix.diagonal_apply_eq, ne_eq, zero_ne_one,
          not_false_eq_true, Matrix.diagonal_apply_ne, one_ne_zero, mul_zero, sub_zero] at hdet
        exact (sq c).trans hdet
      apply hz1; rw [← hZ_mk]
      change ((Z : Matrix.SpecialLinearGroup (Fin 2) F) : PSL2) =
        ((1 : Matrix.SpecialLinearGroup (Fin 2) F) : PSL2)
      rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
      rcases sq_eq_one_iff.mp hc2 with rfl | rfl
      · exact Or.inl (Subtype.ext (by rw [← hc, map_one]; rfl))
      · refine Or.inr (Subtype.ext ?_); ext i j
        change (1 : Matrix.SpecialLinearGroup (Fin 2) F).1 i j = -Z.1 i j
        rw [← hc]; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    have hcomm_of_zpow : ∀ M : Matrix.SpecialLinearGroup (Fin 2) F,
        (z : PSL2) ∈ Subgroup.zpowers (QuotientGroup.mk' _ M) → Commute Z M := fun M hmem ↦ by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hmk : ((M ^ m : Matrix.SpecialLinearGroup (Fin 2) F) : PSL2) = (Z : PSL2) := by
        simpa [← hZ_mk] using hm
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with rfl | rfl
      exacts [(Commute.refl M).zpow_left m, ((Commute.refl M).zpow_left m).neg_left]
    have hZX : Commute Z X := hcomm_of_zpow X z.2.1
    have hZY : Commute Z Y := hcomm_of_zpow Y z.2.2
    let C := Subgroup.centralizer ({Z} : Set (Matrix.SpecialLinearGroup (Fin 2) F))
    let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
    have hnot_adj_of_cyc : IsCyclic (C.map π) → (Nat.card (C.map π)).IsPrimePowOrSemiprime →
        False := fun hcyc hcard_p ↦ by
      have hempC := (isEmpty_diffGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime (C.map π)).mpr
        hcard_p
      rw [isEmpty_diffGraphVertex_iff, SimpleGraph.eq_bot_iff_isIsolated] at hempC
      exact hempC
        ⟨π X, Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ hZX)⟩
        ⟨π Y, Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ hZY)⟩
        ((subgroup_undeletedDiffGraph_adj_iff (C.map π)).mpr hadj)
    by_cases hroot : ∃ r : F, r ^ 2 - (Z : Matrix (Fin 2) (Fin 2) F).trace * r + 1 = 0
    · obtain ⟨r, hr⟩ := hroot
      by_cases hr_eq : r = r⁻¹
      · have hord : orderOf (π X) = p :=
          orderOf_eq_prime (parabolic_commute_pow_char_eq_one Z X hZ₀ hr hr_eq hZX) hx1
        have hp_ord : (orderOf (π X)).Prime := by rw [hord]; exact hp.out
        exact isIsolated_undeletedDiffGraph_of_prime_orderOf hp_ord (π Y) hadj
      · obtain ⟨hcyc, hdvd⟩ := hyperbolic_centralizer_psl2 hk Z hZ₀ hr hr_eq
        exact hnot_adj_of_cyc hcyc (hminus.of_dvd hdvd)
    · push Not at hroot
      obtain ⟨hcyc, hcard⟩ := elliptic_centralizer_psl2 hk Z hZ₀ hroot
      exact hnot_adj_of_cyc hcyc (hcard ▸ hplus)

/-- For any simple projective special linear group `PSL(2, p ^ k)` (`1 ≤ k`, `4 ≤ p ^ k`), its
difference graph is empty if and only if each of `(p ^ k - 1) / d` and `(p ^ k + 1) / d`
(`d = Nat.gcd (p ^ k - 1) 2`) is either a prime power or the product of two primes. -/
theorem isEmpty_diffGraphVertex_psl2_of_four_le_iff {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hq : 4 ≤ p ^ k) :
    IsEmpty (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ↔
      (IsPrimePow ((p ^ k - 1) / Nat.gcd (p ^ k - 1) 2) ∨
        ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ (p ^ k - 1) / Nat.gcd (p ^ k - 1) 2 = r * s) ∧
      (IsPrimePow ((p ^ k + 1) / Nat.gcd (p ^ k - 1) 2) ∨
        ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ (p ^ k + 1) / Nat.gcd (p ^ k - 1) 2 = r * s) := by
  set d := Nat.gcd (p ^ k - 1) 2
  have hd_le : d ≤ 2 := Nat.le_of_dvd two_pos (Nat.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ two_pos
  have h2_minus : 2 ≤ (p ^ k - 1) / d := by
    by_cases h4 : p ^ k = 4
    · have hd1 : d = 1 := by simp [d, h4]
      rw [h4, hd1]; decide
    · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  have h2_plus : 2 ≤ (p ^ k + 1) / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  rw [isEmpty_diffGraphVertex_psl2_iff hk, Nat.isPrimePowOrSemiprime_iff_of_two_le h2_minus,
    Nat.isPrimePowOrSemiprime_iff_of_two_le h2_plus]

/-- For `1 ≤ k` and `4 ≤ p ^ k`, emptiness of `diffGraphVertex (PSL(2, GaloisField p k))` is
equivalent to `Group.IsPSL2CographParam p k`. -/
theorem isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam {p k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hq : 4 ≤ p ^ k) :
    IsEmpty (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ↔
      Group.IsPSL2CographParam p k := by
  rw [isEmpty_diffGraphVertex_psl2_iff hk, Group.isPSL2CographParam_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hp.out, hk, hq, h1, h2⟩, fun ⟨_, _, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- For any prime `p` and `k ≥ 1`, `diffGraph (PSL(2, GaloisField p k))` is empty if and only if
`Group.powerGraph (PSL(2, GaloisField p k))` is a cograph (under standard Lean axioms). -/
theorem isEmpty_diffGraphVertex_psl2_iff_isCograph_powerGraph {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) :
    IsEmpty (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))) ↔
      (Group.powerGraph
        (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k))).IsCograph := by
  refine ⟨isCograph_powerGraph_of_isEmpty_diffGraphVertex, fun hcograph ↦ ?_⟩
  obtain ⟨T₁, _, hcard₁⟩ := exists_split_torus_psl2 (p := p) hk
  obtain ⟨T₂, _, hcard₂⟩ := exists_nonsplit_torus_psl2 (p := p) hk
  exact (isEmpty_diffGraphVertex_psl2_iff hk).mpr
    ⟨hcard₁ ▸ Group.isCograph_powerGraph_of_isCyclic_iff.mp (T₁.isCograph_powerGraph hcograph),
      hcard₂ ▸ Group.isCograph_powerGraph_of_isCyclic_iff.mp (T₂.isCograph_powerGraph hcograph)⟩

end PSL2

/-! ### 3. Suzuki Groups $\mathrm{Sz}(q)$, Counterexamples, and $\mathrm{PSL}(3, 4)$ -/

section SuzukiAndPSL3Four

private lemma mem_zpowers_of_pow_four_eq_one {G : Type*} [Group G] {g h : G} (hg4 : g ^ 4 = 1)
    (hmem : h ∈ Subgroup.zpowers g) : h = 1 ∨ h = g ∨ h = g ^ 2 ∨ h = g ^ 3 := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h0 : 0 ≤ n % 4 := Int.emod_nonneg n (by decide)
  have hlt : n % 4 < 4 := Int.emod_lt_of_pos n (by decide)
  have heq : g ^ n = g ^ (n % 4).toNat := by
    conv_lhs => rw [← Int.mul_ediv_add_emod n 4]
    rw [zpow_add, zpow_mul, zpow_ofNat, hg4, one_zpow, one_mul, ← zpow_natCast,
      Int.toNat_of_nonneg h0]
  rw [heq]; set r := (n % 4).toNat; have hr : r < 4 := by omega
  interval_cases r <;> simp

private lemma suzuki_unipotent_sq (m : ℕ) (a b : GaloisField 2 (2 * m + 1)) :
    TauCeti.Suzuki.unipotent m a b ^ 2 =
      TauCeti.Suzuki.unipotent m 0 (a * a ^ 2 ^ (m + 1)) := by
  rw [sq, TauCeti.Suzuki.unipotent_mul_unipotent, CharTwo.add_self_eq_zero,
    CharTwo.add_self_eq_zero, zero_add]

/-- In `TauCeti.Suzuki.unipotentSubgroupOf m`, any two elements `x` and `y` satisfying
`x ^ 2 = y ^ 2` and `x ^ 2 ≠ 1` commute, so the subgroup they generate is abelian. -/
theorem suzuki_elements_commute_of_sq_eq {m : ℕ} {x y : TauCeti.Suzuki.unipotentSubgroupOf m}
    (hsq : x ^ 2 = y ^ 2) (hne : x ^ 2 ≠ 1) : Commute x y := by
  obtain ⟨a, b, hx⟩ := TauCeti.Suzuki.mem_unipotentSubgroup.mp x.2
  obtain ⟨c, d, hy⟩ := TauCeti.Suzuki.mem_unipotentSubgroup.mp y.2
  simp only [Subgroup.coe_subtype] at hx hy
  have hsq_gl : TauCeti.Suzuki.unipotent m a b ^ 2 = TauCeti.Suzuki.unipotent m c d ^ 2 := by
    simpa [← hx, ← hy] using congrArg (fun z : TauCeti.Suzuki.unipotentSubgroupOf m ↦ z.1.1) hsq
  have hne_gl : TauCeti.Suzuki.unipotent m a b ^ 2 ≠ 1 := fun h1 ↦ hne <| Subtype.ext <|
    Subtype.ext <| by change x.1.1 ^ 2 = 1; rwa [← hx]
  rw [suzuki_unipotent_sq, suzuki_unipotent_sq] at hsq_gl
  have hs_eq : a * a ^ 2 ^ (m + 1) = c * c ^ 2 ^ (m + 1) :=
    ((TauCeti.Suzuki.unipotent_inj m).mp hsq_gl).2
  have hs_ne : a * a ^ 2 ^ (m + 1) ≠ 0 := fun h0 ↦ hne_gl <| by
    rw [suzuki_unipotent_sq, h0, TauCeti.Suzuki.unipotent_zero_zero]
  have hpow_id : ∀ t : GaloisField 2 (2 * m + 1),
      (t * t ^ 2 ^ (m + 1)) ^ 2 ^ (m + 1) = t * (t * t ^ 2 ^ (m + 1)) := fun t ↦ by
    rw [mul_pow, TauCeti.Suzuki.pow_two_pow_succ_pow_two_pow_succ]; ring
  have hac : a = c := mul_right_cancel₀ hs_ne (by rw [← hpow_id a, hs_eq, hpow_id c])
  subst hac; apply Subtype.ext; apply Subtype.ext
  change x.1.1 * y.1.1 = y.1.1 * x.1.1
  rw [← hx, ← hy, TauCeti.Suzuki.unipotent_mul_unipotent, TauCeti.Suzuki.unipotent_mul_unipotent,
    add_comm b d]

private lemma weyl_mul_torus_mul_weyl (m : ℕ) (κ : (GaloisField 2 (2 * m + 1))ˣ) :
    TauCeti.Suzuki.weyl m * TauCeti.Suzuki.torus m κ * TauCeti.Suzuki.weyl m =
      TauCeti.Suzuki.torus m κ⁻¹ := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  simp only [Units.val_mul, TauCeti.Suzuki.coe_weyl, TauCeti.Suzuki.coe_torus]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, TauCeti.Suzuki.weylMatrix_apply,
      TauCeti.Suzuki.torusMatrix_apply, Matrix.diagonal_apply, inv_pow, mul_comm]

private lemma odd_index_unipotentSubgroupOf {m : ℕ} (hm : 1 ≤ m) :
    Odd (TauCeti.Suzuki.unipotentSubgroupOf m).index := by
  classical
  have hm0 : m ≠ 0 := by omega
  let F := GaloisField 2 (2 * m + 1); let _ : Fintype F := Fintype.ofFinite F
  let G := ↥(TauCeti.suzukiGroup m)
  let B := TauCeti.Suzuki.borelSubgroupOf m
  let U := TauCeti.Suzuki.unipotentSubgroupOf m
  have hUB : U ≤ B := fun _ hg ↦ TauCeti.Suzuki.unipotentSubgroup_le_borelSubgroup m hg
  let torusB : Fˣ → B := fun κ ↦
    ⟨⟨TauCeti.Suzuki.torus m κ, TauCeti.Suzuki.torus_mem_suzukiGroup m κ⟩,
      TauCeti.Suzuki.mem_borelSubgroup.mpr ⟨κ, 0, 0, by simp [TauCeti.Suzuki.unipotent_zero_zero]⟩⟩
  have hbij_BU :
      Function.Bijective (fun κ : Fˣ ↦ (QuotientGroup.mk (torusB κ) : B ⧸ U.subgroupOf B)) :=
    ⟨fun κ₁ κ₂ h ↦ Units.ext <| by
      have hmem : (torusB κ₁)⁻¹ * torusB κ₂ ∈ U.subgroupOf B := QuotientGroup.eq.mp h
      obtain ⟨a, c, hac⟩ :=
        TauCeti.Suzuki.mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp hmem)
      have hgl : TauCeti.Suzuki.unipotent m a c = TauCeti.Suzuki.torus m (κ₁⁻¹ * κ₂) := by
        calc TauCeti.Suzuki.unipotent m a c = ((torusB κ₁)⁻¹ * torusB κ₂ : B).1.1 := hac
          _ = (TauCeti.Suzuki.torus m κ₁)⁻¹ * TauCeti.Suzuki.torus m κ₂ := rfl
          _ = TauCeti.Suzuki.torus m (κ₁⁻¹ * κ₂) := by rw [map_mul, map_inv]
      have h00 := congrArg (fun M : GL (Fin 4) F ↦ (M : Matrix (Fin 4) (Fin 4) F) 0 0) hgl
      simp only [TauCeti.Suzuki.coe_unipotent, TauCeti.Suzuki.unipotentMatrix_apply,
        TauCeti.Suzuki.coe_torus, TauCeti.Suzuki.torusMatrix_apply] at h00
      have hprod : κ₁⁻¹ * κ₂ = 1 := Units.ext h00.symm
      exact (inv_mul_eq_one.mp hprod) ▸ rfl,
    fun q ↦ by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨κ, a, c, hκ⟩ := TauCeti.Suzuki.mem_borelSubgroup.mp b.2
      refine ⟨κ, QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr ?_⟩
      refine TauCeti.Suzuki.mem_unipotentSubgroup.mpr ⟨a, c, ?_⟩
      change _ = (TauCeti.Suzuki.torus m κ)⁻¹ * ((b : G) : GL (Fin 4) F)
      rw [show ((b : G) : GL (Fin 4) F) = TauCeti.Suzuki.torus m κ * TauCeti.Suzuki.unipotent m a c
        from hκ.symm, inv_mul_cancel_left]⟩
  have hcard_BU : U.relIndex B = 2 ^ (2 * m + 1) - 1 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card,
      ← Nat.card_congr (Equiv.ofBijective _ hbij_BU), Nat.card_eq_fintype_card,
      Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card 2 (2 * m + 1) (by omega)]
  let uOf : F → F → G := fun a c ↦
    ⟨TauCeti.Suzuki.unipotent m a c, TauCeti.Suzuki.unipotent_mem_suzukiGroup a c⟩
  let cosetFn : Unit ⊕ (F × F) → G ⧸ B := Sum.elim (fun _ ↦ QuotientGroup.mk 1)
    (fun p ↦ QuotientGroup.mk (uOf p.1 p.2 * TauCeti.Suzuki.weylOf m))
  have hweyl_not_B : TauCeti.Suzuki.weylOf m ∉ B := fun hw ↦ by
    obtain ⟨κ, a, c, hκ⟩ := TauCeti.Suzuki.mem_borelSubgroup.mp hw
    have h03 := congrArg (fun M : GL (Fin 4) F ↦ (M : Matrix (Fin 4) (Fin 4) F) 0 3) hκ
    simp [Matrix.mul_apply, TauCeti.Suzuki.weylMatrix_apply, TauCeti.Suzuki.torusMatrix_apply,
      TauCeti.Suzuki.unipotentMatrix_apply, Matrix.diagonal_apply] at h03
  have hnot_inl_inr : ∀ a c : F, cosetFn (Sum.inl ()) ≠ cosetFn (Sum.inr (a, c)) := fun a c h ↦ by
    have hmem : (1 : G)⁻¹ * (uOf a c * TauCeti.Suzuki.weylOf m) ∈ B := QuotientGroup.eq.mp h
    have huB : uOf a c ∈ B := hUB (TauCeti.Suzuki.mem_unipotentSubgroup.mpr ⟨a, c, rfl⟩)
    exact hweyl_not_B (by simpa using mul_mem (inv_mem huB) hmem)
  have hbij_coset : Function.Bijective cosetFn := by
    refine ⟨?_, fun q ↦ ?_⟩
    · rintro (⟨⟩ | ⟨a₁, c₁⟩) (⟨⟩ | ⟨a₂, c₂⟩) h
      · rfl
      · exact (hnot_inl_inr a₂ c₂ h).elim
      · exact (hnot_inl_inr a₁ c₁ h.symm).elim
      · have hmem : (uOf a₁ c₁ * TauCeti.Suzuki.weylOf m)⁻¹ *
            (uOf a₂ c₂ * TauCeti.Suzuki.weylOf m) ∈ B := QuotientGroup.eq.mp h
        have hgl_eq : ((uOf a₁ c₁ * TauCeti.Suzuki.weylOf m)⁻¹ *
            (uOf a₂ c₂ * TauCeti.Suzuki.weylOf m) : G).1 =
            TauCeti.Suzuki.weyl m * ((TauCeti.Suzuki.unipotent m a₁ c₁)⁻¹ *
              TauCeti.Suzuki.unipotent m a₂ c₂) * TauCeti.Suzuki.weyl m := by
          change (TauCeti.Suzuki.weyl m)⁻¹ * (TauCeti.Suzuki.unipotent m a₁ c₁)⁻¹ *
            (TauCeti.Suzuki.unipotent m a₂ c₂ * TauCeti.Suzuki.weyl m) = _
          rw [TauCeti.Suzuki.weyl_inv]; group
        have hgl : TauCeti.Suzuki.weyl m * ((TauCeti.Suzuki.unipotent m a₁ c₁)⁻¹ *
            TauCeti.Suzuki.unipotent m a₂ c₂) * TauCeti.Suzuki.weyl m ∈
            TauCeti.Suzuki.borelSubgroup m := hgl_eq ▸ hmem
        rw [TauCeti.Suzuki.unipotent_inv, TauCeti.Suzuki.unipotent_mul_unipotent,
          TauCeti.Suzuki.weyl_mul_unipotent_mul_weyl_mem_borelSubgroup_iff] at hgl
        have ha : a₁ = a₂ := CharTwo.add_eq_zero.mp hgl.1; subst ha
        have hc : c₁ = c₂ := CharTwo.add_eq_zero.mp <| by
          have h2 := hgl.2
          rw [add_assoc (c₁ + a₁ * a₁ ^ 2 ^ (m + 1)) c₂ _, add_comm c₂ (a₁ * a₁ ^ 2 ^ (m + 1)),
            ← add_assoc, add_assoc c₁, CharTwo.add_self_eq_zero, add_zero] at h2; exact h2
        subst hc; rfl
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rcases TauCeti.Suzuki.mem_borelSubgroupOf_or_mem_doubleCoset m hm0 g with hgB | hgBwB
      · exact ⟨Sum.inl (), QuotientGroup.eq.mpr (by simpa using hgB)⟩
      · obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hgBwB
        obtain ⟨κ, x, y, hκ⟩ := TauCeti.Suzuki.mem_borelSubgroup.mp hb₁
        set a := (κ : F) ^ 2 ^ (m + 1) / (κ : F) ^ 2 * x
        set c := y / (κ : F) ^ 2 ^ (m + 1)
        refine ⟨Sum.inr (a, c), QuotientGroup.eq.mpr ?_⟩
        have hb₁_eq : (b₁ : GL (Fin 4) F) =
            TauCeti.Suzuki.unipotent m a c * TauCeti.Suzuki.torus m κ := by
          change TauCeti.Suzuki.torus m κ * TauCeti.Suzuki.unipotent m x y =
            (b₁ : GL (Fin 4) F) at hκ
          rw [← hκ]
          have hconj := TauCeti.Suzuki.torus_mul_unipotent_mul_torus_inv m κ x y
          calc TauCeti.Suzuki.torus m κ * TauCeti.Suzuki.unipotent m x y
              = TauCeti.Suzuki.torus m κ * TauCeti.Suzuki.unipotent m x y *
                  (TauCeti.Suzuki.torus m κ)⁻¹ * TauCeti.Suzuki.torus m κ := by
                rw [mul_assoc (TauCeti.Suzuki.torus m κ * _), inv_mul_cancel, mul_one]
            _ = TauCeti.Suzuki.unipotent m a c * TauCeti.Suzuki.torus m κ := by rw [hconj]
        have hprod : ((uOf a c * TauCeti.Suzuki.weylOf m)⁻¹ *
            (b₁ * TauCeti.Suzuki.weylOf m * b₂) : G).1 =
            TauCeti.Suzuki.torus m κ⁻¹ * (b₂ : GL (Fin 4) F) := by
          calc
            (TauCeti.Suzuki.weyl m)⁻¹ * (TauCeti.Suzuki.unipotent m a c)⁻¹ *
                ((b₁ : GL (Fin 4) F) * TauCeti.Suzuki.weyl m * (b₂ : GL (Fin 4) F)) =
              (TauCeti.Suzuki.weyl m * TauCeti.Suzuki.torus m κ * TauCeti.Suzuki.weyl m) *
                (b₂ : GL (Fin 4) F) := by rw [hb₁_eq, TauCeti.Suzuki.weyl_inv]; group
            _ = TauCeti.Suzuki.torus m κ⁻¹ * (b₂ : GL (Fin 4) F) := by rw [weyl_mul_torus_mul_weyl]
        change ((uOf a c * TauCeti.Suzuki.weylOf m)⁻¹ *
          (b₁ * TauCeti.Suzuki.weylOf m * b₂) : G).1 ∈ TauCeti.Suzuki.borelSubgroup m
        rw [hprod]; exact mul_mem (TauCeti.Suzuki.mem_borelSubgroup.mpr
          ⟨κ⁻¹, 0, 0, by simp [TauCeti.Suzuki.unipotent_zero_zero]⟩) hb₂
  have hcard_BG : B.index = 1 + 2 ^ (2 * m + 1) * 2 ^ (2 * m + 1) := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective _ hbij_coset),
      Nat.card_sum, Nat.card_unique, Nat.card_prod, GaloisField.card 2 (2 * m + 1) (by omega)]
  rw [← Subgroup.relIndex_mul_index hUB, hcard_BU, hcard_BG]
  refine Odd.mul ⟨2 ^ (2 * m) - 1, ?_⟩ ⟨2 ^ (2 * m) * 2 ^ (2 * m + 1), by ring⟩
  have := Nat.one_le_pow (2 * m) 2 two_pos
  have : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
  omega

/-- For every `m ≥ 1`, the Suzuki group `TauCeti.suzukiGroup m` ($\mathrm{Sz}(2^{2m+1})$) contains
no subgroup isomorphic to `QuaternionGroup 2` ($Q_8$). -/
theorem not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ H : Subgroup ↥(TauCeti.suzukiGroup m), Nonempty (H ≃* QuaternionGroup 2) := by
  classical
  rintro ⟨H, ⟨e⟩⟩
  let G := ↥(TauCeti.suzukiGroup m); let U := TauCeti.Suzuki.unipotentSubgroupOf m
  have hH_pg : IsPGroup 2 H := IsPGroup.of_card (n := 3)
    ((Nat.card_congr e.toEquiv).trans (by simpa using QuaternionGroup.nat_card_two_pow 1))
  obtain ⟨P₀, hUP₀⟩ := (TauCeti.Suzuki.isPGroup_unipotentSubgroupOf (n := m)).exists_le_sylow
  have hodd_rel : Odd (U.subgroupOf P₀.1).index := by
    have hodd_U := odd_index_unipotentSubgroupOf hm
    rw [← Subgroup.relIndex_mul_index hUP₀] at hodd_U; exact (Nat.odd_mul.mp hodd_U).1
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp P₀.isPGroup
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hr ▸ (U.subgroupOf P₀.1).index_dvd_card)
  have hs0 : s = 0 := by
    by_contra hs_ne
    exact (Nat.not_even_iff_odd.mpr hodd_rel) (hs ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 hs_ne))
  have htop : U.subgroupOf P₀.1 = ⊤ := Subgroup.index_eq_one.mp (by rw [hs, hs0, pow_zero])
  have hP₀U : (P₀ : Subgroup G) ≤ U := fun g hg ↦ by
    have hmem : (⟨g, hg⟩ : P₀.1) ∈ U.subgroupOf P₀.1 := by rw [htop]; trivial
    exact Subgroup.mem_subgroupOf.mp hmem
  obtain ⟨P₁, hHP₁⟩ := hH_pg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₁ P₀
  have hconj_mem : ∀ h : H, MulAut.conj g h.1 ∈ U := fun h ↦ hP₀U <| hg ▸ by
    change g * h.1 * g⁻¹ ∈ (g • P₁).1
    exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
      (by simpa [MulAut.conj_apply, mul_assoc] using hHP₁ h.2)
  let φ : QuaternionGroup 2 →* U :=
    { toFun := fun q ↦ ⟨MulAut.conj g (e.symm q).1, hconj_mem (e.symm q)⟩
      map_one' := by simp, map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hφ_inj : Function.Injective φ := fun _ _ hq ↦
    e.symm.injective <| Subtype.ext <| (MulAut.conj g).injective (congrArg Subtype.val hq)
  let q₁ : QuaternionGroup 2 := .xa 0; let q₂ : QuaternionGroup 2 := .a 1
  have hcomm_U : Commute (φ q₁) (φ q₂) := suzuki_elements_commute_of_sq_eq
    (by rw [← map_pow, ← map_pow, (by decide : q₁ ^ 2 = q₂ ^ 2)])
    (fun h1 ↦ (by decide : q₁ ^ 2 ≠ 1) (hφ_inj (by rw [map_pow, h1, map_one])))
  exact (by decide : q₁ * q₂ ≠ q₂ * q₁) (hφ_inj (by rw [map_mul, map_mul]; exact hcomm_U.eq))

/-- Specialization to $m = 1$: `TauCeti.suzukiGroup 1` ($\mathrm{Sz}(8)$) contains no subgroup
isomorphic to `QuaternionGroup 2` ($Q_8$). -/
theorem not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup_one :
    ¬ ∃ H : Subgroup ↥(TauCeti.suzukiGroup 1), Nonempty (H ≃* QuaternionGroup 2) :=
  not_exists_subgroup_mulEquiv_quaternionGroup_suzukiGroup le_rfl

private lemma exists_ne_zero_ne_one_of_card_gt_two {F : Type*} [Field F] [Finite F]
    (hcard : 2 < Nat.card F) : ∃ β : F, β ≠ 0 ∧ β ≠ 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hgt : 0 < ((Finset.univ : Finset F) \ {0, 1}).card := by
    have hle : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({0, 1} : Finset F))
    rw [Finset.card_univ] at this; rw [Nat.card_eq_fintype_card] at hcard; omega
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp hgt
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hβ
  exact ⟨β, hβ.1, hβ.2⟩

/-- For every `m ≥ 1`, `diffGraph (TauCeti.suzukiGroup m)` ($\mathrm{Sz}(2^{2m+1})$) is
non-empty. -/
theorem nonempty_diffGraphVertex_suzukiGroup {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (diffGraphVertex ↥(TauCeti.suzukiGroup m)) := by
  let F := GaloisField 2 (2 * m + 1); let G := ↥(TauCeti.suzukiGroup m)
  have hcard : 2 < Nat.card F := by
    rw [GaloisField.card 2 (2 * m + 1) (by omega)]
    exact Nat.pow_lt_pow_right one_lt_two (by omega : 1 < 2 * m + 1)
  obtain ⟨β, hβ0, hβ1⟩ := exists_ne_zero_ne_one_of_card_gt_two hcard
  let u : F → G := fun t ↦
    ⟨TauCeti.Suzuki.unipotent m 1 t, TauCeti.Suzuki.unipotent_mem_suzukiGroup 1 t⟩
  let z : G := ⟨TauCeti.Suzuki.unipotent m 0 1, TauCeti.Suzuki.unipotent_mem_suzukiGroup 0 1⟩
  have hu_sq : ∀ t : F, u t ^ 2 = z := fun t ↦ Subtype.ext <| by
    change TauCeti.Suzuki.unipotent m 1 t ^ 2 = TauCeti.Suzuki.unipotent m 0 1
    rw [suzuki_unipotent_sq]; simp
  have hz1 : z ≠ 1 := fun h ↦ one_ne_zero
    ((TauCeti.Suzuki.unipotent_eq_one_iff m).mp (congrArg Subtype.val h)).2
  have hinf : Subgroup.zpowers (u 0) ⊓ Subgroup.zpowers (u β) ≠ ⊥ := fun hbot ↦ hz1 <|
    Subgroup.mem_bot.mp <| hbot ▸
      ⟨hu_sq 0 ▸ Subgroup.npow_mem_zpowers _ 2, hu_sq β ▸ Subgroup.npow_mem_zpowers _ 2⟩
  have hnot_zpow : ∀ s t : F, s ≠ t → s ≠ 1 + t → u s ∉ Subgroup.zpowers (u t) :=
    fun s t hst hst1 hmem ↦ by
      have hu4 : u t ^ 4 = 1 := Subtype.ext (TauCeti.Suzuki.unipotent_pow_four m 1 t)
      rcases mem_zpowers_of_pow_four_eq_one hu4 hmem with h | h | h | h
      · exact one_ne_zero ((TauCeti.Suzuki.unipotent_eq_one_iff m).mp (congrArg Subtype.val h)).1
      · exact hst ((TauCeti.Suzuki.unipotent_inj m).mp (congrArg Subtype.val h)).2
      · rw [hu_sq] at h
        exact one_ne_zero ((TauCeti.Suzuki.unipotent_inj m).mp (congrArg Subtype.val h)).1
      · have h3 : (u t ^ 3 : G).1 = TauCeti.Suzuki.unipotent m 1 (1 + t) := by
          rw [pow_succ (u t) 2, hu_sq, Subgroup.coe_mul]
          change TauCeti.Suzuki.unipotent m 0 1 * TauCeti.Suzuki.unipotent m 1 t = _
          rw [TauCeti.Suzuki.unipotent_mul_unipotent]; simp
        exact hst1 ((TauCeti.Suzuki.unipotent_inj m).mp ((congrArg Subtype.val h).trans h3)).2
  exact ⟨⟨u 0, mem_diffGraphVertex_iff_exists_adj.mpr ⟨u β, undeletedDiffGraph_adj.mpr ⟨hinf,
    hnot_zpow 0 β hβ0.symm (fun h ↦ hβ1 (CharTwo.add_eq_zero.mp h.symm).symm),
    hnot_zpow β 0 hβ0 (by simpa using hβ1)⟩⟩⟩⟩

private def sl3Upper {R : Type*} [CommRing R] (a b c : R) :
    Matrix.SpecialLinearGroup (Fin 3) R :=
  ⟨Matrix.of fun i j : Fin 3 ↦
    if i = j then 1
    else if i = 0 ∧ j = 1 then a
    else if i = 1 ∧ j = 2 then b
    else if i = 0 ∧ j = 2 then c
    else 0, by
    refine (Matrix.det_of_isUpperTriangular ?_).trans (by simp)
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private lemma coe_sl3Upper_apply {R : Type*} [CommRing R] (a b c : R) (i j : Fin 3) :
    (sl3Upper a b c : Matrix (Fin 3) (Fin 3) R) i j =
      if i = j then 1
      else if i = 0 ∧ j = 1 then a
      else if i = 1 ∧ j = 2 then b
      else if i = 0 ∧ j = 2 then c
      else 0 := rfl

private lemma sl3Upper_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    sl3Upper a₁ b₁ c₁ * sl3Upper a₂ b₂ c₂ =
      sl3Upper (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ + a₁ * b₂) :=
  Subtype.ext <| by
    ext i j
    change ((sl3Upper a₁ b₁ c₁ : Matrix (Fin 3) (Fin 3) R) *
      (sl3Upper a₂ b₂ c₂ : Matrix (Fin 3) (Fin 3) R)) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [coe_sl3Upper_apply] <;> ring

private lemma sl3Upper_zero {R : Type*} [CommRing R] :
    sl3Upper (0 : R) 0 0 = 1 :=
  Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_sl3Upper_apply]

private lemma sl3Upper_inv {R : Type*} [CommRing R] (a b c : R) :
    (sl3Upper a b c)⁻¹ = sl3Upper (-a) (-b) (a * b - c) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [sl3Upper_mul, add_neg_cancel, add_neg_cancel,
      show c + (a * b - c) + a * -b = 0 by ring, sl3Upper_zero]

private lemma sl3Upper_mem_center_iff {F : Type*} [Field F] {a b c : F} :
    sl3Upper a b c ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F) ↔
      a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun hcent ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rw [sl3Upper_zero]; exact one_mem _⟩
  have h1 := Subgroup.mem_center_iff.mp hcent (sl3Upper 0 1 0)
  rw [sl3Upper_mul, sl3Upper_mul] at h1
  have ha : a = 0 := by
    simpa [coe_sl3Upper_apply] using
      (congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) F ↦ M.1 0 2) h1).symm
  have h2 := Subgroup.mem_center_iff.mp hcent (sl3Upper 1 0 0)
  rw [sl3Upper_mul, sl3Upper_mul] at h2
  have hb : b = 0 := by
    simpa [coe_sl3Upper_apply] using
      congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) F ↦ M.1 0 2) h2
  subst ha hb
  let L : Matrix.SpecialLinearGroup (Fin 3) F :=
    ⟨Matrix.transpose (sl3Upper (1 : F) 0 0 : Matrix (Fin 3) (Fin 3) F), by
      rw [Matrix.det_transpose]; exact (sl3Upper (1 : F) 0 0).2⟩
  have h3 := Subgroup.mem_center_iff.mp hcent L
  have hc : c = 0 := by
    have e12 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) F ↦ M.1 1 2) h3
    change ((L : Matrix (Fin 3) (Fin 3) F) *
        (sl3Upper (0 : F) 0 c : Matrix (Fin 3) (Fin 3) F)) 1 2 =
      ((sl3Upper (0 : F) 0 c : Matrix (Fin 3) (Fin 3) F) *
        (L : Matrix (Fin 3) (Fin 3) F)) 1 2 at e12
    simpa [L, Matrix.mul_apply, Fin.sum_univ_three, coe_sl3Upper_apply] using e12
  exact ⟨rfl, rfl, hc⟩

private lemma psl3_mk_sl3Upper_inj {F : Type*} [Field F] {a₁ b₁ c₁ a₂ b₂ c₂ : F} :
    (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F))
        (sl3Upper a₁ b₁ c₁) : Matrix.ProjectiveSpecialLinearGroup (Fin 3) F) =
      QuotientGroup.mk' _ (sl3Upper a₂ b₂ c₂) ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  change QuotientGroup.mk (sl3Upper a₁ b₁ c₁) = QuotientGroup.mk (sl3Upper a₂ b₂ c₂) ↔ _
  rw [QuotientGroup.eq, sl3Upper_inv, sl3Upper_mul, sl3Upper_mem_center_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; simp⟩
  have ha : a₁ = a₂ := by linear_combination -h1
  have hb : b₁ = b₂ := by linear_combination -h2
  exact ⟨ha, hb, by subst ha hb; linear_combination -h3⟩

/-- The difference graph of $\mathrm{PSL}(3, 4)$
(`Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)`) is non-empty. -/
theorem nonempty_diffGraphVertex_psl3_four :
    Nonempty
      (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2))) := by
  let F4 := GaloisField 2 2
  have hcard : 2 < Nat.card F4 := by rw [GaloisField.card 2 2 (by decide)]; decide
  obtain ⟨ω, hω0, hω1⟩ := exists_ne_zero_ne_one_of_card_gt_two hcard
  let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) F4))
  let X : F4 → Matrix.SpecialLinearGroup (Fin 3) F4 := fun a ↦ sl3Upper a a⁻¹ 0
  let Z := sl3Upper (0 : F4) 0 1
  have hX_sq : ∀ {a : F4}, a ≠ 0 → X a ^ 2 = Z := fun {a} ha ↦ by
    rw [sq, sl3Upper_mul, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, mul_inv_cancel₀ ha]
    simp [Z]
  have hZ_sq : Z ^ 2 = 1 := by
    rw [sq, sl3Upper_mul]; simp only [mul_zero, CharTwo.add_self_eq_zero, sl3Upper_zero]
  let x : F4 → Matrix.ProjectiveSpecialLinearGroup (Fin 3) F4 := fun a ↦ π (X a)
  let z := π Z
  have h1_eq : (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 3) F4) = π (sl3Upper 0 0 0) := by
    rw [sl3Upper_zero, map_one]
  have hz_ne : z ≠ 1 := by
    rw [h1_eq, Ne, psl3_mk_sl3Upper_inj]; exact fun ⟨_, _, h⟩ ↦ one_ne_zero h
  have hx_sq : ∀ {a : F4}, a ≠ 0 → x a ^ 2 = z := fun ha ↦ by rw [← map_pow, hX_sq ha]
  have hinf : Subgroup.zpowers (x 1) ⊓ Subgroup.zpowers (x ω) ≠ ⊥ := fun hbot ↦ hz_ne <|
    Subgroup.mem_bot.mp <| hbot ▸ ⟨hx_sq one_ne_zero ▸ Subgroup.npow_mem_zpowers _ 2,
      hx_sq hω0 ▸ Subgroup.npow_mem_zpowers _ 2⟩
  have hnot_zpow : ∀ {a b : F4}, a ≠ 0 → b ≠ 0 → a ≠ b → x a ∉ Subgroup.zpowers (x b) :=
    fun {a b} ha hb hab hmem ↦ by
      have hxb4 : x b ^ 4 = 1 := by
        rw [← map_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hX_sq hb, hZ_sq, map_one]
      rcases mem_zpowers_of_pow_four_eq_one hxb4 hmem with h | h | h | h
      · rw [h1_eq, psl3_mk_sl3Upper_inj] at h; exact ha h.1
      · exact hab (psl3_mk_sl3Upper_inj.mp h).1
      · rw [hx_sq hb, psl3_mk_sl3Upper_inj] at h; exact ha h.1
      · have h3 : X b ^ 3 = sl3Upper b b⁻¹ 1 := by
          rw [pow_succ (X b) 2, hX_sq hb, sl3Upper_mul]; simp
        rw [← map_pow, h3, psl3_mk_sl3Upper_inj] at h; exact hab h.1
  exact ⟨⟨x 1, mem_diffGraphVertex_iff_exists_adj.mpr ⟨x ω, undeletedDiffGraph_adj.mpr
    ⟨hinf, hnot_zpow one_ne_zero hω0 hω1.symm, hnot_zpow hω0 one_ne_zero hω1⟩⟩⟩⟩

end SuzukiAndPSL3Four

/-! ### 4. Classification of Finite Non-Abelian Simple Groups with Empty Difference Graph -/

section Classification

/-- A finite non-abelian simple group `G` has empty difference graph if and only if `G` is
isomorphic to `Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)` for some prime `p`
and `k ≥ 1` satisfying `Group.IsPSL2CographParam p k`. -/
theorem isEmpty_diffGraphVertex_of_isNonabelianSimple_iff {G : Type*} [Group G] [Finite G]
    [Group.IsNonabelianSimple G] :
    IsEmpty (diffGraphVertex G) ↔
      ∃ (p k : ℕ) (_ : Fact p.Prime),
        Group.IsPSL2CographParam p k ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) := by
  refine ⟨fun hemp ↦ ?_, ?_⟩
  · rcases Group.isCMMCographSimpleFamily_iff.mp
        (Group.isCMMCographSimpleFamily_of_isCograph_powerGraph
          (isCograph_powerGraph_of_isEmpty_diffGraphVertex hemp)) with
      ⟨p, k, hp, hparam, he⟩ | ⟨m, hm, ⟨e⟩⟩ | he
    · exact ⟨p, k, hp, hparam, he⟩
    · exact (((isEmpty_diffGraphVertex_congr e).mp hemp).false
        (nonempty_diffGraphVertex_suzukiGroup hm.1).some).elim
    · obtain ⟨e⟩ := he
      exact (((isEmpty_diffGraphVertex_congr e).mp hemp).false
        nonempty_diffGraphVertex_psl3_four.some).elim
  · rintro ⟨p, k, hp, hparam, ⟨e⟩⟩
    exact (isEmpty_diffGraphVertex_congr e).mpr
      ((isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam hparam.2.1 hparam.2.2.1).mpr hparam)

private lemma isNonabelianSimple_psl2_of_four_le {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hq : 4 ≤ p ^ k) :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) := by
  let SL2 := Matrix.SpecialLinearGroup (Fin 2) (GaloisField p k)
  let PSL2 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)
  have hcard : 4 ≤ Nat.card (GaloisField p k) := by rw [GaloisField.card p k (by omega)]; exact hq
  refine Group.isNonabelianSimple_iff.mpr
    ⟨Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hcard, fun hcomm ↦ ?_⟩
  let π := QuotientGroup.mk' (Subgroup.center SL2)
  have hperf := Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard
    (ι := Fin 2) hcard
  have hker : commutator SL2 ≤ π.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩; rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hcomm.is_comm.comm _ _)
  rw [hperf, top_le_iff] at hker
  obtain ⟨u, v, huv⟩ := exists_pair_ne PSL2
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ v
  exact huv ((MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top x)).trans
    (MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top y)).symm)

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeTwentyThree : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Intended-domain positive witness: $\mathrm{PSL}(2, 5)$ (`GaloisField 5 1`) is a finite
non-abelian simple group whose difference graph is empty ($(5 - 1) / 2 = 2$ and
$(5 + 1) / 2 = 3$). -/
theorem isNonabelianSimple_and_isEmpty_diffGraphVertex_psl2_five :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1)) ∧
      IsEmpty
        (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1))) := by
  have hparam : Group.IsPSL2CographParam 5 1 :=
    ⟨by decide, by decide, by decide,
      Nat.prime_two.isPrimePowOrSemiprime, Nat.prime_three.isPrimePowOrSemiprime⟩
  exact ⟨isNonabelianSimple_psl2_of_four_le le_rfl (by decide),
    (isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam le_rfl (by decide)).mpr hparam⟩

/-- Intended-domain positive witness: $\mathrm{PSL}(2, 7)$ (`GaloisField 7 1`) is a finite
non-abelian simple group whose difference graph is empty ($(7 - 1) / 2 = 3$ and
$(7 + 1) / 2 = 4 = 2^2$). -/
theorem isNonabelianSimple_and_isEmpty_diffGraphVertex_psl2_seven :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1)) ∧
      IsEmpty
        (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1))) := by
  have h4 : IsPrimePow 4 := (isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, rfl⟩
  have hparam : Group.IsPSL2CographParam 7 1 :=
    ⟨by decide, by decide, by decide,
      Nat.prime_three.isPrimePowOrSemiprime, h4.isPrimePowOrSemiprime⟩
  exact ⟨isNonabelianSimple_psl2_of_four_le le_rfl (by decide),
    (isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam le_rfl (by decide)).mpr hparam⟩

/-- Intended-domain negative witness: $\mathrm{PSL}(2, 23)$ (`GaloisField 23 1`) is a finite
non-abelian simple group whose difference graph is non-empty, since
$(23 + 1) / 2 = 12 = 2^2 \cdot 3$ fails `Nat.IsPrimePowOrSemiprime`. -/
theorem isNonabelianSimple_and_nonempty_diffGraphVertex_psl2_twentyThree :
    Group.IsNonabelianSimple (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 23 1)) ∧
      Nonempty
        (diffGraphVertex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 23 1))) := by
  refine ⟨isNonabelianSimple_psl2_of_four_le le_rfl (by decide), not_isEmpty_iff.mp fun hemp ↦ ?_⟩
  exact Group.not_isPSL2CographParam_twentyThree_one
    ((isEmpty_diffGraphVertex_psl2_iff_isPSL2CographParam le_rfl (by decide)).mp hemp)

end Classification

end Papers.arxiv_2509_03919
