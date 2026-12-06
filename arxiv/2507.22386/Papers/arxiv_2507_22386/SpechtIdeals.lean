module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_22386.ArtinWedderburn
public import Papers.arxiv_2507_22386.MainBasisTheorem
public import Papers.arxiv_2507_22386.TensorAnnihilators
import Papers.arxiv_2507_22386.SpechtStandardCommRing

/-!
# Specht Module Ideal Decompositions and Pattern-Avoidance Corollaries

This module formalizes Sections 2.9.1, 2.9.2, and 2.9.4 (from `thm.TJ.rep` onward) of Darij
Grinberg, *Rook sums in the symmetric group algebra* (`arXiv:2507.22386`), identifying `I_k` and
`J_k` as Artin–Wedderburn subproduct ideals when `n!` is invertible in `k`, deriving the
enumerative avoidance identities via `ℚ`-dimensions, and computing the sign-twist images of
subproduct ideals, `J_{n-k-1}`, tuple rook-sum spans, and the Even–Zohar orthogonal complement
description.

## Main declarations

* **Submodule lemma (`lem.IUJV`)**: `eq_and_eq_of_sup_eq_top_of_le_of_inf_eq_bot`.
* **Subproduct preimage ideals `\mathcal{A}_U`**: `spechtSubproduct`, `idealAU`,
  `mem_idealAU`, `idealAU_eq_infi_repAnn`, `idealAUTwoSided`, `idealAU_inf_idealAU`,
  `idealAU_empty`, `idealAU_univ`, `idealAUEquivSubproduct`.
* **Artin–Wedderburn decomposition (`thm.IJ.rep`) and avoidance count (`cor.num-avoid`)**:
  `idealI_le_idealAU`, `idealJ_le_idealAU`, `idealI_eq_idealAU`, `idealJ_eq_idealAU`,
  `card_avInc_eq_sum_sq_colLen_le`, `card_avInc_eq_sum_sq_rowLen_le`.
* **Sign-twist dualities (`prop.AW.dual-A`, `thm.TJ.rep`, `eq.thm.TJ.rep.cor`, Even–Zohar
  Lemma 3)**: `map_signTwist_idealAU`, `map_signTwist_idealJ_int_eq_idealAU`,
  `map_signTwist_idealJ_int_eq_idealAU_int`, `span_tupleNabla_eq_idealAU`,
  `span_tupleNabla_eq_idealAU_int`, `counterexample_tj_rep_cor_zero`, `symmetrizerFirst`,
  `coeff_symmetrizerFirst`, `dotForm_signTwist`, `ortho_map_signTwist`,
  `idealAU_rowLen_lt_eq_ortho`.

## Source correspondence

* `rooksn.tex`:
  - Section 2.9.1 (`lines 5787–6096`): `lem.IUJV`, `thm.IJ.rep`.
  - Section 2.9.2 (`lines 6113–6178`): `cor.num-avoid`.
  - Section 2.9.4 (`lines 6596–6750`): `thm.TJ.rep`, and Even–Zohar display equation `(23)`.

## Formalization Notes

* In `rooksn.tex` (`arXiv:2507.22386`, Section 2.9.4, lines
  6713–6720), display equation `eq.thm.TJ.rep.cor` omits the exclusion `¬(n = 0 ∧ k₀ ≥ 1)`
  inherited from Proposition `prop.Nabbaspan`. At `n = 0, k₀ = 1, k = ℚ`, `0! = 1` is a
  unit, the tuple rook-sum span is `⊥`, while the right-hand side is `𝒜 = ⊤ ≠ ⊥`; see
  `counterexample_tj_rep_cor_zero`. Adding `0 < n ∨ k₀ = 0` repairs the identity.
* In the proof of `thm.TJ.rep` (`rooksn.tex`, line 6670), the parenthetical remark for
  `k ≥ n` writes "(both sides are `0`)", whereas `J_{n-k-1} = 𝒜` for `n - k - 1 < 0` and every
  `λ ⊢ n` satisfies `λ₁ ≥ 0 ≥ n - k`, so both sides equal `𝒜 = ⊤`. The theorem statement itself
  at lines 6596–6604 holds unconditionally for all `k ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2507_22386

open TauCeti TauCeti.YoungTableau
open scoped BigOperators MonoidAlgebra

section SubmoduleLemma

/-- Lemma `lem.IUJV`: if `I ⊔ J = ⊤`, `I ≤ U`, `J ≤ V`, and `U ⊓ V = ⊥` in a `k`-module `M`,
then `I = U` and `J = V`. -/
theorem eq_and_eq_of_sup_eq_top_of_le_of_inf_eq_bot {k M : Type*} [Ring k] [AddCommGroup M]
    [Module k M] {I J U V : Submodule k M} (hIJ : I ⊔ J = ⊤) (hIU : I ≤ U) (hJV : J ≤ V)
    (hUV : U ⊓ V = ⊥) : I = U ∧ J = V := by
  have hle : ∀ {A B C D : Submodule k M}, A ⊔ B = ⊤ → A ≤ C → B ≤ D → C ⊓ D = ⊥ → C ≤ A := by
    intro A B C D hAB hAC hBD hCD c hcC
    rcases Submodule.mem_sup.mp (hAB ▸ trivial : c ∈ A ⊔ B) with ⟨a, ha, b, hb, hab⟩
    have hbC : b ∈ C := (eq_sub_iff_add_eq'.mpr hab) ▸ C.sub_mem hcC (hAC ha)
    have hbbot : b = 0 := (Submodule.mem_bot k).mp (hCD ▸ Submodule.mem_inf.mpr ⟨hbC, hBD hb⟩)
    exact (show c = a by rw [← hab, hbbot, add_zero]) ▸ ha
  exact ⟨le_antisymm hIU (hle hIJ hIU hJV hUV),
    le_antisymm hJV (hle (by rw [sup_comm, hIJ]) hJV hIU (by rw [inf_comm, hUV]))⟩

end SubmoduleLemma

section SubproductIdeals

/-- The subproduct `∏_{μ ∈ U} End_k(S^μ)` inside `∏_{μ ⊢ n} End_k(S^μ)`. -/
noncomputable def spechtSubproduct (k : Type*) [CommRing k] (n : ℕ) (U : Set n.Partition) :
    Submodule k (∀ μ : n.Partition, Module.End k (TauCeti.spechtModule (R := k) μ)) :=
  ⨅ (μ : n.Partition) (_ : μ ∉ U), LinearMap.ker (LinearMap.proj μ)

/-- Unapplied definitional equality for `spechtSubproduct`. -/
theorem spechtSubproduct_def (k : Type*) [CommRing k] (n : ℕ) (U : Set n.Partition) :
    spechtSubproduct k n U =
      ⨅ (μ : n.Partition) (_ : μ ∉ U), LinearMap.ker (LinearMap.proj μ) := (rfl)

/-- Membership in `spechtSubproduct k n U` means vanishing at every partition outside `U`. -/
@[simp]
theorem mem_spechtSubproduct {k : Type*} [CommRing k] {n : ℕ} {U : Set n.Partition}
    {f : ∀ μ : n.Partition, Module.End k (TauCeti.spechtModule (R := k) μ)} :
    f ∈ spechtSubproduct k n U ↔ ∀ μ ∉ U, f μ = 0 := by
  simp [spechtSubproduct_def]

/-- The Artin–Wedderburn subproduct preimage ideal `𝒜_U` in `k[S_n]`. -/
noncomputable def idealAU (k : Type*) [CommRing k] (n : ℕ) (U : Set n.Partition) :
    Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  Submodule.comap (artinWedderburnHom k n).toLinearMap (spechtSubproduct k n U)

/-- Unapplied definitional equality for `idealAU`. -/
theorem idealAU_def (k : Type*) [CommRing k] (n : ℕ) (U : Set n.Partition) :
    idealAU k n U =
      Submodule.comap (artinWedderburnHom k n).toLinearMap (spechtSubproduct k n U) := (rfl)

/-- Membership in `idealAU k n U` means annihilating every Specht module `S^μ` with `μ ∉ U`. -/
@[simp]
theorem mem_idealAU {k : Type*} [CommRing k] {n : ℕ} {U : Set n.Partition}
    {a : MonoidAlgebra k (Equiv.Perm (Fin n))} :
    a ∈ idealAU k n U ↔
      ∀ μ ∉ U, Representation.asAlgebraHom (TauCeti.spechtModule (R := k) μ).ρ a = 0 := by
  simp [idealAU_def]

/-- `idealAU k n U` is the infimum of the annihilators of `spechtModule μ` for `μ ∉ U`. -/
theorem idealAU_eq_infi_repAnn (k : Type*) [CommRing k] (n : ℕ) (U : Set n.Partition) :
    idealAU k n U =
      ⨅ (μ : n.Partition) (_ : μ ∉ U), repAnn (TauCeti.spechtModule (R := k) μ).ρ := by
  ext a
  simp only [mem_idealAU, Submodule.mem_iInf, mem_repAnn, LinearMap.ext_iff, LinearMap.zero_apply]

/-- `idealAU k n U` is closed under left multiplication. -/
theorem mul_mem_idealAU_left {k : Type*} [CommRing k] {n : ℕ} {U : Set n.Partition}
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) {x : MonoidAlgebra k (Equiv.Perm (Fin n))}
    (hx : x ∈ idealAU k n U) : a * x ∈ idealAU k n U := by
  rw [mem_idealAU] at hx ⊢
  intro μ hμ
  rw [map_mul, hx μ hμ, mul_zero]

/-- `idealAU k n U` is closed under right multiplication. -/
theorem mul_mem_idealAU_right {k : Type*} [CommRing k] {n : ℕ} {U : Set n.Partition}
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} (b : MonoidAlgebra k (Equiv.Perm (Fin n)))
    (hx : x ∈ idealAU k n U) : x * b ∈ idealAU k n U := by
  rw [mem_idealAU] at hx ⊢
  intro μ hμ
  rw [map_mul, hx μ hμ, zero_mul]

/-- View `idealAU k n U` as a `TwoSidedIdeal` of `k[S_n]`. -/
noncomputable def idealAUTwoSided (k : Type*) [CommRing k] (n : ℕ) (U : Set n.Partition) :
    TwoSidedIdeal (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  TwoSidedIdeal.mk' (idealAU k n U) (idealAU k n U).zero_mem
    (fun ha hb ↦ (idealAU k n U).add_mem ha hb) (fun ha ↦ (idealAU k n U).neg_mem ha)
    (fun {a _} hb ↦ mul_mem_idealAU_left a hb) (fun {_ b} ha ↦ mul_mem_idealAU_right b ha)

/-- Membership in `idealAUTwoSided k n U` agrees with membership in `idealAU k n U`. -/
@[simp]
theorem mem_idealAUTwoSided {k : Type*} [CommRing k] {n : ℕ} {U : Set n.Partition}
    {x : MonoidAlgebra k (Equiv.Perm (Fin n))} :
    x ∈ idealAUTwoSided k n U ↔ x ∈ idealAU k n U := by
  simp [idealAUTwoSided]

/-- Intersection of subproduct preimage ideals corresponds to intersection of partition sets. -/
theorem idealAU_inf_idealAU (k : Type*) [CommRing k] (n : ℕ) (X Y : Set n.Partition) :
    idealAU k n X ⊓ idealAU k n Y = idealAU k n (X ∩ Y) := by
  ext a
  simp only [Submodule.mem_inf, mem_idealAU, Set.mem_inter_iff, not_and_or]
  exact ⟨fun ⟨hX, hY⟩ μ hμ ↦ hμ.elim (hX μ) (hY μ),
    fun h ↦ ⟨fun μ hμ ↦ h μ (Or.inl hμ), fun μ hμ ↦ h μ (Or.inr hμ)⟩⟩

/-- When `n!` is a unit in `k`, `𝒜_∅ = ⊥`. -/
theorem idealAU_empty (k : Type*) [CommRing k] {n : ℕ} (hn : IsUnit ((n.factorial : ℕ) : k)) :
    idealAU k n ∅ = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  apply (artinWedderburnHom_bijective k n hn).1
  rw [map_zero]
  funext μ
  rw [artinWedderburnHom_apply]
  exact (mem_idealAU.mp ha) μ (Set.notMem_empty μ)

/-- `𝒜_{Set.univ} = ⊤`. -/
theorem idealAU_univ (k : Type*) [CommRing k] (n : ℕ) : idealAU k n Set.univ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_idealAU.mpr fun μ hμ ↦ absurd (Set.mem_univ μ) hμ

/-- When `n!` is a unit in `k`, `𝒜_U` is `k`-linearly isomorphic to the subproduct
`∏_{μ ∈ U} End_k(S^μ)`. -/
noncomputable def idealAUEquivSubproduct (k : Type*) [CommRing k] (n : ℕ)
    (hn : IsUnit ((n.factorial : ℕ) : k)) (U : Set n.Partition) :
    idealAU k n U ≃ₗ[k] ∀ μ : U, Module.End k (TauCeti.spechtModule (R := k) μ.1) := by
  let f : idealAU k n U →ₗ[k] ∀ μ : U, Module.End k (TauCeti.spechtModule (R := k) μ.1) :=
    { toFun := fun x μ ↦ artinWedderburnHom k n x.1 μ.1
      map_add' := fun x y ↦ funext fun μ ↦ by simp
      map_smul' := fun r x ↦ funext fun μ ↦ by simp }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · classical
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    apply Subtype.ext
    apply (artinWedderburnHom_bijective k n hn).1
    rw [ZeroMemClass.coe_zero, map_zero]
    funext μ
    by_cases hμ : μ ∈ U
    · exact congrFun hx ⟨μ, hμ⟩
    · rw [artinWedderburnHom_apply]
      exact (mem_idealAU.mp x.2) μ hμ
  · classical
    intro g
    let g' : ∀ μ : n.Partition, Module.End k (TauCeti.spechtModule (R := k) μ) :=
      fun μ ↦ if hμ : μ ∈ U then g ⟨μ, hμ⟩ else 0
    let a := (artinWedderburnEquiv k n hn).symm g'
    have haw : artinWedderburnHom k n a = g' := by
      rw [← coe_artinWedderburnEquiv_toAlgHom k n hn]
      exact (artinWedderburnEquiv k n hn).apply_symm_apply g'
    have ha : a ∈ idealAU k n U := mem_idealAU.mpr fun μ hμ ↦ by
      have hμ' := congrFun haw μ
      simpa [artinWedderburnHom_apply, g', hμ] using hμ'
    refine ⟨⟨a, ha⟩, funext fun μ ↦ ?_⟩
    change artinWedderburnHom k n a μ.1 = g μ
    rw [haw]
    simp [g', μ.2]

/-- Evaluating `idealAUEquivSubproduct` at `μ` gives the action on `spechtModule (R := k) μ.1`. -/
@[simp]
theorem idealAUEquivSubproduct_apply (k : Type*) [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (U : Set n.Partition) (x : idealAU k n U) (μ : U) :
    idealAUEquivSubproduct k n hn U x μ =
      Representation.asAlgebraHom (TauCeti.spechtModule (R := k) μ.1).ρ x.1 := by
  change artinWedderburnHom k n x.1 μ.1 = _
  rw [artinWedderburnHom_apply]

end SubproductIdeals

section SpechtIdealDecompositions

private lemma mem_idealAU_of_forall_polytabloid {k : Type*} [CommRing k] {n : ℕ}
    {U : Set n.Partition} {a : MonoidAlgebra k (Equiv.Perm (Fin n))}
    (h : ∀ μ ∉ U, ∀ t : YoungTableau (YoungDiagram.ofPartition μ),
      (TauCeti.permutationModule (R := k)
          (TauCeti.shapePartition (YoungDiagram.ofPartition μ))).ρ.asAlgebraHom
        (MonoidAlgebra.domCongr k k
          (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom a)
        (polytabloid (R := k) t) = 0) :
    a ∈ idealAU k n U := by
  rw [mem_idealAU]
  intro μ hμ
  refine LinearMap.ext fun v ↦ ?_
  let S := TauCeti.spechtSubrepresentation (R := k) (YoungDiagram.ofPartition μ)
  let e := (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom
  change (Representation.asAlgebraHom (TauCeti.spechtModule (R := k) μ).ρ a v : S.toSubmodule) = 0
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, FDRep.of_ρ', ← Representation.asAlgebraHom_domCongr,
    Subrepresentation.coe_toRepresentation_asAlgebraHom_apply]
  have hkill : S.toSubmodule ≤
      LinearMap.ker ((TauCeti.permutationModule (R := k)
        (TauCeti.shapePartition (YoungDiagram.ofPartition μ))).ρ.asAlgebraHom
        (MonoidAlgebra.domCongr k k e a)) := by
    rw [TauCeti.spechtSubrepresentation_toSubmodule, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact h μ hμ t
  exact hkill (v : S.toSubmodule).2

private lemma swap_smul_setDecomp_eq_self {n m : ℕ} (A : SetDecomp n m) {u v : Fin n}
    (huv : A.blockOf u = A.blockOf v) : (Equiv.swap u v)⁻¹ • A = A := by
  rw [Equiv.Perm.inv_def, Equiv.symm_swap]
  have hmem : ∀ j (y : Fin n), y ∈ A.blocks j ↔ Equiv.swap u v y ∈ A.blocks j := fun j y ↦ by
    simp only [← A.blockOf_eq_iff]
    by_cases hyu : y = u
    · subst hyu; simp [huv]
    · by_cases hyv : y = v
      · subst hyv; simp [huv]
      · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
  ext j x
  rw [SetDecomp.blocks_smul, Finset.mem_image]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hmem j y).mp hy,
    fun hx ↦ ⟨Equiv.swap u v x, (hmem j (Equiv.swap u v x)).mpr (by simpa using hx), by simp⟩⟩

private lemma domCongr_rowNabla_mul_columnAntisymmetrizer_eq_zero {k : Type*} [CommRing k]
    {n m k₀ : ℕ} (hm : m ≤ k₀) (A B : SetDecomp n m) {D : YoungDiagram} (hcard : n = D.card)
    (hD : k₀ < D.colLen 0) (t : YoungTableau D) :
    MonoidAlgebra.domCongr k k (finCongr hcard).permCongrHom (rowNabla k B A) *
      columnAntisymmetrizer (R := k) t = 0 := by
  classical
  let e : Fin n ≃ Fin D.card := finCongr hcard
  have hlt : Fintype.card (Fin m) < D.colLen 0 := by simpa using lt_of_le_of_lt hm hD
  obtain ⟨x, y, hx0, hy0, hxy, heq⟩ :=
    exists_ne_and_apply_eq_of_lt_colLen t (j := 0) hlt fun z ↦ A.blockOf (e.symm z)
  let τ : Equiv.Perm (Fin D.card) := Equiv.swap x y
  have hτ : τ ∈ colSubgroup t := swap_mem_colSubgroup (hx0.trans hy0.symm)
  have hτ_ne : τ ≠ 1 := fun h ↦ hxy (by simpa [τ] using (Equiv.Perm.ext_iff.mp h x).symm)
  let τ₀ : Equiv.Perm (Fin n) := e.symm.permCongrHom τ
  have hτ₀_eq : τ₀ = Equiv.swap (e.symm x) (e.symm y) := by
    ext z
    dsimp only [τ₀, τ]
    rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_symm]
    by_cases h1 : z = e.symm x
    · subst h1; simp
    · by_cases h2 : z = e.symm y
      · subst h2; simp
      · have hx' : e z ≠ x := fun h ↦ h1 (e.eq_symm_apply.mpr h)
        have hy' : e z ≠ y := fun h ↦ h2 (e.eq_symm_apply.mpr h)
        simp [Equiv.swap_apply_of_ne_of_ne hx' hy', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hmul : MonoidAlgebra.domCongr k k e.permCongrHom (rowNabla k B A) *
      MonoidAlgebra.single τ (1 : k) =
      MonoidAlgebra.domCongr k k e.permCongrHom (rowNabla k B A) := by
    have hpre : rowNabla k B A * MonoidAlgebra.single τ₀ (1 : k) = rowNabla k B A := by
      rw [rowNabla_mul_single, hτ₀_eq, swap_smul_setDecomp_eq_self A heq]
    have hdom := congrArg (MonoidAlgebra.domCongr k k e.permCongrHom) hpre
    rw [map_mul, MonoidAlgebra.domCongr_single] at hdom
    have heτ : e.permCongrHom τ₀ = τ := by
      ext z; simp [τ₀, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
    rwa [heτ] at hdom
  let a := MonoidAlgebra.domCongr k k e.permCongrHom (rowNabla k B A)
  change a * columnAntisymmetrizer (R := k) t = 0
  rw [columnAntisymmetrizer_def, Finset.mul_sum]
  refine Finset.sum_involution (fun q _ ↦ ⟨τ, hτ⟩ * q) (fun q _ ↦ ?_) (fun q _ _ hq ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun q _ ↦ Subtype.ext <| by simp [τ])
  · rw [mul_smul_comm, mul_smul_comm]
    have hprod : a * MonoidAlgebra.of k _ (↑(⟨τ, hτ⟩ * q) : Equiv.Perm (Fin D.card)) =
        a * MonoidAlgebra.of k _ (q : Equiv.Perm (Fin D.card)) := by
      simp only [Subgroup.coe_mul, MonoidAlgebra.of_apply]
      rw [← mul_one (1 : k), ← MonoidAlgebra.single_mul_single, ← mul_assoc, hmul, mul_one]
    rw [hprod]
    have hsign : (((Equiv.Perm.sign (↑(⟨τ, hτ⟩ * q) : Equiv.Perm (Fin D.card)) : ℤ) : k)) =
        -(((Equiv.Perm.sign (q : Equiv.Perm (Fin D.card)) : ℤ) : k)) := by
      simp [τ, Equiv.Perm.sign_swap hxy]
    rw [hsign, neg_smul, add_neg_cancel]
  · have h1 : (⟨τ, hτ⟩ : colSubgroup t) = 1 := by simpa using congrArg (· * q⁻¹) hq
    exact hτ_ne (congrArg Subtype.val h1)

/-- Claim 1 of `thm.IJ.rep`: `I_{k₀} ⊆ 𝒜_{ℓ(λ) ≤ k₀}` over every commutative ring `k`. -/
theorem idealI_le_idealAU (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealI k n k₀ ≤
      idealAU k n { μ : n.Partition | (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ } := by
  rw [idealI_eq_span_setDecomp_le, Submodule.span_le]
  rintro _ ⟨m, hm, A, B, rfl⟩
  refine mem_idealAU_of_forall_polytabloid fun μ hμ t ↦ ?_
  have hcol : k₀ < (YoungDiagram.ofPartition μ).colLen 0 := by simpa using hμ
  rw [polytabloid_def, ← mul_apply_eq_comp, ← map_mul,
    domCongr_rowNabla_mul_columnAntisymmetrizer_eq_zero hm A B
      (YoungDiagram.card_ofPartition μ).symm hcol t,
    map_zero, LinearMap.zero_apply]

private lemma domCongr_antisymmetrizerOn {k : Type*} [CommRing k] {α β : Type*}
    [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] (e : α ≃ β) (U : Finset α) :
    MonoidAlgebra.domCongr k k e.permCongrHom (TauCeti.antisymmetrizerOn k U) =
      TauCeti.antisymmetrizerOn k (U.image e) := by
  ext w
  rw [MonoidAlgebra.coeff_domCongr, TauCeti.antisymmetrizerOn_coeff,
    TauCeti.antisymmetrizerOn_coeff]
  have hcond : (∀ i ∉ U, (e.permCongrHom.symm w) i = i) ↔ ∀ j ∉ U.image e, w j = j := by
    rw [Equiv.permCongrHom_symm]
    constructor
    · intro h j hj
      have hjU : e.symm j ∉ U := fun hm ↦ hj (Finset.mem_image.mpr ⟨e.symm j, hm, by simp⟩)
      have h1 := congrArg e (h (e.symm j) hjU)
      simpa [Equiv.permCongrHom_coe, Equiv.permCongr_apply] using h1
    · intro h i hi
      have hiU : e i ∉ U.image e := fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨a, ha, hae⟩
        exact hi (e.injective hae ▸ ha)
      have h1 := congrArg e.symm (h (e i) hiU)
      simpa [Equiv.permCongrHom_coe, Equiv.permCongr_apply] using h1
  have hsign : Equiv.Perm.sign (e.permCongrHom.symm w) = Equiv.Perm.sign w := by
    simp [Equiv.permCongrHom_symm]
  simp only [hcond, hsign]

private lemma asAlgebraHom_antisymmetrizerOn_polytabloid_commRing_eq_zero {k : Type*} [CommRing k]
    {D : YoungDiagram} (t : YoungTableau D) {k₀ : ℕ} (hD : D.colLen 0 ≤ k₀)
    {U : Finset (Fin D.card)} (hU : k₀ < U.card) :
    (TauCeti.permutationModule (R := k) (TauCeti.shapePartition D)).ρ.asAlgebraHom
      (TauCeti.antisymmetrizerOn k U) (polytabloid (R := k) t) = 0 := by
  classical
  rw [polytabloid_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [map_smul, asAlgebraHom_antisymmetrizerOn_apply]
  let t' : YoungTableau D := relabel (q : Equiv.Perm (Fin D.card)) t
  have hmaps : ∀ u ∈ U, rowIndex t' u ∈ Finset.range (D.colLen 0) := fun u _ ↦
    Finset.mem_range.mpr (rowIndex_lt_colLen_zero t' u)
  have hcard : (Finset.range (D.colLen 0)).card < U.card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt hD hU
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂, hrow⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  let τ : Equiv.Perm (Fin D.card) := Equiv.swap u₁ u₂
  have hτ_tab : τ • ((q : Equiv.Perm (Fin D.card)) • tabloid t) =
      (q : Equiv.Perm (Fin D.card)) • tabloid t := by
    rw [← tabloid_relabel]
    exact smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hrow)
  have hτ_fix : ∀ z ∉ U, τ z = z := fun z hz ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hz (h ▸ hu₁)) (fun h ↦ hz (h ▸ hu₂))
  have hτ_ne : τ ≠ 1 := fun h ↦ hu₁₂ (by simpa [τ] using (Equiv.Perm.ext_iff.mp h u₁).symm)
  rw [Finset.sum_involution (fun σ _ ↦ σ * τ) (fun σ _ ↦ ?_) (fun σ _ _ hσ ↦ ?_)
    (fun σ hσ ↦ ?_) (fun σ _ ↦ by simp [mul_assoc, τ]), smul_zero]
  · simp only [Representation.ofMulAction_single, mul_smul, hτ_tab]
    have hsign : (((Equiv.Perm.sign (σ * τ) : ℤ) : k)) = -(((Equiv.Perm.sign σ : ℤ) : k)) := by
      simp [τ, Equiv.Perm.sign_swap hu₁₂]
    rw [hsign, neg_smul, add_neg_cancel]
  · have h1 : τ = 1 := by simpa using congrArg (σ⁻¹ * ·) hσ
    exact hτ_ne h1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro z hz
    rw [Equiv.Perm.mul_apply, hτ_fix z hz, hσ z hz]

/-- Claim 2 of `thm.IJ.rep`: `J_{k₀} ⊆ 𝒜_{ℓ(λ) > k₀}` over every commutative ring `k`. -/
theorem idealJ_le_idealAU (k : Type*) [CommRing k] (n k₀ : ℕ) :
    idealJ k n k₀ ≤
      idealAU k n { μ : n.Partition | k₀ < (YoungDiagram.ofPartition μ).colLen 0 } := by
  let A_gt := idealAU k n { μ : n.Partition | k₀ < (YoungDiagram.ofPartition μ).colLen 0 }
  have hS : Submodule.span k
      { x | ∃ U : Finset (Fin n), U.card = k₀ + 1 ∧ x = TauCeti.antisymmetrizerOn k U } ≤
      A_gt := by
    rw [Submodule.span_le]
    rintro _ ⟨U, hU, rfl⟩
    refine mem_idealAU_of_forall_polytabloid fun μ hμ t ↦ ?_
    have hD : (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ := by simpa using hμ
    let e := finCongr (YoungDiagram.card_ofPartition μ).symm
    rw [domCongr_antisymmetrizerOn e U]
    have hcard : k₀ < (U.image e).card := by
      rw [Finset.card_image_of_injective U e.injective, hU]
      exact Nat.lt_succ_self k₀
    exact asAlgebraHom_antisymmetrizerOn_polytabloid_commRing_eq_zero t hD hcard
  rw [idealJ_def]
  refine Submodule.mul_le.mpr fun x hx b _ ↦ ?_
  have hxA : x ∈ A_gt :=
    (Submodule.mul_le.mpr fun _ _ y hy ↦ mul_mem_idealAU_left _ (hS hy)) hx
  exact mul_mem_idealAU_right b hxA

private lemma idealI_and_idealJ_eq_idealAU (k : Type*) [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (k₀ : ℕ) :
    idealI k n k₀ =
        idealAU k n { μ : n.Partition | (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ } ∧
      idealJ k n k₀ =
        idealAU k n { μ : n.Partition | k₀ < (YoungDiagram.ofPartition μ).colLen 0 } := by
  have hIJ : idealI k n k₀ ⊔ idealJ k n k₀ = ⊤ := (row_main_splitting hn k₀).1.sup_eq_top
  have hUV :
      idealAU k n { μ : n.Partition | (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ } ⊓
        idealAU k n { μ : n.Partition | k₀ < (YoungDiagram.ofPartition μ).colLen 0 } = ⊥ := by
    rw [idealAU_inf_idealAU]
    have hinter : { μ : n.Partition | (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ } ∩
        { μ : n.Partition | k₀ < (YoungDiagram.ofPartition μ).colLen 0 } = ∅ := by
      ext μ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hinter, idealAU_empty k hn]
  exact eq_and_eq_of_sup_eq_top_of_le_of_inf_eq_bot hIJ (idealI_le_idealAU k n k₀)
    (idealJ_le_idealAU k n k₀) hUV

/-- Theorem `thm.IJ.rep` (part 1): when `n!` is invertible in `k`, `I_{k₀} = 𝒜_{ℓ(λ) ≤ k₀}`. -/
theorem idealI_eq_idealAU (k : Type*) [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (k₀ : ℕ) :
    idealI k n k₀ =
      idealAU k n { μ : n.Partition | (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ } :=
  (idealI_and_idealJ_eq_idealAU k hn k₀).1

/-- Theorem `thm.IJ.rep` (part 2): when `n!` is invertible in `k`, `J_{k₀} = 𝒜_{ℓ(λ) > k₀}`. -/
theorem idealJ_eq_idealAU (k : Type*) [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (k₀ : ℕ) :
    idealJ k n k₀ =
      idealAU k n { μ : n.Partition | k₀ < (YoungDiagram.ofPartition μ).colLen 0 } :=
  (idealI_and_idealJ_eq_idealAU k hn k₀).2

/-- Corollary `cor.num-avoid` (first sum): `|Av_n(k₀ + 1)| = ∑_{μ ⊢ n, ℓ(μ) ≤ k₀} (f^μ)^2`. -/
theorem card_avInc_eq_sum_sq_colLen_le (n k₀ : ℕ) :
    (avInc n (k₀ + 1)).card =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀),
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  classical
  let U : Set n.Partition := { μ : n.Partition | (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀ }
  have hnQ : IsUnit ((n.factorial : ℕ) : ℚ) :=
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero).isUnit
  have hdimI : Module.finrank ℚ (idealI ℚ n k₀) = (avInc n (k₀ + 1)).card := finrank_idealI ℚ n k₀
  have heq := LinearEquiv.finrank_eq
    ((LinearEquiv.ofEq _ _ (idealI_eq_idealAU ℚ hnQ k₀)).trans
      (idealAUEquivSubproduct ℚ n hnQ U))
  rw [hdimI, Module.finrank_pi_fintype] at heq
  rw [heq]
  have hterm : ∀ μ : U, Module.finrank ℚ (Module.End ℚ (TauCeti.spechtModule (R := ℚ) μ.1)) =
      TauCeti.standardCount (YoungDiagram.ofPartition μ.1) ^ 2 :=
    fun μ ↦ finrank_end_spechtModule_commRing ℚ hnQ μ.1
  simp_rw [hterm]
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun μ : n.Partition ↦
      (YoungDiagram.ofPartition μ).colLen 0 ≤ k₀)]
  refine Fintype.sum_equiv
    { toFun := fun μ ↦ ⟨μ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.2⟩⟩
      invFun := fun μ ↦ ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- Corollary `cor.num-avoid` (second sum): `|Av_n(k₀ + 1)| = ∑_{μ ⊢ n, μ₁ ≤ k₀} (f^μ)^2`. -/
theorem card_avInc_eq_sum_sq_rowLen_le (n k₀ : ℕ) :
    (avInc n (k₀ + 1)).card =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦
          (YoungDiagram.ofPartition μ).rowLen 0 ≤ k₀),
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
  classical
  rw [card_avInc_eq_sum_sq_colLen_le n k₀]
  refine Finset.sum_nbij' (fun μ ↦ μ.conjugate) (fun μ ↦ μ.conjugate) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    rwa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
  · intro μ hμ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    rwa [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
  · intro μ _; exact Nat.Partition.conjugate_conjugate μ
  · intro μ _; exact Nat.Partition.conjugate_conjugate μ
  · intro μ _
    rw [YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose]

end SpechtIdealDecompositions

section SignTwistAndDualIdeals

private lemma mem_repAnn_spechtModule_conjugate_iff {k : Type*} [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (μ : n.Partition)
    (a : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    a ∈ repAnn (TauCeti.spechtModule (R := k) μ.conjugate).ρ ↔
      TauCeti.signTwist k (Fin n) a ∈ repAnn (TauCeti.spechtModule (R := k) μ).ρ := by
  have heq : repAnn (TauCeti.spechtModule (R := k) μ.conjugate).ρ =
      Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (repAnn (TauCeti.spechtModule (R := k) μ).ρ) := by
    rw [← repAnn_charTwist_signLinearCharacter,
      ← repAnn_eq_of_equiv (spechtModuleCharTwistEquivCommRing k hn μ)]
  rw [heq, Submodule.mem_map]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ by
      have hba' := congrArg (TauCeti.signTwist k (Fin n)) hba
      simp only [AlgEquiv.toLinearMap_apply, TauCeti.signTwist_signTwist] at hba'
      exact hba' ▸ hb,
    fun h ↦ ⟨TauCeti.signTwist k (Fin n) a, h, TauCeti.signTwist_signTwist a⟩⟩

/-- Proposition `prop.AW.dual-A`: when `n!` is invertible in `k`,
`T_sign(𝒜_X) = 𝒜_{X^t}` for every `X ⊆ {μ ⊢ n}`. -/
theorem map_signTwist_idealAU (k : Type*) [CommRing k] {n : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (X : Set n.Partition) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealAU k n X) =
      idealAU k n (Nat.Partition.conjugate '' X) := by
  have hmem : ∀ (Y : Set n.Partition) (b : MonoidAlgebra k (Equiv.Perm (Fin n))),
      b ∈ idealAU k n Y →
      TauCeti.signTwist k (Fin n) b ∈ idealAU k n (Nat.Partition.conjugate '' Y) := by
    intro Y b hb
    refine mem_idealAU.mpr fun μ hμ ↦ LinearMap.ext (mem_repAnn.mp
      ((mem_repAnn_spechtModule_conjugate_iff hn μ b).mp (mem_repAnn.mpr
        (LinearMap.congr_fun (mem_idealAU.mp hb μ.conjugate
          fun hc ↦ hμ ⟨μ.conjugate, hc, Nat.Partition.conjugate_conjugate μ⟩)))))
  have himg : Nat.Partition.conjugate '' (Nat.Partition.conjugate '' X) = X := by
    ext μ; simp only [Set.mem_image]
    refine ⟨fun ⟨_, ⟨ρ, hρ, h1⟩, h2⟩ ↦ ?_,
      fun hμ ↦ ⟨μ.conjugate, ⟨μ, hμ, rfl⟩, Nat.Partition.conjugate_conjugate μ⟩⟩
    rw [← h2, ← h1, Nat.Partition.conjugate_conjugate]; exact hρ
  ext a; rw [Submodule.mem_map]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hmem X b hb,
    fun ha ↦ ⟨TauCeti.signTwist k (Fin n) a,
      himg ▸ hmem (Nat.Partition.conjugate '' X) a ha, TauCeti.signTwist_signTwist a⟩⟩

/-- Theorem `thm.TJ.rep` (`ℕ`-threshold form): when `n!` is invertible in `k`,
`T_sign(J_{n - k₀ - 1}) = 𝒜_{μ ⊢ n | n - k₀ ≤ μ₁}` for all `k₀ : ℕ`. Note that for `n ≤ k₀`,
both sides equal `𝒜 = ⊤` (fixing the parenthetical remark in `rooksn.tex` line 6670). -/
theorem map_signTwist_idealJ_int_eq_idealAU (k : Type*) [CommRing k] {n k₀ : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (idealJInt k n ((n : ℤ) - k₀ - 1)) =
      idealAU k n { μ : n.Partition | n - k₀ ≤ (YoungDiagram.ofPartition μ).rowLen 0 } := by
  by_cases hkn : k₀ < n
  · have hm : (n : ℤ) - k₀ - 1 = ((n - k₀ - 1 : ℕ) : ℤ) := by omega
    rw [hm, idealJ_int_ofNat, idealJ_eq_idealAU k hn (n - k₀ - 1), map_signTwist_idealAU k hn]
    congr 1
    ext μ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
      omega
    · intro hμ
      refine ⟨μ.conjugate, ?_, Nat.Partition.conjugate_conjugate μ⟩
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
      omega
  · have hm : (n : ℤ) - k₀ - 1 < 0 := by omega
    rw [idealJ_int_of_neg k n hm]
    have htop : Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ ⟨TauCeti.signTwist k (Fin n) x, trivial,
        TauCeti.signTwist_signTwist x⟩
    have huniv : { μ : n.Partition | n - k₀ ≤ (YoungDiagram.ofPartition μ).rowLen 0 } =
        Set.univ := by
      ext μ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    rw [htop, huniv, idealAU_univ]

/-- Theorem `thm.TJ.rep` (`ℤ`-threshold form): `T_sign(J_{n - k₀ - 1}) = 𝒜_{μ ⊢ n | n - k₀ ≤ μ₁}`
with integer comparison `(n : ℤ) - k₀ ≤ μ₁`. -/
theorem map_signTwist_idealJ_int_eq_idealAU_int (k : Type*) [CommRing k] {n k₀ : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) :
    Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (idealJInt k n ((n : ℤ) - k₀ - 1)) =
      idealAU k n { μ : n.Partition |
        (n : ℤ) - k₀ ≤ ((YoungDiagram.ofPartition μ).rowLen 0 : ℤ) } := by
  have heq : { μ : n.Partition | (n : ℤ) - k₀ ≤ ((YoungDiagram.ofPartition μ).rowLen 0 : ℤ) } =
      { μ : n.Partition | n - k₀ ≤ (YoungDiagram.ofPartition μ).rowLen 0 } := by
    ext μ; simp only [Set.mem_ofPred_eq]; omega
  rw [heq]
  exact map_signTwist_idealJ_int_eq_idealAU k hn

/-- Display corollary `eq.thm.TJ.rep.cor`: under `n!` invertible and `0 < n ∨ k₀ = 0`, the span
of all tuple rook sums `∇_{b, a}` (`a, b : Fin k₀ → Fin n`) equals
`𝒜_{μ ⊢ n | n - k₀ ≤ μ₁}`. -/
theorem span_tupleNabla_eq_idealAU (k : Type*) [CommRing k] {n k₀ : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (hnk : 0 < n ∨ k₀ = 0) :
    Submodule.span k { x | ∃ a b : Fin k₀ → Fin n, x = tupleNabla k b a } =
      idealAU k n { μ : n.Partition | n - k₀ ≤ (YoungDiagram.ofPartition μ).rowLen 0 } := by
  rw [← signTwist_idealJ_int_eq_span_tupleNabla k hnk, map_signTwist_idealJ_int_eq_idealAU k hn]

/-- Display corollary `eq.thm.TJ.rep.cor` (`ℤ`-threshold form). -/
theorem span_tupleNabla_eq_idealAU_int (k : Type*) [CommRing k] {n k₀ : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (hnk : 0 < n ∨ k₀ = 0) :
    Submodule.span k { x | ∃ a b : Fin k₀ → Fin n, x = tupleNabla k b a } =
      idealAU k n { μ : n.Partition |
        (n : ℤ) - k₀ ≤ ((YoungDiagram.ofPartition μ).rowLen 0 : ℤ) } := by
  rw [← signTwist_idealJ_int_eq_span_tupleNabla k hnk,
    map_signTwist_idealJ_int_eq_idealAU_int k hn]

/-- Counterexample at `n = 0, k₀ = 1, k = ℚ` showing that `0 < n ∨ k₀ = 0` is necessary in
display corollary `eq.thm.TJ.rep.cor`: `0!` is a unit in `ℚ`, yet the tuple rook-sum span is `⊥`
while `𝒜_{μ ⊢ 0 | 0 - 1 ≤ μ₁} = ⊤`. -/
theorem counterexample_tj_rep_cor_zero :
    IsUnit ((Nat.factorial 0 : ℕ) : ℚ) ∧
      Submodule.span ℚ { x : MonoidAlgebra ℚ (Equiv.Perm (Fin 0)) |
          ∃ a b : Fin 1 → Fin 0, x = tupleNabla ℚ b a } ≠
        idealAU ℚ 0 { μ : Nat.Partition 0 |
          0 - 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 } := by
  refine ⟨by norm_num, fun heq ↦ ?_⟩
  have hbot : Submodule.span ℚ { x : MonoidAlgebra ℚ (Equiv.Perm (Fin 0)) |
      ∃ a b : Fin 1 → Fin 0, x = tupleNabla ℚ b a } = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨a, _, _⟩ ↦ Fin.elim0 (a 0)
  have huniv : { μ : Nat.Partition 0 | 0 - 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 } =
      Set.univ := by
    ext μ; simp
  rw [hbot, huniv, idealAU_univ] at heq
  have h1 : (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 0))) ∈
      (⊥ : Submodule ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 0)))) := heq ▸ trivial
  rw [Submodule.mem_bot] at h1
  have hc := congrArg (fun z : MonoidAlgebra ℚ (Equiv.Perm (Fin 0)) ↦ z.coeff 1) h1
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hc

/-- The symmetrizer `∇_{[l]} = ∑_{w ∈ S_n, ∀ i ≥ l, w i = i} w = T_sign(∇_{[l]}^-)` on the
first `l` elements of `Fin n`. -/
noncomputable def symmetrizerFirst (k : Type*) [CommRing k] (n l : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  TauCeti.signTwist k (Fin n)
    (TauCeti.antisymmetrizerOn k (Finset.univ.filter fun i : Fin n ↦ i.1 < l))

/-- Unapplied definitional equality for `symmetrizerFirst`. -/
theorem symmetrizerFirst_def (k : Type*) [CommRing k] (n l : ℕ) :
    symmetrizerFirst k n l = TauCeti.signTwist k (Fin n)
      (TauCeti.antisymmetrizerOn k (Finset.univ.filter fun i : Fin n ↦ i.1 < l)) := (rfl)

/-- The coefficient of `w` in `symmetrizerFirst k n l` is `1` if `w` fixes every `i ≥ l`, and
`0` otherwise. -/
@[simp]
theorem coeff_symmetrizerFirst (k : Type*) [CommRing k] (n l : ℕ)
    (w : Equiv.Perm (Fin n)) :
    (symmetrizerFirst k n l).coeff w = if ∀ i : Fin n, l ≤ i.1 → w i = i then 1 else 0 := by
  rw [symmetrizerFirst_def, TauCeti.coeff_signTwist, TauCeti.antisymmetrizerOn_coeff]
  have hcond : (∀ i ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < l), w i = i) ↔
      ∀ i : Fin n, l ≤ i.1 → w i = i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  simp only [hcond]
  split_ifs
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · simp

/-- `T_sign` preserves the bilinear dot product `dotForm k n`. -/
theorem dotForm_signTwist {k : Type*} [CommRing k] {n : ℕ}
    (x y : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    dotForm k n (TauCeti.signTwist k (Fin n) x) (TauCeti.signTwist k (Fin n) y) =
      dotForm k n x y := by
  rw [dotForm_apply, dotForm_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [TauCeti.coeff_signTwist, TauCeti.coeff_signTwist]
  calc (((Equiv.Perm.sign w : ℤ) : k) * x.coeff w) *
        (((Equiv.Perm.sign w : ℤ) : k) * y.coeff w)
      = ((((Equiv.Perm.sign w * Equiv.Perm.sign w : ℤˣ) : ℤ) : k)) *
          (x.coeff w * y.coeff w) := by
        push_cast; ring
    _ = x.coeff w * y.coeff w := by rw [Int.units_mul_self]; simp

/-- Orthogonal complement commutes with `T_sign`: `(T_sign(B))^⊥ = T_sign(B^⊥)`. -/
theorem ortho_map_signTwist {k : Type*} [CommRing k] {n : ℕ}
    (B : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) :
    ortho k (Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap B :
        Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) =
      Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
        (ortho k (B : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))) := by
  ext x
  simp only [mem_ortho, SetLike.mem_coe, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro hx
    refine ⟨TauCeti.signTwist k (Fin n) x, fun b hb ↦ ?_, TauCeti.signTwist_signTwist x⟩
    calc dotForm k n (TauCeti.signTwist k (Fin n) x) b
        = dotForm k n (TauCeti.signTwist k (Fin n) (TauCeti.signTwist k (Fin n) x))
            (TauCeti.signTwist k (Fin n) b) := (dotForm_signTwist _ _).symm
      _ = dotForm k n x (TauCeti.signTwist k (Fin n) b) := by rw [TauCeti.signTwist_signTwist]
      _ = 0 := hx b hb
  · rintro ⟨y, hy, rfl⟩ b hb
    simp only [AlgEquiv.toLinearMap_apply]
    rw [dotForm_signTwist]
    exact hy b hb

/-- Even–Zohar identity (display equation of Lemma 3 in Even–Zohar, `rooksn.tex` Section 2.9.4):
whenever `n!` is invertible in `k` and `1 ≤ l ≤ n`,
`𝒜_{μ ⊢ n | μ₁ < l} = (k[S_n] · ∇_{[l]} · k[S_n])^⊥`. -/
theorem idealAU_rowLen_lt_eq_ortho (k : Type*) [CommRing k] {n l : ℕ}
    (hn : IsUnit ((n.factorial : ℕ) : k)) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    idealAU k n { μ : n.Partition | (YoungDiagram.ofPartition μ).rowLen 0 < l } =
      ortho k (((⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) *
        Submodule.span k {symmetrizerFirst k n l} *
        (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) :
        Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))))) := by
  let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < l
  have hU : U.card = (l - 1) + 1 := by
    have heq : U = Finset.image (Fin.castLE hln) Finset.univ := by
      ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    have hcard : U.card = l := by
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hln), Finset.card_fin]
    omega
  have hJ := idealJ_eq_top_mul_span_singleton_mul_top k hU
  have hmap_mul : ∀ P Q : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n))),
      Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (P * Q) =
        Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap P *
          Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap Q := by
    intro P Q; refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro p hp q hq
      rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hp) (Submodule.mem_map_of_mem hq)
    · rw [Submodule.mul_le]; rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      simp only [AlgEquiv.toLinearMap_apply, ← map_mul]
      exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hp hq)
  have htop : Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap
      (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ ⟨TauCeti.signTwist k (Fin n) x, trivial,
      TauCeti.signTwist_signTwist x⟩
  have hmapJ : Submodule.map (TauCeti.signTwist k (Fin n)).toLinearMap (idealJ k n (l - 1)) =
      (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) *
        Submodule.span k {symmetrizerFirst k n l} *
        (⊤ : Submodule k (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
    rw [hJ, hmap_mul, hmap_mul, htop, Submodule.map_span, Set.image_singleton,
      AlgEquiv.toLinearMap_apply, ← symmetrizerFirst_def]
  rw [← hmapJ, ortho_map_signTwist, ← idealI_eq_ortho_idealJ, idealI_eq_idealAU k hn (l - 1),
    map_signTwist_idealAU k hn]
  congr 1; ext μ; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun hμ ↦ ⟨μ.conjugate, ?_, Nat.Partition.conjugate_conjugate μ⟩, ?_⟩
  · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]; omega
  · rintro ⟨ν, hν, hμ⟩
    rw [← hμ, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]; omega

end SignTwistAndDualIdeals

end Papers.arxiv_2507_22386
