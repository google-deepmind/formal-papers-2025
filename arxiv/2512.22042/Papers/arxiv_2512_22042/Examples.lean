module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2512_22042.EsakiaCompactifications

import Mathlib.Topology.Constructions

/-!
# Counterexamples and Separating Constructions for Esakia Order-Compactifications

Concrete separating spaces and compactification counterexamples from Section 4 of Rodrigo Nicolau
Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and locally
Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».DiscreteNat`, `Papers.«arxiv-2512.22042».AlexandroffTopNat`,
  `Papers.«arxiv-2512.22042».alexandroffTopNatEmb`,
  `Papers.«arxiv-2512.22042».alexandroffTopNatHeytingCompactification`,
  `Papers.«arxiv-2512.22042».alexandroffTopNatBasis`:
  the discretely ordered natural numbers, their Alexandroff compactification with top element
  $\infty$, and the resulting Heyting order-compactification.
- `Papers.«arxiv-2512.22042».isHeytingBasis_alexandroffTopNatBasis`,
  `Papers.«arxiv-2512.22042».not_isEsakiaBasis_alexandroffTopNatBasis`,
  `Papers.«arxiv-2512.22042».not_isEsakiaOrderCompactification_alexandroffTopNatEmb`,
  `Papers.«arxiv-2512.22042».nonzeroUpset_himp_bot_eq_zeroSingletonUpset`,
  `Papers.«arxiv-2512.22042».alexandroffTopNatBasis_inf_nonzeroUpset_le_bot_iff`,
  `Papers.«arxiv-2512.22042».alexandroffTopNatHeytingBasis_nonzeroUpset_himp_bot`,
  `Papers.«arxiv-2512.22042».not_isNOrderCompactification_alexandroffTopNatEmb`:
  proof that $\mathcal{R}_Y$ is a Heyting basis yet not an Esakia basis (witnessed explicitly on
  $U_0 = \mathbb{N} \setminus \{0\}$), and that $(Y, e)$ is not an N-order-compactification.
- `Papers.«arxiv-2512.22042».CompactNonEsakiaPriestley`,
  `Papers.«arxiv-2512.22042».not_esakiaSpace_compactNonEsakiaPriestley`,
  `Papers.«arxiv-2512.22042».not_isHOrderZeroDimensional_compactNonEsakiaPriestley`,
  `Papers.«arxiv-2512.22042».not_isEOrderZeroDimensional_compactNonEsakiaPriestley`:
  a compact Priestley (hence order-zero-dimensional) space on `OnePoint ℕ` that is not Esakia and
  therefore neither H- nor E-order-zero-dimensional.
- `Papers.«arxiv-2512.22042».CantorSpace`, `Papers.«arxiv-2512.22042».CantorDense`,
  `Papers.«arxiv-2512.22042».CantorSum`, `Papers.«arxiv-2512.22042».CantorDouble`,
  `Papers.«arxiv-2512.22042».cantorSumEmb`,
  `Papers.«arxiv-2512.22042».isHeytingOrderCompactification_cantorSumEmb`,
  `Papers.«arxiv-2512.22042».not_isContinuouslyOrdered_cantorSum`,
  `Papers.«arxiv-2512.22042».not_isEOrderZeroDimensional_cantorSum`:
  an H-order-zero-dimensional space $C \oplus D$ admitting the Heyting order-compactification
  $C \oplus C$ while failing to be continuously ordered or E-order-zero-dimensional.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 4:
- Example 4.7 (lines 689–719, Figure 2): `DiscreteNat`, `AlexandroffTopNat`,
  `alexandroffTopNatEmb`, `isHeytingOrderCompactification_alexandroffTopNatEmb`,
  `isHeytingBasis_alexandroffTopNatBasis`, `not_isEsakiaBasis_alexandroffTopNatBasis`,
  `not_isEsakiaOrderCompactification_alexandroffTopNatEmb`, `nonzeroUpset`,
  `nonzeroUpset_mem_alexandroffTopNatBasis`, `nonzeroUpset_himp_bot_eq_zeroSingletonUpset`,
  `zeroSingletonUpset_notMem_alexandroffTopNatBasis`,
  `alexandroffTopNatBasis_inf_nonzeroUpset_le_bot_iff`,
  `alexandroffTopNatHeytingBasis_nonzeroUpset_himp_bot`.
- Non-N-order-compactification remark (lines 935–940):
  `some_le_infty_notMem_closure_alexandroffTopNatEmb`,
  `not_isNOrderCompactification_alexandroffTopNatEmb`.
- Compact non-Esakia Priestley space witness (line 959): `CompactNonEsakiaPriestley`,
  `not_esakiaSpace_compactNonEsakiaPriestley`,
  `not_isHOrderZeroDimensional_compactNonEsakiaPriestley`,
  `not_isEOrderZeroDimensional_compactNonEsakiaPriestley`.
- Example 4.18 (lines 1017–1067, Figure 3): `CantorSpace`, `CantorDense`, `dense_cantorDense`,
  `not_isOpen_cantorDense`, `CantorSum`, `CantorDouble`, `cantorSumEmb`,
  `isHeytingOrderCompactification_cantorSumEmb`, `CantorSum.instIsHOrderZeroDimensional`,
  `not_isContinuouslyOrdered_cantorSum`, `not_isEOrderZeroDimensional_cantorSum`.
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology

/-! ### 1. Alexandroff Top Compactification of Discrete Naturals -/

/-- The natural numbers equipped with the discrete topology and the equality partial order
(`x ≤ y ↔ x = y`). -/
@[ext]
structure DiscreteNat where
  /-- Underlying natural number. -/
  val : ℕ
deriving DecidableEq

namespace DiscreteNat

/-- Zero as the default element of `DiscreteNat`. -/
instance instInhabited : Inhabited DiscreteNat := ⟨⟨0⟩⟩
/-- Discrete topology on `DiscreteNat`. -/
instance instTopologicalSpace : TopologicalSpace DiscreteNat := ⊥
/-- Witness that `DiscreteNat` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology DiscreteNat := ⟨rfl⟩

/-- Equality partial order on `DiscreteNat` (`x ≤ y ↔ x = y`). -/
instance instPartialOrder : PartialOrder DiscreteNat where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[grind =] theorem le_iff {x y : DiscreteNat} : x ≤ y ↔ x = y := Iff.rfl
@[simp, grind =] theorem mk_le_mk {m n : ℕ} : (⟨m⟩ : DiscreteNat) ≤ ⟨n⟩ ↔ m = n :=
  DiscreteNat.ext_iff

/-- Homeomorphism between `DiscreteNat` and discrete `ℕ`. -/
def homeoNat : DiscreteNat ≃ₜ ℕ :=
  ⟨⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩

/-- Every subset of `DiscreteNat` is upward closed for the equality order. -/
theorem isUpperSet (s : Set DiscreteNat) : IsUpperSet s :=
  fun _ _ hab ha ↦ (le_iff.mp hab) ▸ ha

/-- `DiscreteNat` is order-zero-dimensional since every subset is a clopen upper set. -/
instance instIsOrderZeroDimensional : IsOrderZeroDimensional DiscreteNat where
  toPriestleySpace := inferInstance
  isTopologicalBasis_clopenUpperSet_sdiff :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun _ W hxW _ ↦
      ⟨W, ⟨ClopenUpperSet.ofIsClopen W (isClopen_discrete W) (isUpperSet W), ⊥, by simp⟩,
        hxW, Subset.rfl⟩

/-- `DiscreteNat` is an Esakia space. -/
instance instEsakiaSpace : EsakiaSpace DiscreteNat := inferInstance

/-- Order isomorphism identifying `ClopenUpperSet DiscreteNat` with the powerset
`Set DiscreteNat`. -/
def clopenUpperSetOrderIsoSet : ClopenUpperSet DiscreteNat ≃o Set DiscreteNat where
  toFun U := U
  invFun s := ClopenUpperSet.ofIsClopen s (isClopen_discrete s) (isUpperSet s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end DiscreteNat

private lemma isClopen_singleton_onePoint_some (n : ℕ) :
    IsClopen ({OnePoint.some n} : Set (OnePoint ℕ)) := by
  refine ⟨isClosed_singleton, ?_⟩
  rw [← image_singleton]
  exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)

/-- The one-point compactification `OnePoint ℕ` equipped with the Alexandroff topology and the
flat top partial order `x ≤ y ↔ x = y ∨ y = infty`, placing the point at infinity strictly above
all pairwise-incomparable natural numbers. -/
@[ext]
structure AlexandroffTopNat where
  /-- Underlying element of `OnePoint ℕ`. -/
  raw : OnePoint ℕ

namespace AlexandroffTopNat

/-- The compactification point $\infty$ in `AlexandroffTopNat`. -/
@[expose] def infty : AlexandroffTopNat := ⟨OnePoint.infty⟩
/-- Embedding of a natural number `n` as an isolated minimal point of `AlexandroffTopNat`. -/
@[expose] def some (n : ℕ) : AlexandroffTopNat := ⟨OnePoint.some n⟩

@[simp, grind =] theorem some_inj {m n : ℕ} : some m = some n ↔ m = n := by
  simp [some, AlexandroffTopNat.ext_iff]
@[simp] theorem some_ne_infty (n : ℕ) : some n ≠ infty :=
  fun h ↦ OnePoint.coe_ne_infty n (congrArg raw h)
@[simp] theorem infty_ne_some (n : ℕ) : infty ≠ some n := (some_ne_infty n).symm

/-- Case split on elements of `AlexandroffTopNat`. -/
theorem eq_infty_or_exists_some (y : AlexandroffTopNat) :
    y = infty ∨ ∃ n : ℕ, y = some n := by
  rcases y with ⟨y⟩
  induction y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

/-- `Inhabited` instance on `AlexandroffTopNat` witnessed by `infty`. -/
instance instInhabited : Inhabited AlexandroffTopNat := ⟨infty⟩
/-- Topology on `AlexandroffTopNat` induced from `OnePoint ℕ`. -/
instance instTopologicalSpace : TopologicalSpace AlexandroffTopNat :=
  TopologicalSpace.induced raw inferInstance

/-- Canonical homeomorphism between `AlexandroffTopNat` and `OnePoint ℕ`. -/
def homeoOnePoint : AlexandroffTopNat ≃ₜ OnePoint ℕ :=
  ⟨⟨raw, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

/-- Compactness of `AlexandroffTopNat`. -/
instance instCompactSpace : CompactSpace AlexandroffTopNat := homeoOnePoint.symm.compactSpace
/-- Hausdorff property of `AlexandroffTopNat`. -/
instance instT2Space : T2Space AlexandroffTopNat := homeoOnePoint.symm.t2Space

/-- Flat top partial order on `AlexandroffTopNat`: `x ≤ y ↔ x = y ∨ y = infty`. -/
instance instPartialOrder : PartialOrder AlexandroffTopNat where
  le x y := x = y ∨ y = infty
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := hyz.elim (fun hy ↦ hy ▸ hxy) Or.inr
  le_antisymm _ _ hxy hyx := hxy.elim id fun hy ↦ hyx.elim Eq.symm fun hx ↦ hx.trans hy.symm

@[grind =] theorem le_iff {x y : AlexandroffTopNat} : x ≤ y ↔ x = y ∨ y = infty := Iff.rfl
@[simp] theorem le_infty (x : AlexandroffTopNat) : x ≤ infty := Or.inr rfl
@[simp, grind =] theorem some_le_some_iff {m n : ℕ} : some m ≤ some n ↔ m = n := by
  simp [le_iff, some_ne_infty]

/-- Every natural-number point `{some n}` is clopen in `AlexandroffTopNat`. -/
theorem isClopen_singleton_some (n : ℕ) : IsClopen ({some n} : Set AlexandroffTopNat) := by
  have heq : ({some n} : Set AlexandroffTopNat) = homeoOnePoint ⁻¹' {OnePoint.some n} := by
    ext ⟨y⟩; simp [AlexandroffTopNat.ext_iff, homeoOnePoint, some]
  exact heq ▸ (isClopen_singleton_onePoint_some n).preimage homeoOnePoint.continuous

/-- Complement `{some n}ᶜ` is an upper set in `AlexandroffTopNat`. -/
theorem isUpperSet_compl_singleton_some (n : ℕ) :
    IsUpperSet (({some n} : Set AlexandroffTopNat)ᶜ) := by
  rintro a b hab ha (rfl : b = some n)
  exact (le_iff.mp hab).elim (fun h ↦ ha (h ▸ rfl)) (some_ne_infty n)

/-- Priestley separation on `AlexandroffTopNat`: if `¬ x ≤ y`, then `y = some n` for some `n` and
`{some n}ᶜ` is a clopen upper set containing `x` and missing `y`. -/
instance instPriestleySpace : PriestleySpace AlexandroffTopNat where
  priestley {x y} hxy := by
    rcases eq_infty_or_exists_some y with rfl | ⟨n, rfl⟩
    · exact (hxy (le_infty x)).elim
    · exact ⟨{some n}ᶜ, (isClopen_singleton_some n).compl, isUpperSet_compl_singleton_some n,
        fun h ↦ hxy (Or.inl h), not_not.mpr rfl⟩

/-- Order-closed topology on `AlexandroffTopNat`. -/
instance instOrderClosedTopology : OrderClosedTopology AlexandroffTopNat :=
  instOrderClosedTopologyOfPriestleySpace

/-- If `infty ∈ S`, then `lowerClosure S = Set.univ` in `AlexandroffTopNat`. -/
theorem lowerClosure_eq_univ_of_infty_mem {S : Set AlexandroffTopNat} (h : infty ∈ S) :
    (lowerClosure S : Set AlexandroffTopNat) = Set.univ :=
  eq_univ_iff_forall.mpr fun x ↦ mem_lowerClosure.mpr ⟨infty, h, le_infty x⟩

/-- If `infty ∉ S`, then `lowerClosure S = S` in `AlexandroffTopNat`. -/
theorem lowerClosure_eq_self_of_infty_notMem {S : Set AlexandroffTopNat} (h : infty ∉ S) :
    (lowerClosure S : Set AlexandroffTopNat) = S := by
  refine Subset.antisymm (fun x hx ↦ ?_) subset_lowerClosure
  obtain ⟨y, hyS, hxy⟩ := mem_lowerClosure.mp hx
  exact (le_iff.mp hxy).elim (fun heq ↦ heq ▸ hyS) fun hy ↦ (h (hy ▸ hyS)).elim

/-- `AlexandroffTopNat` is an Esakia space because `lowerClosure S` equals either `Set.univ` (when
`infty ∈ S`) or `S` itself (when `infty ∉ S`). -/
instance instEsakiaSpace : EsakiaSpace AlexandroffTopNat where
  isClopen_lowerClosure {S} hS := by
    by_cases hinf : infty ∈ S
    · rw [lowerClosure_eq_univ_of_infty_mem hinf]; exact isClopen_univ
    · rw [lowerClosure_eq_self_of_infty_notMem hinf]; exact hS

end AlexandroffTopNat

/-- Canonical inclusion of `DiscreteNat` into `AlexandroffTopNat`. -/
@[expose] def alexandroffTopNatEmb (x : DiscreteNat) : AlexandroffTopNat :=
  AlexandroffTopNat.some x.val

@[simp, grind =] theorem alexandroffTopNatEmb_apply (x : DiscreteNat) :
    alexandroffTopNatEmb x = AlexandroffTopNat.some x.val := rfl

/-- `alexandroffTopNatEmb` is a topological order-embedding. -/
theorem isTopOrderEmbedding_alexandroffTopNatEmb :
    IsTopOrderEmbedding alexandroffTopNatEmb := by
  have heq : alexandroffTopNatEmb =
      AlexandroffTopNat.homeoOnePoint.symm ∘ ((↑) : ℕ → OnePoint ℕ) ∘ DiscreteNat.homeoNat := rfl
  refine ⟨heq ▸ AlexandroffTopNat.homeoOnePoint.symm.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp DiscreteNat.homeoNat.isEmbedding), ?_⟩
  intro x y
  simp [DiscreteNat.le_iff, DiscreteNat.ext_iff]

/-- `alexandroffTopNatEmb` has dense range in `AlexandroffTopNat`. -/
theorem denseRange_alexandroffTopNatEmb : DenseRange alexandroffTopNatEmb := by
  intro y
  rw [mem_closure_iff]
  intro O hOo hyO
  rcases AlexandroffTopNat.eq_infty_or_exists_some y with rfl | ⟨n, rfl⟩
  · let S : Set (OnePoint ℕ) := AlexandroffTopNat.homeoOnePoint.symm ⁻¹' O
    have hSo : IsOpen S := hOo.preimage AlexandroffTopNat.homeoOnePoint.symm.continuous
    have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' S)ᶜ.Finite :=
      isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hyO).mp hSo).2
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset hfin.toFinset
    exact ⟨AlexandroffTopNat.some n, not_not.mp fun hnS ↦ hn (hfin.mem_toFinset.mpr hnS), ⟨n⟩, rfl⟩
  · exact ⟨AlexandroffTopNat.some n, hyO, ⟨n⟩, rfl⟩

/-- `alexandroffTopNatEmb` is a Heyting order-compactification of `DiscreteNat`. -/
theorem isHeytingOrderCompactification_alexandroffTopNatEmb :
    IsHeytingOrderCompactification alexandroffTopNatEmb :=
  ⟨⟨inferInstance, inferInstance, isTopOrderEmbedding_alexandroffTopNatEmb,
    denseRange_alexandroffTopNatEmb⟩, inferInstance⟩

/-- Bundled Heyting order-compactification of `DiscreteNat` given by `AlexandroffTopNat`. -/
@[expose]
def alexandroffTopNatHeytingCompactification : HeytingOrderCompactification DiscreteNat where
  carrier := AlexandroffTopNat
  emb := alexandroffTopNatEmb
  isTopOrderEmbedding_emb := isTopOrderEmbedding_alexandroffTopNatEmb
  denseRange_emb := denseRange_alexandroffTopNatEmb

@[simp, grind =] theorem alexandroffTopNatHeytingCompactification_emb :
    alexandroffTopNatHeytingCompactification.emb = alexandroffTopNatEmb := rfl

/-- The Priestley basis $\mathcal{R}_Y$ on `DiscreteNat` induced by `AlexandroffTopNat`. -/
@[expose] def alexandroffTopNatBasis : PriestleyBasis DiscreteNat :=
  alexandroffTopNatHeytingCompactification.toPriestleyOrderCompactification.priestleyBasis

/-- The Priestley basis `alexandroffTopNatBasis` is a Heyting basis of `DiscreteNat`. -/
theorem isHeytingBasis_alexandroffTopNatBasis :
    IsHeytingBasis (alexandroffTopNatBasis : Set (Upset DiscreteNat)) :=
  alexandroffTopNatHeytingCompactification.heytingBasis.isHeytingBasis

private lemma finite_compl_of_mem_alexandroffTopNatBasis {Z : Upset DiscreteNat}
    (hZ : Z ∈ alexandroffTopNatBasis) (hne : ∃ x : DiscreteNat, x ∈ Z) :
    {n : ℕ | (⟨n⟩ : DiscreteNat) ∉ Z}.Finite := by
  obtain ⟨V, hZV⟩ := PriestleyOrderCompactification.mem_priestleyBasis_iff.mp hZ
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀V : AlexandroffTopNat.some x₀.val ∈ V := by
    have h : x₀ ∈ (Z : Set DiscreteNat) := hx₀; rwa [hZV] at h
  let V' : ClopenUpperSet AlexandroffTopNat := V
  let S : Set (OnePoint ℕ) := AlexandroffTopNat.homeoOnePoint.symm ⁻¹' (V' : Set AlexandroffTopNat)
  have hSo : IsOpen S := V'.isClopen.isOpen.preimage AlexandroffTopNat.homeoOnePoint.symm.continuous
  have hinfS : (OnePoint.infty : OnePoint ℕ) ∈ S := V.upper (AlexandroffTopNat.le_infty _) hx₀V
  have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' S)ᶜ.Finite :=
    isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hinfS).mp hSo).2
  refine hfin.subset fun n hn hnS ↦ hn ?_
  change (⟨n⟩ : DiscreteNat) ∈ (Z : Set DiscreteNat)
  rwa [hZV]

/-- The upset $U_0 = \{x \in \mathbb{N} \mid x \ne 0\}$ of `DiscreteNat`. -/
@[expose]
def nonzeroUpset : Upset DiscreteNat := ⟨{x : DiscreteNat | x.val ≠ 0}, DiscreteNat.isUpperSet _⟩
/-- The singleton upset $\{0\}$ of `DiscreteNat`. -/
@[expose] def zeroSingletonUpset : Upset DiscreteNat := ⟨{⟨0⟩}, DiscreteNat.isUpperSet _⟩

@[simp, grind =] theorem mem_nonzeroUpset_iff {x : DiscreteNat} :
    x ∈ nonzeroUpset ↔ x.val ≠ 0 := Iff.rfl
@[simp, grind =] theorem mem_zeroSingletonUpset_iff {x : DiscreteNat} :
    x ∈ zeroSingletonUpset ↔ x = ⟨0⟩ := Iff.rfl

/-- `nonzeroUpset` belongs to `alexandroffTopNatBasis` as the preimage of `{some 0}ᶜ`. -/
theorem nonzeroUpset_mem_alexandroffTopNatBasis : nonzeroUpset ∈ alexandroffTopNatBasis := by
  refine PriestleyOrderCompactification.mem_priestleyBasis_iff.mpr
    ⟨ClopenUpperSet.ofIsClopen ({AlexandroffTopNat.some 0}ᶜ)
      (AlexandroffTopNat.isClopen_singleton_some 0).compl
      (AlexandroffTopNat.isUpperSet_compl_singleton_some 0), ?_⟩
  ext x
  exact AlexandroffTopNat.some_inj.not.symm

/-- In `Upset DiscreteNat` ($\wp(\mathbb{N})$), the Kripke pseudocomplement `nonzeroUpset ⇨ ⊥`
equals `{0}`. -/
theorem nonzeroUpset_himp_bot_eq_zeroSingletonUpset :
    (nonzeroUpset ⇨ ⊥ : Upset DiscreteNat) = zeroSingletonUpset := by
  ext x
  simp only [Upset.mem_himp_iff, DiscreteNat.le_iff, mem_nonzeroUpset_iff, Upset.notMem_bot,
    imp_false, not_not, mem_zeroSingletonUpset_iff, DiscreteNat.ext_iff]
  exact ⟨fun h ↦ h x rfl, fun hx _ hxy ↦ hxy ▸ hx⟩

/-- The singleton `{0}` does not belong to `alexandroffTopNatBasis`. -/
theorem zeroSingletonUpset_notMem_alexandroffTopNatBasis :
    zeroSingletonUpset ∉ alexandroffTopNatBasis := by
  intro hmem
  have hfin := finite_compl_of_mem_alexandroffTopNatBasis hmem ⟨⟨0⟩, rfl⟩
  refine Set.infinite_range_of_injective Nat.succ_injective (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  simp [DiscreteNat.ext_iff]

/-- The Kripke pseudocomplement `nonzeroUpset ⇨ ⊥` in `Upset DiscreteNat` falls outside
`alexandroffTopNatBasis`. -/
theorem nonzeroUpset_himp_bot_notMem_alexandroffTopNatBasis :
    (nonzeroUpset ⇨ ⊥ : Upset DiscreteNat) ∉ alexandroffTopNatBasis :=
  nonzeroUpset_himp_bot_eq_zeroSingletonUpset ▸ zeroSingletonUpset_notMem_alexandroffTopNatBasis

/-- Relative to `alexandroffTopNatBasis`, the pseudocomplement of `nonzeroUpset` with respect to
`⊥` is `⊥`: for every `Z ∈ alexandroffTopNatBasis`, `Z ⊓ nonzeroUpset ≤ ⊥ ↔ Z ≤ ⊥`. -/
theorem alexandroffTopNatBasis_inf_nonzeroUpset_le_bot_iff {Z : Upset DiscreteNat}
    (hZ : Z ∈ alexandroffTopNatBasis) :
    Z ⊓ nonzeroUpset ≤ ⊥ ↔ Z ≤ ⊥ := by
  refine ⟨fun hle x hxZ ↦ ?_, fun hle ↦ inf_le_left.trans hle⟩
  have hfin := finite_compl_of_mem_alexandroffTopNatBasis hZ ⟨x, hxZ⟩
  have hnot_sub : ¬ Set.range Nat.succ ⊆ {n : ℕ | (⟨n⟩ : DiscreteNat) ∉ Z} :=
    fun hsub ↦ Set.infinite_range_of_injective Nat.succ_injective (hfin.subset hsub)
  obtain ⟨_, ⟨n, rfl⟩, hnZ⟩ := Set.not_subset.mp hnot_sub
  exact (@hle ⟨n + 1⟩ ⟨not_not.mp hnZ, Nat.succ_ne_zero n⟩).elim

/-- In the induced Heyting algebra structure on `alexandroffTopNatHeytingCompactification`'s
Heyting basis $\mathcal{R}_Y$, the pseudocomplement `U₀ ⇨ ⊥` equals `⊥`. -/
theorem alexandroffTopNatHeytingBasis_nonzeroUpset_himp_bot :
    ((⟨nonzeroUpset, nonzeroUpset_mem_alexandroffTopNatBasis⟩ :
        alexandroffTopNatHeytingCompactification.heytingBasis) ⇨ ⊥) = ⊥ := by
  let R := alexandroffTopNatHeytingCompactification.heytingBasis
  let u₀ : R := ⟨nonzeroUpset, nonzeroUpset_mem_alexandroffTopNatBasis⟩
  let w : R := u₀ ⇨ ⊥
  have hw_coe : w.1 ⊓ nonzeroUpset ≤ ⊥ := fun x hx ↦
    have hmem : (⟨w.1 ⊓ nonzeroUpset, R.isPriestleyBasis.1.1.inf_mem w.2 u₀.2⟩ : R) ≤ w ⊓ u₀ :=
      le_inf (Subtype.mk_le_mk.mpr inf_le_left) (Subtype.mk_le_mk.mpr inf_le_right)
    Subtype.mk_le_mk.mp (hmem.trans himp_inf_le) hx
  exact le_bot_iff.mp ((alexandroffTopNatBasis_inf_nonzeroUpset_le_bot_iff w.2).mp hw_coe)

/-- `alexandroffTopNatBasis` is not an Esakia basis of `DiscreteNat`. -/
theorem not_isEsakiaBasis_alexandroffTopNatBasis :
    ¬ IsEsakiaBasis (alexandroffTopNatBasis : Set (Upset DiscreteNat)) := fun hEsa ↦
  nonzeroUpset_himp_bot_notMem_alexandroffTopNatBasis
    ((isEsakiaBasis_iff_isPriestleyBasis_and_himp_mem.mp hEsa).2
      nonzeroUpset_mem_alexandroffTopNatBasis alexandroffTopNatBasis.bot_mem)

/-- `alexandroffTopNatEmb` is a Heyting order-compactification that is not an Esakia
order-compactification. -/
theorem not_isEsakiaOrderCompactification_alexandroffTopNatEmb :
    ¬ IsEsakiaOrderCompactification alexandroffTopNatEmb :=
  PriestleyOrderCompactification.isEsakiaOrderCompactification_iff_isEsakiaBasis
    alexandroffTopNatHeytingCompactification.toPriestleyOrderCompactification |>.not.mpr
      not_isEsakiaBasis_alexandroffTopNatBasis

/-- For every `n : ℕ`, `some n ≤ infty` in `AlexandroffTopNat`, yet `(some n, infty)` is isolated
from the image of the equality order on `DiscreteNat` by `{some n} × {some n}ᶜ`. -/
theorem some_le_infty_notMem_closure_alexandroffTopNatEmb (n : ℕ) :
    AlexandroffTopNat.some n ≤ AlexandroffTopNat.infty ∧
      (AlexandroffTopNat.some n, AlexandroffTopNat.infty) ∉
        closure (Prod.map alexandroffTopNatEmb alexandroffTopNatEmb ''
          {p : DiscreteNat × DiscreteNat | p.1 ≤ p.2}) := by
  refine ⟨AlexandroffTopNat.le_infty _, fun hcl ↦ ?_⟩
  have hWo : IsOpen (({AlexandroffTopNat.some n} : Set AlexandroffTopNat) ×ˢ
      ({AlexandroffTopNat.some n}ᶜ : Set AlexandroffTopNat)) :=
    (AlexandroffTopNat.isClopen_singleton_some n).isOpen.prod
      (AlexandroffTopNat.isClopen_singleton_some n).compl.isOpen
  obtain ⟨_, ⟨⟨h₁, h₂⟩, ⟨x, y⟩, hxy, rfl⟩⟩ :=
    mem_closure_iff.mp hcl _ hWo ⟨rfl, AlexandroffTopNat.infty_ne_some n⟩
  have hxy' : x = y := hxy
  exact h₂ (hxy' ▸ h₁)

/-- `alexandroffTopNatEmb` is not an N-order-compactification despite being a Heyting
order-compactification. -/
theorem not_isNOrderCompactification_alexandroffTopNatEmb :
    ¬ IsNOrderCompactification alexandroffTopNatEmb := fun hN ↦
  let ⟨hle, hnot⟩ := some_le_infty_notMem_closure_alexandroffTopNatEmb 0
  hnot (hN.2 ▸ hle)

/-! ### 2. Concrete Compact Non-Esakia Priestley Space -/

/-- The one-point compactification `OnePoint ℕ` equipped with the Alexandroff topology and the
two-element chain relation `infty ≤ some 0` (with all other distinct points incomparable). -/
@[ext]
structure CompactNonEsakiaPriestley where
  /-- Underlying element of `OnePoint ℕ`. -/
  raw : OnePoint ℕ

namespace CompactNonEsakiaPriestley

/-- The limit point $\infty$ in `CompactNonEsakiaPriestley`. -/
@[expose] def infty : CompactNonEsakiaPriestley := ⟨OnePoint.infty⟩
/-- Embedding of a natural number `n` into `CompactNonEsakiaPriestley`. -/
@[expose] def some (n : ℕ) : CompactNonEsakiaPriestley := ⟨OnePoint.some n⟩

@[simp, grind =] theorem some_inj {m n : ℕ} : some m = some n ↔ m = n := by
  simp [some, CompactNonEsakiaPriestley.ext_iff]
@[simp] theorem some_ne_infty (n : ℕ) : some n ≠ infty :=
  fun h ↦ OnePoint.coe_ne_infty n (congrArg raw h)
@[simp] theorem infty_ne_some (n : ℕ) : infty ≠ some n := (some_ne_infty n).symm

/-- Case split on elements of `CompactNonEsakiaPriestley`. -/
theorem eq_infty_or_exists_some (y : CompactNonEsakiaPriestley) :
    y = infty ∨ ∃ n : ℕ, y = some n := by
  rcases y with ⟨y⟩
  induction y using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

/-- `Inhabited` instance on `CompactNonEsakiaPriestley`. -/
instance instInhabited : Inhabited CompactNonEsakiaPriestley := ⟨infty⟩
/-- Topology on `CompactNonEsakiaPriestley` induced from `OnePoint ℕ`. -/
instance instTopologicalSpace : TopologicalSpace CompactNonEsakiaPriestley :=
  TopologicalSpace.induced raw inferInstance

/-- Canonical homeomorphism between `CompactNonEsakiaPriestley` and `OnePoint ℕ`. -/
def homeoOnePoint : CompactNonEsakiaPriestley ≃ₜ OnePoint ℕ :=
  ⟨⟨raw, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

/-- Compactness of `CompactNonEsakiaPriestley`. -/
instance instCompactSpace : CompactSpace CompactNonEsakiaPriestley :=
  homeoOnePoint.symm.compactSpace
/-- Hausdorff property of `CompactNonEsakiaPriestley`. -/
instance instT2Space : T2Space CompactNonEsakiaPriestley := homeoOnePoint.symm.t2Space

/-- Partial order on `CompactNonEsakiaPriestley`: `x ≤ y ↔ x = y ∨ (x = infty ∧ y = some 0)`. -/
instance instPartialOrder : PartialOrder CompactNonEsakiaPriestley where
  le x y := x = y ∨ (x = infty ∧ y = some 0)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · exact hyz.elim (fun h ↦ h ▸ Or.inr ⟨rfl, rfl⟩) fun ⟨h, _⟩ ↦ (some_ne_infty 0 h).elim
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · rfl
    · exact hyx.elim Eq.symm fun ⟨h, _⟩ ↦ (some_ne_infty 0 h).elim

@[grind =] theorem le_iff {x y : CompactNonEsakiaPriestley} :
    x ≤ y ↔ x = y ∨ (x = infty ∧ y = some 0) := Iff.rfl

/-- Every isolated point `{some n}` is clopen in `CompactNonEsakiaPriestley`. -/
theorem isClopen_singleton_some (n : ℕ) :
    IsClopen ({some n} : Set CompactNonEsakiaPriestley) := by
  have heq : ({some n} : Set CompactNonEsakiaPriestley) = homeoOnePoint ⁻¹' {OnePoint.some n} := by
    ext ⟨y⟩; simp [CompactNonEsakiaPriestley.ext_iff, homeoOnePoint, some]
  exact heq ▸ (isClopen_singleton_onePoint_some n).preimage homeoOnePoint.continuous

/-- Priestley separation on `CompactNonEsakiaPriestley`: `{some n}` is a clopen upper singleton
for every `n`, and `{some m}ᶜ` is a clopen upper set for every `m ≠ 0`. -/
instance instPriestleySpace : PriestleySpace CompactNonEsakiaPriestley where
  priestley {x y} hxy := by
    rcases eq_infty_or_exists_some x with rfl | ⟨n, rfl⟩
    · rcases eq_infty_or_exists_some y with rfl | ⟨m, rfl⟩
      · exact (hxy (Or.inl rfl)).elim
      · have hm : m ≠ 0 := fun h ↦ hxy (Or.inr ⟨rfl, congrArg some h⟩)
        refine ⟨{some m}ᶜ, (isClopen_singleton_some m).compl, ?_, infty_ne_some m,
          not_not.mpr rfl⟩
        rintro a b hab ha (rfl : b = some m)
        exact (le_iff.mp hab).elim (fun h ↦ ha (h ▸ rfl)) fun ⟨_, h0⟩ ↦ hm (some_inj.mp h0)
    · refine ⟨{some n}, isClopen_singleton_some n, ?_, rfl, fun hy ↦ hxy (Or.inl hy.symm)⟩
      rintro a b hab (rfl : a = some n)
      exact (le_iff.mp hab).elim Eq.symm fun ⟨h, _⟩ ↦ (some_ne_infty n h).elim

/-- Order-closed topology on `CompactNonEsakiaPriestley`. -/
instance instOrderClosedTopology : OrderClosedTopology CompactNonEsakiaPriestley :=
  instOrderClosedTopologyOfPriestleySpace
/-- Compact Priestley space structure on `CompactNonEsakiaPriestley`. -/
instance instIsPriestleySpace : IsPriestleySpace CompactNonEsakiaPriestley :=
  ⟨inferInstance, inferInstance⟩
/-- Order-zero-dimensionality of `CompactNonEsakiaPriestley`. -/
instance instIsOrderZeroDimensional : IsOrderZeroDimensional CompactNonEsakiaPriestley :=
  PriestleySpace.instIsOrderZeroDimensional

/-- Explicit calculation `lowerClosure {some 0} = {some 0, infty}`. -/
theorem lowerClosure_singleton_some_zero :
    (lowerClosure ({some 0} : Set CompactNonEsakiaPriestley) : Set CompactNonEsakiaPriestley) =
      {some 0, infty} := by
  ext x
  simp only [SetLike.mem_coe, mem_lowerClosure, mem_singleton_iff, exists_eq_left, le_iff,
    mem_insert_iff, and_true]

/-- `lowerClosure {some 0}` is not open in `CompactNonEsakiaPriestley` because `infty` is a limit
point of `{some (n + 1) | n : ℕ}`. -/
theorem not_isOpen_lowerClosure_singleton_some_zero :
    ¬ IsOpen (lowerClosure ({some 0} : Set CompactNonEsakiaPriestley) :
      Set CompactNonEsakiaPriestley) := by
  rw [lowerClosure_singleton_some_zero]
  intro ho
  let S : Set (OnePoint ℕ) :=
    homeoOnePoint.symm ⁻¹' ({some 0, infty} : Set CompactNonEsakiaPriestley)
  have hSo : IsOpen S := ho.preimage homeoOnePoint.symm.continuous
  have hinfS : (OnePoint.infty : OnePoint ℕ) ∈ S := Or.inr rfl
  have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' S)ᶜ.Finite :=
    isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hinfS).mp hSo).2
  refine Set.infinite_range_of_injective Nat.succ_injective (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩ (h0 | hinf)
  · exact Nat.succ_ne_zero n (some_inj.mp h0)
  · exact some_ne_infty (n + 1) hinf

end CompactNonEsakiaPriestley

/-- `CompactNonEsakiaPriestley` is a compact Priestley space that is not an Esakia space. -/
theorem not_esakiaSpace_compactNonEsakiaPriestley :
    ¬ EsakiaSpace CompactNonEsakiaPriestley := fun hEsa ↦
  CompactNonEsakiaPriestley.not_isOpen_lowerClosure_singleton_some_zero
    ((@EsakiaSpace.isClopen_lowerClosure _ _ _ hEsa _
      (CompactNonEsakiaPriestley.isClopen_singleton_some 0)).isOpen)

/-- `CompactNonEsakiaPriestley` is order-zero-dimensional yet not H-order-zero-dimensional. -/
theorem not_isHOrderZeroDimensional_compactNonEsakiaPriestley :
    ¬ IsHOrderZeroDimensional CompactNonEsakiaPriestley :=
  not_isHOrderZeroDimensional_of_compactSpace_not_esakiaSpace
    not_esakiaSpace_compactNonEsakiaPriestley

/-- `CompactNonEsakiaPriestley` is order-zero-dimensional yet not E-order-zero-dimensional. -/
theorem not_isEOrderZeroDimensional_compactNonEsakiaPriestley :
    ¬ IsEOrderZeroDimensional CompactNonEsakiaPriestley :=
  not_isEOrderZeroDimensional_of_compactSpace_not_esakiaSpace
    not_esakiaSpace_compactNonEsakiaPriestley

/-! ### 3. Cantor-Sum Counterexample: H-OZD Does Not Imply E-OZD -/

/-- The Cantor space `ℕ → Bool` with the product topology. -/
abbrev CantorSpace : Type := ℕ → Bool

/-- Dense non-open subset of `CantorSpace` consisting of eventually-`false` binary sequences. -/
def CantorDense : Set CantorSpace :=
  {f : CantorSpace | ∃ N : ℕ, ∀ n ≥ N, f n = false}

/-- `CantorDense` is dense in `CantorSpace`. -/
theorem dense_cantorDense : Dense CantorDense := by
  intro f
  rw [mem_closure_iff]
  intro U hUo hfU
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo f hfU
  let g : CantorSpace := fun n ↦ if n ∈ I then f n else false
  have hg_pi : g ∈ (I : Set ℕ).pi t := fun i hi ↦ by
    simpa [g, Finset.mem_coe.mp hi] using (ht i hi).2
  refine ⟨g, hsub hg_pi, I.sup id + 1, fun n hn ↦ ?_⟩
  have hnotI : n ∉ I := fun hnI ↦
    Nat.not_lt.mpr (Finset.le_sup (f := id) hnI) (Nat.lt_of_succ_le hn)
  simp [g, hnotI]

/-- `CantorDense` is not open in `CantorSpace` because every basic cylinder around the all-`false`
sequence contains sequences taking the value `true` at arbitrarily large indices. -/
theorem not_isOpen_cantorDense : ¬ IsOpen CantorDense := by
  intro hUo
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo (fun _ ↦ false) ⟨0, fun _ _ ↦ rfl⟩
  let g : CantorSpace := fun n ↦ if n ∈ I then false else true
  have hg_pi : g ∈ (I : Set ℕ).pi t := fun i hi ↦ by
    simpa [g, Finset.mem_coe.mp hi] using (ht i hi).2
  obtain ⟨N, hN⟩ := hsub hg_pi
  let m : ℕ := max N (I.sup id + 1)
  have hnotI : m ∉ I := fun hmI ↦
    Nat.not_lt.mpr (Finset.le_sup (f := id) hmI) (Nat.lt_of_succ_le (le_max_right _ _))
  have htrue : g m = true := by simp [g, hnotI]
  exact Bool.false_ne_true ((hN m (le_max_left _ _)).symm.trans htrue)

/-- `CantorDense` is not clopen in `CantorSpace`. -/
theorem not_isClopen_cantorDense : ¬ IsClopen CantorDense :=
  fun h ↦ not_isOpen_cantorDense h.isOpen

private lemma isClopen_cantorCylinder (n : ℕ) (b : Bool) :
    IsClopen {h : CantorSpace | h n = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply n)

/-- Topological disjoint union `CantorSpace ⊕ CantorDense` ordered by the reflexive closure of
`{(inl d.1, inr d) | d : CantorDense}`. -/
@[ext]
structure CantorSum where
  /-- Underlying point in `CantorSpace ⊕ CantorDense`. -/
  raw : CantorSpace ⊕ CantorDense

namespace CantorSum

/-- Left injection of `CantorSpace` into `CantorSum`. -/
@[expose] def inl (c : CantorSpace) : CantorSum := ⟨Sum.inl c⟩
/-- Right injection of `CantorDense` into `CantorSum`. -/
@[expose] def inr (d : CantorDense) : CantorSum := ⟨Sum.inr d⟩

@[simp, grind =] theorem inl_inj {c₁ c₂ : CantorSpace} : inl c₁ = inl c₂ ↔ c₁ = c₂ := by
  simp [inl, CantorSum.ext_iff]
@[simp, grind =] theorem inr_inj {d₁ d₂ : CantorDense} : inr d₁ = inr d₂ ↔ d₁ = d₂ := by
  simp [inr, CantorSum.ext_iff]
@[simp] theorem inl_ne_inr (c : CantorSpace) (d : CantorDense) : inl c ≠ inr d :=
  fun h ↦ Sum.inl_ne_inr (congrArg raw h)
@[simp] theorem inr_ne_inl (d : CantorDense) (c : CantorSpace) : inr d ≠ inl c :=
  (inl_ne_inr c d).symm

/-- Topology on `CantorSum` induced from `CantorSpace ⊕ CantorDense`. -/
instance instTopologicalSpace : TopologicalSpace CantorSum :=
  TopologicalSpace.induced raw inferInstance

/-- Openness characterization on `CantorSum` via its two summands. -/
theorem isOpen_iff {S : Set CantorSum} :
    IsOpen S ↔ IsOpen (inl ⁻¹' S) ∧ IsOpen (inr ⁻¹' S) :=
  ⟨fun ⟨_, hTo, hTS⟩ ↦ hTS ▸ isOpen_sum_iff.mp hTo,
    fun h ↦ ⟨mk ⁻¹' S, isOpen_sum_iff.mpr h, rfl⟩⟩

/-- Clopenness characterization on `CantorSum` via its two summands. -/
theorem isClopen_iff {S : Set CantorSum} :
    IsClopen S ↔ IsClopen (inl ⁻¹' S) ∧ IsClopen (inr ⁻¹' S) := by
  simp only [IsClopen, ← isOpen_compl_iff, isOpen_iff, preimage_compl]; tauto

/-- Continuity of `CantorSum.inl`. -/
theorem continuous_inl : Continuous inl :=
  continuous_def.mpr fun _ hS ↦ (isOpen_iff.mp hS).1

/-- Partial order on `CantorSum` given by the reflexive closure of `{(d.1, d) | d : CantorDense}`.
-/
instance instPartialOrder : PartialOrder CantorSum where
  le a b := a = b ∨ ∃ d : CantorDense, a = inl d.1 ∧ b = inr d
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | ⟨d, rfl, rfl⟩
    · exact hbc
    · exact hbc.elim (fun h ↦ h ▸ Or.inr ⟨d, rfl, rfl⟩) fun ⟨d', hd, _⟩ ↦
        (inr_ne_inl d d'.1 hd).elim
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | ⟨d, rfl, rfl⟩
    · rfl
    · exact hba.elim Eq.symm fun ⟨d', hd, _⟩ ↦ (inr_ne_inl d d'.1 hd).elim

@[grind =] theorem le_iff {a b : CantorSum} :
    a ≤ b ↔ a = b ∨ ∃ d : CantorDense, a = inl d.1 ∧ b = inr d := Iff.rfl

end CantorSum

/-- Topological disjoint union `CantorSpace ⊕ CantorSpace` ordered by the reflexive closure of
`{(inl c, inr c) | c : CantorSpace}`. -/
@[ext]
structure CantorDouble where
  /-- Underlying point in `CantorSpace ⊕ CantorSpace`. -/
  raw : CantorSpace ⊕ CantorSpace

namespace CantorDouble

/-- Left injection of `CantorSpace` into `CantorDouble`. -/
@[expose] def inl (c : CantorSpace) : CantorDouble := ⟨Sum.inl c⟩
/-- Right injection of `CantorSpace` into `CantorDouble`. -/
@[expose] def inr (c : CantorSpace) : CantorDouble := ⟨Sum.inr c⟩
/-- Folding projection `CantorDouble → CantorSpace` identifying paired points. -/
@[expose] def proj (z : CantorDouble) : CantorSpace := Sum.elim id id z.raw

@[simp, grind =] theorem inl_inj {c₁ c₂ : CantorSpace} : inl c₁ = inl c₂ ↔ c₁ = c₂ := by
  simp [inl, CantorDouble.ext_iff]
@[simp, grind =] theorem inr_inj {c₁ c₂ : CantorSpace} : inr c₁ = inr c₂ ↔ c₁ = c₂ := by
  simp [inr, CantorDouble.ext_iff]
@[simp] theorem inl_ne_inr (c₁ c₂ : CantorSpace) : inl c₁ ≠ inr c₂ :=
  fun h ↦ Sum.inl_ne_inr (congrArg raw h)
@[simp] theorem inr_ne_inl (c₁ c₂ : CantorSpace) : inr c₁ ≠ inl c₂ := (inl_ne_inr c₂ c₁).symm
@[simp] theorem proj_inl (c : CantorSpace) : proj (inl c) = c := rfl
@[simp] theorem proj_inr (c : CantorSpace) : proj (inr c) = c := rfl

/-- Case split on elements of `CantorDouble`. -/
theorem exists_inl_or_inr (y : CantorDouble) :
    (∃ c : CantorSpace, y = inl c) ∨ ∃ c : CantorSpace, y = inr c := by
  rcases y with ⟨c | c⟩
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨c, rfl⟩

/-- Topology on `CantorDouble` induced from `CantorSpace ⊕ CantorSpace`. -/
instance instTopologicalSpace : TopologicalSpace CantorDouble :=
  TopologicalSpace.induced raw inferInstance

/-- Canonical homeomorphism between `CantorDouble` and `CantorSpace ⊕ CantorSpace`. -/
def homeoSum : CantorDouble ≃ₜ CantorSpace ⊕ CantorSpace :=
  ⟨⟨raw, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩

/-- Openness characterization on `CantorDouble` via its two summands. -/
theorem isOpen_iff {S : Set CantorDouble} :
    IsOpen S ↔ IsOpen (inl ⁻¹' S) ∧ IsOpen (inr ⁻¹' S) :=
  ⟨fun ⟨_, hTo, hTS⟩ ↦ hTS ▸ isOpen_sum_iff.mp hTo,
    fun h ↦ ⟨mk ⁻¹' S, isOpen_sum_iff.mpr h, rfl⟩⟩

/-- Clopenness characterization on `CantorDouble` via its two summands. -/
theorem isClopen_iff {S : Set CantorDouble} :
    IsClopen S ↔ IsClopen (inl ⁻¹' S) ∧ IsClopen (inr ⁻¹' S) := by
  simp only [IsClopen, ← isOpen_compl_iff, isOpen_iff, preimage_compl]; tauto

/-- Continuity of `CantorDouble.inr`. -/
theorem continuous_inr : Continuous inr :=
  continuous_def.mpr fun _ hS ↦ (isOpen_iff.mp hS).2
/-- Continuity of `CantorDouble.proj`. -/
theorem continuous_proj : Continuous proj :=
  continuous_def.mpr fun _ hU ↦ isOpen_iff.mpr ⟨hU, hU⟩

/-- Compactness of `CantorDouble`. -/
instance instCompactSpace : CompactSpace CantorDouble := homeoSum.symm.compactSpace
/-- Hausdorff property of `CantorDouble`. -/
instance instT2Space : T2Space CantorDouble := homeoSum.symm.t2Space

/-- Partial order on `CantorDouble` given by the reflexive closure of `{(c, c') | c ∈ C}`. -/
instance instPartialOrder : PartialOrder CantorDouble where
  le a b := a = b ∨ ∃ c : CantorSpace, a = inl c ∧ b = inr c
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | ⟨c, rfl, rfl⟩
    · exact hbc
    · exact hbc.elim (fun h ↦ h ▸ Or.inr ⟨c, rfl, rfl⟩) fun ⟨c', hc, _⟩ ↦ (inr_ne_inl c c' hc).elim
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | ⟨c, rfl, rfl⟩
    · rfl
    · exact hba.elim Eq.symm fun ⟨c', hc, _⟩ ↦ (inr_ne_inl c c' hc).elim

@[grind =] theorem le_iff {a b : CantorDouble} :
    a ≤ b ↔ a = b ∨ ∃ c : CantorSpace, a = inl c ∧ b = inr c := Iff.rfl

private lemma proj_eq_of_le {a b : CantorDouble} (hab : a ≤ b) : proj a = proj b := by
  rcases le_iff.mp hab with rfl | ⟨_, rfl, rfl⟩ <;> rfl

/-- Priestley separation on `CantorDouble` via coordinate cylinders and `Set.range inr`. -/
instance instPriestleySpace : PriestleySpace CantorDouble where
  priestley {x y} hxy := by
    by_cases hproj : proj x = proj y
    · rcases exists_inl_or_inr x with ⟨c₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
        rcases exists_inl_or_inr y with ⟨c₂, rfl⟩ | ⟨c₂, rfl⟩
      · exact (hxy (Or.inl (congrArg inl hproj))).elim
      · exact (hxy (Or.inr ⟨c₁, rfl, congrArg inr hproj.symm⟩)).elim
      · have h₀ : inl ⁻¹' Set.range inr = ∅ :=
          eq_empty_of_forall_notMem fun c ⟨c', hc⟩ ↦ inr_ne_inl c' c hc
        have h₁ : inr ⁻¹' Set.range inr = Set.univ := eq_univ_iff_forall.mpr fun c ↦ ⟨c, rfl⟩
        refine ⟨Set.range inr, isClopen_iff.mpr (by rw [h₀, h₁]; exact ⟨isClopen_empty,
          isClopen_univ⟩), ?_, ⟨c₁, rfl⟩, fun ⟨c, hc⟩ ↦ inr_ne_inl c c₂ hc⟩
        exact fun a b hab ha ↦ (le_iff.mp hab).elim (fun h ↦ h ▸ ha) fun ⟨c, _, hb⟩ ↦ hb ▸ ⟨c, rfl⟩
      · exact (hxy (Or.inl (congrArg inr hproj))).elim
    · obtain ⟨n, hn⟩ := Function.ne_iff.mp hproj
      refine ⟨proj ⁻¹' {h : CantorSpace | h n = proj x n},
        (isClopen_cantorCylinder n (proj x n)).preimage continuous_proj,
        fun a b hab ha ↦ ?_, rfl, fun hy ↦ hn (Eq.symm hy)⟩
      change proj b n = proj x n
      exact (proj_eq_of_le hab) ▸ ha

/-- Order-closed topology on `CantorDouble`. -/
instance instOrderClosedTopology : OrderClosedTopology CantorDouble :=
  instOrderClosedTopologyOfPriestleySpace

/-- Explicit decomposition of downward closures in `CantorDouble`:
`lowerClosure S = inl '' (inl ⁻¹' S ∪ inr ⁻¹' S) ∪ inr '' (inr ⁻¹' S)`. -/
theorem lowerClosure_eq (S : Set CantorDouble) :
    (lowerClosure S : Set CantorDouble) =
      inl '' (inl ⁻¹' S ∪ inr ⁻¹' S) ∪ inr '' (inr ⁻¹' S) := by
  ext x
  rcases exists_inl_or_inr x with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · simp only [SetLike.mem_coe, mem_lowerClosure, le_iff, mem_union, mem_image, inl_inj,
      exists_eq_right, mem_preimage]
    refine ⟨fun ⟨y, hyS, hle⟩ ↦ Or.inl ?_, ?_⟩
    · rcases hle with rfl | ⟨c', hc', rfl⟩
      · exact Or.inl hyS
      · subst hc'; exact Or.inr hyS
    · rintro ((hcS | hcS) | ⟨c', _, hce⟩)
      · exact ⟨inl c, hcS, Or.inl rfl⟩
      · exact ⟨inr c, hcS, Or.inr ⟨c, rfl, rfl⟩⟩
      · exact (inr_ne_inl c' c hce).elim
  · simp only [SetLike.mem_coe, mem_lowerClosure, le_iff, mem_union, mem_image, inr_inj,
      exists_eq_right, mem_preimage]
    refine ⟨fun ⟨y, hyS, hle⟩ ↦ Or.inr ?_, ?_⟩
    · exact hle.elim (fun h ↦ h ▸ hyS) fun ⟨c', hc', _⟩ ↦ (inr_ne_inl c c' hc').elim
    · exact fun h ↦ h.elim (fun ⟨c', _, hce⟩ ↦ (inl_ne_inr c' c hce).elim)
        fun hcS ↦ ⟨inr c, hcS, Or.inl rfl⟩

/-- `CantorDouble` is an Esakia space. -/
instance instEsakiaSpace : EsakiaSpace CantorDouble where
  isClopen_lowerClosure {S} hS := by
    obtain ⟨hU, hV⟩ := isClopen_iff.mp hS
    rw [lowerClosure_eq]
    have h₁ : inl ⁻¹' (inl '' (inl ⁻¹' S ∪ inr ⁻¹' S) ∪ inr '' (inr ⁻¹' S)) =
        inl ⁻¹' S ∪ inr ⁻¹' S := by ext c; simp [inl_inj, inr_ne_inl]
    have h₂ : inr ⁻¹' (inl '' (inl ⁻¹' S ∪ inr ⁻¹' S) ∪ inr '' (inr ⁻¹' S)) = inr ⁻¹' S := by
      ext c; simp [inr_inj, inl_ne_inr]
    refine isClopen_iff.mpr ?_
    rw [h₁, h₂]; exact ⟨hU.union hV, hV⟩

end CantorDouble

/-- Canonical dense topological order-embedding `CantorSum → CantorDouble` acting as the identity
on the left copy of `CantorSpace` and subtype inclusion on `CantorDense`. -/
@[expose] def cantorSumEmb (x : CantorSum) : CantorDouble :=
  ⟨Sum.map id Subtype.val x.raw⟩

@[simp, grind =] theorem cantorSumEmb_inl (c : CantorSpace) :
    cantorSumEmb (CantorSum.inl c) = CantorDouble.inl c := rfl
@[simp, grind =] theorem cantorSumEmb_inr (d : CantorDense) :
    cantorSumEmb (CantorSum.inr d) = CantorDouble.inr d.1 := rfl

/-- `cantorSumEmb` is a topological order-embedding. -/
theorem isTopOrderEmbedding_cantorSumEmb : IsTopOrderEmbedding cantorSumEmb := by
  have hinj : Function.Injective cantorSumEmb := by
    rintro ⟨c₁ | d₁⟩ ⟨c₂ | d₂⟩ h
    · exact congrArg CantorSum.inl (CantorDouble.inl_inj.mp h)
    · exact (CantorDouble.inl_ne_inr c₁ d₂.1 h).elim
    · exact (CantorDouble.inr_ne_inl d₁.1 c₂ h).elim
    · exact congrArg CantorSum.inr (Subtype.ext (CantorDouble.inr_inj.mp h))
  have hcont : Continuous cantorSumEmb :=
    continuous_def.mpr fun S hS ↦
      let ⟨h₁, h₂⟩ := CantorDouble.isOpen_iff.mp hS
      CantorSum.isOpen_iff.mpr ⟨h₁, h₂.preimage continuous_subtype_val⟩
  have hind : IsInducing cantorSumEmb := by
    refine ⟨le_antisymm hcont.le_induced (TopologicalSpace.le_def.mpr fun U hUo ↦ ?_)⟩
    obtain ⟨hU₁, hU₂⟩ := CantorSum.isOpen_iff.mp hUo
    obtain ⟨V₂, hV₂o, hV₂eq⟩ := isOpen_induced_iff.mp hU₂
    refine isOpen_induced_iff.mpr
      ⟨CantorDouble.inl '' (CantorSum.inl ⁻¹' U) ∪ CantorDouble.inr '' V₂, ?_, ?_⟩
    · have hp₁ : CantorDouble.inl ⁻¹' (CantorDouble.inl '' (CantorSum.inl ⁻¹' U) ∪
          CantorDouble.inr '' V₂) = CantorSum.inl ⁻¹' U := by
        ext c; simp [CantorDouble.inl_inj, CantorDouble.inr_ne_inl]
      have hp₂ : CantorDouble.inr ⁻¹' (CantorDouble.inl '' (CantorSum.inl ⁻¹' U) ∪
          CantorDouble.inr '' V₂) = V₂ := by
        ext c; simp [CantorDouble.inr_inj, CantorDouble.inl_ne_inr]
      refine CantorDouble.isOpen_iff.mpr ?_
      rw [hp₁, hp₂]; exact ⟨hU₁, hV₂o⟩
    · ext ⟨c | d⟩
      · change CantorDouble.inl c ∈
          CantorDouble.inl '' (CantorSum.inl ⁻¹' U) ∪ CantorDouble.inr '' V₂ ↔ CantorSum.inl c ∈ U
        simp [CantorDouble.inl_inj, CantorDouble.inr_ne_inl]
      · change CantorDouble.inr d.1 ∈
          CantorDouble.inl '' (CantorSum.inl ⁻¹' U) ∪ CantorDouble.inr '' V₂ ↔ CantorSum.inr d ∈ U
        simpa [CantorDouble.inr_inj, CantorDouble.inl_ne_inr] using Set.ext_iff.mp hV₂eq d
  refine ⟨⟨hind, hinj⟩, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
  · rcases CantorSum.le_iff.mp hxy with rfl | ⟨d, rfl, rfl⟩
    · exact le_rfl
    · exact CantorDouble.le_iff.mpr (Or.inr ⟨d.1, rfl, rfl⟩)
  · rcases CantorDouble.le_iff.mp hxy with heq | ⟨c, hx, hy⟩
    · exact le_of_eq (hinj heq)
    · rcases x with ⟨c₁ | d₁⟩ <;> rcases y with ⟨c₂ | d₂⟩
      · exact (CantorDouble.inl_ne_inr c₂ c hy).elim
      · obtain rfl := CantorDouble.inl_inj.mp hx
        exact CantorSum.le_iff.mpr (Or.inr ⟨d₂, congrArg CantorSum.inl
          (CantorDouble.inr_inj.mp hy).symm, rfl⟩)
      · exact (CantorDouble.inr_ne_inl d₁.1 c hx).elim
      · exact (CantorDouble.inr_ne_inl d₁.1 c hx).elim

/-- `cantorSumEmb` has dense range in `CantorDouble`. -/
theorem denseRange_cantorSumEmb : DenseRange cantorSumEmb := by
  intro y
  rw [mem_closure_iff]
  intro O hOo hyO
  rcases CantorDouble.exists_inl_or_inr y with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨CantorDouble.inl c, hyO, CantorSum.inl c, rfl⟩
  · obtain ⟨d, hdD, hdO⟩ :=
      dense_cantorDense.exists_mem_open (hOo.preimage CantorDouble.continuous_inr) ⟨c, hyO⟩
    exact ⟨CantorDouble.inr d, hdO, CantorSum.inr ⟨d, hdD⟩, rfl⟩

/-- `cantorSumEmb : CantorSum → CantorDouble` is a Heyting order-compactification. -/
theorem isHeytingOrderCompactification_cantorSumEmb :
    IsHeytingOrderCompactification cantorSumEmb :=
  ⟨⟨inferInstance, inferInstance, isTopOrderEmbedding_cantorSumEmb, denseRange_cantorSumEmb⟩,
    inferInstance⟩

/-- Bundled Heyting order-compactification of `CantorSum` with carrier `CantorDouble`. -/
@[expose] def cantorSumHeytingCompactification : HeytingOrderCompactification CantorSum where
  carrier := CantorDouble
  emb := cantorSumEmb
  isTopOrderEmbedding_emb := isTopOrderEmbedding_cantorSumEmb
  denseRange_emb := denseRange_cantorSumEmb

/-- `CantorSum` is order-zero-dimensional. -/
instance CantorSum.instIsOrderZeroDimensional : IsOrderZeroDimensional CantorSum :=
  isHeytingOrderCompactification_cantorSumEmb.isOrderZeroDimensional_domain

/-- `CantorSum` is H-order-zero-dimensional. -/
instance CantorSum.instIsHOrderZeroDimensional : IsHOrderZeroDimensional CantorSum :=
  isHOrderZeroDimensional_iff.mpr ⟨cantorSumHeytingCompactification⟩

/-- The right summand `Set.range CantorSum.inr` is clopen in `CantorSum`. -/
theorem isClopen_range_inr_cantorSum : IsClopen (Set.range CantorSum.inr) := by
  have h₁ : CantorSum.inl ⁻¹' Set.range CantorSum.inr = ∅ :=
    eq_empty_of_forall_notMem fun c ⟨d, hd⟩ ↦ CantorSum.inr_ne_inl d c hd
  have h₂ : CantorSum.inr ⁻¹' Set.range CantorSum.inr = Set.univ :=
    eq_univ_iff_forall.mpr fun d ↦ ⟨d, rfl⟩
  exact CantorSum.isClopen_iff.mpr ⟨h₁ ▸ isClopen_empty, h₂ ▸ isClopen_univ⟩

/-- Preimage under `CantorSum.inl` of the downward closure of `Set.range CantorSum.inr` equals
`CantorDense`. -/
theorem preimage_inl_lowerClosure_range_inr_cantorSum :
    CantorSum.inl ⁻¹' (lowerClosure (Set.range CantorSum.inr) : Set CantorSum) = CantorDense := by
  ext c
  simp only [mem_preimage, SetLike.mem_coe, mem_lowerClosure, CantorSum.le_iff]
  refine ⟨?_, fun hc ↦ ⟨CantorSum.inr ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, Or.inr ⟨⟨c, hc⟩, rfl, rfl⟩⟩⟩
  rintro ⟨_, ⟨d, rfl⟩, heq | ⟨d', hc, _⟩⟩
  · exact (CantorSum.inl_ne_inr c d heq).elim
  · exact (CantorSum.inl_inj.mp hc) ▸ d'.2

/-- `CantorSum` is not continuously ordered because `Set.range CantorSum.inr` is clopen while its
downward closure intersects the left summand in the non-open set `CantorDense`. -/
theorem not_isContinuouslyOrdered_cantorSum : ¬ IsContinuouslyOrdered CantorSum := fun hco ↦
  have ho := (hco.isOpen_lowerClosure isClopen_range_inr_cantorSum.isOpen).preimage
    CantorSum.continuous_inl
  not_isOpen_cantorDense (preimage_inl_lowerClosure_range_inr_cantorSum ▸ ho)

/-- `CantorSum` is H-order-zero-dimensional yet not E-order-zero-dimensional. -/
theorem not_isEOrderZeroDimensional_cantorSum : ¬ IsEOrderZeroDimensional CantorSum :=
  fun h ↦ not_isContinuouslyOrdered_cantorSum
    (@IsEOrderZeroDimensional.isContinuouslyOrdered _ _ _ h)

end Papers.arxiv_2512_22042
