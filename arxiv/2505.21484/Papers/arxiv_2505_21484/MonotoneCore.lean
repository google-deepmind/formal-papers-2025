module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.PNat
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Polish Monoids of Monotone Maps and Galois Pseudo-Inverses

Algebraic, topological, and order-theoretic foundations for monoids of order-preserving maps on
`ℕ+` in Appendix B (`\label{sec:related}`, lines 792--966 and 980--993) of Tom Hutchcroft,
Nicolas Monod, and Omer Tamuz, *A fixed-point theorem for face maps, or deletion-tolerant random
finite sets*, `arXiv:2505.21484v2` (`arXiv:2505.21484`; compiled source
`sums.tex`).

We construct the Polish topological monoid `PNatSelfMap`, its Polish submonoids `endLe`, `embLe`,
`epiLe`, and `endLeInfty`, the eventually-translation submonoids `endLeTr`, `epiLeTr`, and
`embLeTr`, the finite-range ideal `endLeFin`, the generators `monoFaceMap` and `monoCofaceMap`,
the truncations `truncApprox`, `waltzMap`, and the Galois pseudo-inverse `pseudoInv`
(Propositions B.3 and B.6, Corollary B.4, and `eq:intertwine`). All results in this module are
proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Function Set Topology

private theorem coe_le_coe_iff {a b : ℕ+} : (a : ℕ) ≤ (b : ℕ) ↔ a ≤ b := Iff.rfl
private theorem coe_lt_coe_iff {a b : ℕ+} : (a : ℕ) < (b : ℕ) ↔ a < b := Iff.rfl

/-! ## Ambient Polish Topological Monoid of Self-Maps of `ℕ+` -/

/-- Self-maps of `ℕ+`, forming a Polish topological monoid under composition and pointwise
convergence. -/
structure PNatSelfMap where
  /-- Underlying function `ℕ+ → ℕ+`. -/
  toFun : ℕ+ → ℕ+

instance instFunLikePNatSelfMap : FunLike PNatSelfMap ℕ+ ℕ+ :=
  { coe := PNatSelfMap.toFun, coe_injective := fun f g h ↦ by cases f; cases g; congr }

@[ext] theorem PNatSelfMap.ext {f g : PNatSelfMap} (h : ∀ n : ℕ+, f n = g n) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem PNatSelfMap.toFun_eq_coe (f : PNatSelfMap) : f.toFun = f := by rfl
@[simp, grind =] theorem PNatSelfMap.coe_mk (f : ℕ+ → ℕ+) : ⇑(PNatSelfMap.mk f) = f := by rfl

instance instOnePNatSelfMap : One PNatSelfMap where one := ⟨id⟩
instance instMulPNatSelfMap : Mul PNatSelfMap where mul f g := ⟨f ∘ g⟩
instance instMonoidPNatSelfMap : Monoid PNatSelfMap :=
  { mul_assoc := fun _ _ _ ↦ by rfl, one_mul := fun _ ↦ by rfl, mul_one := fun _ ↦ by rfl }

@[simp, grind =] theorem PNatSelfMap.one_apply (n : ℕ+) : (1 : PNatSelfMap) n = n := by rfl
@[simp, grind =] theorem PNatSelfMap.mul_apply (f g : PNatSelfMap) (n : ℕ+) :
    (f * g) n = f (g n) := by rfl
@[simp, grind =] theorem PNatSelfMap.pow_apply (f : PNatSelfMap) (m : ℕ) (n : ℕ+) :
    (f ^ m) n = (⇑f)^[m] n := by
  induction m generalizing n with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply, ih]; exact (Function.iterate_succ_apply' (⇑f) k n).symm

instance instPartialOrderPNatSelfMap : PartialOrder PNatSelfMap :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective
theorem PNatSelfMap.le_def {f g : PNatSelfMap} : f ≤ g ↔ ∀ n : ℕ+, f n ≤ g n := by rfl

instance instTopologicalSpacePNatSelfMap : TopologicalSpace PNatSelfMap :=
  TopologicalSpace.induced DFunLike.coe Pi.topologicalSpace

/-- Canonical homeomorphism between `PNatSelfMap` and the product space `ℕ+ → ℕ+`. -/
def pnatSelfMapHomeomorphPi : PNatSelfMap ≃ₜ (ℕ+ → ℕ+) :=
  { toFun := DFunLike.coe, invFun := PNatSelfMap.mk
    left_inv := fun _ ↦ by rfl, right_inv := fun _ ↦ by rfl
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }
theorem pnatSelfMapHomeomorphPi_def :
    (pnatSelfMapHomeomorphPi : PNatSelfMap → (ℕ+ → ℕ+)) = DFunLike.coe := by rfl
@[simp, grind =] theorem pnatSelfMapHomeomorphPi_apply (f : PNatSelfMap) (n : ℕ+) :
    pnatSelfMapHomeomorphPi f n = f n := by rfl
@[simp, grind =] theorem pnatSelfMapHomeomorphPi_symm_apply (f : ℕ+ → ℕ+) :
    pnatSelfMapHomeomorphPi.symm f = PNatSelfMap.mk f := by rfl

@[fun_prop] theorem PNatSelfMap.continuous_eval (n : ℕ+) : Continuous (fun f : PNatSelfMap ↦ f n) :=
  (continuous_apply n).comp pnatSelfMapHomeomorphPi.continuous
theorem PNatSelfMap.continuous_iff_eval {X : Type*} [TopologicalSpace X] {Φ : X → PNatSelfMap} :
    Continuous Φ ↔ ∀ n : ℕ+, Continuous (fun x ↦ Φ x n) :=
  continuous_induced_rng.trans continuous_pi_iff
private theorem isOpen_eval_eq (n y : ℕ+) : IsOpen {f : PNatSelfMap | f n = y} :=
  (isOpen_discrete {y}).preimage (PNatSelfMap.continuous_eval n)

instance instT2SpacePNatSelfMap : T2Space PNatSelfMap := pnatSelfMapHomeomorphPi.symm.t2Space
instance instPolishSpacePNatSelfMap : PolishSpace PNatSelfMap :=
  pnatSelfMapHomeomorphPi.isClosedEmbedding.polishSpace
instance instContinuousMulPNatSelfMap : ContinuousMul PNatSelfMap where
  continuous_mul := PNatSelfMap.continuous_iff_eval.mpr fun n ↦
    continuous_iff_continuousAt.mpr fun ⟨f₀, g₀⟩ ↦ by
      have hopen : IsOpen {p : PNatSelfMap × PNatSelfMap |
          p.1 (g₀ n) = f₀ (g₀ n) ∧ p.2 n = g₀ n} :=
        ((isOpen_eval_eq (g₀ n) (f₀ (g₀ n))).preimage continuous_fst).inter
          ((isOpen_eval_eq n (g₀ n)).preimage continuous_snd)
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hopen.mem_nhds ⟨rfl, rfl⟩] with p hp
      rw [PNatSelfMap.mul_apply, PNatSelfMap.mul_apply, hp.2, hp.1]

instance instFunLikeSubmonoidPNatSelfMap (S : Submonoid PNatSelfMap) : FunLike ↥S ℕ+ ℕ+ :=
  { coe := fun f ↦ ⇑(f : PNatSelfMap)
    coe_injective := fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h) }
private theorem submonoid_ext {S : Submonoid PNatSelfMap} {f g : ↥S} (h : ∀ n : ℕ+, f n = g n) :
    f = g := DFunLike.ext f g h
attribute [local ext] submonoid_ext

@[simp, grind =] theorem coe_submonoid_apply {S : Submonoid PNatSelfMap} (f : ↥S) (n : ℕ+) :
    (f : PNatSelfMap) n = f n := by rfl
theorem submonoid_one_apply (S : Submonoid PNatSelfMap) (n : ℕ+) : (1 : ↥S) n = n := by rfl
@[simp, grind =] theorem submonoid_mul_apply {S : Submonoid PNatSelfMap} (f g : ↥S) (n : ℕ+) :
    (f * g) n = f (g n) := by rfl
@[simp, grind =] theorem submonoid_inclusion_apply {S T : Submonoid PNatSelfMap} (h : S ≤ T)
    (f : ↥S) (n : ℕ+) : Submonoid.inclusion h f n = f n := by rfl

/-! ## Submonoids of Monotone Maps, Lattice Inclusions, and Polish Topologies -/

/-- The monoid $\mathrm{End}_\le(\mathbf{N})$ of all order-preserving maps `ℕ+ → ℕ+`. -/
def endLe : Submonoid PNatSelfMap :=
  { carrier := {f | Monotone f}, one_mem' := monotone_id, mul_mem' := fun hf hg ↦ hf.comp hg }
theorem endLe_def : (endLe : Set PNatSelfMap) = {f : PNatSelfMap | Monotone f} := by rfl
@[simp, grind =] theorem mem_endLe_iff {f : PNatSelfMap} : f ∈ endLe ↔ Monotone f := by rfl

/-- The submonoid $\mathrm{Emb}_\le(\mathbf{N})$ of injective order-preserving maps `ℕ+ → ℕ+`. -/
def embLe : Submonoid PNatSelfMap :=
  { carrier := {f | Monotone f ∧ Injective f}, one_mem' := ⟨monotone_id, injective_id⟩
    mul_mem' := fun hf hg ↦ ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩ }
theorem embLe_def :
    (embLe : Set PNatSelfMap) = {f : PNatSelfMap | Monotone f ∧ Injective f} := by rfl
@[simp, grind =] theorem mem_embLe_iff {f : PNatSelfMap} :
    f ∈ embLe ↔ Monotone f ∧ Injective f := by rfl
theorem mem_embLe_iff_strictMono {f : PNatSelfMap} : f ∈ embLe ↔ StrictMono f :=
  ⟨fun h ↦ (mem_embLe_iff.mp h).1.strictMono_of_injective (mem_embLe_iff.mp h).2,
   fun hs ↦ mem_embLe_iff.mpr ⟨hs.monotone, hs.injective⟩⟩
theorem id_le_of_mem_embLe {f : PNatSelfMap} (hf : f ∈ embLe) (n : ℕ+) : n ≤ f n := by
  have hs := mem_embLe_iff_strictMono.mp hf
  induction n with
  | one => exact one_le
  | succ k ih => exact PNat.add_one_le_iff.mpr (ih.trans_lt (hs (PNat.lt_add_one_iff.mpr le_rfl)))

/-- The submonoid $\mathrm{Epi}_\le(\mathbf{N})$ of surjective order-preserving maps `ℕ+ → ℕ+`. -/
def epiLe : Submonoid PNatSelfMap :=
  { carrier := {f | Monotone f ∧ Surjective f}, one_mem' := ⟨monotone_id, surjective_id⟩
    mul_mem' := fun hf hg ↦ ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩ }
theorem epiLe_def :
    (epiLe : Set PNatSelfMap) = {f : PNatSelfMap | Monotone f ∧ Surjective f} := by rfl
@[simp, grind =] theorem mem_epiLe_iff {f : PNatSelfMap} :
    f ∈ epiLe ↔ Monotone f ∧ Surjective f := by rfl
theorem epiLe_apply_one {f : PNatSelfMap} (hf : f ∈ epiLe) : f 1 = 1 := by
  obtain ⟨k, hk⟩ := (mem_epiLe_iff.mp hf).2 1
  exact le_antisymm (((mem_epiLe_iff.mp hf).1 one_le).trans_eq hk) one_le

theorem epiLe_apply_add_one {f : PNatSelfMap} (hf : f ∈ epiLe) (n : ℕ+) :
    f (n + 1) = f n ∨ f (n + 1) = f n + 1 := by
  obtain ⟨hm, hsurj⟩ := mem_epiLe_iff.mp hf
  have hle : f n ≤ f (n + 1) := hm (PNat.lt_add_one_iff.mpr le_rfl).le
  by_cases hEq : f (n + 1) = f n
  · exact Or.inl hEq
  · refine Or.inr (le_antisymm ?_ (PNat.add_one_le_iff.mpr (lt_of_le_of_ne hle (Ne.symm hEq))))
    by_contra hgt; obtain ⟨k, hk⟩ := hsurj (f n + 1)
    rcases le_or_gt k n with hkn | hnk
    · exact absurd ((hm hkn).trans_eq' hk) (not_le.mpr (PNat.lt_add_one_iff.mpr le_rfl))
    · exact absurd (hk ▸ hm (PNat.add_one_le_iff.mpr hnk)) hgt

theorem finite_preimage_singleton_of_mem_epiLe {f : PNatSelfMap} (hf : f ∈ epiLe) (y : ℕ+) :
    (⇑f ⁻¹' {y}).Finite := by
  obtain ⟨hm, hsurj⟩ := mem_epiLe_iff.mp hf; obtain ⟨m, hm_eq⟩ := hsurj (y + 1)
  refine ((finite_le_nat (m : ℕ)).preimage Subtype.coe_injective.injOn).subset fun n hn ↦ ?_
  have hn' : f n = y := hn; by_contra hmn; have hlt : (m : ℕ) < (n : ℕ) := not_le.mp hmn
  have := hm_eq ▸ hm (coe_le_coe_iff.mp hlt.le); rw [hn'] at this
  exact absurd this (not_le.mpr (PNat.lt_add_one_iff.mpr le_rfl))
theorem finite_preimage_of_mem_epiLe {f : PNatSelfMap} (hf : f ∈ epiLe) {s : Set ℕ+}
    (hs : s.Finite) : (⇑f ⁻¹' s).Finite := by
  rw [← biUnion_preimage_singleton]
  exact hs.biUnion fun y _ ↦ finite_preimage_singleton_of_mem_epiLe hf y

/-- The submonoid $\mathrm{End}_\le^\infty(\mathbf{N})$ of unbounded order-preserving maps
`ℕ+ → ℕ+`. -/
def endLeInfty : Submonoid PNatSelfMap where
  carrier := {f | Monotone f ∧ ∀ M : ℕ+, ∃ n : ℕ+, M ≤ f n}
  one_mem' := ⟨monotone_id, fun M ↦ ⟨M, le_rfl⟩⟩
  mul_mem' hf hg := ⟨hf.1.comp hg.1, fun M ↦
    let ⟨n₁, hn₁⟩ := hf.2 M; let ⟨n₂, hn₂⟩ := hg.2 n₁; ⟨n₂, hn₁.trans (hf.1 hn₂)⟩⟩
theorem endLeInfty_def : (endLeInfty : Set PNatSelfMap) =
    {f : PNatSelfMap | Monotone f ∧ ∀ M : ℕ+, ∃ n : ℕ+, M ≤ f n} := by rfl
@[simp, grind =] theorem mem_endLeInfty_iff {f : PNatSelfMap} :
    f ∈ endLeInfty ↔ Monotone f ∧ ∀ M : ℕ+, ∃ n : ℕ+, M ≤ f n := by rfl
theorem mem_endLeInfty_iff_tendsto {f : PNatSelfMap} :
    f ∈ endLeInfty ↔ Monotone f ∧ Tendsto f atTop atTop := by
  rw [mem_endLeInfty_iff, tendsto_atTop_atTop]
  exact and_congr_right fun hm ↦
    ⟨fun h M ↦ let ⟨N, hN⟩ := h M; ⟨N, fun n hn ↦ hN.trans (hm hn)⟩,
     fun h M ↦ let ⟨N, hN⟩ := h M; ⟨N, hN N le_rfl⟩⟩

/-- The submonoid $\mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N})$ of monotone maps `ℕ+ → ℕ+` that act
as integer translations `f n = n + k` for all sufficiently large `n`. -/
def endLeTr : Submonoid PNatSelfMap where
  carrier := {f | Monotone f ∧ ∃ N : ℕ+, ∃ k : ℤ, ∀ n : ℕ+, N ≤ n → (f n : ℤ) = (n : ℤ) + k}
  one_mem' := ⟨monotone_id, 1, 0, fun n _ ↦ by simp⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨N₁, k₁, h₁⟩ := hf.2; obtain ⟨N₂, k₂, h₂⟩ := hg.2
    let M : ℕ := max (N₂ : ℕ) (Int.toNat ((N₁ : ℤ) - k₂) + 1)
    refine ⟨hf.1.comp hg.1, ⟨M, by positivity⟩, k₂ + k₁, fun n hn ↦ ?_⟩
    have hn' : M ≤ (n : ℕ) := coe_le_coe_iff.mpr hn
    have hgn := h₂ n (coe_le_coe_iff.mp ((Nat.le_max_left _ _).trans hn'))
    have hn₁ : N₁ ≤ g n := coe_le_coe_iff.mp (by
      have : Int.toNat ((N₁ : ℤ) - k₂) + 1 ≤ (n : ℕ) := (Nat.le_max_right _ _).trans hn'; omega)
    change (f (g n) : ℤ) = (n : ℤ) + (k₂ + k₁); rw [h₁ (g n) hn₁, hgn, add_assoc]
theorem endLeTr_def : (endLeTr : Set PNatSelfMap) = {f : PNatSelfMap |
    Monotone f ∧ ∃ N : ℕ+, ∃ k : ℤ, ∀ n : ℕ+, N ≤ n → (f n : ℤ) = (n : ℤ) + k} := by rfl
@[simp, grind =] theorem mem_endLeTr_iff {f : PNatSelfMap} : f ∈ endLeTr ↔
    Monotone f ∧ ∃ N : ℕ+, ∃ k : ℤ, ∀ n : ℕ+, N ≤ n → (f n : ℤ) = (n : ℤ) + k := by rfl
theorem endLeTr_pos_bound {f : PNatSelfMap} {N : ℕ+} {k : ℤ}
    (h : ∀ n : ℕ+, N ≤ n → (f n : ℤ) = (n : ℤ) + k) : 1 ≤ (N : ℤ) + k := by
  have := h N le_rfl; have : (1 : ℤ) ≤ (f N : ℤ) := Nat.one_le_cast.mpr (f N).pos; omega
theorem endLeTr_offset_unique {f : PNatSelfMap} {N₁ N₂ : ℕ+} {k₁ k₂ : ℤ}
    (h₁ : ∀ n : ℕ+, N₁ ≤ n → (f n : ℤ) = (n : ℤ) + k₁)
    (h₂ : ∀ n : ℕ+, N₂ ≤ n → (f n : ℤ) = (n : ℤ) + k₂) : k₁ = k₂ := by
  have := h₁ (max N₁ N₂) (le_max_left _ _); have := h₂ (max N₁ N₂) (le_max_right _ _); omega

/-- The submonoid $\mathrm{Epi}_\le^{\mathrm{tr}}(\mathbf{N}) =
\mathrm{Epi}_\le(\mathbf{N}) \cap \mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N})$. -/
def epiLeTr : Submonoid PNatSelfMap := epiLe ⊓ endLeTr
theorem epiLeTr_def : epiLeTr = epiLe ⊓ endLeTr := by rfl
@[simp, grind =] theorem mem_epiLeTr_iff {f : PNatSelfMap} :
    f ∈ epiLeTr ↔ f ∈ epiLe ∧ f ∈ endLeTr := by rfl

/-- The submonoid $\mathrm{Emb}_\le^{\mathrm{tr}}(\mathbf{N}) =
\mathrm{Emb}_\le(\mathbf{N}) \cap \mathrm{End}_\le^{\mathrm{tr}}(\mathbf{N})$. -/
def embLeTr : Submonoid PNatSelfMap := embLe ⊓ endLeTr
theorem embLeTr_def : embLeTr = embLe ⊓ endLeTr := by rfl
@[simp, grind =] theorem mem_embLeTr_iff {f : PNatSelfMap} :
    f ∈ embLeTr ↔ f ∈ embLe ∧ f ∈ endLeTr := by rfl

/-- The subsemigroup $\mathrm{End}_\le^{\mathrm{fin}}(\mathbf{N})$ of order-preserving maps
`ℕ+ → ℕ+` with finite image. -/
def endLeFin : Subsemigroup PNatSelfMap :=
  { carrier := {f | Monotone f ∧ (range f).Finite}
    mul_mem' := fun {f g} hf hg ↦ ⟨hf.1.comp hg.1, hf.2.subset (range_comp_subset_range g f)⟩ }
theorem endLeFin_def :
    (endLeFin : Set PNatSelfMap) = {f : PNatSelfMap | Monotone f ∧ (range f).Finite} := by rfl
@[simp, grind =] theorem mem_endLeFin_iff {f : PNatSelfMap} :
    f ∈ endLeFin ↔ Monotone f ∧ (range f).Finite := by rfl

theorem mem_endLeFin_iff_not_mem_endLeInfty {f : PNatSelfMap} (hf : f ∈ endLe) :
    f ∈ endLeFin ↔ f ∉ endLeInfty := by
  rw [mem_endLeFin_iff, mem_endLeInfty_iff]
  refine ⟨fun ⟨_, hfin⟩ ⟨_, hunbdd⟩ ↦ ?_, fun hnot ↦ ⟨mem_endLe_iff.mp hf, ?_⟩⟩
  · obtain ⟨B, hB⟩ := hfin.bddAbove; obtain ⟨n, hn⟩ := hunbdd (B + 1)
    exact absurd (hn.trans (hB ⟨n, rfl⟩)) (not_le.mpr (PNat.lt_add_one_iff.mpr le_rfl))
  · push Not at hnot; obtain ⟨M, hM⟩ := hnot (mem_endLe_iff.mp hf)
    refine ((finite_le_nat (M : ℕ)).preimage Subtype.coe_injective.injOn).subset ?_
    rintro _ ⟨n, rfl⟩; exact coe_le_coe_iff.mpr (hM n).le
theorem endLeFin_ideal {f g : PNatSelfMap} (hf : f ∈ endLe) (hg : g ∈ endLeFin) :
    f * g ∈ endLeFin ∧ g * f ∈ endLeFin := by
  rw [mem_endLe_iff] at hf; rw [mem_endLeFin_iff, mem_endLeFin_iff]
  obtain ⟨hgm, hgf⟩ := mem_endLeFin_iff.mp hg
  refine ⟨⟨hf.comp hgm, ?_⟩, ⟨hgm.comp hf, hgf.subset (range_comp_subset_range f g)⟩⟩
  change (range (⇑f ∘ ⇑g)).Finite; rw [range_comp]; exact hgf.image f

theorem embLe_le_endLeInfty : embLe ≤ endLeInfty := fun _ hf ↦
  mem_endLeInfty_iff.mpr ⟨(mem_embLe_iff.mp hf).1, fun M ↦ ⟨M, id_le_of_mem_embLe hf M⟩⟩
theorem epiLe_le_endLeInfty : epiLe ≤ endLeInfty := fun _ hf ↦
  mem_endLeInfty_iff.mpr ⟨(mem_epiLe_iff.mp hf).1,
    fun M ↦ let ⟨n, hn⟩ := (mem_epiLe_iff.mp hf).2 M; ⟨n, hn.symm.le⟩⟩
theorem endLeInfty_le_endLe : endLeInfty ≤ endLe := fun _ hf ↦
  mem_endLe_iff.mpr (mem_endLeInfty_iff.mp hf).1
theorem endLeTr_le_endLeInfty : endLeTr ≤ endLeInfty := fun f hf ↦ by
  obtain ⟨hm, N, k, hk⟩ := mem_endLeTr_iff.mp hf; refine mem_endLeInfty_iff.mpr ⟨hm, fun M ↦ ?_⟩
  let mNat : ℕ := max (N : ℕ) (Int.toNat ((M : ℤ) - k) + 1)
  let m : ℕ+ := ⟨mNat, by positivity⟩; have hm_coe : (m : ℕ) = mNat := rfl
  refine ⟨m, coe_le_coe_iff.mp ?_⟩
  have hval : ((f m : ℕ) : ℤ) = (m : ℤ) + k := hk m (coe_le_coe_iff.mp (Nat.le_max_left _ _))
  have : Int.toNat ((M : ℤ) - k) + 1 ≤ mNat := Nat.le_max_right _ _
  rw [hm_coe] at hval; omega
theorem endLeTr_le_endLe : endLeTr ≤ endLe := endLeTr_le_endLeInfty.trans endLeInfty_le_endLe
theorem epiLeTr_le_epiLe : epiLeTr ≤ epiLe := inf_le_left
theorem embLeTr_le_embLe : embLeTr ≤ embLe := inf_le_left

private theorem endLe_eq_iInter :
    (endLe : Set PNatSelfMap) = ⋂ p : ℕ+ × ℕ+, {f : PNatSelfMap | p.1 ≤ p.2 → f p.1 ≤ f p.2} := by
  ext f; simp [Monotone]
theorem isClosed_endLe : IsClosed (endLe : Set PNatSelfMap) := endLe_eq_iInter ▸
  isClosed_iInter fun p ↦ (isClosed_discrete {q : ℕ+ × ℕ+ | p.1 ≤ p.2 → q.1 ≤ q.2}).preimage
    ((PNatSelfMap.continuous_eval p.1).prodMk (PNatSelfMap.continuous_eval p.2))
private theorem isGδ_endLe : IsGδ (endLe : Set PNatSelfMap) := endLe_eq_iInter ▸
  IsGδ.iInter_of_isOpen fun p ↦ (isOpen_discrete {q : ℕ+ × ℕ+ | p.1 ≤ p.2 → q.1 ≤ q.2}).preimage
    ((PNatSelfMap.continuous_eval p.1).prodMk (PNatSelfMap.continuous_eval p.2))

theorem isClosed_embLe : IsClosed (embLe : Set PNatSelfMap) := by
  have hEq : (embLe : Set PNatSelfMap) =
      ⋂ p : ℕ+ × ℕ+, {f : PNatSelfMap | p.1 < p.2 → f p.1 < f p.2} := by
    ext f; simp only [SetLike.mem_coe, mem_embLe_iff_strictMono, StrictMono, mem_iInter,
      mem_ofPred_eq, Prod.forall]
  exact hEq ▸ isClosed_iInter fun p ↦
    (isClosed_discrete {q : ℕ+ × ℕ+ | p.1 < p.2 → q.1 < q.2}).preimage
      ((PNatSelfMap.continuous_eval p.1).prodMk (PNatSelfMap.continuous_eval p.2))
theorem isGδ_epiLe : IsGδ (epiLe : Set PNatSelfMap) := by
  have hEq : (epiLe : Set PNatSelfMap) =
      (endLe : Set PNatSelfMap) ∩ ⋂ y : ℕ+, ⋃ x : ℕ+, {f : PNatSelfMap | f x = y} := by
    ext f; simp [Surjective]
  exact hEq ▸ isGδ_endLe.inter
    (IsGδ.iInter_of_isOpen fun y ↦ isOpen_iUnion fun x ↦ isOpen_eval_eq x y)
theorem isGδ_endLeInfty : IsGδ (endLeInfty : Set PNatSelfMap) := by
  have hEq : (endLeInfty : Set PNatSelfMap) =
      (endLe : Set PNatSelfMap) ∩ ⋂ M : ℕ+, ⋃ n : ℕ+, {f : PNatSelfMap | M ≤ f n} := by ext f; simp
  exact hEq ▸ isGδ_endLe.inter (IsGδ.iInter_of_isOpen fun M ↦ isOpen_iUnion fun n ↦
    (isOpen_discrete {k : ℕ+ | M ≤ k}).preimage (PNatSelfMap.continuous_eval n))

instance instPolishSpaceEndLe : PolishSpace ↥endLe := isClosed_endLe.polishSpace
instance instPolishSpaceEmbLe : PolishSpace ↥embLe := isClosed_embLe.polishSpace
instance instPolishSpaceEpiLe : PolishSpace ↥epiLe := isGδ_epiLe.polishSpace
instance instPolishSpaceEndLeInfty : PolishSpace ↥endLeInfty := isGδ_endLeInfty.polishSpace
theorem continuousMul_polishSubmonoids :
    ContinuousMul ↥endLe ∧ ContinuousMul ↥embLe ∧
      ContinuousMul ↥epiLe ∧ ContinuousMul ↥endLeInfty :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-! ## Simplicial Face and Coface Maps, Truncation Density, and the Waltz Map -/

/-- The monotone surjective face map $s_i : \mathbb{N}_+ \to \mathbb{N}_+$, keeping `n ≤ i`
unchanged and sending `n ≥ i + 1` to `n - 1`. -/
def monoFaceMap (i : ℕ+) : PNatSelfMap where
  toFun n := if h : n ≤ i then n else ⟨(n : ℕ) - 1,
    Nat.sub_pos_of_lt (Subtype.coe_lt_coe.mpr ((one_le : 1 ≤ i).trans_lt (not_le.mp h)))⟩
theorem monoFaceMap_def (i : ℕ+) : monoFaceMap i = ⟨fun n ↦ if h : n ≤ i then n else
    ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt
      (Subtype.coe_lt_coe.mpr ((one_le : 1 ≤ i).trans_lt (not_le.mp h)))⟩⟩ := by rfl
@[simp, grind =] theorem coe_monoFaceMap_apply (i n : ℕ+) :
    ((monoFaceMap i n : ℕ+) : ℕ) = if n ≤ i then (n : ℕ) else (n : ℕ) - 1 := by
  by_cases h : n ≤ i <;> simp [monoFaceMap_def, h]
@[simp, grind =] theorem monoFaceMap_apply_of_le {i n : ℕ+} (h : n ≤ i) : monoFaceMap i n = n :=
  PNat.eq (by simp [coe_monoFaceMap_apply, h])
@[simp, grind =] theorem monoFaceMap_apply_add_one_of_le {i m : ℕ+} (h : i ≤ m) :
    monoFaceMap i (m + 1) = m := PNat.eq (by
  simp [coe_monoFaceMap_apply, not_le.mpr (h.trans_lt (PNat.lt_add_one_iff.mpr le_rfl))])

theorem monoFaceMap_mem_epiLeTr (i : ℕ+) : monoFaceMap i ∈ epiLeTr := by
  have hmono : Monotone (monoFaceMap i) := fun m n hmn ↦ by
    rw [← coe_le_coe_iff, coe_monoFaceMap_apply, coe_monoFaceMap_apply]
    simp only [← coe_le_coe_iff]
    have := m.pos; have := n.pos; have := coe_le_coe_iff.mpr hmn; split_ifs <;> omega
  refine mem_epiLeTr_iff.mpr ⟨mem_epiLe_iff.mpr ⟨hmono, fun y ↦ ?_⟩,
    mem_endLeTr_iff.mpr ⟨hmono, i + 1, -1, fun n hn ↦ ?_⟩⟩
  · by_cases hy : y ≤ i
    · exact ⟨y, monoFaceMap_apply_of_le hy⟩
    · exact ⟨y + 1, monoFaceMap_apply_add_one_of_le (not_le.mp hy).le⟩
  · have hnot : ¬(n ≤ i) := not_le.mpr ((PNat.lt_add_one_iff.mpr le_rfl).trans_le hn)
    have := n.pos; have hc := coe_monoFaceMap_apply i n; simp only [hnot, ↓reduceIte] at hc; omega

/-- Bundled element `monoFaceMap i` in `↥epiLeTr`. -/
def monoFaceMapTr (i : ℕ+) : ↥epiLeTr := ⟨monoFaceMap i, monoFaceMap_mem_epiLeTr i⟩
@[simp, grind =] theorem coe_monoFaceMapTr (i : ℕ+) :
    (monoFaceMapTr i : PNatSelfMap) = monoFaceMap i := by rfl
/-- Bundled element `monoFaceMap i` in `↥endLeInfty`. -/
def monoFaceMapInfty (i : ℕ+) : ↥endLeInfty :=
  ⟨monoFaceMap i, epiLe_le_endLeInfty (mem_epiLeTr_iff.mp (monoFaceMap_mem_epiLeTr i)).1⟩
@[simp, grind =] theorem coe_monoFaceMapInfty (i : ℕ+) :
    (monoFaceMapInfty i : PNatSelfMap) = monoFaceMap i := by rfl

/-- The monotone injective coface map $t_i : \mathbb{N}_+ \to \mathbb{N}_+$, keeping `n < i`
unchanged and sending `n ≥ i` to `n + 1`. -/
def monoCofaceMap (i : ℕ+) : PNatSelfMap where toFun n := if n < i then n else n + 1
theorem monoCofaceMap_def (i : ℕ+) :
    monoCofaceMap i = ⟨fun n ↦ if n < i then n else n + 1⟩ := by rfl
theorem monoCofaceMap_apply (i n : ℕ+) : monoCofaceMap i n = if n < i then n else n + 1 := by rfl
@[simp, grind =] theorem coe_monoCofaceMap_apply (i n : ℕ+) :
    ((monoCofaceMap i n : ℕ+) : ℕ) = if n < i then (n : ℕ) else (n : ℕ) + 1 := by
  rw [monoCofaceMap_apply]; split_ifs <;> rfl
@[simp, grind =] theorem monoCofaceMap_apply_of_lt {i n : ℕ+} (h : n < i) : monoCofaceMap i n = n :=
  by rw [monoCofaceMap_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
@[simp, grind =] theorem monoCofaceMap_apply_of_le {i n : ℕ+} (h : i ≤ n) :
    monoCofaceMap i n = n + 1 := by
  rw [monoCofaceMap_apply, ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_lt.mpr h)]
theorem coe_monoCofaceMap_one_pow_apply (m : ℕ) (n : ℕ+) :
    (((monoCofaceMap 1 ^ m) n : ℕ+) : ℕ) = (n : ℕ) + m := by
  induction m with
  | zero => rw [pow_zero, PNatSelfMap.one_apply, Nat.add_zero]
  | succ k ih =>
      rw [pow_succ', PNatSelfMap.mul_apply, monoCofaceMap_apply_of_le one_le, PNat.add_coe,
        PNat.val_ofNat, ih]; omega

theorem monoCofaceMap_mem_embLeTr (i : ℕ+) : monoCofaceMap i ∈ embLeTr := by
  have hsm : StrictMono (monoCofaceMap i) := fun m n hmn ↦ by
    rw [← coe_lt_coe_iff, coe_monoCofaceMap_apply, coe_monoCofaceMap_apply]
    simp only [← coe_lt_coe_iff]; have := coe_lt_coe_iff.mpr hmn; split_ifs <;> omega
  refine mem_embLeTr_iff.mpr ⟨mem_embLe_iff_strictMono.mpr hsm,
    mem_endLeTr_iff.mpr ⟨hsm.monotone, i, 1, fun n hn ↦ ?_⟩⟩
  rw [monoCofaceMap_apply_of_le hn]; simp

/-- Bundled element `monoCofaceMap i` in `↥embLeTr`. -/
def monoCofaceMapTr (i : ℕ+) : ↥embLeTr := ⟨monoCofaceMap i, monoCofaceMap_mem_embLeTr i⟩
@[simp, grind =] theorem coe_monoCofaceMapTr (i : ℕ+) :
    (monoCofaceMapTr i : PNatSelfMap) = monoCofaceMap i := by rfl
/-- Bundled element `monoCofaceMap i` in `↥endLeInfty`. -/
def monoCofaceMapInfty (i : ℕ+) : ↥endLeInfty :=
  ⟨monoCofaceMap i, embLe_le_endLeInfty (mem_embLeTr_iff.mp (monoCofaceMap_mem_embLeTr i)).1⟩
@[simp, grind =] theorem coe_monoCofaceMapInfty (i : ℕ+) :
    (monoCofaceMapInfty i : PNatSelfMap) = monoCofaceMap i := by rfl

theorem monoFaceMap_mul_monoFaceMap {i j : ℕ+} (hij : i ≤ j) :
    monoFaceMap j * monoFaceMap i = monoFaceMap i * monoFaceMap (j + 1) := by
  ext n; apply PNat.eq; have := n.pos; have := coe_le_coe_iff.mpr hij
  simp only [PNatSelfMap.mul_apply, coe_monoFaceMap_apply, ← coe_le_coe_iff, PNat.add_coe,
    PNat.val_ofNat]; split_ifs <;> omega
theorem monoCofaceMap_mul_monoCofaceMap {i j : ℕ+} (hij : i ≤ j) :
    monoCofaceMap i * monoCofaceMap j = monoCofaceMap (j + 1) * monoCofaceMap i := by
  ext n; apply PNat.eq; have := coe_le_coe_iff.mpr hij
  simp only [PNatSelfMap.mul_apply, coe_monoCofaceMap_apply, ← coe_lt_coe_iff, PNat.add_coe,
    PNat.val_ofNat]; split_ifs <;> omega
@[simp, grind =] theorem monoFaceMap_mul_monoCofaceMap_self (i : ℕ+) :
    monoFaceMap i * monoCofaceMap i = 1 := by
  ext n; apply PNat.eq
  simp only [PNatSelfMap.mul_apply, PNatSelfMap.one_apply, coe_monoFaceMap_apply,
    coe_monoCofaceMap_apply, ← coe_le_coe_iff, ← coe_lt_coe_iff]; split_ifs <;> omega
@[simp, grind =] theorem monoFaceMap_mul_monoCofaceMap_add_one (i : ℕ+) :
    monoFaceMap i * monoCofaceMap (i + 1) = 1 := by
  ext n; apply PNat.eq
  simp only [PNatSelfMap.mul_apply, PNatSelfMap.one_apply, coe_monoFaceMap_apply,
    coe_monoCofaceMap_apply, ← coe_le_coe_iff, ← coe_lt_coe_iff, PNat.add_coe, PNat.val_ofNat]
  split_ifs <;> omega
theorem monoFaceMap_add_one_mul_monoCofaceMap_of_le {i j : ℕ+} (hji : j ≤ i) :
    monoFaceMap (i + 1) * monoCofaceMap j = monoCofaceMap j * monoFaceMap i := by
  ext n; apply PNat.eq; have := n.pos; have := coe_le_coe_iff.mpr hji
  simp only [PNatSelfMap.mul_apply, coe_monoFaceMap_apply, coe_monoCofaceMap_apply,
    ← coe_le_coe_iff, ← coe_lt_coe_iff, PNat.add_coe, PNat.val_ofNat]; split_ifs <;> omega
theorem monoFaceMap_mul_monoCofaceMap_add_one_of_lt {i j : ℕ+} (hij : i < j) :
    monoFaceMap i * monoCofaceMap (j + 1) = monoCofaceMap j * monoFaceMap i := by
  ext n; apply PNat.eq; have := n.pos; have := coe_lt_coe_iff.mpr hij
  simp only [PNatSelfMap.mul_apply, coe_monoFaceMap_apply, coe_monoCofaceMap_apply,
    ← coe_le_coe_iff, ← coe_lt_coe_iff, PNat.add_coe, PNat.val_ofNat]; split_ifs <;> omega

theorem mul_monoCofaceMap_one_pow {f : PNatSelfMap} {N : ℕ+} {k : ℤ}
    (hf : ∀ n : ℕ+, N ≤ n → (f n : ℤ) = (n : ℤ) + k) {m : ℕ} (hm : (N : ℤ) - 1 ≤ (m : ℤ)) :
    0 ≤ (m : ℤ) + k ∧ f * monoCofaceMap 1 ^ m = monoCofaceMap 1 ^ Int.toNat ((m : ℤ) + k) := by
  have hpos : 1 ≤ (N : ℤ) + k := endLeTr_pos_bound hf
  refine ⟨by omega, ?_⟩; ext n; apply PNat.eq
  rw [PNatSelfMap.mul_apply, coe_monoCofaceMap_one_pow_apply]; have := n.pos
  have hval := hf ((monoCofaceMap 1 ^ m) n) (by
    rw [← coe_le_coe_iff, coe_monoCofaceMap_one_pow_apply]; omega)
  rw [coe_monoCofaceMap_one_pow_apply] at hval; omega

/-- Linear-tail truncation approximation $f_N$ of `f : PNatSelfMap`, agreeing with `f` on `n ≤ N`
and extending with unit slope `f N + n - N` for `n ≥ N + 1`. -/
def truncApprox (f : PNatSelfMap) (N : ℕ+) : PNatSelfMap where
  toFun n := if n ≤ N then f n else ⟨(f N : ℕ) + ((n : ℕ) - (N : ℕ)), Nat.add_pos_left (f N).pos _⟩
theorem truncApprox_def (f : PNatSelfMap) (N : ℕ+) : truncApprox f N =
    ⟨fun n ↦ if n ≤ N then f n
      else ⟨(f N : ℕ) + ((n : ℕ) - (N : ℕ)), Nat.add_pos_left (f N).pos _⟩⟩ := by rfl
@[simp, grind =] theorem coe_truncApprox_apply (f : PNatSelfMap) (N n : ℕ+) :
    ((truncApprox f N n : ℕ+) : ℕ) =
      if n ≤ N then (f n : ℕ) else (f N : ℕ) + ((n : ℕ) - (N : ℕ)) := by
  by_cases h : n ≤ N <;> simp [truncApprox_def, h]
@[simp, grind =] theorem truncApprox_apply_of_le (f : PNatSelfMap) {N n : ℕ+} (h : n ≤ N) :
    truncApprox f N n = f n := PNat.eq (by simp [coe_truncApprox_apply, h])
theorem zcoe_truncApprox_apply_of_ge (f : PNatSelfMap) {N n : ℕ+} (h : N ≤ n) :
    ((truncApprox f N n : ℕ+) : ℤ) = (n : ℤ) + ((f N : ℤ) - (N : ℤ)) := by
  have := coe_le_coe_iff.mpr h; have hc := coe_truncApprox_apply f N n
  by_cases hle : n ≤ N
  · cases le_antisymm hle h; simp
  · simp only [hle, ↓reduceIte] at hc; omega

theorem truncApprox_mem_endLeTr {f : PNatSelfMap} (hf : f ∈ endLe) (N : ℕ+) :
    truncApprox f N ∈ endLeTr := by
  have hm_f : Monotone f := mem_endLe_iff.mp hf
  refine mem_endLeTr_iff.mpr ⟨fun m n hmn ↦ ?_, N, (f N : ℤ) - (N : ℤ),
    fun n hn ↦ zcoe_truncApprox_apply_of_ge f hn⟩
  rw [← coe_le_coe_iff, coe_truncApprox_apply, coe_truncApprox_apply]
  have := coe_le_coe_iff.mpr hmn
  by_cases hm : m ≤ N <;> by_cases hn : n ≤ N
  · simp only [hm, hn, ↓reduceIte]; exact coe_le_coe_iff.mpr (hm_f hmn)
  · have := coe_le_coe_iff.mpr (hm_f hm); simp [hm, hn]; omega
  · exact absurd (hmn.trans hn) hm
  · simp [hm, hn]; omega
theorem truncApprox_mem_embLeTr {f : PNatSelfMap} (hf : f ∈ embLe) (N : ℕ+) :
    truncApprox f N ∈ embLeTr := by
  have hs := mem_embLe_iff_strictMono.mp hf
  refine mem_embLeTr_iff.mpr ⟨mem_embLe_iff_strictMono.mpr fun m n hmn ↦ ?_,
    truncApprox_mem_endLeTr (mem_endLe_iff.mpr hs.monotone) N⟩
  rw [← coe_lt_coe_iff, coe_truncApprox_apply, coe_truncApprox_apply]
  have := coe_lt_coe_iff.mpr hmn
  by_cases hm : m ≤ N <;> by_cases hn : n ≤ N
  · simp only [hm, hn, ↓reduceIte]; exact coe_lt_coe_iff.mpr (hs hmn)
  · have := coe_le_coe_iff.mpr (hs.monotone hm); have := coe_lt_coe_iff.mpr (not_le.mp hn)
    simp [hm, hn]; omega
  · exact absurd (hmn.le.trans hn) hm
  · have := coe_lt_coe_iff.mpr (not_le.mp hm); simp [hm, hn]; omega
theorem truncApprox_mem_epiLeTr {f : PNatSelfMap} (hf : f ∈ epiLe) (N : ℕ+) :
    truncApprox f N ∈ epiLeTr := by
  obtain ⟨hm_f, hsurj⟩ := mem_epiLe_iff.mp hf
  have htr := truncApprox_mem_endLeTr (mem_endLe_iff.mpr hm_f) N
  refine mem_epiLeTr_iff.mpr ⟨mem_epiLe_iff.mpr ⟨(mem_endLeTr_iff.mp htr).1, fun y ↦ ?_⟩, htr⟩
  rcases le_or_gt y (f N) with hy | hy
  · obtain ⟨m, hm⟩ := hsurj y
    rcases le_or_gt m N with hmN | hNm
    · exact ⟨m, (truncApprox_apply_of_le f hmN).trans hm⟩
    · exact ⟨N, (truncApprox_apply_of_le f le_rfl).trans
        (le_antisymm ((hm_f hNm.le).trans_eq hm) hy)⟩
  · have hy' := coe_lt_coe_iff.mpr hy
    let n : ℕ+ := ⟨(N : ℕ) + ((y : ℕ) - (f N : ℕ)), Nat.add_pos_left N.pos _⟩
    have hNn : ¬(n ≤ N) := by rw [← coe_le_coe_iff]; change ¬((N : ℕ) + _ ≤ (N : ℕ)); omega
    refine ⟨n, PNat.eq ?_⟩
    rw [coe_truncApprox_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hNn]
    change (f N : ℕ) + (((N : ℕ) + ((y : ℕ) - (f N : ℕ))) - (N : ℕ)) = (y : ℕ); omega

theorem tendsto_truncApprox (f : PNatSelfMap) :
    Tendsto (fun N : ℕ+ ↦ truncApprox f N) atTop (𝓝 f) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; intro n
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop n] with N hN; exact (truncApprox_apply_of_le f hN).symm
private theorem denseRange_inclusion_of_trunc {S T : Submonoid PNatSelfMap} (h : S ≤ T)
    (htr : ∀ f ∈ T, ∀ N : ℕ+, truncApprox f N ∈ S) : DenseRange (Submonoid.inclusion h) := fun f ↦
  mem_closure_of_tendsto (tendsto_subtype_rng.mpr (tendsto_truncApprox f.1))
    (Eventually.of_forall fun N ↦ ⟨⟨truncApprox f.1 N, htr f.1 f.2 N⟩, rfl⟩)
theorem denseRange_inclusion_epiLeTr_epiLe : DenseRange (Submonoid.inclusion epiLeTr_le_epiLe) :=
  denseRange_inclusion_of_trunc _ fun _ ↦ truncApprox_mem_epiLeTr
theorem denseRange_inclusion_embLeTr_embLe : DenseRange (Submonoid.inclusion embLeTr_le_embLe) :=
  denseRange_inclusion_of_trunc _ fun _ ↦ truncApprox_mem_embLeTr
theorem denseRange_inclusion_endLeTr_endLe : DenseRange (Submonoid.inclusion endLeTr_le_endLe) :=
  denseRange_inclusion_of_trunc _ fun _ ↦ truncApprox_mem_endLeTr
theorem denseRange_inclusion_endLeTr_endLeInfty :
    DenseRange (Submonoid.inclusion endLeTr_le_endLeInfty) :=
  denseRange_inclusion_of_trunc _ fun _ hf ↦ truncApprox_mem_endLeTr (endLeInfty_le_endLe hf)

private def waltzRaw (n : ℕ+) : ℕ+ :=
  ⟨if (n : ℕ) % 3 = 0 then 2 * (n : ℕ) / 3 else 2 * ((n : ℕ) / 3) + 1, by
    have := n.pos; split_ifs <;> omega⟩
@[simp] private theorem coe_waltzRaw (n : ℕ+) :
    (waltzRaw n : ℕ) = if (n : ℕ) % 3 = 0 then 2 * (n : ℕ) / 3 else 2 * ((n : ℕ) / 3) + 1 := by rfl
private theorem waltzRaw_mem_epiLe : PNatSelfMap.mk waltzRaw ∈ epiLe := by
  refine mem_epiLe_iff.mpr ⟨fun m n hmn ↦ ?_, fun y ↦ ?_⟩
  · rw [← coe_le_coe_iff, PNatSelfMap.coe_mk, coe_waltzRaw, coe_waltzRaw]
    have := coe_le_coe_iff.mpr hmn; split_ifs <;> omega
  · rcases Nat.even_or_odd (y : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : 0 < k := by have := y.pos; omega
      let n : ℕ+ := ⟨3 * k, by omega⟩; have hn : (n : ℕ) = 3 * k := rfl
      refine ⟨n, PNat.eq ?_⟩; rw [PNatSelfMap.coe_mk, coe_waltzRaw, hn]; split_ifs <;> omega
    · let n : ℕ+ := ⟨3 * k + 1, by omega⟩; have hn : (n : ℕ) = 3 * k + 1 := rfl
      refine ⟨n, PNat.eq ?_⟩; rw [PNatSelfMap.coe_mk, coe_waltzRaw, hn]; split_ifs <;> omega

/-- The Waltz map $w \in \mathrm{Epi}_\le(\mathbf{N})$ sending multiples of `3` to `2n / 3` and
other positive integers to `2 ⌊n / 3⌋ + 1`. -/
def waltzMap : ↥epiLe := ⟨PNatSelfMap.mk waltzRaw, waltzRaw_mem_epiLe⟩
@[simp, grind =] theorem coe_waltzMap_apply (n : ℕ+) :
    (waltzMap n : ℕ) = if (n : ℕ) % 3 = 0 then 2 * (n : ℕ) / 3 else 2 * ((n : ℕ) / 3) + 1 := by rfl
theorem waltzMap_def : (fun n : ℕ+ ↦ (waltzMap n : ℕ)) =
    fun n : ℕ+ ↦ if (n : ℕ) % 3 = 0 then 2 * (n : ℕ) / 3 else 2 * ((n : ℕ) / 3) + 1 := by rfl
theorem even_waltzMap_iff (n : ℕ+) : Even (waltzMap n : ℕ) ↔ 3 ∣ (n : ℕ) := by
  rw [coe_waltzMap_apply, Nat.dvd_iff_mod_eq_zero, Nat.even_iff]; split_ifs <;> omega

/-! ## Galois Pseudo-Inverse on $\mathrm{End}_\le^\infty(\mathbf{N})$ -/

private theorem exists_succPNat_ge (f : ↥endLeInfty) (x : ℕ+) :
    ∃ k : ℕ, x ≤ f (Nat.succPNat k) := by
  obtain ⟨n, hn⟩ := (mem_endLeInfty_iff.mp f.2).2 x
  have hEq : Nat.succPNat ((n : ℕ) - 1) = n :=
    PNat.eq (by have := n.pos; simp [Nat.succPNat]; omega)
  exact ⟨(n : ℕ) - 1, hEq.symm ▸ hn⟩
private def pseudoInvFun (f : ↥endLeInfty) (x : ℕ+) : ℕ+ :=
  Nat.succPNat (Nat.find (exists_succPNat_ge f x))
private theorem pseudoInvFun_le_iff (f : ↥endLeInfty) (x y : ℕ+) :
    pseudoInvFun f x ≤ y ↔ x ≤ f y := by
  dsimp [pseudoInvFun]
  refine ⟨fun h ↦ (Nat.find_spec (exists_succPNat_ge f x)).trans ((mem_endLeInfty_iff.mp f.2).1 h),
    fun hxy ↦ ?_⟩
  have hy : Nat.succPNat ((y : ℕ) - 1) = y :=
    PNat.eq (by have := y.pos; simp [Nat.succPNat]; omega)
  rw [← hy]; exact Nat.succPNat_mono (Nat.find_min' (exists_succPNat_ge f x) (hy.symm ▸ hxy))
private theorem pseudoInvFun_mem_endLeInfty (f : ↥endLeInfty) :
    PNatSelfMap.mk (pseudoInvFun f) ∈ endLeInfty := by
  refine mem_endLeInfty_iff.mpr ⟨fun x₁ x₂ hx ↦ ?_, fun M ↦ ⟨f M + 1, ?_⟩⟩
  · exact (pseudoInvFun_le_iff f x₁ (pseudoInvFun f x₂)).mpr
      (hx.trans ((pseudoInvFun_le_iff f x₂ (pseudoInvFun f x₂)).mp le_rfl))
  · by_contra hlt
    exact absurd ((pseudoInvFun_le_iff f (f M + 1) M).mp (not_le.mp hlt).le)
      (not_le.mpr (PNat.lt_add_one_iff.mpr le_rfl))

/-- The Galois pseudo-inverse $f^- \in \mathrm{End}_\le^\infty(\mathbf{N})$ defined by
$f^-(x) = \min\{y \in \mathbb{N}_+ : x \le f(y)\}$. -/
def pseudoInv (f : ↥endLeInfty) : ↥endLeInfty :=
  ⟨PNatSelfMap.mk (pseudoInvFun f), pseudoInvFun_mem_endLeInfty f⟩
@[simp, grind =] theorem pseudoInv_apply_le_iff (f : ↥endLeInfty) (x y : ℕ+) :
    pseudoInv f x ≤ y ↔ x ≤ f y := pseudoInvFun_le_iff f x y
theorem galoisConnection_pseudoInv (f : ↥endLeInfty) : GaloisConnection (pseudoInv f) f :=
  pseudoInv_apply_le_iff f
theorem isLeast_pseudoInv_apply (f : ↥endLeInfty) (x : ℕ+) :
    IsLeast {y : ℕ+ | x ≤ f y} (pseudoInv f x) :=
  ⟨(pseudoInv_apply_le_iff f x (pseudoInv f x)).mp le_rfl,
   fun y hy ↦ (pseudoInv_apply_le_iff f x y).mpr hy⟩
theorem pseudoInv_def (f g : ↥endLeInfty) :
    pseudoInv f = g ↔ ∀ x y : ℕ+, g x ≤ y ↔ x ≤ f y := by
  refine ⟨by rintro rfl x y; exact pseudoInv_apply_le_iff f x y, fun h ↦ ?_⟩; ext x
  exact le_antisymm
    ((pseudoInv_apply_le_iff f x (g x)).mpr ((h x (g x)).mp le_rfl))
    ((h x (pseudoInv f x)).mpr ((pseudoInv_apply_le_iff f x (pseudoInv f x)).mp le_rfl))

@[simp, grind =] theorem pseudoInv_one : pseudoInv 1 = 1 :=
  (pseudoInv_def 1 1).mpr fun _ _ ↦ by rw [submonoid_one_apply, submonoid_one_apply]
@[simp, grind =] theorem pseudoInv_mul (f g : ↥endLeInfty) :
    pseudoInv (f * g) = pseudoInv g * pseudoInv f :=
  (pseudoInv_def (f * g) (pseudoInv g * pseudoInv f)).mpr fun x y ↦ by
    rw [submonoid_mul_apply, submonoid_mul_apply, pseudoInv_apply_le_iff, pseudoInv_apply_le_iff]
theorem pseudoInv_mul_self_le_one (f : ↥endLeInfty) : pseudoInv f * f ≤ 1 :=
  fun n ↦ (pseudoInv_apply_le_iff f (f n) n).mpr le_rfl
theorem one_le_self_mul_pseudoInv (f : ↥endLeInfty) : 1 ≤ f * pseudoInv f :=
  fun n ↦ (pseudoInv_apply_le_iff f n (pseudoInv f n)).mp le_rfl

theorem pseudoInv_mul_self_eq_one_iff (f : ↥endLeInfty) :
    pseudoInv f * f = 1 ↔ (f : PNatSelfMap) ∈ embLe := by
  refine ⟨fun h ↦ mem_embLe_iff.mpr ⟨(mem_endLeInfty_iff.mp f.2).1,
    Function.LeftInverse.injective (g := ⇑(pseudoInv f)) fun n ↦
      congrArg (fun k : ↥endLeInfty ↦ k n) h⟩, fun hf ↦ ?_⟩
  have hs := mem_embLe_iff_strictMono.mp hf; ext n
  apply le_antisymm ((pseudoInv_apply_le_iff f (f n) n).mpr le_rfl); by_contra hlt
  exact absurd (hs (not_le.mp hlt)) (not_lt.mpr ((pseudoInv_apply_le_iff f (f n) _).mp le_rfl))
theorem self_mul_pseudoInv_eq_one_iff (f : ↥endLeInfty) :
    f * pseudoInv f = 1 ↔ (f : PNatSelfMap) ∈ epiLe := by
  refine ⟨fun h ↦ mem_epiLe_iff.mpr ⟨(mem_endLeInfty_iff.mp f.2).1,
    Function.RightInverse.surjective (g := ⇑(pseudoInv f)) fun n ↦
      congrArg (fun k : ↥endLeInfty ↦ k n) h⟩, fun hf ↦ ?_⟩
  ext x; apply le_antisymm ?_ ((pseudoInv_apply_le_iff f x (pseudoInv f x)).mp le_rfl)
  obtain ⟨y, rfl⟩ := (mem_epiLe_iff.mp hf).2 x
  exact (mem_endLeInfty_iff.mp f.2).1 ((pseudoInv_apply_le_iff f (f y) y).mpr le_rfl)

theorem pseudoInv_mem_epiLe_of_mem_embLe {f : ↥endLeInfty} (hf : (f : PNatSelfMap) ∈ embLe) :
    (pseudoInv f : PNatSelfMap) ∈ epiLe := by
  rw [← self_mul_pseudoInv_eq_one_iff, ← pseudoInv_mul, (pseudoInv_mul_self_eq_one_iff f).mpr hf,
    pseudoInv_one]
theorem pseudoInv_mem_embLe_of_mem_epiLe {f : ↥endLeInfty} (hf : (f : PNatSelfMap) ∈ epiLe) :
    (pseudoInv f : PNatSelfMap) ∈ embLe := by
  rw [← pseudoInv_mul_self_eq_one_iff, ← pseudoInv_mul, (self_mul_pseudoInv_eq_one_iff f).mpr hf,
    pseudoInv_one]

theorem pseudoInv_mem_endLeTr_of_mem_endLeTr {f : ↥endLeInfty}
    (hf : (f : PNatSelfMap) ∈ endLeTr) : (pseudoInv f : PNatSelfMap) ∈ endLeTr := by
  obtain ⟨_, N, k, hk⟩ := mem_endLeTr_iff.mp hf
  refine mem_endLeTr_iff.mpr ⟨(mem_endLeInfty_iff.mp (pseudoInv f).2).1, f N + 1, -k, fun x hx ↦ ?_⟩
  have := N.pos; have hfN : ((f N : ℕ) : ℤ) = (N : ℤ) + k := hk N le_rfl
  have hxN : (f N : ℕ) + 1 ≤ (x : ℕ) := by
    simpa only [← coe_le_coe_iff, PNat.add_coe, PNat.val_ofNat] using hx
  let y : ℕ+ := ⟨Int.toNat ((x : ℤ) - k), by omega⟩
  have hy_coe : (y : ℕ) = Int.toNat ((x : ℤ) - k) := rfl
  have hfy : f y = x := PNat.eq (by
    have hky : ((f y : ℕ) : ℤ) = (y : ℤ) + k := hk y (coe_le_coe_iff.mp (by rw [hy_coe]; omega))
    rw [hy_coe] at hky; omega)
  have hle : pseudoInv f x ≤ y := (pseudoInv_apply_le_iff f x y).mpr hfy.symm.le
  let y' : ℕ+ := ⟨(y : ℕ) - 1, by rw [hy_coe]; omega⟩
  have hy'_coe : (y' : ℕ) = (y : ℕ) - 1 := rfl
  have hfy' : ¬(x ≤ f y') := by
    rw [← coe_le_coe_iff]
    have hky' : ((f y' : ℕ) : ℤ) = (y' : ℤ) + k :=
      hk y' (coe_le_coe_iff.mp (by rw [hy'_coe, hy_coe]; omega))
    rw [hy'_coe, hy_coe] at hky'; omega
  have hge : y ≤ pseudoInv f x := coe_le_coe_iff.mp (by
    have := coe_lt_coe_iff.mpr (not_le.mp (mt (pseudoInv_apply_le_iff f x y').mp hfy'))
    rw [hy'_coe] at this; omega)
  change ((pseudoInv f x : ℕ) : ℤ) = (x : ℤ) + -k; rw [le_antisymm hle hge, hy_coe]; omega

/-- Bundled pseudo-inverse mapping $\mathrm{Emb}_\le(\mathbf{N})$ into
$\mathrm{Epi}_\le(\mathbf{N})$. -/
def embToEpiPseudoInv (f : ↥embLe) : ↥epiLe :=
  ⟨(pseudoInv (Submonoid.inclusion embLe_le_endLeInfty f) : PNatSelfMap),
   pseudoInv_mem_epiLe_of_mem_embLe f.2⟩
theorem embToEpiPseudoInv_def (f : ↥embLe) : embToEpiPseudoInv f =
    ⟨(pseudoInv (Submonoid.inclusion embLe_le_endLeInfty f) : PNatSelfMap),
     pseudoInv_mem_epiLe_of_mem_embLe f.2⟩ := by rfl
@[simp, grind =] theorem coe_embToEpiPseudoInv (f : ↥embLe) : (embToEpiPseudoInv f : PNatSelfMap) =
    (pseudoInv (Submonoid.inclusion embLe_le_endLeInfty f) : PNatSelfMap) := by rfl
@[simp, grind =] theorem embToEpiPseudoInv_apply_le_iff (f : ↥embLe) (x y : ℕ+) :
    embToEpiPseudoInv f x ≤ y ↔ x ≤ f y :=
  pseudoInv_apply_le_iff (Submonoid.inclusion embLe_le_endLeInfty f) x y
@[simp, grind =] theorem embToEpiPseudoInv_mul (f g : ↥embLe) :
    embToEpiPseudoInv (f * g) = embToEpiPseudoInv g * embToEpiPseudoInv f := by
  ext x; exact congrArg (fun k : ↥endLeInfty ↦ k x)
    (pseudoInv_mul (Submonoid.inclusion embLe_le_endLeInfty f)
      (Submonoid.inclusion embLe_le_endLeInfty g))

/-- Bundled pseudo-inverse mapping $\mathrm{Epi}_\le(\mathbf{N})$ into
$\mathrm{Emb}_\le(\mathbf{N})$. -/
def epiToEmbPseudoInv (f : ↥epiLe) : ↥embLe :=
  ⟨(pseudoInv (Submonoid.inclusion epiLe_le_endLeInfty f) : PNatSelfMap),
   pseudoInv_mem_embLe_of_mem_epiLe f.2⟩
@[simp, grind =] theorem coe_epiToEmbPseudoInv (f : ↥epiLe) : (epiToEmbPseudoInv f : PNatSelfMap) =
    (pseudoInv (Submonoid.inclusion epiLe_le_endLeInfty f) : PNatSelfMap) := by rfl
@[simp, grind =] theorem epiToEmbPseudoInv_apply_le_iff (f : ↥epiLe) (x y : ℕ+) :
    epiToEmbPseudoInv f x ≤ y ↔ x ≤ f y :=
  pseudoInv_apply_le_iff (Submonoid.inclusion epiLe_le_endLeInfty f) x y

/-- Bundled pseudo-inverse mapping $\mathrm{Emb}_\le^{\mathrm{tr}}(\mathbf{N})$ into
$\mathrm{Epi}_\le^{\mathrm{tr}}(\mathbf{N})$. -/
def embTrToEpiTrPseudoInv (f : ↥embLeTr) : ↥epiLeTr :=
  ⟨(pseudoInv (Submonoid.inclusion (embLeTr_le_embLe.trans embLe_le_endLeInfty) f) : PNatSelfMap),
   mem_epiLeTr_iff.mpr
     ⟨pseudoInv_mem_epiLe_of_mem_embLe (mem_embLeTr_iff.mp f.2).1,
      pseudoInv_mem_endLeTr_of_mem_endLeTr (mem_embLeTr_iff.mp f.2).2⟩⟩
@[simp, grind =] theorem inclusion_embTrToEpiTrPseudoInv (f : ↥embLeTr) :
    Submonoid.inclusion epiLeTr_le_epiLe (embTrToEpiTrPseudoInv f) =
      embToEpiPseudoInv (Submonoid.inclusion embLeTr_le_embLe f) := by rfl

@[simp, grind =] theorem pseudoInv_monoCofaceMapInfty (i : ℕ+) :
    pseudoInv (monoCofaceMapInfty i) = monoFaceMapInfty i := by
  refine (pseudoInv_def (monoCofaceMapInfty i) (monoFaceMapInfty i)).mpr fun x y ↦ ?_
  change monoFaceMap i x ≤ y ↔ x ≤ monoCofaceMap i y
  simp only [← coe_le_coe_iff, coe_monoFaceMap_apply, coe_monoCofaceMap_apply, ← coe_lt_coe_iff]
  have := x.pos; have := y.pos; split_ifs <;> omega
@[simp, grind =] theorem pseudoInv_monoFaceMapInfty (i : ℕ+) :
    pseudoInv (monoFaceMapInfty i) = monoCofaceMapInfty (i + 1) := by
  refine (pseudoInv_def (monoFaceMapInfty i) (monoCofaceMapInfty (i + 1))).mpr fun x y ↦ ?_
  change monoCofaceMap (i + 1) x ≤ y ↔ x ≤ monoFaceMap i y
  simp only [← coe_le_coe_iff, coe_monoCofaceMap_apply, coe_monoFaceMap_apply, ← coe_lt_coe_iff,
    PNat.add_coe, PNat.val_ofNat]
  have := x.pos; have := y.pos; split_ifs <;> omega

@[fun_prop] theorem continuous_pseudoInv : Continuous pseudoInv := by
  refine Continuous.subtype_mk (PNatSelfMap.continuous_iff_eval.mpr fun x ↦ ?_) _
  refine continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
  let y₀ : ℕ+ := pseudoInv f₀ x
  by_cases hy₀ : y₀ = 1
  · have hopen : IsOpen {f : ↥endLeInfty | f 1 = f₀ 1} :=
      (isOpen_eval_eq 1 (f₀ 1)).preimage continuous_subtype_val
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hopen.mem_nhds rfl] with f hf
    have hx1 : x ≤ f 1 := by
      have : x ≤ f₀ y₀ := (pseudoInv_apply_le_iff f₀ x y₀).mp le_rfl; rwa [hy₀, ← hf] at this
    exact hy₀.trans (le_antisymm ((pseudoInv_apply_le_iff f x 1).mpr hx1) one_le).symm
  · have hy₀_gt : 1 < (y₀ : ℕ) := Nat.lt_of_le_of_ne y₀.pos (Ne.symm fun h ↦ hy₀ (PNat.eq h))
    let y₁ : ℕ+ := ⟨(y₀ : ℕ) - 1, by omega⟩
    have hopen : IsOpen {f : ↥endLeInfty | f y₀ = f₀ y₀ ∧ f y₁ = f₀ y₁} :=
      ((isOpen_eval_eq y₀ (f₀ y₀)).preimage continuous_subtype_val).inter
        ((isOpen_eval_eq y₁ (f₀ y₁)).preimage continuous_subtype_val)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hopen.mem_nhds ⟨rfl, rfl⟩] with f hf
    have hle : pseudoInv f x ≤ y₀ := by
      rw [pseudoInv_apply_le_iff, hf.1]; exact (pseudoInv_apply_le_iff f₀ x y₀).mp le_rfl
    have hnot : ¬(pseudoInv f x ≤ y₁) := by
      rw [pseudoInv_apply_le_iff, hf.2, ← pseudoInv_apply_le_iff, ← coe_le_coe_iff]
      change ¬((y₀ : ℕ) ≤ (y₀ : ℕ) - 1); omega
    have hge : y₀ ≤ pseudoInv f x := coe_le_coe_iff.mp (by
      have := coe_lt_coe_iff.mpr (not_le.mp hnot); change (y₀ : ℕ) - 1 < _ at this; omega)
    exact (le_antisymm hle hge).symm
@[fun_prop] theorem continuous_embToEpiPseudoInv : Continuous embToEpiPseudoInv :=
  Continuous.subtype_mk (continuous_subtype_val.comp <|
    continuous_pseudoInv.comp (continuous_inclusion embLe_le_endLeInfty)) _

theorem pseudoInv_injOn_epiLe {f g : ↥endLeInfty}
    (hf : (f : PNatSelfMap) ∈ epiLe) (hg : (g : PNatSelfMap) ∈ epiLe)
    (h : pseudoInv f = pseudoInv g) : f = g := by
  ext n; wlog hlt : g n < f n generalizing f g
  · rcases lt_trichotomy (f n) (g n) with hfg | hEq | hgf
    · exact (this hg hf h.symm hfg).symm
    · exact hEq
    · exact absurd hgf hlt
  have hgn : g (pseudoInv f (f n)) = f n := by
    rw [h]
    exact congrArg (fun k : ↥endLeInfty ↦ k (f n)) ((self_mul_pseudoInv_eq_one_iff g).mpr hg)
  have hle : pseudoInv f (f n) ≤ n := (pseudoInv_apply_le_iff f (f n) n).mpr le_rfl
  exact absurd (hgn ▸ (mem_endLeInfty_iff.mp g.2).1 hle) (not_le.mpr hlt)
theorem injective_epiToEmbPseudoInv : Injective epiToEmbPseudoInv := fun f g h ↦ by
  have h' : pseudoInv (Submonoid.inclusion epiLe_le_endLeInfty f) =
      pseudoInv (Submonoid.inclusion epiLe_le_endLeInfty g) := by
    ext x; exact congrArg (fun k : ↥embLe ↦ k x) h
  ext x; exact congrArg (fun k : ↥endLeInfty ↦ k x) (pseudoInv_injOn_epiLe f.2 g.2 h')

private theorem one_lt_epiToEmbPseudoInv_add_one (f : ↥epiLe) (x : ℕ+) :
    1 < (epiToEmbPseudoInv f (x + 1) : ℕ) := by
  by_contra hle
  have h1 : epiToEmbPseudoInv f (x + 1) ≤ 1 :=
    coe_le_coe_iff.mp (show (epiToEmbPseudoInv f (x + 1) : ℕ) ≤ 1 by omega)
  have hx1 : x + 1 ≤ f 1 := (epiToEmbPseudoInv_apply_le_iff f (x + 1) 1).mp h1
  rw [show (f 1 : ℕ+) = 1 from epiLe_apply_one f.2] at hx1
  have := x.pos; have hx1' := coe_le_coe_iff.mpr hx1
  simp only [PNat.add_coe, PNat.val_ofNat] at hx1'; omega
private def preimageEmbRaw (f : ↥epiLe) (x : ℕ+) : ℕ+ :=
  ⟨(epiToEmbPseudoInv f (x + 1) : ℕ) - 1,
    Nat.sub_pos_of_lt (one_lt_epiToEmbPseudoInv_add_one f x)⟩
@[simp] private theorem coe_preimageEmbRaw (f : ↥epiLe) (x : ℕ+) :
    (preimageEmbRaw f x : ℕ) = (epiToEmbPseudoInv f (x + 1) : ℕ) - 1 := by rfl
private def preimageEmbOfEpi (f : ↥epiLe) : ↥embLe :=
  ⟨PNatSelfMap.mk (preimageEmbRaw f), mem_embLe_iff_strictMono.mpr fun x₁ x₂ hx ↦ by
    have hs := mem_embLe_iff_strictMono.mp (epiToEmbPseudoInv f).2
    have hx12 : x₁ + 1 < x₂ + 1 :=
      coe_lt_coe_iff.mp (Nat.add_lt_add_right (coe_lt_coe_iff.mpr hx) 1)
    have hlt : (epiToEmbPseudoInv f (x₁ + 1) : ℕ) < (epiToEmbPseudoInv f (x₂ + 1) : ℕ) :=
      coe_lt_coe_iff.mpr (hs hx12)
    have := one_lt_epiToEmbPseudoInv_add_one f x₁; have := one_lt_epiToEmbPseudoInv_add_one f x₂
    rw [← coe_lt_coe_iff, PNatSelfMap.coe_mk, coe_preimageEmbRaw, coe_preimageEmbRaw]; omega⟩
private theorem preimageEmbOfEpi_add_one (f : ↥epiLe) (x : ℕ+) :
    preimageEmbOfEpi f x + 1 = epiToEmbPseudoInv f (x + 1) := PNat.eq (by
  have := one_lt_epiToEmbPseudoInv_add_one f x
  change (preimageEmbRaw f x : ℕ) + 1 = (epiToEmbPseudoInv f (x + 1) : ℕ)
  rw [coe_preimageEmbRaw]; omega)
private theorem embToEpiPseudoInv_preimageEmbOfEpi (f : ↥epiLe) :
    embToEpiPseudoInv (preimageEmbOfEpi f) = f := by
  have hiff : ∀ y x : ℕ+, y ≤ preimageEmbOfEpi f x ↔ f y ≤ x := fun y x ↦ by
    rw [← not_lt, ← PNat.add_one_le_iff, preimageEmbOfEpi_add_one, epiToEmbPseudoInv_apply_le_iff,
      PNat.add_one_le_iff, not_lt]
  ext y
  exact le_antisymm
    ((embToEpiPseudoInv_apply_le_iff _ y (f y)).mpr ((hiff y (f y)).mpr le_rfl))
    ((hiff y _).mp ((embToEpiPseudoInv_apply_le_iff _ y _).mp le_rfl))

theorem surjective_embToEpiPseudoInv : Surjective embToEpiPseudoInv := fun f ↦
  ⟨preimageEmbOfEpi f, embToEpiPseudoInv_preimageEmbOfEpi f⟩
theorem surjective_embTrToEpiTrPseudoInv : Surjective embTrToEpiTrPseudoInv := fun f ↦ by
  let fEpi : ↥epiLe := ⟨f.1, (mem_epiLeTr_iff.mp f.2).1⟩
  have hg_tr : (preimageEmbOfEpi fEpi : PNatSelfMap) ∈ endLeTr := by
    obtain ⟨_, N, k, hk⟩ := mem_endLeTr_iff.mp (pseudoInv_mem_endLeTr_of_mem_endLeTr
      (f := Submonoid.inclusion epiLe_le_endLeInfty fEpi) (mem_epiLeTr_iff.mp f.2).2)
    refine mem_endLeTr_iff.mpr ⟨(mem_embLe_iff.mp (preimageEmbOfEpi fEpi).2).1, N, k,
      fun x hx ↦ ?_⟩
    have hval : ((epiToEmbPseudoInv fEpi (x + 1) : ℕ) : ℤ) = ((x + 1 : ℕ+) : ℤ) + k :=
      hk (x + 1) (hx.trans (PNat.lt_add_one_iff.mpr le_rfl).le)
    have hga : ((preimageEmbOfEpi fEpi x + 1 : ℕ+) : ℕ) = (epiToEmbPseudoInv fEpi (x + 1) : ℕ) :=
      congrArg (fun z : ℕ+ ↦ (z : ℕ)) (preimageEmbOfEpi_add_one fEpi x)
    rw [PNat.add_coe, PNat.val_ofNat] at hval hga; push_cast at hval
    change ((preimageEmbOfEpi fEpi x : ℕ) : ℤ) = ((x : ℕ) : ℤ) + k; omega
  refine ⟨⟨(preimageEmbOfEpi fEpi : PNatSelfMap),
    mem_embLeTr_iff.mpr ⟨(preimageEmbOfEpi fEpi).2, hg_tr⟩⟩, ?_⟩
  ext y; exact congrArg (fun h : ↥epiLe ↦ h y) (embToEpiPseudoInv_preimageEmbOfEpi fEpi)

end Papers.arxiv_2505_21484
