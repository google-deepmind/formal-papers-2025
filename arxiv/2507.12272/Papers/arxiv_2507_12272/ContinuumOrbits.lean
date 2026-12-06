module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12272.Defs
public import Mathlib.Topology.MetricSpace.PiNat
import Papers.arxiv_2507_12272.OrbitSets

/-!
# Orbit Sets as Base Compacta and Infinite-Dimensional Continua

This module formalizes the first part of Section 4 (`\label{MoreOrbits}`) of `arXiv:2507.12272`
under standard Lean axioms (while Examples 4.4 and 4.5 are formalized in `DendriteOrbits` and
`GehmanDendrite`):
- Example 4.2 (`\label{fig:enter-labelegt34}`): four constructions on convergent sequences, Cantor
  space, general compacta with closed homeomorphic copies, and `[0, 1]` whose orbit sets are
  homeomorphic to the base space.
- Proposition 4.3 (`\label{ex0}`): an upper semicontinuous map on `[0, 1]` whose orbit set is an
  infinite-dimensional continuum admitting a topological embedding of `[0, 1]^ℕ`.

## Source correspondence

- `arXiv:2507.12272`, Section 4 (`\label{MoreOrbits}`): Example 4.2
  (`\label{fig:enter-labelegt34}`) and Proposition 4.3 (`\label{ex0}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology
open scoped PiCountable

section SharedHelpers

private lemma upperHemicontinuous_of_isClopen {X : Type*} [TopologicalSpace X] {N Y : Set X}
    (hN_open : IsOpen N) (hN_closed : IsClosed N) {F : X → Set X}
    (hF_in : ∀ x ∈ N, F x = Y) (hF_out : ∀ x ∉ N, F x = {x}) :
    UpperHemicontinuous F := by
  intro x V hV
  by_cases hxN : x ∈ N
  · refine Filter.mem_of_superset (hN_open.mem_nhds hxN) fun z hzN ↦ ?_
    simpa [hF_in x hxN, hF_in z hzN] using hV
  · obtain ⟨U, hU_open, hFU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
    have hxU : x ∈ U := hFU (by simp [hF_out x hxN])
    refine Filter.mem_of_superset ((hN_closed.isOpen_compl.inter hU_open).mem_nhds ⟨hxN, hxU⟩)
      fun z hz ↦ Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr ?_) hUV
    simp [hF_out z hz.1, hz.2]

/-- A set-valued map `F : X → Set X` taking the value `Set.univ` on a closed set `S` and `{x}`
outside `S` is upper hemicontinuous. -/
lemma upperHemicontinuous_of_isClosed_univ {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) {F : X → Set X}
    (hF_in : ∀ x ∈ S, F x = Set.univ) (hF_out : ∀ x ∉ S, F x = {x}) :
    UpperHemicontinuous F := by
  intro x V hV
  by_cases hxS : x ∈ S
  · have hV_univ : V = Set.univ :=
      eq_univ_of_univ_subset (hF_in x hxS ▸ subset_of_mem_nhdsSet hV)
    subst hV_univ
    exact Filter.Eventually.of_forall fun _ ↦
      mem_nhdsSet_iff_exists.mpr ⟨Set.univ, isOpen_univ, subset_univ _, subset_univ _⟩
  · obtain ⟨U, hU_open, hFU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
    have hxU : x ∈ U := hFU (by simp [hF_out x hxS])
    refine Filter.mem_of_superset ((hS.isOpen_compl.inter hU_open).mem_nhds ⟨hxS, hxU⟩)
      fun z hz ↦ Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr ?_) hUV
    simp [hF_out z hz.1, hz.2]

private lemma nonempty_orbitSet_homeomorph_of_constTail {X : Type*} [TopologicalSpace X]
    [T2Space X] {F : X → Set X} {p : X} {Y : Set X} [CompactSpace ↥Y]
    (hFp : F p = Y) (hFy : ∀ y ∈ Y, F y = {y}) : Nonempty (↥(orbitSet F p) ≃ₜ ↥Y) := by
  let toOrb : ↥Y → ↥(orbitSet F p) := fun y ↦
    ⟨fun n ↦ match n with | 0 => p | _ + 1 => y.1, mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ by
      cases n with
      | zero => rw [hFp]; exact y.2
      | succ n => rw [hFy y.1 y.2]; exact mem_singleton _⟩⟩
  have hcont : Continuous toOrb := Continuous.subtype_mk
    (continuous_pi fun | 0 => continuous_const | _ + 1 => continuous_subtype_val) _
  have hbij : Function.Bijective toOrb := by
    refine ⟨fun y₁ y₂ h ↦ Subtype.ext (congrFun (congrArg Subtype.val h) 1), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨hx0, hstep⟩ := mem_orbitSet_iff.mp hx
    have hx1 : x 1 ∈ Y := by have h0 := hstep 0; rwa [hx0, hFp] at h0
    have hconst : ∀ n : ℕ, x (n + 1) = x 1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hk := hstep (n + 1); rw [ih, hFy (x 1) hx1, mem_singleton_iff] at hk; exact hk
    refine ⟨⟨x 1, hx1⟩, Subtype.ext <| funext fun n ↦ ?_⟩
    cases n with | zero => exact hx0.symm | succ n => exact (hconst n).symm
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toOrb hbij) hcont).symm⟩

/-- Upper bound `(1 / 2) ^ m` on the product metric distance between sequences agreeing through
index `m`. -/
lemma dist_piNat_le_of_eq_le (m : ℕ) {x y : ℕ → unitInterval}
    (heq : ∀ i ≤ m, x i = y i) : dist x y ≤ (1 / 2 : ℝ) ^ m := by
  rw [PiCountable.dist_eq_tsum]
  have hsum_eq : (∑' i : ℕ, min ((2 : ℝ)⁻¹ ^ Encodable.encode i) (dist (x i) (y i))) =
      ∑' j : ℕ, min ((2 : ℝ)⁻¹ ^ (m + 1 + j)) (dist (x (m + 1 + j)) (y (m + 1 + j))) := by
    rw [← Summable.sum_add_tsum_nat_add (m + 1) (PiCountable.dist_summable x y)]
    have hzero : ∑ i ∈ Finset.range (m + 1),
        min ((2 : ℝ)⁻¹ ^ Encodable.encode i) (dist (x i) (y i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [heq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), dist_self,
          min_eq_right (by positivity)]
    rw [hzero, zero_add]; exact tsum_congr fun j ↦ by simp [add_comm, add_left_comm]
  rw [hsum_eq]
  have hterm_le : ∀ j : ℕ,
      min ((2 : ℝ)⁻¹ ^ (m + 1 + j)) (dist (x (m + 1 + j)) (y (m + 1 + j))) ≤
        (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    refine le_trans (min_le_left _ _) ?_; rw [one_div, ← pow_add, add_assoc]
  have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : Summable (fun j : ℕ ↦
      min ((2 : ℝ)⁻¹ ^ (m + 1 + j)) (dist (x (m + 1 + j)) (y (m + 1 + j)))) :=
    hgeom.of_nonneg_of_le (fun _ ↦ le_min (by positivity) dist_nonneg) hterm_le
  calc ∑' j : ℕ, min ((2 : ℝ)⁻¹ ^ (m + 1 + j)) (dist (x (m + 1 + j)) (y (m + 1 + j)))
      ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ j :=
        hbound.tsum_le_tsum hterm_le hgeom
    _ = (1 / 2 : ℝ) ^ (m + 1) * (1 - (1 / 2 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (1 / 2 : ℝ) ^ m := by ring

end SharedHelpers

section Example42

section GeneralCompactum

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Set-valued map $F \colon X \to 2^X$ from Example 4.2(3) for a disjoint closed decomposition
$X = M \cup N$ and closed $Y \subseteq M$: $F(x) = Y$ on $N$ and $F(x) = \{x\}$ on $M$. -/
noncomputable def ex42ThreeMap (N Y : Set X) (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty) (x : X) :
    TopologicalSpace.NonemptyCompacts X := by
  classical
  exact if x ∈ N then ⟨⟨Y, hY_closed.isCompact⟩, hY_ne⟩
    else ⟨⟨{x}, isCompact_singleton⟩, singleton_nonempty x⟩

lemma ex42ThreeMap_def (N Y : Set X) (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty) (x : X) :
    ex42ThreeMap N Y hY_closed hY_ne x =
      by classical exact if x ∈ N then ⟨⟨Y, hY_closed.isCompact⟩, hY_ne⟩
        else ⟨⟨{x}, isCompact_singleton⟩, singleton_nonempty x⟩ := by rfl

@[simp, grind =]
lemma coe_ex42ThreeMap_of_mem_right {N Y : Set X} {hY_closed : IsClosed Y}
    {hY_ne : Y.Nonempty} {x : X} (hx : x ∈ N) :
    (ex42ThreeMap N Y hY_closed hY_ne x : Set X) = Y := by
  classical simp [ex42ThreeMap_def, hx]

@[simp, grind =]
lemma coe_ex42ThreeMap_of_notMem_right {N Y : Set X} {hY_closed : IsClosed Y}
    {hY_ne : Y.Nonempty} {x : X} (hx : x ∉ N) :
    (ex42ThreeMap N Y hY_closed hY_ne x : Set X) = {x} := by
  classical simp [ex42ThreeMap_def, hx]

/-- `ex42ThreeMap` is upper hemicontinuous (Example 4.2(3)). -/
theorem upperHemicontinuous_ex42ThreeMap {M N Y : Set X} (hM_closed : IsClosed M)
    (hN_closed : IsClosed N) (hdisj : Disjoint M N) (hunion : M ∪ N = Set.univ)
    (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty) :
    UpperHemicontinuous (fun x ↦ (ex42ThreeMap N Y hY_closed hY_ne x : Set X)) := by
  have hN_open : IsOpen N := by
    have heq : N = Mᶜ := Subset.antisymm (Set.disjoint_right.mp hdisj) fun x hxM ↦
      ((hunion.symm ▸ mem_univ x : x ∈ M ∪ N)).resolve_left hxM
    rw [heq]; exact hM_closed.isOpen_compl
  exact upperHemicontinuous_of_isClopen hN_open hN_closed
    (fun _ hx ↦ coe_ex42ThreeMap_of_mem_right hx) (fun _ hx ↦ coe_ex42ThreeMap_of_notMem_right hx)

/-- Example 4.2(3): For $p \in N$, if $Y \subseteq M$ is homeomorphic to $X$, then
$\mathcal{O}_F(p)$ is homeomorphic to $X$. -/
theorem nonempty_orbitSet_ex42ThreeMap_homeomorph [T2Space X] {M N Y : Set X}
    (hdisj : Disjoint M N) (hY_sub : Y ⊆ M) (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty)
    (he : Nonempty (↥Y ≃ₜ X)) {p : X} (hp : p ∈ N) :
    Nonempty (↥(orbitSet
      (fun x ↦ (ex42ThreeMap N Y hY_closed hY_ne x : Set X)) p) ≃ₜ X) := by
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY_closed.isCompact
  obtain ⟨e₁⟩ := nonempty_orbitSet_homeomorph_of_constTail (coe_ex42ThreeMap_of_mem_right hp)
    fun y hy ↦ coe_ex42ThreeMap_of_notMem_right (Set.disjoint_left.mp hdisj (hY_sub hy))
  obtain ⟨e₂⟩ := he; exact ⟨e₁.trans e₂⟩

end GeneralCompactum

/-- The convergent sequence space $X_1 = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\} \subseteq
\mathbb{R}$ from Example 4.2(1). -/
noncomputable def ex42OneSpace : Set ℝ :=
  insert 0 (Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)))

lemma ex42OneSpace_def :
    ex42OneSpace = insert 0 (Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) := by rfl

@[simp, grind =]
lemma mem_ex42OneSpace_iff {x : ℝ} :
    x ∈ ex42OneSpace ↔ x = 0 ∨ ∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) = x := by
  simp [ex42OneSpace_def]

/-- The point `1` in `ex42OneSpace`. -/
noncomputable def ex42OneOne : ↥ex42OneSpace :=
  ⟨1, mem_ex42OneSpace_iff.mpr (Or.inr ⟨0, by norm_num⟩)⟩

lemma ex42OneOne_def :
    ex42OneOne = ⟨1, mem_ex42OneSpace_iff.mpr (Or.inr ⟨0, by norm_num⟩)⟩ := by rfl

@[simp, grind =]
lemma coe_ex42OneOne : (ex42OneOne : ℝ) = 1 := by rfl

/-- `ex42OneSpace` is compact in `ℝ`. -/
theorem isCompact_ex42OneSpace : IsCompact ex42OneSpace :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range

/-- The singleton `{1}` is open in `↥ex42OneSpace`. -/
theorem isOpen_singleton_ex42OneOne : IsOpen ({ex42OneOne} : Set ↥ex42OneSpace) := by
  have heq : ({ex42OneOne} : Set ↥ex42OneSpace) =
      ((↑) : ↥ex42OneSpace → ℝ) ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
    ext ⟨x, hx⟩; simp only [mem_singleton_iff, mem_preimage, mem_Ioi]
    refine ⟨fun h ↦ by cases h; norm_num, fun h ↦ ?_⟩
    rcases mem_ex42OneSpace_iff.mp hx with rfl | ⟨n, rfl⟩
    · linarith
    · rcases n with _ | n
      · exact Subtype.ext (by norm_num)
      · have hle : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
  rw [heq]; exact isOpen_Ioi.preimage continuous_subtype_val

/-- Set-valued map $F \colon X_1 \to 2^{X_1}$ in Example 4.2(1): $F(1) = X_1 \setminus \{1\}$ and
$F(x) = \{x\}$ for $x \neq 1$. -/
noncomputable def ex42OneMap (x : ↥ex42OneSpace) :
    TopologicalSpace.NonemptyCompacts ↥ex42OneSpace :=
  have : CompactSpace ↥ex42OneSpace := isCompact_iff_compactSpace.mp isCompact_ex42OneSpace
  ex42ThreeMap ({ex42OneOne} : Set ↥ex42OneSpace) ({ex42OneOne}ᶜ : Set ↥ex42OneSpace)
    isOpen_singleton_ex42OneOne.isClosed_compl
    ⟨⟨0, mem_ex42OneSpace_iff.mpr (Or.inl rfl)⟩, fun h ↦ by
      have := congrArg Subtype.val h; norm_num at this⟩ x

lemma ex42OneMap_def :
    ex42OneMap = fun x ↦
      have : CompactSpace ↥ex42OneSpace := isCompact_iff_compactSpace.mp isCompact_ex42OneSpace
      ex42ThreeMap ({ex42OneOne} : Set ↥ex42OneSpace) ({ex42OneOne}ᶜ : Set ↥ex42OneSpace)
        isOpen_singleton_ex42OneOne.isClosed_compl
        ⟨⟨0, mem_ex42OneSpace_iff.mpr (Or.inl rfl)⟩, fun h ↦ by
          have := congrArg Subtype.val h; norm_num at this⟩ x := by rfl

@[simp, grind =]
lemma coe_ex42OneMap_one :
    (ex42OneMap ex42OneOne : Set ↥ex42OneSpace) = ({ex42OneOne}ᶜ : Set ↥ex42OneSpace) := by
  have hc : CompactSpace ↥ex42OneSpace := isCompact_iff_compactSpace.mp isCompact_ex42OneSpace
  rw [ex42OneMap_def]; dsimp only
  exact @coe_ex42ThreeMap_of_mem_right _ _ hc _ _ _ _ _ rfl

@[simp, grind =]
lemma coe_ex42OneMap_of_ne {x : ↥ex42OneSpace} (hx : x ≠ ex42OneOne) :
    (ex42OneMap x : Set ↥ex42OneSpace) = {x} := by
  have hc : CompactSpace ↥ex42OneSpace := isCompact_iff_compactSpace.mp isCompact_ex42OneSpace
  rw [ex42OneMap_def]; dsimp only
  exact @coe_ex42ThreeMap_of_notMem_right _ _ hc _ _ _ _ _ hx

/-- `ex42OneMap` is upper hemicontinuous (Example 4.2(1)). -/
theorem upperHemicontinuous_ex42OneMap :
    UpperHemicontinuous (fun x ↦ (ex42OneMap x : Set ↥ex42OneSpace)) :=
  upperHemicontinuous_of_isClopen isOpen_singleton_ex42OneOne isClosed_singleton
    (fun _ hx ↦ by rw [mem_singleton_iff.mp hx, coe_ex42OneMap_one])
    (fun _ hx ↦ coe_ex42OneMap_of_ne hx)

/-- Example 4.2(1): $\mathcal{O}_F(1)$ is homeomorphic to $X_1$. -/
theorem nonempty_orbitSet_ex42OneMap_homeomorph :
    Nonempty (↥(orbitSet (fun x ↦ (ex42OneMap x : Set ↥ex42OneSpace)) ex42OneOne) ≃ₜ
      ↥ex42OneSpace) := by
  have : CompactSpace ↥ex42OneSpace := isCompact_iff_compactSpace.mp isCompact_ex42OneSpace
  let Y : Set ↥ex42OneSpace := ({ex42OneOne}ᶜ : Set ↥ex42OneSpace)
  have hY_closed : IsClosed Y := isOpen_singleton_ex42OneOne.isClosed_compl
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY_closed.isCompact
  have hshift_mem : ∀ x : ↥ex42OneSpace, ((x : ℝ) / (1 + (x : ℝ))) ∈ ex42OneSpace := by
    intro ⟨x, hx⟩
    rcases mem_ex42OneSpace_iff.mp hx with rfl | ⟨n, rfl⟩
    · simp
    · refine mem_ex42OneSpace_iff.mpr (Or.inr ⟨n + 1, ?_⟩)
      push_cast
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp
  have hshift_ne_one : ∀ x : ↥ex42OneSpace,
      (⟨(x : ℝ) / (1 + (x : ℝ)), hshift_mem x⟩ : ↥ex42OneSpace) ∈ Y := by
    intro ⟨x, hx⟩ h
    have hval : x / (1 + x) = 1 := congrArg Subtype.val h
    have hx_nonneg : 0 ≤ x := by
      rcases mem_ex42OneSpace_iff.mp hx with rfl | ⟨n, rfl⟩
      · exact le_rfl
      · positivity
    rw [div_eq_one_iff_eq (by linarith)] at hval; linarith
  have hinv_mem : ∀ y : ↥Y, ((y.1 : ℝ) / (1 - (y.1 : ℝ))) ∈ ex42OneSpace := by
    intro ⟨⟨y, hy⟩, hy1⟩
    rcases mem_ex42OneSpace_iff.mp hy with rfl | ⟨n, rfl⟩
    · simp
    · rcases n with _ | n
      · exact False.elim (hy1 (Subtype.ext (by norm_num)))
      · refine mem_ex42OneSpace_iff.mpr (Or.inr ⟨n, ?_⟩)
        push_cast
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp; ring
  let eY : ↥ex42OneSpace ≃ₜ ↥Y := by
    let eqv : ↥ex42OneSpace ≃ ↥Y :=
      { toFun := fun x ↦ ⟨⟨(x : ℝ) / (1 + (x : ℝ)), hshift_mem x⟩, hshift_ne_one x⟩
        invFun := fun y ↦ ⟨(y.1 : ℝ) / (1 - (y.1 : ℝ)), hinv_mem y⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          have hx_nonneg : 0 ≤ x := by
            rcases mem_ex42OneSpace_iff.mp hx with rfl | ⟨n, rfl⟩
            · exact le_rfl
            · positivity
          dsimp only
          have : 1 + x ≠ 0 := by linarith
          field_simp; ring
        right_inv := fun ⟨⟨y, hy⟩, hy1⟩ ↦ Subtype.ext <| Subtype.ext <| by
          have hy_lt : y < 1 := by
            rcases mem_ex42OneSpace_iff.mp hy with rfl | ⟨n, rfl⟩
            · norm_num
            · rcases n with _ | n
              · exact False.elim (hy1 (Subtype.ext (by norm_num)))
              · rw [div_lt_one (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
          dsimp only
          have : 1 - y ≠ 0 := by linarith
          field_simp; ring }
    refine Continuous.homeoOfEquivCompactToT2 (f := eqv) ?_
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val) fun x ↦ by
      rcases mem_ex42OneSpace_iff.mp x.2 with h0 | ⟨n, hn⟩
      · change 1 + (x : ℝ) ≠ 0; linarith
      · change 1 + (x : ℝ) ≠ 0; rw [← hn]; positivity
  exact nonempty_orbitSet_ex42ThreeMap_homeomorph disjoint_compl_left subset_rfl
    hY_closed ⟨⟨0, mem_ex42OneSpace_iff.mpr (Or.inl rfl)⟩, fun h ↦ by
      have := congrArg Subtype.val h; norm_num at this⟩ ⟨eY.symm⟩ rfl

/-- The cylinder $\mathcal{C}_0 = \{x \in \{0, 1\}^{\mathbb{N}} : x_0 = 0\}$ from Example 4.2(2). -/
def cantorZeroCylinder : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = false}

lemma cantorZeroCylinder_def : cantorZeroCylinder = {x : ℕ → Bool | x 0 = false} := by rfl

@[simp, grind =]
lemma mem_cantorZeroCylinder_iff {x : ℕ → Bool} : x ∈ cantorZeroCylinder ↔ x 0 = false := by
  exact Iff.rfl

/-- The cylinder $\mathcal{C}_1 = \{x \in \{0, 1\}^{\mathbb{N}} : x_0 = 1\}$ from Example 4.2(2). -/
def cantorOneCylinder : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = true}

lemma cantorOneCylinder_def : cantorOneCylinder = {x : ℕ → Bool | x 0 = true} := by rfl

@[simp, grind =]
lemma mem_cantorOneCylinder_iff {x : ℕ → Bool} : x ∈ cantorOneCylinder ↔ x 0 = true := by
  exact Iff.rfl

/-- `cantorZeroCylinder` is closed in `ℕ → Bool`. -/
theorem isClosed_cantorZeroCylinder : IsClosed cantorZeroCylinder :=
  isClosed_singleton.preimage (continuous_apply 0)

/-- `cantorOneCylinder` is closed in `ℕ → Bool`. -/
theorem isClosed_cantorOneCylinder : IsClosed cantorOneCylinder :=
  isClosed_singleton.preimage (continuous_apply 0)

/-- `cantorZeroCylinder` is nonempty. -/
theorem nonempty_cantorZeroCylinder : cantorZeroCylinder.Nonempty := ⟨fun _ ↦ false, rfl⟩

/-- Set-valued map $F \colon \{0, 1\}^{\mathbb{N}} \to 2^{\{0, 1\}^{\mathbb{N}}}$ in Example 4.2(2):
$F(x) = \{x\}$ on $\mathcal{C}_0$ and $F(x) = \mathcal{C}_0$ on $\mathcal{C}_1$. -/
noncomputable def ex42TwoMap : (ℕ → Bool) → TopologicalSpace.NonemptyCompacts (ℕ → Bool) :=
  ex42ThreeMap cantorOneCylinder cantorZeroCylinder
    isClosed_cantorZeroCylinder nonempty_cantorZeroCylinder

lemma ex42TwoMap_def :
    ex42TwoMap = ex42ThreeMap cantorOneCylinder cantorZeroCylinder
      isClosed_cantorZeroCylinder nonempty_cantorZeroCylinder := by rfl

@[simp, grind =]
lemma coe_ex42TwoMap_of_zero {x : ℕ → Bool} (hx : x 0 = false) :
    (ex42TwoMap x : Set (ℕ → Bool)) = {x} :=
  coe_ex42ThreeMap_of_notMem_right (by simp [hx])

@[simp, grind =]
lemma coe_ex42TwoMap_of_one {x : ℕ → Bool} (hx : x 0 = true) :
    (ex42TwoMap x : Set (ℕ → Bool)) = cantorZeroCylinder :=
  coe_ex42ThreeMap_of_mem_right hx

/-- `ex42TwoMap` is upper hemicontinuous (Example 4.2(2)). -/
theorem upperHemicontinuous_ex42TwoMap :
    UpperHemicontinuous (fun x ↦ (ex42TwoMap x : Set (ℕ → Bool))) :=
  upperHemicontinuous_ex42ThreeMap isClosed_cantorZeroCylinder isClosed_cantorOneCylinder
    (Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
      rw [mem_cantorZeroCylinder_iff] at hx0; rw [mem_cantorOneCylinder_iff] at hx1
      rw [hx0] at hx1; cases hx1)
    (by ext x; simp only [mem_union, mem_cantorZeroCylinder_iff, mem_cantorOneCylinder_iff,
          mem_univ, iff_true]; cases x 0 <;> simp)
    isClosed_cantorZeroCylinder nonempty_cantorZeroCylinder

/-- Example 4.2(2): For $p \in \mathcal{C}_1$, $\mathcal{O}_F(p)$ is homeomorphic to
$\{0, 1\}^{\mathbb{N}}$. -/
theorem nonempty_orbitSet_ex42TwoMap_homeomorph {p : ℕ → Bool} (hp : p 0 = true) :
    Nonempty (↥(orbitSet (fun x ↦ (ex42TwoMap x : Set (ℕ → Bool))) p) ≃ₜ (ℕ → Bool)) := by
  let invC : (ℕ → Bool) → ↥cantorZeroCylinder := fun s ↦
    ⟨fun n ↦ Nat.casesOn n false s, by simp [mem_cantorZeroCylinder_iff]⟩
  let eC : ↥cantorZeroCylinder ≃ₜ (ℕ → Bool) :=
    { toFun := fun x n ↦ x.1 (n + 1)
      invFun := invC
      left_inv := fun x ↦ Subtype.ext <| funext fun | 0 => x.2.symm | _ + 1 => rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun n ↦
        (continuous_apply (n + 1)).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun | 0 => continuous_const | n + 1 => continuous_apply n) _ }
  exact nonempty_orbitSet_ex42ThreeMap_homeomorph
    (Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
      rw [mem_cantorZeroCylinder_iff] at hx0; rw [mem_cantorOneCylinder_iff] at hx1
      rw [hx0] at hx1; cases hx1)
    subset_rfl isClosed_cantorZeroCylinder nonempty_cantorZeroCylinder ⟨eC⟩ hp

/-- Piecewise linear branch defining $F(t)$ for $t \in (0, 1]$ in Example 4.2(4) (Figure 1). -/
noncomputable def ex42FourBranch (t : unitInterval) : unitInterval :=
  ⟨if (t : ℝ) ≤ 1 / 2 then |2 * (t : ℝ) - 1 / 2| else (t : ℝ),
    by split_ifs <;> [exact abs_nonneg _; exact t.2.1],
    by split_ifs with h
       · rw [abs_le]; exact ⟨by linarith [t.2.1], by linarith⟩
       · exact t.2.2⟩

lemma ex42FourBranch_def (t : unitInterval) :
    (ex42FourBranch t : ℝ) =
      if (t : ℝ) ≤ 1 / 2 then |2 * (t : ℝ) - 1 / 2| else (t : ℝ) := by rfl

private lemma ex42FourBranch_zero : ex42FourBranch 0 = halfUnit :=
  Subtype.ext (by simp [ex42FourBranch_def, coe_halfUnit])

private lemma ex42FourBranch_eq_self {t : unitInterval} (ht : (1 / 2 : ℝ) ≤ t) :
    ex42FourBranch t = t := Subtype.ext <| by
  rw [ex42FourBranch_def]; split_ifs with h
  · rw [le_antisymm h ht]; norm_num
  · rfl

private lemma continuous_ex42FourBranch : Continuous ex42FourBranch := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.if_le
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs
    continuous_subtype_val continuous_subtype_val continuous_const fun t ht ↦ ?_
  rw [ht]; norm_num

/-- Set-valued map $F \colon [0, 1] \to 2^{[0, 1]}$ from Example 4.2(4) (Figure 1,
`\label{fig:enter-labelegt34}`): $F(0) = [1/2, 1]$, $F(t) = \{1/2 - 2t\}$ on $(0, 1/4]$,
$F(t) = \{2t - 1/2\}$ on $[1/4, 1/2]$, and $F(t) = \{t\}$ on $[1/2, 1]$. -/
noncomputable def ex42FourMap (t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  if t = 0 then
    ⟨⟨{s : unitInterval | (1 / 2 : ℝ) ≤ s},
        (isClosed_le continuous_const continuous_subtype_val).isCompact⟩,
      ⟨1, by norm_num⟩⟩
  else ⟨⟨{ex42FourBranch t}, isCompact_singleton⟩, singleton_nonempty _⟩

lemma ex42FourMap_def (t : unitInterval) :
    ex42FourMap t = if t = 0 then
      ⟨⟨{s : unitInterval | (1 / 2 : ℝ) ≤ s},
          (isClosed_le continuous_const continuous_subtype_val).isCompact⟩,
        ⟨1, by norm_num⟩⟩
    else ⟨⟨{ex42FourBranch t}, isCompact_singleton⟩, singleton_nonempty _⟩ := by rfl

@[simp, grind =]
lemma coe_ex42FourMap_zero :
    (ex42FourMap 0 : Set unitInterval) = {s : unitInterval | (1 / 2 : ℝ) ≤ s} := by
  simp [ex42FourMap_def]

@[simp, grind =]
lemma coe_ex42FourMap_of_ne_zero {t : unitInterval} (ht : t ≠ 0) :
    (ex42FourMap t : Set unitInterval) = {ex42FourBranch t} := by
  simp [ex42FourMap_def, ht]

/-- `ex42FourMap` is upper hemicontinuous (Example 4.2(4)). -/
theorem upperHemicontinuous_ex42FourMap :
    UpperHemicontinuous (fun t ↦ (ex42FourMap t : Set unitInterval)) := by
  intro t V hV
  obtain ⟨U, hU_open, hFU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
  by_cases ht : t = 0
  · subst ht
    have hhalfU : halfUnit ∈ U := hFU (by simp [coe_ex42FourMap_zero])
    have hpre : ex42FourBranch ⁻¹' U ∈ 𝓝 (0 : unitInterval) :=
      (hU_open.preimage continuous_ex42FourBranch).mem_nhds (by
        rw [mem_preimage, ex42FourBranch_zero]; exact hhalfU)
    refine Filter.mem_of_superset hpre fun s hs ↦ ?_
    by_cases hs0 : s = 0
    · subst hs0; exact hV
    · refine Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr ?_) hUV
      dsimp only; rw [coe_ex42FourMap_of_ne_zero hs0, singleton_subset_iff]; exact hs
  · have hbrU : ex42FourBranch t ∈ U := by
      have hmem : (ex42FourMap t : Set unitInterval) ⊆ U := hFU
      rw [coe_ex42FourMap_of_ne_zero ht, singleton_subset_iff] at hmem; exact hmem
    have hopen : IsOpen ({(0 : unitInterval)}ᶜ ∩ ex42FourBranch ⁻¹' U) :=
      isClosed_singleton.isOpen_compl.inter (hU_open.preimage continuous_ex42FourBranch)
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨ht, hbrU⟩) fun s hs ↦ ?_
    refine Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr ?_) hUV
    dsimp only; rw [coe_ex42FourMap_of_ne_zero hs.1, singleton_subset_iff]; exact hs.2

/-- Example 4.2(4): $\mathcal{O}_F(0) = \{(0, t, t, \ldots) : t \in [1/2, 1]\}$ is homeomorphic to
$[0, 1]$. -/
theorem nonempty_orbitSet_ex42FourMap_homeomorph :
    Nonempty (↥(orbitSet (fun t ↦ (ex42FourMap t : Set unitInterval)) 0) ≃ₜ unitInterval) := by
  let Y : Set unitInterval := {s : unitInterval | (1 / 2 : ℝ) ≤ s}
  have hY_closed : IsClosed Y := isClosed_le continuous_const continuous_subtype_val
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY_closed.isCompact
  obtain ⟨e₁⟩ := nonempty_orbitSet_homeomorph_of_constTail
    (F := fun t ↦ (ex42FourMap t : Set unitInterval)) (Y := Y) coe_ex42FourMap_zero
    fun y hy ↦ by
      have hy' : (1 / 2 : ℝ) ≤ y := hy
      have hne : y ≠ 0 := fun h0 ↦ by rw [h0] at hy'; norm_num at hy'
      rw [coe_ex42FourMap_of_ne_zero hne, ex42FourBranch_eq_self hy']
  let e₂ : unitInterval ≃ₜ ↥Y := by
    let eqv : unitInterval ≃ ↥Y :=
      { toFun := fun t ↦ ⟨⟨1 / 2 + (t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
          by change (1 / 2 : ℝ) ≤ 1 / 2 + (t : ℝ) / 2; linarith [t.2.1]⟩
        invFun := fun y ↦ ⟨2 * (y.1 : ℝ) - 1,
          by have hy' : (1 / 2 : ℝ) ≤ (y.1 : ℝ) := y.2; linarith, by linarith [y.1.2.2]⟩
        left_inv := fun t ↦ Subtype.ext (by dsimp; ring)
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (by dsimp; ring)) }
    refine Continuous.homeoOfEquivCompactToT2 (f := eqv) ?_
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_const.add (continuous_subtype_val.div_const 2)
  exact ⟨e₁.trans e₂.symm⟩

end Example42

section Proposition43

/-- Set-valued map $F \colon [0, 1] \to 2^{[0, 1]}$ in Proposition 4.3 (`\label{ex0}`):
$F(r) = [0, 1]$ and $F(t) = \{r\}$ for $t \neq r$. -/
noncomputable def infDimOrbitMap (r t : unitInterval) :
    TopologicalSpace.NonemptyCompacts unitInterval :=
  if t = r then ⊤ else ⟨⟨{r}, isCompact_singleton⟩, singleton_nonempty r⟩
lemma infDimOrbitMap_def (r t : unitInterval) :
    infDimOrbitMap r t =
      if t = r then ⊤ else ⟨⟨{r}, isCompact_singleton⟩, singleton_nonempty r⟩ := by rfl
@[simp, grind =]
lemma coe_infDimOrbitMap_self (r : unitInterval) :
    (infDimOrbitMap r r : Set unitInterval) = Set.univ := by simp [infDimOrbitMap_def]
@[simp, grind =]
lemma coe_infDimOrbitMap_of_ne {r t : unitInterval} (ht : t ≠ r) :
    (infDimOrbitMap r t : Set unitInterval) = {r} := by simp [infDimOrbitMap_def, ht]

/-- `infDimOrbitMap r` is upper hemicontinuous (Proposition 4.3). -/
theorem upperHemicontinuous_infDimOrbitMap (r : unitInterval) :
    UpperHemicontinuous (fun t ↦ (infDimOrbitMap r t : Set unitInterval)) := by
  intro t V hV
  obtain ⟨U, hU_open, hFU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
  by_cases ht : t = r
  · subst ht
    have hV_univ : V = Set.univ :=
      eq_univ_of_univ_subset (coe_infDimOrbitMap_self t ▸ subset_of_mem_nhdsSet hV)
    subst hV_univ
    exact Filter.Eventually.of_forall fun _ ↦
      mem_nhdsSet_iff_exists.mpr ⟨Set.univ, isOpen_univ, subset_univ _, subset_univ _⟩
  · have hrU : r ∈ U := by
      have hmem : (infDimOrbitMap r t : Set unitInterval) ⊆ U := hFU
      rw [coe_infDimOrbitMap_of_ne ht, singleton_subset_iff] at hmem; exact hmem
    refine Filter.mem_of_superset (isClosed_singleton.isOpen_compl.mem_nhds ht) fun s hs ↦ ?_
    refine Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr ?_) hUV
    dsimp only; rw [coe_infDimOrbitMap_of_ne hs, singleton_subset_iff]; exact hrU

/-- Proposition 4.3 (`\label{ex0}`): For every $t_0 \in [0, 1]$, $\mathcal{O}_F(t_0)$ is a
continuum. -/
theorem isContinuum_orbitSet_infDimOrbitMap (r t₀ : unitInterval) :
    TopologicalSpace.IsContinuum
      (orbitSet (fun t ↦ (infDimOrbitMap r t : Set unitInterval)) t₀) := by
  refine isContinuum_orbitSet (infDimOrbitMap r) (upperHemicontinuous_infDimOrbitMap r)
    (fun t ↦ ?_) t₀
  by_cases ht : t = r
  · subst ht; rw [coe_infDimOrbitMap_self]; exact isConnected_univ
  · rw [coe_infDimOrbitMap_of_ne ht]; exact isConnected_singleton

/-- Sequence $(t_0, r, s_0, r, s_1, r, \ldots) \in [0, 1]^{\mathbb{N}}$ used in Proposition 4.3. -/
def infDimOrbitEmbedSeq (r t₀ : unitInterval) (s : ℕ → unitInterval) : ℕ → unitInterval
  | 0 => t₀
  | n + 1 => if Even n then r else s (n / 2)
lemma infDimOrbitEmbedSeq_def (r t₀ : unitInterval) (s : ℕ → unitInterval) :
    infDimOrbitEmbedSeq r t₀ s = fun n ↦ match n with
      | 0 => t₀
      | n + 1 => if Even n then r else s (n / 2) := by ext n; cases n <;> rfl
@[simp, grind =]
lemma infDimOrbitEmbedSeq_zero (r t₀ : unitInterval) (s : ℕ → unitInterval) :
    infDimOrbitEmbedSeq r t₀ s 0 = t₀ := by rfl
@[simp, grind =]
lemma infDimOrbitEmbedSeq_two_mul_add_one (r t₀ : unitInterval) (s : ℕ → unitInterval) (k : ℕ) :
    infDimOrbitEmbedSeq r t₀ s (2 * k + 1) = r := by simp [infDimOrbitEmbedSeq_def]
@[simp, grind =]
lemma infDimOrbitEmbedSeq_two_mul_add_two (r t₀ : unitInterval) (s : ℕ → unitInterval) (k : ℕ) :
    infDimOrbitEmbedSeq r t₀ s (2 * k + 2) = s k := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [infDimOrbitEmbedSeq_def, hodd, hdiv]

/-- Every sequence $(t_0, r, s_0, r, s_1, r, \ldots)$ lies in $\mathcal{O}_F(t_0)$. -/
theorem infDimOrbitEmbedSeq_mem_orbitSet (r t₀ : unitInterval) (s : ℕ → unitInterval) :
    infDimOrbitEmbedSeq r t₀ s ∈
      orbitSet (fun t ↦ (infDimOrbitMap r t : Set unitInterval)) t₀ := by
  refine mem_orbitSet_iff.mpr ⟨rfl, fun n ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hstep : infDimOrbitEmbedSeq r t₀ s (k + k + 1) = r := by
      simpa [two_mul] using infDimOrbitEmbedSeq_two_mul_add_one r t₀ s k
    rw [hstep]
    by_cases hprev : infDimOrbitEmbedSeq r t₀ s (k + k) = r
    · rw [hprev, coe_infDimOrbitMap_self]; exact mem_univ r
    · rw [coe_infDimOrbitMap_of_ne hprev]; exact mem_singleton r
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, infDimOrbitEmbedSeq_two_mul_add_one,
      coe_infDimOrbitMap_self]
    exact mem_univ _

/-- The embedding $\varphi \colon [0, 1]^{\mathbb{N}} \to \mathcal{O}_F(t_0)$ given by
$\varphi(s) = (t_0, r, s_0, r, s_1, r, \ldots)$ in Proposition 4.3 (`\label{ex0}`). -/
def infDimOrbitEmbed (r t₀ : unitInterval) (s : ℕ → unitInterval) :
    ↥(orbitSet (fun t ↦ (infDimOrbitMap r t : Set unitInterval)) t₀) :=
  ⟨infDimOrbitEmbedSeq r t₀ s, infDimOrbitEmbedSeq_mem_orbitSet r t₀ s⟩
@[simp, grind =]
lemma coe_infDimOrbitEmbed (r t₀ : unitInterval) (s : ℕ → unitInterval) :
    (infDimOrbitEmbed r t₀ s : ℕ → unitInterval) = infDimOrbitEmbedSeq r t₀ s := by rfl

/-- Proposition 4.3 (`\label{ex0}`): $\varphi \colon [0, 1]^{\mathbb{N}} \to \mathcal{O}_F(t_0)$
is a topological embedding, so $\mathcal{O}_F(t_0)$ is an infinite-dimensional continuum. -/
theorem isEmbedding_infDimOrbitEmbed (r t₀ : unitInterval) :
    Topology.IsEmbedding (infDimOrbitEmbed r t₀) := by
  have hcont : Continuous (infDimOrbitEmbed r t₀) := by
    refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
    simp only [infDimOrbitEmbedSeq_def]
    cases n with
    | zero => exact continuous_const
    | succ n => dsimp only; split_ifs <;> [exact continuous_const; exact continuous_apply (n / 2)]
  have hinj : Function.Injective (infDimOrbitEmbed r t₀) := fun s₁ s₂ h ↦ funext fun k ↦ by
    simpa using congrFun (congrArg Subtype.val h) (2 * k + 2)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

end Proposition43

end Papers.arxiv_2507_12272
