module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Power Graphs, Reduced Power Graphs, and Cyclic Order Classification

Lean 4 formalization of the power graph preliminaries, the generator equivalence relation `~`,
the reduced power graph $R(G)$, and the divisibility classification of reduced power graphs of
finite cyclic groups from L. Sunil Chandran and Jinia Ghosh, *Boxicity and Cubicity of Divisor
Graphs and Power Graphs* (`arXiv:2501.16233v2`, `main.tex`),
built over `PaperLib.GroupTheory.PowerGraph.Basic`.

## Main declarations

- **Power graph positive-exponent characterization**:
  - `Papers.arxiv_2501_16233.powerGraph_adj_iff_exists_pos_pow`.
- **Generator equivalence relation and element orders**:
  - `Papers.arxiv_2501_16233.genSetoid`, `Papers.arxiv_2501_16233.genSetoid_rel_iff`,
    `Papers.arxiv_2501_16233.GenClass`, `Papers.arxiv_2501_16233.genClassMk`,
    `Papers.arxiv_2501_16233.genClassMk_eq_iff`,
    `Papers.arxiv_2501_16233.isClique_powerGraph_genClass`,
    `Papers.arxiv_2501_16233.genClassOrder`,
    `Papers.arxiv_2501_16233.genClassOrder_mk`,
    `Papers.arxiv_2501_16233.powerGraph_adj_congr_of_zpowers_eq`.
- **Reduced power graph $R(G)$ and induced-subgraph / blowup relations**:
  - `Papers.arxiv_2501_16233.reducedPowerGraph`,
    `Papers.arxiv_2501_16233.reducedPowerGraph_adj_mk`,
    `Papers.arxiv_2501_16233.reducedPowerGraph_adj_mk_iff_zpowers`,
    `Papers.arxiv_2501_16233.reducedPowerGraphCongr`,
    `Papers.arxiv_2501_16233.reducedPowerGraphEmbedding`,
    `Papers.arxiv_2501_16233.powerGraph_adj_iff_genClassMk`.
- **Finite cyclic groups and divisor bijection**:
  - `Papers.arxiv_2501_16233.mem_zpowers_iff_orderOf_dvd_of_isCyclic`,
    `Papers.arxiv_2501_16233.zpowers_le_iff_orderOf_dvd_of_isCyclic`,
    `Papers.arxiv_2501_16233.zpowers_eq_iff_orderOf_eq_of_isCyclic`,
    `Papers.arxiv_2501_16233.exists_orderOf_eq_of_dvd_natCard_of_isCyclic`,
    `Papers.arxiv_2501_16233.genClassOrderEquivDivisors`,
    `Papers.arxiv_2501_16233.genClassOrderEquivDivisors_apply_coe`,
    `Papers.arxiv_2501_16233.genClassOrderEquivDivisorsOfCardEq`,
    `Papers.arxiv_2501_16233.reducedPowerGraph_adj_iff_dvd_of_isCyclic`,
    `Papers.arxiv_2501_16233.natCard_multiplicative_zmod`.
- **Concrete witnesses on `Multiplicative (ZMod 6)`**:
  - `Papers.arxiv_2501_16233.reducedPowerGraph_zmod_six_not_adj_orders_two_three`,
    `Papers.arxiv_2501_16233.reducedPowerGraph_zmod_six_adj_orders_two_six`,
    `Papers.arxiv_2501_16233.genClassMk_zmod_six_one_eq_five`,
    `Papers.arxiv_2501_16233.natCard_genClass_zmod_six`.

## Source correspondence

- `main.tex`:
  - Section `\label{sec: power graphs}`, Definition `\label{def power graph}` (lines 252–263):
    `powerGraph_adj_iff_exists_pos_pow`.
  - Section `\label{divisor and power}`, reduced power graph construction (lines 335–350):
    `genSetoid`, `GenClass`, `genClassMk`, `isClique_powerGraph_genClass`, `genClassOrder`,
    `powerGraph_adj_congr_of_zpowers_eq`, `reducedPowerGraph`, `reducedPowerGraphCongr`.
  - Observation `\label{boxicity of reduced power graph}` (lines 351–359):
    `reducedPowerGraphEmbedding`, `powerGraph_adj_iff_genClassMk`.
  - Observation `\label{reduced power graph is a divisor graph}` (lines 365–372):
    `genClassOrderEquivDivisors`, `genClassOrderEquivDivisorsOfCardEq`,
    `reducedPowerGraph_adj_iff_dvd_of_isCyclic`, `natCard_multiplicative_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### Positive-Exponent Power Graph Adjacency -/

/-- In a finite group `G`, two elements are adjacent in `Group.powerGraph G` if and only if they
are distinct and one is a positive natural-number power of the other. -/
theorem Papers.arxiv_2501_16233.powerGraph_adj_iff_exists_pos_pow
    {G : Type*} [Group G] [Finite G] {x y : G} :
    (Group.powerGraph G).Adj x y ↔
      x ≠ y ∧ ((∃ m : ℕ, 0 < m ∧ y ^ m = x) ∨ (∃ m : ℕ, 0 < m ∧ x ^ m = y)) := by
  rw [Group.powerGraph_adj_iff_exists_pow]
  refine and_congr_right fun _ ↦ ?_
  refine or_congr ?_ ?_
  · refine ⟨?_, fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩⟩
    rintro ⟨m, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨orderOf y, orderOf_pos y, by simp [pow_orderOf_eq_one]⟩
    · exact ⟨m, hm, rfl⟩
  · refine ⟨?_, fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩⟩
    rintro ⟨m, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨orderOf x, orderOf_pos x, by simp [pow_orderOf_eq_one]⟩
    · exact ⟨m, hm, rfl⟩

open Papers.arxiv_2501_16233

/-! ### Generator Equivalence Relation and Classes -/

/-- The generator equivalence relation on a group `G`, relating `x` and `y` when they generate
the same cyclic subgroup (`Subgroup.zpowers x = Subgroup.zpowers y`). -/
def Papers.arxiv_2501_16233.genSetoid (G : Type*) [Group G] : Setoid G where
  r x y := Subgroup.zpowers x = Subgroup.zpowers y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional expansion of `Papers.arxiv_2501_16233.genSetoid`. -/
lemma Papers.arxiv_2501_16233.genSetoid_def (G : Type*) [Group G] :
    genSetoid G =
      { r := fun x y ↦ Subgroup.zpowers x = Subgroup.zpowers y
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genSetoid_rel_iff {G : Type*} [Group G] {x y : G} :
    (genSetoid G).r x y ↔ Subgroup.zpowers x = Subgroup.zpowers y :=
  Iff.rfl

/-- The quotient type of generator equivalence classes of a group `G`. -/
abbrev Papers.arxiv_2501_16233.GenClass (G : Type*) [Group G] : Type _ :=
  Quotient (genSetoid G)

/-- The canonical projection mapping an element `x : G` to its generator equivalence class. -/
def Papers.arxiv_2501_16233.genClassMk {G : Type*} [Group G] (x : G) : GenClass G :=
  Quotient.mk (genSetoid G) x

/-- Definitional expansion of `Papers.arxiv_2501_16233.genClassMk`. -/
lemma Papers.arxiv_2501_16233.genClassMk_def {G : Type*} [Group G] (x : G) :
    genClassMk x = Quotient.mk (genSetoid G) x := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genClassMk_eq_iff {G : Type*} [Group G] {x y : G} :
    genClassMk x = genClassMk y ↔ Subgroup.zpowers x = Subgroup.zpowers y :=
  Quotient.eq (r := genSetoid G)

/-- The quotient projection `genClassMk` is surjective. -/
theorem Papers.arxiv_2501_16233.genClassMk_surjective {G : Type*} [Group G] :
    Function.Surjective (genClassMk (G := G)) :=
  Quotient.mk_surjective

@[simp]
theorem Papers.arxiv_2501_16233.genClassMk_out {G : Type*} [Group G] (c : GenClass G) :
    genClassMk (Quotient.out c) = c :=
  Quotient.out_eq c

/-- Distinct elements in the same generator equivalence class are adjacent in
`Group.powerGraph G`. -/
theorem Papers.arxiv_2501_16233.powerGraph_adj_of_genClassMk_eq {G : Type*} [Group G]
    {x y : G} (hxy : x ≠ y) (heq : genClassMk x = genClassMk y) :
    (Group.powerGraph G).Adj x y := by
  have hz : Subgroup.zpowers x = Subgroup.zpowers y := genClassMk_eq_iff.mp heq
  exact Group.powerGraph_adj.mpr ⟨hxy, Or.inl (hz ▸ Subgroup.mem_zpowers x)⟩

/-- Every generator equivalence class forms a clique in `Group.powerGraph G`. -/
theorem Papers.arxiv_2501_16233.isClique_powerGraph_genClass {G : Type*} [Group G]
    (c : GenClass G) :
    (Group.powerGraph G).IsClique {y : G | genClassMk y = c} := by
  intro x hx y hy hxy
  exact powerGraph_adj_of_genClassMk_eq hxy (hx.trans hy.symm)

/-- The element order shared by all members of a generator equivalence class `c : GenClass G`. -/
noncomputable def Papers.arxiv_2501_16233.genClassOrder {G : Type*} [Group G] :
    GenClass G → ℕ :=
  Quotient.lift orderOf fun x y (h : Subgroup.zpowers x = Subgroup.zpowers y) ↦ by
    rw [← Nat.card_zpowers x, ← Nat.card_zpowers y, h]

/-- Definitional expansion of `Papers.arxiv_2501_16233.genClassOrder`. -/
lemma Papers.arxiv_2501_16233.genClassOrder_def (G : Type*) [Group G] :
    genClassOrder (G := G) =
      Quotient.lift orderOf fun x y (h : Subgroup.zpowers x = Subgroup.zpowers y) ↦ by
        rw [← Nat.card_zpowers x, ← Nat.card_zpowers y, h] :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genClassOrder_mk {G : Type*} [Group G] (x : G) :
    genClassOrder (genClassMk x) = orderOf x :=
  rfl

/-- In a finite group `G`, every generator equivalence class has positive order. -/
theorem Papers.arxiv_2501_16233.genClassOrder_pos {G : Type*} [Group G] [Finite G]
    (c : GenClass G) : 0 < genClassOrder c := by
  obtain ⟨x, rfl⟩ := genClassMk_surjective c
  exact orderOf_pos x

/-- In any group `G`, the order of every generator equivalence class divides `Nat.card G`. -/
theorem Papers.arxiv_2501_16233.genClassOrder_dvd_natCard {G : Type*} [Group G]
    (c : GenClass G) : genClassOrder c ∣ Nat.card G := by
  obtain ⟨x, rfl⟩ := genClassMk_surjective c
  exact orderOf_dvd_natCard x

/-- Power-graph adjacency is uniform across representatives of two distinct generator equivalence
classes. -/
theorem Papers.arxiv_2501_16233.powerGraph_adj_congr_of_zpowers_eq {G : Type*} [Group G]
    {x x' y y' : G}
    (hx : Subgroup.zpowers x = Subgroup.zpowers x')
    (hy : Subgroup.zpowers y = Subgroup.zpowers y')
    (hne : Subgroup.zpowers x ≠ Subgroup.zpowers y) :
    (Group.powerGraph G).Adj x y ↔ (Group.powerGraph G).Adj x' y' := by
  have hxy : x ≠ y := fun h ↦ hne (congrArg Subgroup.zpowers h)
  have hxy' : x' ≠ y' := fun h ↦ hne (hx.trans ((congrArg Subgroup.zpowers h).trans hy.symm))
  simp only [Group.powerGraph_adj, ne_eq, hxy, hxy', not_false_eq_true, true_and]
  have hmem₁ : x ∈ Subgroup.zpowers y ↔ x' ∈ Subgroup.zpowers y' := by
    rw [← Subgroup.zpowers_le, ← Subgroup.zpowers_le, hx, hy]
  have hmem₂ : y ∈ Subgroup.zpowers x ↔ y' ∈ Subgroup.zpowers x' := by
    rw [← Subgroup.zpowers_le, ← Subgroup.zpowers_le, hx, hy]
  exact or_congr hmem₁ hmem₂

/-! ### Reduced Power Graph -/

/-- The reduced power graph `R(G)` on the generator equivalence classes `GenClass G`, where two
distinct classes `[x]` and `[y]` are adjacent if and only if `x` and `y` are adjacent in
`Group.powerGraph G`. -/
def Papers.arxiv_2501_16233.reducedPowerGraph (G : Type*) [Group G] :
    SimpleGraph (GenClass G) where
  Adj c₁ c₂ :=
    c₁ ≠ c₂ ∧
      ∃ x y : G, genClassMk x = c₁ ∧ genClassMk y = c₂ ∧ (Group.powerGraph G).Adj x y
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, let ⟨x, y, hx, hy, hadj⟩ := h.2; ⟨y, x, hy, hx, hadj.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `Papers.arxiv_2501_16233.reducedPowerGraph`. -/
lemma Papers.arxiv_2501_16233.reducedPowerGraph_def (G : Type*) [Group G] :
    reducedPowerGraph G =
      { Adj := fun c₁ c₂ ↦
          c₁ ≠ c₂ ∧
            ∃ x y : G, genClassMk x = c₁ ∧ genClassMk y = c₂ ∧ (Group.powerGraph G).Adj x y
        symm := ⟨fun _ _ h ↦
          ⟨h.1.symm, let ⟨x, y, hx, hy, hadj⟩ := h.2; ⟨y, x, hy, hx, hadj.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Characterization of adjacency in `reducedPowerGraph G` between arbitrary equivalence
classes. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraph_adj {G : Type*} [Group G]
    {c₁ c₂ : GenClass G} :
    (reducedPowerGraph G).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧
        ∃ x y : G, genClassMk x = c₁ ∧ genClassMk y = c₂ ∧ (Group.powerGraph G).Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraph_adj_mk {G : Type*} [Group G] {x y : G} :
    (reducedPowerGraph G).Adj (genClassMk x) (genClassMk y) ↔
      genClassMk x ≠ genClassMk y ∧ (Group.powerGraph G).Adj x y := by
  refine ⟨fun ⟨hne, x', y', hx', hy', hadj⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, hadj⟩ ↦ ⟨hne, x, y, rfl, rfl, hadj⟩⟩
  have hne' : Subgroup.zpowers x' ≠ Subgroup.zpowers y' := by
    intro h
    apply hne
    rw [← hx', ← hy', genClassMk_eq_iff]
    exact h
  exact (powerGraph_adj_congr_of_zpowers_eq
    (genClassMk_eq_iff.mp hx') (genClassMk_eq_iff.mp hy') hne').mp hadj

/-- Adjacency of classes `genClassMk x` and `genClassMk y` in `reducedPowerGraph G` expressed via
inclusion and inequality of generated cyclic subgroups. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraph_adj_mk_iff_zpowers {G : Type*} [Group G]
    {x y : G} :
    (reducedPowerGraph G).Adj (genClassMk x) (genClassMk y) ↔
      Subgroup.zpowers x ≠ Subgroup.zpowers y ∧
        (Subgroup.zpowers x ≤ Subgroup.zpowers y ∨ Subgroup.zpowers y ≤ Subgroup.zpowers x) := by
  rw [reducedPowerGraph_adj_mk, ne_eq, genClassMk_eq_iff, Group.powerGraph_adj,
    Subgroup.zpowers_le, Subgroup.zpowers_le]
  refine ⟨fun ⟨hne, _, hle⟩ ↦ ⟨hne, hle⟩, fun ⟨hne, hle⟩ ↦ ?_⟩
  exact ⟨hne, fun h ↦ hne (congrArg Subgroup.zpowers h), hle⟩

private lemma map_zpowers_eq_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {x y : G} :
    Subgroup.zpowers (e x) = Subgroup.zpowers (e y) ↔ Subgroup.zpowers x = Subgroup.zpowers y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa [MonoidHom.map_zpowers] using congrArg (Subgroup.map e.toMonoidHom) h⟩
  have h' : Subgroup.zpowers (e.symm (e x)) = Subgroup.zpowers (e.symm (e y)) := by
    simpa [MonoidHom.map_zpowers] using congrArg (Subgroup.map e.symm.toMonoidHom) h
  simpa using h'

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`reducedPowerGraph G` and `reducedPowerGraph H`. -/
def Papers.arxiv_2501_16233.reducedPowerGraphCongr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : reducedPowerGraph G ≃g reducedPowerGraph H where
  toFun := Quotient.map' e fun x y (h : Subgroup.zpowers x = Subgroup.zpowers y) ↦ by
    simpa [MonoidHom.map_zpowers] using congrArg (Subgroup.map e.toMonoidHom) h
  invFun := Quotient.map' e.symm fun x y (h : Subgroup.zpowers x = Subgroup.zpowers y) ↦ by
    simpa [MonoidHom.map_zpowers] using congrArg (Subgroup.map e.symm.toMonoidHom) h
  left_inv c := by
    obtain ⟨x, rfl⟩ := genClassMk_surjective c
    change genClassMk (e.symm (e x)) = genClassMk x
    simp
  right_inv c := by
    obtain ⟨y, rfl⟩ := genClassMk_surjective c
    change genClassMk (e (e.symm y)) = genClassMk y
    simp
  map_rel_iff' {c₁ c₂} := by
    obtain ⟨x, rfl⟩ := genClassMk_surjective c₁
    obtain ⟨y, rfl⟩ := genClassMk_surjective c₂
    change (reducedPowerGraph H).Adj (genClassMk (e x)) (genClassMk (e y)) ↔
      (reducedPowerGraph G).Adj (genClassMk x) (genClassMk y)
    simp only [reducedPowerGraph_adj_mk, ne_eq, genClassMk_eq_iff, map_zpowers_eq_iff]
    exact and_congr_right fun _ ↦ by
      simpa using (e.powerGraphIso.map_adj_iff (v := x) (w := y))

/-- Definitional expansion of `Papers.arxiv_2501_16233.reducedPowerGraphCongr`. -/
lemma Papers.arxiv_2501_16233.reducedPowerGraphCongr_def {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    (reducedPowerGraphCongr e : GenClass G → GenClass H) =
      Quotient.map' e fun x y (h : Subgroup.zpowers x = Subgroup.zpowers y) ↦ by
        simpa [MonoidHom.map_zpowers] using congrArg (Subgroup.map e.toMonoidHom) h :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphCongr_mk {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) :
    reducedPowerGraphCongr e (genClassMk x) = genClassMk (e x) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphCongr_symm_mk {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (y : H) :
    (reducedPowerGraphCongr e).symm (genClassMk y) = genClassMk (e.symm y) :=
  rfl

@[simp]
theorem Papers.arxiv_2501_16233.reducedPowerGraphCongr_refl (G : Type*) [Group G] :
    reducedPowerGraphCongr (MulEquiv.refl G) = SimpleGraph.Iso.refl := by
  ext c
  obtain ⟨x, rfl⟩ := genClassMk_surjective c
  rfl

@[simp]
theorem Papers.arxiv_2501_16233.reducedPowerGraphCongr_symm {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    reducedPowerGraphCongr e.symm = (reducedPowerGraphCongr e).symm :=
  rfl

@[simp]
theorem Papers.arxiv_2501_16233.reducedPowerGraphCongr_trans
    {G H K : Type*} [Group G] [Group H] [Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) :
    reducedPowerGraphCongr (e₁.trans e₂) =
      (reducedPowerGraphCongr e₁).trans (reducedPowerGraphCongr e₂) := by
  ext c
  obtain ⟨x, rfl⟩ := genClassMk_surjective c
  rfl

/-- Choosing one representative `Quotient.out c` from each generator equivalence class embeds
`reducedPowerGraph G` as an induced subgraph of `Group.powerGraph G`. -/
noncomputable def Papers.arxiv_2501_16233.reducedPowerGraphEmbedding
    (G : Type*) [Group G] : reducedPowerGraph G ↪g Group.powerGraph G where
  toFun := Quotient.out
  inj' c₁ c₂ h := by
    calc
      c₁ = genClassMk (Quotient.out c₁) := (genClassMk_out c₁).symm
      _ = genClassMk (Quotient.out c₂) := by rw [h]
      _ = c₂ := genClassMk_out c₂
  map_rel_iff' {c₁ c₂} := by
    have h₁ : genClassMk (Quotient.out c₁) = c₁ := genClassMk_out c₁
    have h₂ : genClassMk (Quotient.out c₂) = c₂ := genClassMk_out c₂
    conv_rhs => rw [← h₁, ← h₂]
    rw [reducedPowerGraph_adj_mk]
    refine ⟨fun hadj ↦ ⟨fun heq ↦ ?_, hadj⟩, fun h ↦ h.2⟩
    have hc : c₁ = c₂ := h₁.symm.trans (heq.trans h₂)
    exact hadj.ne (congrArg Quotient.out hc)

/-- Definitional expansion of `Papers.arxiv_2501_16233.reducedPowerGraphEmbedding`. -/
lemma Papers.arxiv_2501_16233.reducedPowerGraphEmbedding_def (G : Type*) [Group G] :
    (reducedPowerGraphEmbedding G : GenClass G → G) = Quotient.out :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphEmbedding_apply (G : Type*) [Group G]
    (c : GenClass G) :
    reducedPowerGraphEmbedding G c = Quotient.out c :=
  rfl

/-- Projecting the representative chosen by `reducedPowerGraphEmbedding G` back to `GenClass G`
recovers the original equivalence class. -/
theorem Papers.arxiv_2501_16233.genClassMk_reducedPowerGraphEmbedding (G : Type*) [Group G]
    (c : GenClass G) :
    genClassMk (reducedPowerGraphEmbedding G c) = c :=
  Quotient.out_eq c

/-- Blowup/twin characterization: two distinct elements `x` and `y` are adjacent in
`Group.powerGraph G` if and only if either they lie in the same generator equivalence class or
their classes are adjacent in `reducedPowerGraph G`. -/
theorem Papers.arxiv_2501_16233.powerGraph_adj_iff_genClassMk {G : Type*} [Group G]
    {x y : G} (hxy : x ≠ y) :
    (Group.powerGraph G).Adj x y ↔
      genClassMk x = genClassMk y ∨ (reducedPowerGraph G).Adj (genClassMk x) (genClassMk y) := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · by_cases heq : genClassMk x = genClassMk y
    · exact Or.inl heq
    · exact Or.inr (reducedPowerGraph_adj_mk.mpr ⟨heq, hadj⟩)
  · rcases h with heq | hadj
    · exact powerGraph_adj_of_genClassMk_eq hxy heq
    · exact (reducedPowerGraph_adj_mk.mp hadj).2

/-! ### Finite Cyclic Groups and Divisibility Isomorphism -/

/-- In a finite cyclic group `G`, `x ∈ Subgroup.zpowers y` if and only if
`orderOf x ∣ orderOf y`. -/
theorem Papers.arxiv_2501_16233.mem_zpowers_iff_orderOf_dvd_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {x y : G} :
    x ∈ Subgroup.zpowers y ↔ orderOf x ∣ orderOf y := by
  refine ⟨orderOf_dvd_of_mem_zpowers, fun hdvd ↦ ?_⟩
  classical
  have : Fintype G := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers y : Set G).toFinset ⊆
      Finset.univ.filter (fun a : G ↦ a ^ orderOf y = 1) := by
    intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rw [Set.mem_toFinset] at ha
    exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers ha)
  have hcard : (Finset.univ.filter (fun a : G ↦ a ^ orderOf y = 1)).card ≤
      (Subgroup.zpowers y : Set G).toFinset.card := by
    calc
      (Finset.univ.filter (fun a : G ↦ a ^ orderOf y = 1)).card ≤ orderOf y :=
        IsCyclic.card_pow_eq_one_le (orderOf_pos y)
      _ = Nat.card (Subgroup.zpowers y) := (Nat.card_zpowers y).symm
      _ = (Subgroup.zpowers y : Set G).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hx : x ∈ Finset.univ.filter (fun a : G ↦ a ^ orderOf y = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rw [← heq, Set.mem_toFinset] at hx
  exact hx

/-- In a finite cyclic group `G`, `Subgroup.zpowers x ≤ Subgroup.zpowers y` if and only if
`orderOf x ∣ orderOf y`. -/
theorem Papers.arxiv_2501_16233.zpowers_le_iff_orderOf_dvd_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {x y : G} :
    Subgroup.zpowers x ≤ Subgroup.zpowers y ↔ orderOf x ∣ orderOf y := by
  rw [Subgroup.zpowers_le]
  exact mem_zpowers_iff_orderOf_dvd_of_isCyclic

/-- In a finite cyclic group `G`, two elements generate the same cyclic subgroup if and only if
they have the same order. -/
theorem Papers.arxiv_2501_16233.zpowers_eq_iff_orderOf_eq_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {x y : G} :
    Subgroup.zpowers x = Subgroup.zpowers y ↔ orderOf x = orderOf y := by
  refine ⟨fun h ↦ by rw [← Nat.card_zpowers x, ← Nat.card_zpowers y, h], fun h ↦ ?_⟩
  exact le_antisymm
    (zpowers_le_iff_orderOf_dvd_of_isCyclic.mpr h.dvd)
    (zpowers_le_iff_orderOf_dvd_of_isCyclic.mpr h.symm.dvd)

/-- In a finite cyclic group `G`, every divisor `d` of `Nat.card G` is realized as `orderOf x`
for some element `x : G`. -/
theorem Papers.arxiv_2501_16233.exists_orderOf_eq_of_dvd_natCard_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : d ∣ Nat.card G) :
    ∃ x : G, orderOf x = d := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic G›
  refine ⟨g ^ (Nat.card G / d), ?_⟩
  rw [orderOf_pow g, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd Nat.card_pos.ne']

/-- In a finite cyclic group `G`, `genClassOrder` is injective on generator equivalence
classes. -/
theorem Papers.arxiv_2501_16233.genClassOrder_injective_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Function.Injective (genClassOrder (G := G)) := by
  intro c₁ c₂ h
  obtain ⟨x, rfl⟩ := genClassMk_surjective c₁
  obtain ⟨y, rfl⟩ := genClassMk_surjective c₂
  rw [genClassMk_eq_iff, zpowers_eq_iff_orderOf_eq_of_isCyclic]
  exact h

/-- For any finite cyclic group `G`, `genClassOrder` induces a bijection between the generator
equivalence classes `GenClass G` and the divisors of `Nat.card G`. -/
noncomputable def Papers.arxiv_2501_16233.genClassOrderEquivDivisors
    (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    GenClass G ≃ {d : ℕ // d ∈ (Nat.card G).divisors} where
  toFun c :=
    ⟨genClassOrder c, Nat.mem_divisors.mpr ⟨genClassOrder_dvd_natCard c, Nat.card_pos.ne'⟩⟩
  invFun d :=
    genClassMk (exists_orderOf_eq_of_dvd_natCard_of_isCyclic
      (Nat.mem_divisors.mp d.2).1).choose
  left_inv c := by
    apply genClassOrder_injective_of_isCyclic
    rw [genClassOrder_mk]
    exact (exists_orderOf_eq_of_dvd_natCard_of_isCyclic (G := G) (d := genClassOrder c)
      (genClassOrder_dvd_natCard c)).choose_spec
  right_inv d := by
    ext
    simp only [genClassOrder_mk]
    exact (exists_orderOf_eq_of_dvd_natCard_of_isCyclic (G := G) (d := d.1)
      (Nat.mem_divisors.mp d.2).1).choose_spec

/-- Definitional expansion of `Papers.arxiv_2501_16233.genClassOrderEquivDivisors`. -/
lemma Papers.arxiv_2501_16233.genClassOrderEquivDivisors_def
    (G : Type*) [Group G] [Finite G] [IsCyclic G] (c : GenClass G) :
    genClassOrderEquivDivisors G c =
      ⟨genClassOrder c, Nat.mem_divisors.mpr ⟨genClassOrder_dvd_natCard c, Nat.card_pos.ne'⟩⟩ :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genClassOrderEquivDivisors_apply_coe
    (G : Type*) [Group G] [Finite G] [IsCyclic G] (c : GenClass G) :
    ((genClassOrderEquivDivisors G c : {d : ℕ // d ∈ (Nat.card G).divisors}) : ℕ) =
      genClassOrder c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genClassOrder_symm_genClassOrderEquivDivisors
    (G : Type*) [Group G] [Finite G] [IsCyclic G]
    (d : {d : ℕ // d ∈ (Nat.card G).divisors}) :
    genClassOrder ((genClassOrderEquivDivisors G).symm d) = (d : ℕ) :=
  calc
    genClassOrder ((genClassOrderEquivDivisors G).symm d) =
        ((genClassOrderEquivDivisors G ((genClassOrderEquivDivisors G).symm d) :
          {d : ℕ // d ∈ (Nat.card G).divisors}) : ℕ) :=
      rfl
    _ = (d : ℕ) := congrArg Subtype.val ((genClassOrderEquivDivisors G).apply_symm_apply d)

/-- Variant of `genClassOrderEquivDivisors` parametrized by an explicit group order
`hn : Nat.card G = n`. -/
noncomputable def Papers.arxiv_2501_16233.genClassOrderEquivDivisorsOfCardEq
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    GenClass G ≃ {d : ℕ // d ∈ n.divisors} :=
  (genClassOrderEquivDivisors G).trans
    { toFun := fun d ↦ ⟨d.1, hn ▸ d.2⟩
      invFun := fun d ↦ ⟨d.1, hn.symm ▸ d.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Definitional expansion of
`Papers.arxiv_2501_16233.genClassOrderEquivDivisorsOfCardEq`. -/
lemma Papers.arxiv_2501_16233.genClassOrderEquivDivisorsOfCardEq_def
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (c : GenClass G) :
    genClassOrderEquivDivisorsOfCardEq hn c =
      ⟨genClassOrder c, hn ▸ (genClassOrderEquivDivisors G c).2⟩ :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genClassOrderEquivDivisorsOfCardEq_apply_coe
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (c : GenClass G) :
    ((genClassOrderEquivDivisorsOfCardEq hn c : {d : ℕ // d ∈ n.divisors}) : ℕ) =
      genClassOrder c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.genClassOrder_symm_genClassOrderEquivDivisorsOfCardEq
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (d : {d : ℕ // d ∈ n.divisors}) :
    genClassOrder ((genClassOrderEquivDivisorsOfCardEq hn).symm d) = (d : ℕ) :=
  calc
    genClassOrder ((genClassOrderEquivDivisorsOfCardEq hn).symm d) =
        ((genClassOrderEquivDivisorsOfCardEq hn
          ((genClassOrderEquivDivisorsOfCardEq hn).symm d) :
          {d : ℕ // d ∈ n.divisors}) : ℕ) :=
      rfl
    _ = (d : ℕ) := congrArg Subtype.val ((genClassOrderEquivDivisorsOfCardEq hn).apply_symm_apply d)

/-- For any finite cyclic group `G`, two generator equivalence classes `c₁` and `c₂` are adjacent
in `reducedPowerGraph G` if and only if they are distinct and one class order divides the
other. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraph_adj_iff_dvd_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {c₁ c₂ : GenClass G} :
    (reducedPowerGraph G).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ (genClassOrder c₁ ∣ genClassOrder c₂ ∨ genClassOrder c₂ ∣ genClassOrder c₁) := by
  obtain ⟨x, rfl⟩ := genClassMk_surjective c₁
  obtain ⟨y, rfl⟩ := genClassMk_surjective c₂
  simp only [reducedPowerGraph_adj_mk_iff_zpowers, zpowers_le_iff_orderOf_dvd_of_isCyclic,
    genClassOrder_mk, ne_eq, genClassMk_eq_iff]

/-- Divisibility-graph form of `reducedPowerGraph_adj_iff_dvd_of_isCyclic` with distinctness
expressed on class orders. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraph_adj_iff_order_ne_and_dvd_of_isCyclic
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {c₁ c₂ : GenClass G} :
    (reducedPowerGraph G).Adj c₁ c₂ ↔
      genClassOrder c₁ ≠ genClassOrder c₂ ∧
        (genClassOrder c₁ ∣ genClassOrder c₂ ∨ genClassOrder c₂ ∣ genClassOrder c₁) := by
  simp only [reducedPowerGraph_adj_iff_dvd_of_isCyclic, ne_eq,
    genClassOrder_injective_of_isCyclic.eq_iff]

/-- The cardinality of `Multiplicative (ZMod n)` equals `n` for every positive modulus `n`. -/
theorem Papers.arxiv_2501_16233.natCard_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card n]

/-! ### Non-Vacuity Witnesses on `Multiplicative (ZMod 6)` -/

private lemma orderOf_multiplicative_zmod_six_three :
    orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 := by
  refine orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) ?_ ?_
  · change Multiplicative.ofAdd ((2 : ℕ) • (3 : ZMod 6)) = Multiplicative.ofAdd 0
    decide
  · intro h
    have h' : (3 : ZMod 6) = 0 := Multiplicative.ofAdd.injective h
    exact absurd h' (by decide)

private lemma orderOf_multiplicative_zmod_six_two :
    orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
  refine orderOf_eq_prime (p := 3) (hp := ⟨Nat.prime_three⟩) ?_ ?_
  · change Multiplicative.ofAdd ((3 : ℕ) • (2 : ZMod 6)) = Multiplicative.ofAdd 0
    decide
  · intro h
    have h' : (2 : ZMod 6) = 0 := Multiplicative.ofAdd.injective h
    exact absurd h' (by decide)

private lemma orderOf_multiplicative_zmod_six_one :
    orderOf (Multiplicative.ofAdd (1 : ZMod 6)) = 6 := by
  calc
    orderOf (Multiplicative.ofAdd (1 : ZMod 6)) = Nat.card (Multiplicative (ZMod 6)) := by
      refine orderOf_eq_card_of_zpowers_eq_top ?_
      refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨(Multiplicative.toAdd x).val, ?_⟩
      change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod 6)) = x
      simp
    _ = 6 := natCard_multiplicative_zmod 6

/-- In `reducedPowerGraph (Multiplicative (ZMod 6))`, the classes of order `2` and `3` are
distinct and non-adjacent. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraph_zmod_six_not_adj_orders_two_three :
    genClassMk (Multiplicative.ofAdd (3 : ZMod 6)) ≠
        genClassMk (Multiplicative.ofAdd (2 : ZMod 6)) ∧
      ¬ (reducedPowerGraph (Multiplicative (ZMod 6))).Adj
          (genClassMk (Multiplicative.ofAdd (3 : ZMod 6)))
          (genClassMk (Multiplicative.ofAdd (2 : ZMod 6))) := by
  have hord₃ : genClassOrder (genClassMk (Multiplicative.ofAdd (3 : ZMod 6))) = 2 := by
    rw [genClassOrder_mk, orderOf_multiplicative_zmod_six_three]
  have hord₂ : genClassOrder (genClassMk (Multiplicative.ofAdd (2 : ZMod 6))) = 3 := by
    rw [genClassOrder_mk, orderOf_multiplicative_zmod_six_two]
  refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
  · have h := congrArg genClassOrder heq
    rw [hord₃, hord₂] at h
    omega
  · rw [reducedPowerGraph_adj_iff_dvd_of_isCyclic, hord₃, hord₂] at hadj
    omega

/-- In `reducedPowerGraph (Multiplicative (ZMod 6))`, the classes of order `2` and `6` are
adjacent. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraph_zmod_six_adj_orders_two_six :
    (reducedPowerGraph (Multiplicative (ZMod 6))).Adj
      (genClassMk (Multiplicative.ofAdd (3 : ZMod 6)))
      (genClassMk (Multiplicative.ofAdd (1 : ZMod 6))) := by
  have hord₃ : genClassOrder (genClassMk (Multiplicative.ofAdd (3 : ZMod 6))) = 2 := by
    rw [genClassOrder_mk, orderOf_multiplicative_zmod_six_three]
  have hord₁ : genClassOrder (genClassMk (Multiplicative.ofAdd (1 : ZMod 6))) = 6 := by
    rw [genClassOrder_mk, orderOf_multiplicative_zmod_six_one]
  rw [reducedPowerGraph_adj_iff_dvd_of_isCyclic, ne_eq,
    ← genClassOrder_injective_of_isCyclic.eq_iff, hord₃, hord₁]
  exact ⟨by omega, Or.inl (by decide)⟩

/-- In `Multiplicative (ZMod 6)`, the distinct generators `ofAdd 1` and `ofAdd 5` lie in the
same generator equivalence class and are adjacent in `Group.powerGraph`. -/
theorem Papers.arxiv_2501_16233.genClassMk_zmod_six_one_eq_five :
    genClassMk (Multiplicative.ofAdd (1 : ZMod 6)) =
        genClassMk (Multiplicative.ofAdd (5 : ZMod 6)) ∧
      (Group.powerGraph (Multiplicative (ZMod 6))).Adj
        (Multiplicative.ofAdd (1 : ZMod 6)) (Multiplicative.ofAdd (5 : ZMod 6)) := by
  have hne : Multiplicative.ofAdd (1 : ZMod 6) ≠ Multiplicative.ofAdd (5 : ZMod 6) := by
    intro h
    have h' : (1 : ZMod 6) = 5 := Multiplicative.ofAdd.injective h
    exact absurd h' (by decide)
  have heq : genClassMk (Multiplicative.ofAdd (1 : ZMod 6)) =
      genClassMk (Multiplicative.ofAdd (5 : ZMod 6)) := by
    rw [genClassMk_eq_iff]
    refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · rw [Subgroup.mem_zpowers_iff]
      refine ⟨5, ?_⟩
      change Multiplicative.ofAdd ((5 : ℤ) • (5 : ZMod 6)) = Multiplicative.ofAdd 1
      decide
    · rw [Subgroup.mem_zpowers_iff]
      refine ⟨5, ?_⟩
      change Multiplicative.ofAdd ((5 : ℤ) • (1 : ZMod 6)) = Multiplicative.ofAdd 5
      decide
  exact ⟨heq, powerGraph_adj_of_genClassMk_eq hne heq⟩

/-- The reduced power graph of `Multiplicative (ZMod 6)` has `4` vertices, matching the `4`
divisors of `6`. -/
theorem Papers.arxiv_2501_16233.natCard_genClass_zmod_six :
    Nat.card (GenClass (Multiplicative (ZMod 6))) = 4 := by
  have heq := Nat.card_congr
    (genClassOrderEquivDivisorsOfCardEq (natCard_multiplicative_zmod 6))
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

end
