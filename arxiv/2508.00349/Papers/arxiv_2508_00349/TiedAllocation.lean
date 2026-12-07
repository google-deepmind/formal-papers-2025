module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuga Kanaya, Kenjiro Takazawa, "On the
   Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular
   Matchings", arXiv:2508.00349 (v1), https://arxiv.org/abs/2508.00349. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00349.Defs

/-!
# House Allocation with Ties (HAT) Instances and First-Choice Decomposition

Formalizes Section 2.3 (`main.tex:533–609`) of Yuga Kanaya and Kenjiro Takazawa, *On the
Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
(`arXiv:2508.00349v2`), under standard Lean axioms:

- `HouseAllocationTies`: bipartite acceptability graph with last resorts and total-preorder
  preferences `(Γ(a), ≳_a)` for each applicant `a ∈ A`.
- `firstHouses`, `firstGraph` (`G_f`), `firstMatching` (`M_f`), and `secondHouses` (`s(a)` via the
  Dulmage–Mendelsohn even set of `G_f`).
- `voteDiff`, `IsPopular`, `GraphChar`, `weight`, and `OptChar`.

## Source correspondence

- Section 2.3 (`main.tex:533–609`): `Papers.arxiv_2508_00349.HouseAllocationTies`

## Formalization Notes

None.
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349

/-- An instance of the House Allocation problem with Ties (HAT) on applicant set `A` and house set
`H` (with last resorts `l : A → H`). -/
@[ext]
structure HouseAllocationTies (A H : Type*) where
  /-- Underlying bipartite acceptability graph `G = (A, H; E)` including last resorts. -/
  G : SimpleGraph (A ⊕ H)
  /-- Every edge of `G` joins an applicant in `A` and a house in `H`. -/
  isBipartite : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)
  /-- Last-resort dummy house `l(a)` attached to each applicant `a ∈ A`. -/
  lastResort : A → H
  /-- Each last resort `l(a)` is adjacent exclusively to `a`. -/
  adj_lastResort_iff : ∀ a' a : A, G.Adj (.inl a') (.inr (lastResort a)) ↔ a' = a
  /-- Every applicant has at least one non-last-resort neighbor in `G`. -/
  exists_nonLastResort_adj : ∀ a : A, ∃ h : H, h ≠ lastResort a ∧ G.Adj (.inl a) (.inr h)
  /-- No house is isolated in `G`. -/
  exists_applicant_adj : ∀ h : H, ∃ a : A, G.Adj (.inl a) (.inr h)
  /-- Weak preference `h₁ ≳_a h₂` of applicant `a` over adjacent houses. -/
  weakPref : A → H → H → Prop
  /-- Reflexivity of `≳_a` on `Γ(a)`. -/
  weakPref_refl : ∀ (a : A) {h : H}, G.Adj (.inl a) (.inr h) → weakPref a h h
  /-- Transitivity of `≳_a` on `Γ(a)`. -/
  weakPref_trans : ∀ (a : A) {h₁ h₂ h₃ : H},
    G.Adj (.inl a) (.inr h₁) → G.Adj (.inl a) (.inr h₂) → G.Adj (.inl a) (.inr h₃) →
    weakPref a h₁ h₂ → weakPref a h₂ h₃ → weakPref a h₁ h₃
  /-- Totality of `≳_a` on `Γ(a)`. -/
  weakPref_total : ∀ (a : A) {h₁ h₂ : H},
    G.Adj (.inl a) (.inr h₁) → G.Adj (.inl a) (.inr h₂) →
    weakPref a h₁ h₂ ∨ weakPref a h₂ h₁
  /-- `l(a)` is strictly less preferred than every non-last-resort neighbor in `Γ(a)`. -/
  strictPref_lastResort : ∀ (a : A) {h : H},
    G.Adj (.inl a) (.inr h) → h ≠ lastResort a →
    weakPref a h (lastResort a) ∧ ¬ weakPref a (lastResort a) h

namespace HouseAllocationTies

section General
variable {A H : Type*} (I : HouseAllocationTies A H)

lemma adj_lastResort (a : A) : I.G.Adj (.inl a) (.inr (I.lastResort a)) :=
  (I.adj_lastResort_iff a a).mpr rfl

lemma lastResort_injective : Function.Injective I.lastResort := fun a₁ a₂ h ↦
  (I.adj_lastResort_iff a₁ a₂).mp (h ▸ I.adj_lastResort a₁)

/-- Strict preference `h₁ ≻_a h₂` (`h₁ ≳_a h₂ ∧ ¬ (h₂ ≳_a h₁)`). -/
def strictPref (a : A) (h₁ h₂ : H) : Prop :=
  I.weakPref a h₁ h₂ ∧ ¬ I.weakPref a h₂ h₁

@[simp, grind =] lemma strictPref_iff {a : A} {h₁ h₂ : H} :
    I.strictPref a h₁ h₂ ↔ I.weakPref a h₁ h₂ ∧ ¬ I.weakPref a h₂ h₁ := by rw [strictPref]

/-- Indifference `h₁ ∼_a h₂` (`h₁ ≳_a h₂ ∧ h₂ ≳_a h₁`). -/
def indiff (a : A) (h₁ h₂ : H) : Prop :=
  I.weakPref a h₁ h₂ ∧ I.weakPref a h₂ h₁

@[simp, grind =] lemma indiff_iff {a : A} {h₁ h₂ : H} :
    I.indiff a h₁ h₂ ↔ I.weakPref a h₁ h₂ ∧ I.weakPref a h₂ h₁ := by rw [indiff]

lemma trichotomous {a : A} {h₁ h₂ : H} (hadj₁ : I.G.Adj (.inl a) (.inr h₁))
    (hadj₂ : I.G.Adj (.inl a) (.inr h₂)) :
    I.strictPref a h₁ h₂ ∨ I.indiff a h₁ h₂ ∨ I.strictPref a h₂ h₁ := by
  rw [strictPref_iff, indiff_iff, strictPref_iff]
  by_cases h12 : I.weakPref a h₁ h₂ <;> by_cases h21 : I.weakPref a h₂ h₁
  · exact Or.inr (Or.inl ⟨h12, h21⟩)
  · exact Or.inl ⟨h12, h21⟩
  · exact Or.inr (Or.inr ⟨h21, h12⟩)
  · rcases I.weakPref_total a hadj₁ hadj₂ with h | h <;> contradiction

/-- Every HAT instance admits an `A`-perfect matching (matching each `a` to `l(a)`). -/
theorem exists_isLeftPerfectMatching : ∃ M : I.G.Subgraph, IsLeftPerfectMatching I.G M := by
  let rel : A ⊕ H → A ⊕ H → Prop
    | .inl a, .inr h | .inr h, .inl a => h = I.lastResort a
    | _, _ => False
  let M : I.G.Subgraph :=
    { verts := Set.range Sum.inl ∪ Set.range (Sum.inr ∘ I.lastResort)
      Adj := rel
      adj_sub := by
        rintro (a | h) (a' | h') hr
        · cases hr
        · exact hr ▸ I.adj_lastResort a
        · exact (hr ▸ I.adj_lastResort a').symm
        · cases hr
      edge_vert := by
        rintro (a | h) (a' | h') hr
        · cases hr
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨a', congrArg Sum.inr hr.symm⟩
        · cases hr
      symm.symm := by rintro (a | h) (a' | h') hr <;> exact hr }
  refine ⟨M, isLeftPerfectMatching_iff.mpr ⟨?_, fun a ↦ Or.inl ⟨a, rfl⟩⟩⟩
  rintro (a | h) hv
  · refine ⟨.inr (I.lastResort a), rfl, ?_⟩
    rintro (a' | h') hr <;> [cases hr; exact congrArg Sum.inr hr]
  · rcases hv with ⟨a, ha⟩ | ⟨a, ha⟩
    · cases ha
    · cases Sum.inr.inj ha
      refine ⟨.inl a, rfl, ?_⟩
      rintro (a' | h') hr <;> [exact congrArg Sum.inl (I.lastResort_injective hr).symm; cases hr]

private lemma exists_matched_house {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (a : A) : ∃ h : H, M.Adj (.inl a) (.inr h) := by
  obtain ⟨w, hw, _⟩ := hM.isMatching (hM.inl_mem_verts a)
  rcases I.isBipartite.mem_of_adj (M.adj_sub hw) with ⟨_, ⟨h, rfl⟩⟩ | ⟨⟨h, hh⟩, _⟩
  · exact ⟨h, hw⟩
  · cases hh

/-- The house `M(a)` matched to applicant `a` under an `A`-perfect matching `M`. -/
noncomputable def matchedHouse {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) (a : A) : H :=
  (I.exists_matched_house hM a).choose

lemma m_adj_matchedHouse {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) (a : A) :
    M.Adj (.inl a) (.inr (I.matchedHouse hM a)) :=
  (I.exists_matched_house hM a).choose_spec

lemma g_adj_matchedHouse {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) (a : A) :
    I.G.Adj (.inl a) (.inr (I.matchedHouse hM a)) :=
  M.adj_sub (I.m_adj_matchedHouse hM a)

@[simp] lemma matchedHouse_eq_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    {a : A} {h : H} : I.matchedHouse hM a = h ↔ M.Adj (.inl a) (.inr h) := by
  refine ⟨fun heq ↦ heq ▸ I.m_adj_matchedHouse hM a, fun hadj ↦ ?_⟩
  exact Sum.inr.inj (hM.isMatching.eq_of_adj_left (I.m_adj_matchedHouse hM a) hadj)

/-- Integer edge-weight vector `w_M ∈ {0, 1, 2}^E` for HAT (`\eqref{EQweightHAT}`). -/
noncomputable def weightZ {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) : ℤ := by
  classical
  exact if I.strictPref e.1.1 e.1.2 (I.matchedHouse hM e.1.1) then 2
    else if I.indiff e.1.1 e.1.2 (I.matchedHouse hM e.1.1) then 1 else 0

/-- Real edge-weight vector `w_M : BipartiteEdge I.G → ℝ` for HAT (`\eqref{EQweightHAT}`). -/
noncomputable def weight {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) : ℝ :=
  (I.weightZ hM e : ℝ)

lemma weight_eq_coe_weightZ {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) : I.weight hM e = (I.weightZ hM e : ℝ) := by rw [weight]

lemma weightZ_eq_two_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weightZ hM e = 2 ↔ I.strictPref e.1.1 e.1.2 (I.matchedHouse hM e.1.1) := by
  rw [weightZ]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩

lemma weightZ_eq_one_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weightZ hM e = 1 ↔ I.indiff e.1.1 e.1.2 (I.matchedHouse hM e.1.1) := by
  rw [weightZ]
  split_ifs with h1 h2
  · rw [strictPref_iff] at h1; rw [indiff_iff]; exact ⟨fun h ↦ by omega, fun hi ↦ absurd hi.2 h1.2⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩

lemma weightZ_eq_zero_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weightZ hM e = 0 ↔ I.strictPref e.1.1 (I.matchedHouse hM e.1.1) e.1.2 := by
  rw [weightZ]
  have hm_adj := I.g_adj_matchedHouse hM e.1.1
  split_ifs with h1 h2
  · rw [strictPref_iff] at h1 ⊢; exact ⟨fun h ↦ by omega, fun hp ↦ absurd hp.1 h1.2⟩
  · rw [indiff_iff] at h2; rw [strictPref_iff]
    exact ⟨fun h ↦ by omega, fun hp ↦ absurd h2.1 hp.2⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases I.trichotomous e.2 hm_adj with hs | hi | hs'
    · exact absurd hs h1
    · exact absurd hi h2
    · exact hs'

lemma weight_eq_two_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 2 ↔ I.strictPref e.1.1 e.1.2 (I.matchedHouse hM e.1.1) := by
  rw [weight_eq_coe_weightZ, ← I.weightZ_eq_two_iff hM e]; norm_cast

lemma weight_eq_one_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 1 ↔ I.indiff e.1.1 e.1.2 (I.matchedHouse hM e.1.1) := by
  rw [weight_eq_coe_weightZ, ← I.weightZ_eq_one_iff hM e]; norm_cast

lemma weight_eq_zero_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 0 ↔ I.strictPref e.1.1 (I.matchedHouse hM e.1.1) e.1.2 := by
  rw [weight_eq_coe_weightZ, ← I.weightZ_eq_zero_iff hM e]; norm_cast

lemma weight_cases {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 0 ∨ I.weight hM e = 1 ∨ I.weight hM e = 2 := by
  rw [weight_eq_coe_weightZ, weightZ]
  split_ifs <;> norm_num

/-- Set `f(a) ⊆ H` of houses most preferred by applicant `a`. -/
def firstHouses (a : A) : Set H :=
  {h : H | I.G.Adj (.inl a) (.inr h) ∧ ∀ h' : H, I.G.Adj (.inl a) (.inr h') → I.weakPref a h h'}

@[simp, grind =] lemma mem_firstHouses_iff {a : A} {h : H} :
    h ∈ I.firstHouses a ↔
      I.G.Adj (.inl a) (.inr h) ∧
        ∀ h' : H, I.G.Adj (.inl a) (.inr h') → I.weakPref a h h' := by rw [firstHouses]; rfl

lemma lastResort_notMem_firstHouses (a a' : A) : I.lastResort a' ∉ I.firstHouses a := by
  rw [mem_firstHouses_iff]; rintro ⟨hadj, hmax⟩
  have ha : a = a' := (I.adj_lastResort_iff a a').mp hadj
  subst ha
  obtain ⟨h, hne, hhadj⟩ := I.exists_nonLastResort_adj a
  exact (I.strictPref_lastResort a hhadj hne).2 (hmax h hhadj)

/-- First-choice bipartite graph `G_f = (A, H; E_f)` with `E_f = {(a, h) | h ∈ f(a)}`. -/
def firstGraph : SimpleGraph (A ⊕ H) where
  Adj x y := match x, y with
    | .inl a, .inr h | .inr h, .inl a => h ∈ I.firstHouses a
    | _, _ => False
  symm := ⟨by rintro (a | h) (a' | h') hr <;> exact hr⟩
  loopless := ⟨by rintro (a | h) hr <;> exact hr⟩

@[simp, grind =] lemma firstGraph_adj_inl_inr_iff {a : A} {h : H} :
    I.firstGraph.Adj (.inl a) (.inr h) ↔ h ∈ I.firstHouses a := by rw [firstGraph]

@[simp, grind =] lemma firstGraph_adj_inr_inl_iff {h : H} {a : A} :
    I.firstGraph.Adj (.inr h) (.inl a) ↔ h ∈ I.firstHouses a := by rw [firstGraph]

@[simp] lemma firstGraph_not_adj_inl_inl (a a' : A) : ¬ I.firstGraph.Adj (.inl a) (.inl a') :=
  by rw [firstGraph]; simp

@[simp] lemma firstGraph_not_adj_inr_inr (h h' : H) : ¬ I.firstGraph.Adj (.inr h) (.inr h') :=
  by rw [firstGraph]; simp

lemma firstGraph_le : I.firstGraph ≤ I.G := by
  rintro (a | h) (a' | h') hr
  · exact absurd hr (I.firstGraph_not_adj_inl_inl a a')
  · exact (I.mem_firstHouses_iff.mp (I.firstGraph_adj_inl_inr_iff.mp hr)).1
  · exact (I.mem_firstHouses_iff.mp (I.firstGraph_adj_inr_inl_iff.mp hr)).1.symm
  · exact absurd hr (I.firstGraph_not_adj_inr_inr h h')

lemma firstGraph_isBipartiteWith :
    I.firstGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  ⟨I.isBipartite.disjoint, fun _ _ hab ↦ I.isBipartite.mem_of_adj (I.firstGraph_le hab)⟩

/-- Restricted subgraph `M_f = M ∩ E_f` inside `G_f`. -/
def firstMatching (M : I.G.Subgraph) : I.firstGraph.Subgraph where
  verts := {x | ∃ y, M.Adj x y ∧ I.firstGraph.Adj x y}
  Adj x y := M.Adj x y ∧ I.firstGraph.Adj x y
  adj_sub h := h.2
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩

@[simp, grind =] lemma firstMatching_adj_iff {M : I.G.Subgraph} {x y : A ⊕ H} :
    (I.firstMatching M).Adj x y ↔ M.Adj x y ∧ I.firstGraph.Adj x y := by rw [firstMatching]

@[simp, grind =] lemma mem_verts_firstMatching_iff {M : I.G.Subgraph} {x : A ⊕ H} :
    x ∈ (I.firstMatching M).verts ↔ ∃ y, M.Adj x y ∧ I.firstGraph.Adj x y := by
  rw [firstMatching]; rfl

lemma firstMatching_isMatching {M : I.G.Subgraph} (hM : M.IsMatching) :
    (I.firstMatching M).IsMatching := fun _ ⟨y, hy⟩ ↦
  ⟨y, I.firstMatching_adj_iff.mpr hy, fun _ hz ↦
    hM.eq_of_adj_left (I.firstMatching_adj_iff.mp hz).1 hy.1⟩

/-- Set `s(a) ⊆ H` of DM-even houses in `G_f` most preferred by applicant `a`. -/
def secondHouses (a : A) : Set H :=
  {h : H | I.G.Adj (.inl a) (.inr h) ∧ I.firstGraph.IsDMEven (.inr h) ∧
    ∀ h' : H, I.G.Adj (.inl a) (.inr h') → I.firstGraph.IsDMEven (.inr h') →
      I.weakPref a h h'}

@[simp, grind =] lemma mem_secondHouses_iff {a : A} {h : H} :
    h ∈ I.secondHouses a ↔
      I.G.Adj (.inl a) (.inr h) ∧ I.firstGraph.IsDMEven (.inr h) ∧
        ∀ h' : H, I.G.Adj (.inl a) (.inr h') → I.firstGraph.IsDMEven (.inr h') →
          I.weakPref a h h' := by rw [secondHouses]; rfl

/-- Graph-structural characterization of popular matchings in HAT. -/
def GraphChar (M : I.G.Subgraph) : Prop :=
  M.IsMatching ∧ (I.firstMatching M).IsMaxMatching ∧
    ∀ a : A, ∃ h ∈ I.firstHouses a ∪ I.secondHouses a, M.Adj (.inl a) (.inr h)

@[simp, grind =] lemma graphChar_iff {M : I.G.Subgraph} :
    I.GraphChar M ↔ M.IsMatching ∧ (I.firstMatching M).IsMaxMatching ∧
      ∀ a : A, ∃ h ∈ I.firstHouses a ∪ I.secondHouses a, M.Adj (.inl a) (.inr h) := by
  rw [GraphChar]

lemma GraphChar.isLeftPerfectMatching {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsLeftPerfectMatching I.G M := by
  rw [graphChar_iff] at hG
  exact isLeftPerfectMatching_iff.mpr
    ⟨hG.1, fun a ↦ let ⟨_, _, hadj⟩ := hG.2.2 a; M.edge_vert hadj⟩

private lemma exists_weakMax_in_finset (a : A) {S : Finset H} (hS : S.Nonempty)
    (hadj : ∀ h ∈ S, I.G.Adj (.inl a) (.inr h)) :
    ∃ h₀ ∈ S, ∀ h ∈ S, I.weakPref a h₀ h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert h₁ T _ ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨h₁, Finset.mem_singleton_self h₁, fun h hh ↦ by
        obtain rfl := Finset.mem_singleton.mp hh
        exact I.weakPref_refl a (hadj h hh)⟩
    · obtain ⟨h₀, hh₀T, hmax⟩ := ih hT (fun h hh ↦ hadj h (Finset.mem_insert_of_mem hh))
      have hh₁_adj := hadj h₁ (Finset.mem_insert_self h₁ T)
      have hh₀_adj := hadj h₀ (Finset.mem_insert_of_mem hh₀T)
      rcases I.weakPref_total a hh₁_adj hh₀_adj with h10 | h01
      · refine ⟨h₁, Finset.mem_insert_self h₁ T, fun h hh ↦ ?_⟩
        rcases Finset.mem_insert.mp hh with rfl | hhT
        · exact I.weakPref_refl a hh₁_adj
        · exact I.weakPref_trans a hh₁_adj hh₀_adj (hadj h (Finset.mem_insert_of_mem hhT))
            h10 (hmax h hhT)
      · refine ⟨h₀, Finset.mem_insert_of_mem hh₀T, fun h hh ↦ ?_⟩
        rcases Finset.mem_insert.mp hh with rfl | hhT
        · exact h01
        · exact hmax h hhT

lemma firstHouses_nonempty [Finite H] (a : A) : (I.firstHouses a).Nonempty := by
  classical
  let _ := Fintype.ofFinite H
  let S := Finset.univ.filter fun h : H ↦ I.G.Adj (.inl a) (.inr h)
  have hS : S.Nonempty := ⟨I.lastResort a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, I.adj_lastResort a⟩⟩
  obtain ⟨h₀, hh₀, hmax⟩ := I.exists_weakMax_in_finset a hS fun _ hh ↦ (Finset.mem_filter.mp hh).2
  exact ⟨h₀, I.mem_firstHouses_iff.mpr ⟨(Finset.mem_filter.mp hh₀).2, fun h hadj ↦
    hmax h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩⟩

lemma firstGraph_isDMEven_lastResort [Finite A] [Finite H] (a : A) :
    I.firstGraph.IsDMEven (.inr (I.lastResort a)) := by
  obtain ⟨M₀, hM₀⟩ := exists_isMaxMatching I.firstGraph
  refine isDMEven_iff.mpr ⟨M₀, hM₀, Subgraph.IsEvenVertex.of_notMem_verts fun hmem ↦ ?_⟩
  obtain ⟨w, hw, _⟩ := hM₀.isMatching hmem
  have hadj := M₀.adj_sub hw
  cases w with
  | inl a' => exact I.lastResort_notMem_firstHouses a' a (I.firstGraph_adj_inr_inl_iff.mp hadj)
  | inr h' => exact I.firstGraph_not_adj_inr_inr _ _ hadj

lemma secondHouses_nonempty [Finite A] [Finite H] (a : A) : (I.secondHouses a).Nonempty := by
  classical
  let _ := Fintype.ofFinite H
  let S := Finset.univ.filter fun h : H ↦
    I.G.Adj (.inl a) (.inr h) ∧ I.firstGraph.IsDMEven (.inr h)
  have hS : S.Nonempty := ⟨I.lastResort a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, I.adj_lastResort a, I.firstGraph_isDMEven_lastResort a⟩⟩
  obtain ⟨h₀, hh₀, hmax⟩ := I.exists_weakMax_in_finset a hS
    fun _ hh ↦ (Finset.mem_filter.mp hh).2.1
  have hm := (Finset.mem_filter.mp hh₀).2
  exact ⟨h₀, I.mem_secondHouses_iff.mpr ⟨hm.1, hm.2, fun h hadj hev ↦
    hmax h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hev⟩)⟩⟩

/-- Majority margin `Δ(M, N)` between two `A`-perfect matchings in the HAT problem. -/
noncomputable def voteDiff [Fintype A] {M N : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hN : IsLeftPerfectMatching I.G N) : ℤ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter fun a : A ↦
      I.strictPref a (I.matchedHouse hM a) (I.matchedHouse hN a)).card : ℤ) -
    ((Finset.univ.filter fun a : A ↦
      I.strictPref a (I.matchedHouse hN a) (I.matchedHouse hM a)).card : ℤ)

lemma voteDiff_eq [Fintype A] {M N : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hN : IsLeftPerfectMatching I.G N)
    [DecidablePred fun a : A ↦ I.strictPref a (I.matchedHouse hM a) (I.matchedHouse hN a)]
    [DecidablePred fun a : A ↦ I.strictPref a (I.matchedHouse hN a) (I.matchedHouse hM a)] :
    I.voteDiff hM hN =
      ((Finset.univ.filter fun a : A ↦
          I.strictPref a (I.matchedHouse hM a) (I.matchedHouse hN a)).card : ℤ) -
        ((Finset.univ.filter fun a : A ↦
          I.strictPref a (I.matchedHouse hN a) (I.matchedHouse hM a)).card : ℤ) := by
  dsimp [voteDiff]; congr

/-- Popularity of an `A`-perfect matching `M` in the HAT problem (`Δ(M, N) - Δ(N, M) ≥ 0`). -/
def IsPopular [Fintype A] (M : I.G.Subgraph) : Prop :=
  ∃ hM : IsLeftPerfectMatching I.G M,
    ∀ (N : I.G.Subgraph) (hN : IsLeftPerfectMatching I.G N),
      0 ≤ I.voteDiff hM hN - I.voteDiff hN hM

@[simp, grind =] lemma isPopular_iff [Fintype A] {M : I.G.Subgraph} :
    I.IsPopular M ↔ ∃ hM : IsLeftPerfectMatching I.G M,
      ∀ (N : I.G.Subgraph) (hN : IsLeftPerfectMatching I.G N),
        0 ≤ I.voteDiff hM hN - I.voteDiff hN hM := by
  rw [IsPopular]

/-- Optimization-based characterization of popular matchings in HAT. -/
def OptChar [Fintype A] [Fintype H] (M : I.G.Subgraph) : Prop :=
  ∃ hM : IsLeftPerfectMatching I.G M, IsMaxWeightAPerfectMatching I.G (I.weight hM) M

@[simp, grind =] lemma optChar_iff [Fintype A] [Fintype H] {M : I.G.Subgraph} :
    I.OptChar M ↔ ∃ hM : IsLeftPerfectMatching I.G M,
      IsMaxWeightAPerfectMatching I.G (I.weight hM) M := by
  rw [OptChar]

end General
end HouseAllocationTies

end Papers.arxiv_2508_00349
