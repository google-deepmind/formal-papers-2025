module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.Invariants
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Cartesian Products, Hypercubes, and Grids

Formalizes the Cartesian-product results from Section 3 of Arun Anil, Manoj Changat, Tanja Dravec,
Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh,
*On the stress transit function* (`arXiv:2502.09153`), under standard Lean axioms:

1. **Cartesian box products (Proposition 20, Lemma 21, Proposition 22)**:
   `dist_boxProd`, `stressNumber_boxProd_le`, `stressInterval_boxProd_subset_pair`, and
   `isStressTrivial_boxProd_iff`.
2. **Hypercube graphs (Corollary 23)**:
   `isStressTrivial_hypercubeGraph`, `stressNumber_hypercubeGraph`, and
   `stressHullNumber_hypercubeGraph`.
3. **Grid graphs `pathGraph m □ pathGraph n` (Corollary 24)**:
   `stressHullNumber_pathGraph_boxProd` (`sh(P_m □ P_n) = 4` for `2 ≤ m`, `2 ≤ n`),
   `stressNumber_pathGraph_boxProd_of_min_eq_two`,
   `stressNumber_pathGraph_boxProd_of_eq_of_odd`,
   `stressNumber_pathGraph_boxProd_of_not_eq_odd`, and the full dichotomy
   `stressNumber_pathGraph_boxProd`.

## Source correspondence

- `main.tex`, Section 3 (lines 406–482): Proposition 20
  (`\label{cart}`), Lemma 21 (`\label{lemcart}`), Proposition 22, Corollary 23, and
  Corollary 24.

## Formalization notes

- Corollary 24 (line 462 of `arXiv:2502.09153v1`): states `sn(P_m □ P_n) = 2 * min{m, n}` for
  all `m, n ≥ 2`. This holds whenever `m ≠ n` or `m` is even, whereas when `m = n` is odd
  (`m = n ≥ 3`) concentric corner layers plus the center vertex form a stress set of size
  `2 * m - 1`, giving `sn(P_m □ P_m) = 2 * m - 1` (e.g. `sn(P_3 □ P_3) = 5` and
  `sn(P_5 □ P_5) = 9`).
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### Cartesian Products, Hypercubes, and Grids -/

section CartesianProducts

variable {V W : Type*}

/-- Distance in the Cartesian box product `G □ H` between reachable components decomposes
additively: `d_{G □ H}((g₁, h₁), (g₂, h₂)) = d_G(g₁, g₂) + d_H(h₁, h₂)`. -/
theorem dist_boxProd {G : SimpleGraph V} {H : SimpleGraph W} {g₁ g₂ : V} {h₁ h₂ : W}
    (hg : G.Reachable g₁ g₂) (hh : H.Reachable h₁ h₂) :
    (G □ H).dist (g₁, h₁) (g₂, h₂) = G.dist g₁ g₂ + H.dist h₁ h₂ := by
  simp only [SimpleGraph.dist, edist_boxProd]
  exact ENat.toNat_add (edist_ne_top_iff_reachable.mpr hg) (edist_ne_top_iff_reachable.mpr hh)

private lemma mem_support_of_ofBoxProdRight_length_eq_zero {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq V] [DecidableRel H.Adj] {x y : V × W} (w : (G □ H).Walk x y)
    (hlen : w.ofBoxProdRight.length = 0) : ∀ z ∈ w.support, z.2 = x.2 := by
  induction w with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons u v _ hadj w' ih =>
    rcases u with ⟨g₁, h₁⟩
    rcases v with ⟨c₁, c₂⟩
    have disj : (G.Adj g₁ c₁ ∧ h₁ = c₂) ∨ (H.Adj h₁ c₂ ∧ g₁ = c₁) := by
      simpa [boxProd_adj] using hadj
    unfold Walk.ofBoxProdRight at hlen
    rcases disj with ⟨hG₁, rfl⟩ | ⟨hH₁, rfl⟩
    · have hnotH : ¬(H.Adj h₁ h₁ ∧ g₁ = c₁) := fun h' ↦ G.loopless.irrefl g₁ (h'.2 ▸ hG₁)
      have hlen' : w'.ofBoxProdRight.length = 0 := by
        simpa [hnotH, Or.by_cases] using hlen
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · rfl
      · exact ih hlen' z hz'
    · exfalso
      have hH : H.Adj h₁ c₂ ∧ g₁ = g₁ := ⟨hH₁, rfl⟩
      simp only [hH, and_self, ↓reduceDIte, Or.by_cases, Walk.length_cons] at hlen
      omega

private lemma mem_support_of_mem_ofBoxProdLeft_support {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq W] [DecidableRel G.Adj] {x y : V × W} (w : (G □ H).Walk x y) {g : V}
    (hg : g ∈ w.ofBoxProdLeft.support) : ∃ h : W, (g, h) ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.ofBoxProdLeft, Walk.support_nil, List.mem_singleton] at hg
    subst hg
    exact ⟨_, Walk.start_mem_support _⟩
  | @cons u v _ hadj w' ih =>
    rcases u with ⟨g₁, h₁⟩
    rcases v with ⟨c₁, c₂⟩
    have disj : (G.Adj g₁ c₁ ∧ h₁ = c₂) ∨ (H.Adj h₁ c₂ ∧ g₁ = c₁) := by
      simpa [boxProd_adj] using hadj
    unfold Walk.ofBoxProdLeft at hg
    rcases disj with ⟨hG₁, rfl⟩ | ⟨hH₁, rfl⟩
    · have hG : G.Adj g₁ c₁ ∧ h₁ = h₁ := ⟨hG₁, rfl⟩
      simp only [hG, and_self, ↓reduceDIte, Or.by_cases, Walk.support_cons, List.mem_cons] at hg
      rcases hg with rfl | hg'
      · exact ⟨h₁, Walk.start_mem_support _⟩
      · obtain ⟨h, hh⟩ := ih hg'
        exact ⟨h, List.mem_cons_of_mem _ hh⟩
    · have hnotG : ¬(G.Adj g₁ g₁ ∧ h₁ = c₂) := fun h' ↦ G.loopless.irrefl g₁ h'.1
      have hg' : g ∈ w'.ofBoxProdLeft.support := by
        simpa [hnotG, Or.by_cases] using hg
      obtain ⟨h, hh⟩ := ih hg'
      exact ⟨h, List.mem_cons_of_mem _ hh⟩

private lemma length_walk_boxProdLeft {G : SimpleGraph V} {H : SimpleGraph W}
    {g₁ g₂ : V} (h : W) (q : G.Walk g₁ g₂) : (q.boxProdLeft H h).length = q.length :=
  Walk.length_map _ _

private lemma length_walk_boxProdRight {G : SimpleGraph V} {H : SimpleGraph W}
    {h₁ h₂ : W} (g : V) (q : H.Walk h₁ h₂) : (q.boxProdRight G g).length = q.length :=
  Walk.length_map _ _

private lemma mem_support_walk_boxProdLeft {G : SimpleGraph V} {H : SimpleGraph W}
    {g₁ g₂ : V} (h : W) (q : G.Walk g₁ g₂) (z : V × W) :
    z ∈ (q.boxProdLeft H h).support ↔ z.1 ∈ q.support ∧ z.2 = h := by
  rcases z with ⟨z₁, z₂⟩
  change (z₁, z₂) ∈ (q.map (G.boxProdLeft H h).toHom).support ↔ z₁ ∈ q.support ∧ z₂ = h
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨w, hw, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hw, rfl⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨z₁, hz, rfl⟩

private lemma mem_support_walk_boxProdRight {G : SimpleGraph V} {H : SimpleGraph W}
    {h₁ h₂ : W} (g : V) (q : H.Walk h₁ h₂) (z : V × W) :
    z ∈ (q.boxProdRight G g).support ↔ z.1 = g ∧ z.2 ∈ q.support := by
  rcases z with ⟨z₁, z₂⟩
  change (z₁, z₂) ∈ (q.map (G.boxProdRight H g).toHom).support ↔ z₁ = g ∧ z₂ ∈ q.support
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨w, hw, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨rfl, hw⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨z₂, hz, rfl⟩

private lemma mem_stressInterval_boxProd_left_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {g₁ g₂ : V} {h : W} {p : V × W} :
    p ∈ stressInterval (G □ H) (g₁, h) (g₂, h) ↔ p.2 = h ∧ p.1 ∈ stressInterval G g₁ g₂ := by
  classical
  constructor
  · intro hp
    obtain ⟨hreach, hall⟩ := mem_stressInterval.mp hp
    have hg_reach : G.Reachable g₁ g₂ := ⟨(hreach.some).ofBoxProdLeft⟩
    refine ⟨?_, hg_reach, fun q hq ↦ ?_⟩
    · obtain ⟨q₀, hq₀⟩ := hg_reach.exists_walk_length_eq_dist
      have hw₀_geo : (q₀.boxProdLeft H h).IsGeodesic := by
        change (q₀.boxProdLeft H h).length = (G □ H).dist (g₁, h) (g₂, h)
        rw [dist_boxProd hg_reach (Reachable.refl h), SimpleGraph.dist_self, Nat.add_zero,
          length_walk_boxProdLeft, hq₀]
      exact ((mem_support_walk_boxProdLeft h q₀ p).mp (hall _ hw₀_geo)).2
    · have hw_geo : (q.boxProdLeft H h).IsGeodesic := by
        change (q.boxProdLeft H h).length = (G □ H).dist (g₁, h) (g₂, h)
        rw [dist_boxProd hg_reach (Reachable.refl h), SimpleGraph.dist_self, Nat.add_zero,
          length_walk_boxProdLeft, hq]
      exact ((mem_support_walk_boxProdLeft h q p).mp (hall _ hw_geo)).1
  · rintro ⟨rfl, hg_reach, hall_G⟩
    refine ⟨reachable_boxProd.mpr ⟨hg_reach, Reachable.refl _⟩, fun w hw ↦ ?_⟩
    have hw_len : w.length = G.dist g₁ g₂ := by
      have h1 : w.length = (G □ H).dist (g₁, p.2) (g₂, p.2) := hw
      rwa [dist_boxProd hg_reach (Reachable.refl p.2), SimpleGraph.dist_self, Nat.add_zero] at h1
    rw [Walk.length_boxProd] at hw_len
    have hl_ge : G.dist g₁ g₂ ≤ w.ofBoxProdLeft.length := dist_le w.ofBoxProdLeft
    have hl_geo : w.ofBoxProdLeft.IsGeodesic := by
      change w.ofBoxProdLeft.length = G.dist g₁ g₂
      omega
    have hr_zero : w.ofBoxProdRight.length = 0 := by omega
    obtain ⟨h', hh'⟩ := mem_support_of_mem_ofBoxProdLeft_support w (hall_G w.ofBoxProdLeft hl_geo)
    have hh'_eq : h' = p.2 :=
      mem_support_of_ofBoxProdRight_length_eq_zero w hr_zero (p.1, h') hh'
    rw [hh'_eq] at hh'
    exact hh'

private lemma mem_stressInterval_boxProd_right_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {g : V} {h₁ h₂ : W} {p : V × W} :
    p ∈ stressInterval (G □ H) (g, h₁) (g, h₂) ↔ p.1 = g ∧ p.2 ∈ stressInterval H h₁ h₂ := by
  have hcomm := Iso.stressInterval_image (boxProdComm G H) (g, h₁) (g, h₂)
  have hmem : (p.2, p.1) ∈ stressInterval (H □ G) (h₁, g) (h₂, g) ↔
      p ∈ stressInterval (G □ H) (g, h₁) (g, h₂) := by
    change (p.2, p.1) ∈ stressInterval (H □ G) ((boxProdComm G H) (g, h₁))
      ((boxProdComm G H) (g, h₂)) ↔ p ∈ stressInterval (G □ H) (g, h₁) (g, h₂)
    rw [← hcomm]
    simp only [Set.mem_image, boxProdComm_apply]
    exact ⟨fun ⟨q, hq, hswap⟩ ↦ by cases q; cases hswap; exact hq,
      fun hp ↦ ⟨p, hp, rfl⟩⟩
  rw [← hmem, mem_stressInterval_boxProd_left_iff]

private lemma stressNumber_boxProd_le_left {A B : Type*} [Finite A] [Fintype B]
    (G₁ : SimpleGraph A) (H₁ : SimpleGraph B) :
    stressNumber (G₁ □ H₁) ≤ stressNumber G₁ * Fintype.card B := by
  obtain ⟨D, hD, hcard⟩ := exists_isStressSet_card_eq_stressNumber G₁
  let S : Finset (A × B) := D ×ˢ Finset.univ
  have hS : IsStressSet (G₁ □ H₁) (S : Set (A × B)) := by
    rw [isStressSet_iff]
    rintro ⟨a, b⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := isStressSet_iff.mp hD a
    refine ⟨(a₁, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha₁, Finset.mem_univ b⟩),
      (a₂, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha₂, Finset.mem_univ b⟩), ?_⟩
    exact mem_stressInterval_boxProd_left_iff.mpr ⟨rfl, ha⟩
  calc stressNumber (G₁ □ H₁) ≤ S.card := stressNumber_le_card_of_isStressSet hS
    _ = D.card * Fintype.card B := by simp [S]
    _ = stressNumber G₁ * Fintype.card B := by rw [hcard]

/-- Upper bound for the stress number of a Cartesian box product:
`sn(G □ H) ≤ min (sn(G) * |V(H)|) (sn(H) * |V(G)|)`. -/
theorem stressNumber_boxProd_le [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    stressNumber (G □ H) ≤
      min (stressNumber G * Fintype.card W) (stressNumber H * Fintype.card V) := by
  refine le_min (stressNumber_boxProd_le_left G H) ?_
  rw [Iso.stressNumber_eq (boxProdComm G H)]
  exact stressNumber_boxProd_le_left H G

/-- If `g ≠ g'` and `h ≠ h'`, then `S_{G □ H}((g, h), (g', h')) ⊆ {(g, h), (g', h')}`. -/
theorem stressInterval_boxProd_subset_pair {G : SimpleGraph V} {H : SimpleGraph W}
    {g g' : V} {h h' : W} (hg : g ≠ g') (hh : h ≠ h') :
    stressInterval (G □ H) (g, h) (g', h') ⊆ {(g, h), (g', h')} := by
  classical
  rintro ⟨x₁, x₂⟩ ⟨hreach, hall⟩
  have hg_reach : G.Reachable g g' := ⟨(hreach.some).ofBoxProdLeft⟩
  have hh_reach : H.Reachable h h' := ⟨(hreach.some).ofBoxProdRight⟩
  obtain ⟨p, hp⟩ := hg_reach.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hh_reach.exists_walk_length_eq_dist
  let w₁ : (G □ H).Walk (g, h) (g', h') := (p.boxProdLeft H h).append (q.boxProdRight G g')
  let w₂ : (G □ H).Walk (g, h) (g', h') := (q.boxProdRight G g).append (p.boxProdLeft H h')
  have hw₁_geo : w₁.IsGeodesic := by
    change w₁.length = (G □ H).dist (g, h) (g', h')
    rw [dist_boxProd hg_reach hh_reach, Walk.length_append, length_walk_boxProdLeft,
      length_walk_boxProdRight, hp, hq]
  have hw₂_geo : w₂.IsGeodesic := by
    change w₂.length = (G □ H).dist (g, h) (g', h')
    rw [dist_boxProd hg_reach hh_reach, Nat.add_comm, Walk.length_append,
      length_walk_boxProdRight, length_walk_boxProdLeft, hq, hp]
  have hmem₁ := hall w₁ hw₁_geo
  have hmem₂ := hall w₂ hw₂_geo
  dsimp only [w₁] at hmem₁
  dsimp only [w₂] at hmem₂
  rw [Walk.support_append, List.mem_append] at hmem₁ hmem₂
  replace hmem₁ := hmem₁.imp id List.mem_of_mem_tail
  replace hmem₂ := hmem₂.imp id List.mem_of_mem_tail
  rw [mem_support_walk_boxProdLeft, mem_support_walk_boxProdRight] at hmem₁
  rw [mem_support_walk_boxProdRight, mem_support_walk_boxProdLeft] at hmem₂
  rcases hmem₁ with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · rcases hmem₂ with ⟨h1, _⟩ | ⟨_, rfl⟩
    · exact Or.inl (Prod.ext h1 rfl)
    · exact absurd rfl hh
  · rcases hmem₂ with ⟨rfl, _⟩ | ⟨_, h2⟩
    · exact absurd rfl hg
    · exact Or.inr (Prod.ext rfl h2)

/-- The Cartesian box product `G □ H` of two nonempty simple graphs is `s`-trivial if and
only if both `G` and `H` are `s`-trivial. -/
theorem isStressTrivial_boxProd_iff [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    IsStressTrivial (G □ H) ↔ IsStressTrivial G ∧ IsStressTrivial H := by
  constructor
  · intro hGH
    obtain ⟨g₀⟩ := ‹Nonempty V›
    obtain ⟨h₀⟩ := ‹Nonempty W›
    refine ⟨fun g₁ g₂ x hx ↦ ?_, fun h₁ h₂ y hy ↦ ?_⟩
    · have hx' := hGH (g₁, h₀) (g₂, h₀)
        ((mem_stressInterval_boxProd_left_iff (p := (x, h₀))).mpr ⟨rfl, hx⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hx' ⊢
      rcases hx' with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hy' := hGH (g₀, h₁) (g₀, h₂)
        ((mem_stressInterval_boxProd_right_iff (p := (g₀, y))).mpr ⟨rfl, hy⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy' ⊢
      rcases hy' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro ⟨hG, hH⟩ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ x hx
    by_cases hg : g₁ = g₂
    · subst hg
      obtain ⟨rfl, hx₂⟩ := mem_stressInterval_boxProd_right_iff.mp hx
      rcases hH h₁ h₂ hx₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · by_cases hh : h₁ = h₂
      · subst hh
        obtain ⟨rfl, hx₁⟩ := mem_stressInterval_boxProd_left_iff.mp hx
        rcases hG g₁ g₂ hx₁ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact stressInterval_boxProd_subset_pair hg hh hx

/-- Every `n`-dimensional hypercube graph `hypercubeGraph n` is `s`-trivial. -/
theorem isStressTrivial_hypercubeGraph (n : ℕ) : IsStressTrivial (hypercubeGraph n) := by
  induction n with
  | zero =>
    intro u v x hx
    have huv : u = v := Subsingleton.elim u v
    subst huv
    rw [stressInterval_self] at hx
    exact Or.inl hx
  | succ n ih =>
    rw [Iso.isStressTrivial_iff (hypercubeGraphAddIsoBoxProd n 1), isStressTrivial_boxProd_iff]
    refine ⟨ih, ?_⟩
    rw [hypercubeGraph_eq_hammingGraph,
      Iso.isStressTrivial_iff (hammingGraphUniqueIsoTop (Fin 1) Bool)]
    exact isStressTrivial_top Bool

/-- The stress number of `hypercubeGraph n` equals `2 ^ n`. -/
theorem stressNumber_hypercubeGraph (n : ℕ) : stressNumber (hypercubeGraph n) = 2 ^ n := by
  have h := (stressNumber_eq_card_iff (hypercubeGraph n)).mpr (isStressTrivial_hypercubeGraph n)
  simpa using h

/-- The stress hull number of `hypercubeGraph n` equals `2 ^ n`. -/
theorem stressHullNumber_hypercubeGraph (n : ℕ) : stressHullNumber (hypercubeGraph n) = 2 ^ n := by
  have h := stressHullNumber_eq_card_of_isStressTrivial (isStressTrivial_hypercubeGraph n)
  simpa using h

private lemma isStressExtreme_of_forall_adj_adj_or_common {G : SimpleGraph V} {v : V}
    (hall : ∀ x y : V, G.Adj v x → G.Adj v y →
      x = y ∨ G.Adj x y ∨ ∃ w ≠ v, G.Adj x w ∧ G.Adj w y) :
    IsStressExtreme G v := by
  rw [isStressExtreme_iff]
  intro a b ha hb z hz hzv
  subst hzv
  obtain ⟨hab, hz_all⟩ := mem_stressInterval.mp hz
  obtain ⟨p, hp⟩ := hab.exists_walk_length_eq_dist
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hz_all p hp)
  have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
  cases p₁ using Walk.concatRec with
  | Hnil => exact ha rfl
  | @Hconcat _ x _ p₁' hx_z =>
    cases p₂ with
    | nil => exact hb rfl
    | @cons _ y _ hz_y p₂' =>
      have hnodup : (p₁'.append (Walk.cons hx_z (Walk.cons hz_y p₂'))).support.Nodup := by
        have : (p₁'.concat hx_z).append (Walk.cons hz_y p₂') =
            p₁'.append (Walk.cons hx_z (Walk.cons hz_y p₂')) := Walk.concat_append p₁' hx_z _
        exact (this ▸ hp').isPath.support_nodup
      rw [Walk.support_append, List.nodup_append'] at hnodup
      have hz_not_p₁' : z ∉ p₁'.support := fun hz₁ ↦ hnodup.2.2 hz₁ (by simp)
      have hz_not_p₂' : z ∉ p₂'.support := by
        have hnd2 : (Walk.cons hz_y p₂').support.Nodup := hnodup.2.1
        simp only [Walk.support_cons, List.nodup_cons] at hnd2
        exact hnd2.1
      have hlen_split : p₁'.length + 2 + p₂'.length = G.dist a b := by
        have h1 : ((p₁'.concat hx_z).append (Walk.cons hz_y p₂')).length = G.dist a b := hp'
        simp only [Walk.length_append, Walk.length_concat, Walk.length_cons] at h1
        omega
      rcases hall x y hx_z.symm hz_y with rfl | hxy | ⟨w, hwz, hxw, hwy⟩
      · exact absurd (dist_le (p₁'.append p₂')) (by simp only [Walk.length_append]; omega)
      · exact absurd (dist_le (p₁'.append (Walk.cons hxy p₂'))) (by
          simp only [Walk.length_append, Walk.length_cons]; omega)
      · let g' : G.Walk a b := p₁'.append (Walk.cons hxw (Walk.cons hwy p₂'))
        have hg'_geo : g'.IsGeodesic := by
          change g'.length = G.dist a b
          simp only [g', Walk.length_append, Walk.length_cons]
          omega
        have hz_in := hz_all g' hg'_geo
        simp only [g', Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz_in
        rcases hz_in with h1 | rfl | rfl | h2
        · exact hz_not_p₁' h1
        · exact hx_z.ne rfl
        · exact hwz rfl
        · exact hz_not_p₂' h2

private def gridCorners (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : Finset (Fin m × Fin n) :=
  {(⟨0, by omega⟩, ⟨0, by omega⟩),
   (⟨0, by omega⟩, ⟨n - 1, by omega⟩),
   (⟨m - 1, by omega⟩, ⟨0, by omega⟩),
   (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)}

private lemma card_gridCorners {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (gridCorners m n hm hn).card = 4 := by
  have hi01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hj01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  simp [gridCorners, hi01, hj01]

private lemma pathGraph_end_unique_adj {k : ℕ} (hk : 2 ≤ k) (e : Fin k)
    (he : e = ⟨0, by omega⟩ ∨ e = ⟨k - 1, by omega⟩) :
    ∃ e' : Fin k, ∀ u : Fin k, (pathGraph k).Adj e u ↔ u = e' := by
  rcases he with rfl | rfl
  · exact ⟨⟨1, by omega⟩, fun u ↦ by simp only [pathGraph_adj, Fin.ext_iff]; omega⟩
  · exact ⟨⟨k - 2, by omega⟩, fun u ↦ by simp only [pathGraph_adj, Fin.ext_iff]; omega⟩

private lemma isStressExtreme_boxProd_of_unique_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {e₁ e₁' : V} {e₂ e₂' : W}
    (h₁ : ∀ u : V, G.Adj e₁ u ↔ u = e₁') (h₂ : ∀ v : W, H.Adj e₂ v ↔ v = e₂') :
    IsStressExtreme (G □ H) (e₁, e₂) := by
  refine isStressExtreme_of_forall_adj_adj_or_common fun x y hcx hcy ↦ ?_
  by_cases hxy : x = y
  · exact Or.inl hxy
  · simp only [boxProd_adj, h₁, h₂] at hcx hcy
    rcases hcx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩ <;> rcases hcy with ⟨hy1, hy2⟩ | ⟨hy2, hy1⟩
    · exact absurd (Prod.ext (hx1.trans hy1.symm) (hx2.symm.trans hy2)) hxy
    · refine Or.inr (Or.inr
        ⟨(e₁', e₂'), ?_, Or.inr ⟨hx2 ▸ (h₂ e₂').mpr rfl, hx1⟩,
          Or.inl ⟨hy1 ▸ ((h₁ e₁').mpr rfl).symm, hy2.symm⟩⟩)
      intro h; have h1 : e₁' = e₁ := (Prod.mk.inj h).1; subst h1
      exact G.loopless.irrefl e₁' ((h₁ e₁').mpr rfl)
    · refine Or.inr (Or.inr
        ⟨(e₁', e₂'), ?_, Or.inl ⟨hx1 ▸ (h₁ e₁').mpr rfl, hx2⟩,
          Or.inr ⟨hy2 ▸ ((h₂ e₂').mpr rfl).symm, hy1.symm⟩⟩)
      intro h; have h1 : e₁' = e₁ := (Prod.mk.inj h).1; subst h1
      exact G.loopless.irrefl e₁' ((h₁ e₁').mpr rfl)
    · exact absurd (Prod.ext (hx1.symm.trans hy1) (hx2.trans hy2.symm)) hxy

private lemma gridCorners_subset_stressExtremeSet {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (gridCorners m n hm hn : Set (Fin m × Fin n)) ⊆
      stressExtremeSet (pathGraph m □ pathGraph n) := by
  intro c hc
  simp only [Finset.mem_coe, gridCorners, Finset.mem_insert, Finset.mem_singleton] at hc
  have h1 : c.1 = ⟨0, by omega⟩ ∨ c.1 = ⟨m - 1, by omega⟩ := by
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  have h2 : c.2 = ⟨0, by omega⟩ ∨ c.2 = ⟨n - 1, by omega⟩ := by
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨e₁', he₁'⟩ := pathGraph_end_unique_adj hm c.1 h1
  obtain ⟨e₂', he₂'⟩ := pathGraph_end_unique_adj hn c.2 h2
  exact isStressExtreme_boxProd_of_unique_adj he₁' he₂'

private lemma mem_support_pathGraph_between {n : ℕ} :
    ∀ {a b : Fin n} (p : (pathGraph n).Walk a b) {x : Fin n},
      a ≤ x → x ≤ b → x ∈ p.support
  | a, _, .nil, x, hax, hxb => by
    have hxa : x = a := le_antisymm hxb hax
    subst hxa
    simp
  | u, b, .cons (v := v) hadj q, x, hux, hxb => by
    rw [Walk.support_cons, List.mem_cons]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · refine Or.inr (mem_support_pathGraph_between q ?_ hxb)
      simp only [pathGraph_adj] at hadj
      rw [Fin.le_def] at hux ⊢
      have hne_val : u.val ≠ x.val := fun h ↦ hxu (Fin.ext h.symm)
      omega

/-- The stress hull number of the `m × n` grid `pathGraph m □ pathGraph n` (`2 ≤ m`, `2 ≤ n`)
equals `4`. -/
theorem stressHullNumber_pathGraph_boxProd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stressHullNumber (pathGraph m □ pathGraph n) = 4 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨m - 1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨n - 1, by omega⟩
  let corners := gridCorners m n hm hn
  apply le_antisymm
  · refine (stressHullNumber_le_card_of_isStressHullSet (U := corners) ?_).trans
      (le_of_eq (card_gridCorners hm hn))
    apply Set.eq_univ_of_forall
    let U : Set (Fin m × Fin n) := (corners : Finset (Fin m × Fin n))
    have hU_sub : U ⊆ stressHull (pathGraph m □ pathGraph n) U :=
      subset_stressHull (pathGraph m □ pathGraph n) U
    have hconv : IsStressConvex (pathGraph m □ pathGraph n)
        (stressHull (pathGraph m □ pathGraph n) U) :=
      isStressConvex_stressHull (pathGraph m □ pathGraph n) U
    have hc00 : (i₀, j₀) ∈ stressHull (pathGraph m □ pathGraph n) U :=
      hU_sub (by simp [U, corners, gridCorners, i₀, j₀])
    have hc01 : (i₀, j₁) ∈ stressHull (pathGraph m □ pathGraph n) U :=
      hU_sub (by simp [U, corners, gridCorners, i₀, j₁])
    have hc10 : (i₁, j₀) ∈ stressHull (pathGraph m □ pathGraph n) U :=
      hU_sub (by simp [U, corners, gridCorners, i₁, j₀])
    have hc11 : (i₁, j₁) ∈ stressHull (pathGraph m □ pathGraph n) U :=
      hU_sub (by simp [U, corners, gridCorners, i₁, j₁])
    have hleft_col : ∀ j : Fin n, (i₀, j) ∈ stressHull (pathGraph m □ pathGraph n) U := by
      intro j
      refine hconv hc00 hc01 (mem_stressInterval_boxProd_right_iff.mpr ⟨rfl,
        preconnected_pathGraph n j₀ j₁, fun p _ ↦ ?_⟩)
      exact mem_support_pathGraph_between p
        (by rw [Fin.le_def]; dsimp [j₀]; omega) (by rw [Fin.le_def]; dsimp [j₁]; omega)
    have hright_col : ∀ j : Fin n, (i₁, j) ∈ stressHull (pathGraph m □ pathGraph n) U := by
      intro j
      refine hconv hc10 hc11 (mem_stressInterval_boxProd_right_iff.mpr ⟨rfl,
        preconnected_pathGraph n j₀ j₁, fun p _ ↦ ?_⟩)
      exact mem_support_pathGraph_between p
        (by rw [Fin.le_def]; dsimp [j₀]; omega) (by rw [Fin.le_def]; dsimp [j₁]; omega)
    rintro ⟨i, j⟩
    refine hconv (hleft_col j) (hright_col j) (mem_stressInterval_boxProd_left_iff.mpr ⟨rfl,
      preconnected_pathGraph m i₀ i₁, fun p _ ↦ ?_⟩)
    exact mem_support_pathGraph_between p
      (by rw [Fin.le_def]; dsimp [i₀]; omega) (by rw [Fin.le_def]; dsimp [i₁]; omega)
  · calc 4 = corners.card := (card_gridCorners hm hn).symm
      _ = (corners : Set (Fin m × Fin n)).ncard := (Set.ncard_coe_finset corners).symm
      _ ≤ (stressExtremeSet (pathGraph m □ pathGraph n)).ncard :=
          Set.ncard_le_ncard (gridCorners_subset_stressExtremeSet hm hn)
      _ ≤ stressHullNumber (pathGraph m □ pathGraph n) :=
          card_stressExtremeSet_le_stressHullNumber _

private lemma two_mul_min_sub_one_le_stressNumber_pathGraph_boxProd {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    2 * min m n - 1 ≤ stressNumber (pathGraph m □ pathGraph n) := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isStressSet_card_eq_stressNumber (pathGraph m □ pathGraph n)
  rw [← hcard]
  let rowCard : Fin n → ℕ := fun j ↦ (S.filter fun p ↦ p.2 = j).card
  let colCard : Fin m → ℕ := fun i ↦ (S.filter fun p ↦ p.1 = i).card
  have hsum_row : ∑ j : Fin n, rowCard j = S.card := by
    simpa [rowCard] using
      (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
  have hsum_col : ∑ i : Fin m, colCard i = S.card := by
    simpa [colCard] using
      (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
  have hcover : ∀ i j, (i, j) ∉ S → 2 ≤ rowCard j ∨ 2 ≤ colCard i := by
    intro i j hij
    obtain ⟨⟨i₁, j₁⟩, h1S, ⟨i₂, j₂⟩, h2S, hmem⟩ := isStressSet_iff.mp hS (i, j)
    have hne1 : (i, j) ≠ (i₁, j₁) := fun h ↦ hij (h ▸ h1S)
    have hne2 : (i, j) ≠ (i₂, j₂) := fun h ↦ hij (h ▸ h2S)
    by_cases hi12 : i₁ = i₂
    · have hi2 : i = i₂ :=
        (mem_stressInterval_boxProd_right_iff.mp (hi12 ▸ hmem)).1
      refine Or.inr (Finset.one_lt_card.mpr
        ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨h1S, (hi2.trans hi12.symm).symm⟩,
         (i₂, j₂), Finset.mem_filter.mpr ⟨h2S, hi2.symm⟩, ?_⟩)
      intro heq
      have hsame : (i₁, j₁) = (i₂, j₂) := Prod.ext hi12 (Prod.mk.inj heq).2
      rw [hsame, stressInterval_self, Set.mem_singleton_iff] at hmem
      exact hne2 hmem
    · by_cases hj12 : j₁ = j₂
      · have hj2 : j = j₂ :=
          (mem_stressInterval_boxProd_left_iff.mp (hj12 ▸ hmem)).1
        refine Or.inl (Finset.one_lt_card.mpr
          ⟨(i₁, j₁), Finset.mem_filter.mpr ⟨h1S, (hj2.trans hj12.symm).symm⟩,
           (i₂, j₂), Finset.mem_filter.mpr ⟨h2S, hj2.symm⟩, ?_⟩)
        intro heq
        exact hi12 (Prod.mk.inj heq).1
      · exfalso
        rcases stressInterval_boxProd_subset_pair hi12 hj12 hmem with h | h
        · exact hne1 h
        · exact hne2 h
  by_cases hall_row : ∀ j : Fin n, 2 ≤ rowCard j
  · have hge : 2 * n ≤ S.card := by
      calc 2 * n = ∑ _j : Fin n, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ j : Fin n, rowCard j := Finset.sum_le_sum fun j _ ↦ hall_row j
        _ = S.card := hsum_row
    have hmin : min m n ≤ n := Nat.min_le_right m n
    omega
  · push Not at hall_row
    obtain ⟨j₀, hj₀⟩ := hall_row
    by_cases hall_col : ∀ i : Fin m, 2 ≤ colCard i
    · have hge : 2 * m ≤ S.card := by
        calc 2 * m = ∑ _i : Fin m, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ i : Fin m, colCard i := Finset.sum_le_sum fun i _ ↦ hall_col i
          _ = S.card := hsum_col
      have hmin : min m n ≤ m := Nat.min_le_left m n
      omega
    · push Not at hall_col
      obtain ⟨i₀, hi₀⟩ := hall_col
      have hi0j0 : (i₀, j₀) ∈ S := by
        by_contra hnot
        rcases hcover i₀ j₀ hnot with hr | hc <;> omega
      have hrow0 : 1 ≤ rowCard j₀ :=
        Finset.card_pos.mpr ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨hi0j0, rfl⟩⟩
      have hcol_only : ∀ j : Fin n, j ≠ j₀ → (i₀, j) ∉ S := by
        intro j hjj hij
        have hle1 : colCard i₀ ≤ 1 := by omega
        have h1lt : 1 < colCard i₀ :=
          Finset.one_lt_card.mpr ⟨(i₀, j₀), by simp [hi0j0], (i₀, j), by simp [hij],
            fun h ↦ hjj (Prod.mk.inj h).2.symm⟩
        omega
      have hother_rows : ∀ j : Fin n, j ≠ j₀ → 2 ≤ rowCard j := by
        intro j hjj
        rcases hcover i₀ j (hcol_only j hjj) with hr | hc
        · exact hr
        · omega
      have hge : 2 * n - 1 ≤ S.card := by
        have hsum_split : ∑ j : Fin n, rowCard j =
            rowCard j₀ + ∑ j ∈ Finset.univ.erase j₀, rowCard j :=
          (Finset.add_sum_erase Finset.univ rowCard (Finset.mem_univ j₀)).symm
        have herase_ge : 2 * (n - 1) ≤ ∑ j ∈ Finset.univ.erase j₀, rowCard j := by
          calc 2 * (n - 1) = ∑ _j ∈ Finset.univ.erase j₀, 2 := by
                simp [Nat.mul_comm]
            _ ≤ ∑ j ∈ Finset.univ.erase j₀, rowCard j :=
                Finset.sum_le_sum fun j hj ↦ hother_rows j (Finset.ne_of_mem_erase hj)
        rw [← hsum_row, hsum_split]
        omega
      have hmin : min m n ≤ n := Nat.min_le_right m n
      omega

/-- When `min m n = 2`, the grid `pathGraph m □ pathGraph n` has stress number
`2 * min m n = 4`. -/
theorem stressNumber_pathGraph_boxProd_of_min_eq_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmin : min m n = 2) :
    stressNumber (pathGraph m □ pathGraph n) = 2 * min m n := by
  apply le_antisymm
  · calc stressNumber (pathGraph m □ pathGraph n)
        ≤ min (stressNumber (pathGraph m) * Fintype.card (Fin n))
            (stressNumber (pathGraph n) * Fintype.card (Fin m)) := stressNumber_boxProd_le _ _
      _ = 2 * min m n := by
          simp [stressNumber_pathGraph hm, stressNumber_pathGraph hn, Nat.min_comm]
  · have hsh := stressHullNumber_pathGraph_boxProd hm hn
    have hle := stressHullNumber_le_stressNumber (pathGraph m □ pathGraph n)
    omega

private lemma mem_stressInterval_pathGraph_of_le {n : ℕ} {a b x : Fin n}
    (hax : a ≤ x) (hxb : x ≤ b) :
    x ∈ stressInterval (pathGraph n) a b :=
  ⟨preconnected_pathGraph n a b, fun p _ ↦ mem_support_pathGraph_between p hax hxb⟩

private lemma exists_mono_walk_pathGraph {n : ℕ} :
    ∀ (d : ℕ) {a b : Fin n}, b.val - a.val = d → a ≤ b →
      ∃ p : (pathGraph n).Walk a b, p.length = d ∧ ∀ z ∈ p.support, a ≤ z ∧ z ≤ b
  | 0, a, b, hd, hab => by
    have hab' : a = b := Fin.ext (by omega)
    subst hab'
    refine ⟨Walk.nil, rfl, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨le_rfl, le_rfl⟩
  | d + 1, a, b, hd, hab => by
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
    have ha'b : a' ≤ b := by rw [Fin.le_def]; dsimp [a']; omega
    obtain ⟨q, hq_len, hq_sup⟩ :=
      exists_mono_walk_pathGraph d (a := a') (b := b) (by dsimp [a']; omega) ha'b
    refine ⟨Walk.cons hadj q, by simp [hq_len], fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨le_rfl, hab⟩
    · obtain ⟨h1, h2⟩ := hq_sup z hz'
      exact ⟨(by rw [Fin.le_def]; dsimp [a']; omega : a ≤ a').trans h1, h2⟩

private lemma sub_le_walk_length_pathGraph {n : ℕ} :
    ∀ {a b : Fin n} (p : (pathGraph n).Walk a b), b.val - a.val ≤ p.length
  | _, _, .nil => by simp
  | u, b, .cons (v := v) hadj q => by
    have ih := sub_le_walk_length_pathGraph q
    simp only [pathGraph_adj] at hadj
    simp only [Walk.length_cons]
    omega

private lemma le_of_mem_stressInterval_pathGraph {n : ℕ} {a b x : Fin n}
    (hx : x ∈ stressInterval (pathGraph n) a b) :
    (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a) := by
  have hle_case : ∀ {u v : Fin n}, u ≤ v → x ∈ stressInterval (pathGraph n) u v →
      u ≤ x ∧ x ≤ v := by
    intro u v huv hxu
    obtain ⟨p, hp_len, hp_sup⟩ := exists_mono_walk_pathGraph (v.val - u.val) rfl huv
    have hp_geo : p.IsGeodesic := by
      change p.length = (pathGraph n).dist u v
      apply le_antisymm
      · obtain ⟨g, hg⟩ := (preconnected_pathGraph n u v).exists_walk_length_eq_dist
        rw [← hg, hp_len]
        exact sub_le_walk_length_pathGraph g
      · exact dist_le p
    exact hp_sup x ((mem_stressInterval.mp hxu).2 p hp_geo)
  rcases le_total a b with hab | hba
  · exact Or.inl (hle_case hab hx)
  · exact Or.inr (hle_case hba (stressInterval_comm (pathGraph n) a b ▸ hx))

/-- When `m` is odd and `3 ≤ m`, the square grid `pathGraph m □ pathGraph m` has stress number
`2 * m - 1`, witnessed by concentric corner layers plus the center vertex. -/
theorem stressNumber_pathGraph_boxProd_of_eq_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    stressNumber (pathGraph m □ pathGraph m) = 2 * m - 1 := by
  apply le_antisymm
  · obtain ⟨t, rfl⟩ := hodd
    let mid : Fin (2 * t + 1) := ⟨t, by omega⟩
    let layer : Fin t → Finset (Fin (2 * t + 1) × Fin (2 * t + 1)) := fun k ↦
      {(⟨k.val, by omega⟩, ⟨k.val, by omega⟩),
       (⟨k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩),
       (⟨2 * t - k.val, by omega⟩, ⟨k.val, by omega⟩),
       (⟨2 * t - k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩)}
    let S : Finset (Fin (2 * t + 1) × Fin (2 * t + 1)) :=
      insert (mid, mid) (Finset.univ.biUnion layer)
    have hlayer_card : ∀ k : Fin t, (layer k).card ≤ 4 := by
      intro k
      calc (layer k).card
          ≤ ({(⟨k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩),
              (⟨2 * t - k.val, by omega⟩, ⟨k.val, by omega⟩),
              (⟨2 * t - k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩)} :
                Finset (Fin (2 * t + 1) × Fin (2 * t + 1))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({(⟨2 * t - k.val, by omega⟩, ⟨k.val, by omega⟩),
              (⟨2 * t - k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩)} :
                Finset (Fin (2 * t + 1) × Fin (2 * t + 1))).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({(⟨2 * t - k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩)} :
                Finset (Fin (2 * t + 1) × Fin (2 * t + 1))).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 2
        _ = 4 := by simp
    have hcard : S.card ≤ 2 * (2 * t + 1) - 1 := by
      have hbi : (Finset.univ.biUnion layer).card ≤ 4 * t := by
        calc (Finset.univ.biUnion layer).card ≤ ∑ k : Fin t, (layer k).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _k : Fin t, 4 := Finset.sum_le_sum fun k _ ↦ hlayer_card k
          _ = 4 * t := by simp [Nat.mul_comm]
      calc S.card ≤ (Finset.univ.biUnion layer).card + 1 := Finset.card_insert_le _ _
        _ ≤ 4 * t + 1 := Nat.add_le_add_right hbi 1
        _ = 2 * (2 * t + 1) - 1 := by omega
    refine (stressNumber_le_card_of_isStressSet (U := S) ?_).trans hcard
    rw [isStressSet_iff]
    rintro ⟨i, j⟩
    let di : ℕ := min i.val (2 * t - i.val)
    let dj : ℕ := min j.val (2 * t - j.val)
    let d : ℕ := min di dj
    have hdi_le : di ≤ t := by dsimp [di]; omega
    have hdj_le : dj ≤ t := by dsimp [dj]; omega
    have hd_le : d ≤ t := by dsimp [d]; omega
    by_cases hdt : d = t
    · have hid : i = mid := Fin.ext (by dsimp [d, di, mid] at hdt ⊢; omega)
      have hjd : j = mid := Fin.ext (by dsimp [d, dj, mid] at hdt ⊢; omega)
      subst hid hjd
      exact ⟨(mid, mid), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        (mid, mid), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        left_mem_stressInterval (Reachable.refl _)⟩
    · let k : Fin t := ⟨d, by omega⟩
      have hk_mem : ∀ p ∈ layer k, p ∈ (S : Set (Fin (2 * t + 1) × Fin (2 * t + 1))) := fun p hp ↦
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hp⟩))
      by_cases hdij : di ≤ dj
      · have hkd : k.val = di := by dsimp [k, d]; omega
        have hj_lo : (⟨k.val, by omega⟩ : Fin (2 * t + 1)) ≤ j := by
          rw [Fin.le_def]; dsimp only; dsimp [dj] at hdij ⊢; omega
        have hj_hi : j ≤ ⟨2 * t - k.val, by omega⟩ := by
          rw [Fin.le_def]; dsimp only; dsimp [dj] at hdij ⊢; omega
        have hi_cases : i = ⟨k.val, by omega⟩ ∨ i = ⟨2 * t - k.val, by omega⟩ := by
          dsimp [di] at hkd
          by_cases hle : i.val ≤ 2 * t - i.val
          · left; apply Fin.ext; dsimp only; omega
          · right; apply Fin.ext; dsimp only; omega
        rcases hi_cases with hi_eq | hi_eq
        · rw [hi_eq]
          exact ⟨(⟨k.val, by omega⟩, ⟨k.val, by omega⟩), hk_mem _ (by simp [layer]),
            (⟨k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩), hk_mem _ (by simp [layer]),
            mem_stressInterval_boxProd_right_iff.mpr
              ⟨rfl, mem_stressInterval_pathGraph_of_le hj_lo hj_hi⟩⟩
        · rw [hi_eq]
          exact ⟨(⟨2 * t - k.val, by omega⟩, ⟨k.val, by omega⟩), hk_mem _ (by simp [layer]),
            (⟨2 * t - k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩), hk_mem _ (by simp [layer]),
            mem_stressInterval_boxProd_right_iff.mpr
              ⟨rfl, mem_stressInterval_pathGraph_of_le hj_lo hj_hi⟩⟩
      · have hkd : k.val = dj := by dsimp [k, d]; omega
        have hi_lo : (⟨k.val, by omega⟩ : Fin (2 * t + 1)) ≤ i := by
          rw [Fin.le_def]; dsimp only; dsimp [di] at hdij ⊢; omega
        have hi_hi : i ≤ ⟨2 * t - k.val, by omega⟩ := by
          rw [Fin.le_def]; dsimp only; dsimp [di] at hdij ⊢; omega
        have hj_cases : j = ⟨k.val, by omega⟩ ∨ j = ⟨2 * t - k.val, by omega⟩ := by
          dsimp [dj] at hkd
          by_cases hle : j.val ≤ 2 * t - j.val
          · left; apply Fin.ext; dsimp only; omega
          · right; apply Fin.ext; dsimp only; omega
        rcases hj_cases with hj_eq | hj_eq
        · rw [hj_eq]
          exact ⟨(⟨k.val, by omega⟩, ⟨k.val, by omega⟩), hk_mem _ (by simp [layer]),
            (⟨2 * t - k.val, by omega⟩, ⟨k.val, by omega⟩), hk_mem _ (by simp [layer]),
            mem_stressInterval_boxProd_left_iff.mpr
              ⟨rfl, mem_stressInterval_pathGraph_of_le hi_lo hi_hi⟩⟩
        · rw [hj_eq]
          exact ⟨(⟨k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩), hk_mem _ (by simp [layer]),
            (⟨2 * t - k.val, by omega⟩, ⟨2 * t - k.val, by omega⟩), hk_mem _ (by simp [layer]),
            mem_stressInterval_boxProd_left_iff.mpr
              ⟨rfl, mem_stressInterval_pathGraph_of_le hi_lo hi_hi⟩⟩
  · have hlb := two_mul_min_sub_one_le_stressNumber_pathGraph_boxProd (m := m) (n := m)
      (by omega) (by omega)
    simpa using hlb

private lemma two_mul_min_le_or_square_crit_of_le {A B r c k : ℕ}
    (hrA : r ≤ A) (hcB : c ≤ B) (hrc : r ≤ c)
    (hk : (A - r) * (B - c) + 2 * c ≤ k) :
    2 * min A B ≤ k ∨ (A = B ∧ r = A - 1 ∧ c = A - 1 ∧ k = 2 * A - 1) := by
  by_cases hr0 : A - r = 0
  · left
    have hmin : min A B ≤ A := Nat.min_le_left A B
    omega
  · by_cases hr1 : A - r = 1
    · have hmul1 : (A - r) * (B - c) = B - c := by rw [hr1, Nat.one_mul]
      by_cases hAB : A + 1 ≤ B
      · left
        have hmin : min A B ≤ A := Nat.min_le_left A B
        omega
      · by_cases hcB_eq : c = B
        · left
          have hmin : min A B ≤ B := Nat.min_le_right A B
          omega
        · have hAB_eq : A = B := by omega
          have hr_eq : r = A - 1 := by omega
          have hc_eq : c = A - 1 := by omega
          have hk_ge : 2 * A - 1 ≤ k := by omega
          by_cases hk2A : 2 * A ≤ k
          · left
            have hmin : min A B ≤ A := Nat.min_le_left A B
            omega
          · right
            exact ⟨hAB_eq, hr_eq, hc_eq, by omega⟩
    · left
      have hmul : 2 * (B - c) ≤ (A - r) * (B - c) :=
        Nat.mul_le_mul_right (B - c) (by omega)
      have hmin : min A B ≤ B := Nat.min_le_right A B
      omega

private lemma two_mul_min_le_or_square_crit {A B r c k : ℕ}
    (hrA : r ≤ A) (hcB : c ≤ B)
    (hk1 : (A - r) * (B - c) + 2 * r ≤ k)
    (hk2 : (A - r) * (B - c) + 2 * c ≤ k) :
    2 * min A B ≤ k ∨ (A = B ∧ r = A - 1 ∧ c = A - 1 ∧ k = 2 * A - 1) := by
  rcases le_total r c with hrc | hcr
  · exact two_mul_min_le_or_square_crit_of_le hrA hcB hrc hk2
  · have hk1' : (B - c) * (A - r) + 2 * r ≤ k := by simpa [Nat.mul_comm] using hk1
    rcases two_mul_min_le_or_square_crit_of_le hcB hrA hcr hk1' with h | ⟨hBA, hc, hr, hk⟩
    · left; simpa [Nat.min_comm] using h
    · right; exact ⟨hBA.symm, hBA ▸ hr, hBA ▸ hc, hBA ▸ hk⟩

private lemma even_grid_interior_parity_contradiction {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {S : Finset (Fin m × Fin m)}
    (hS : IsStressSet (pathGraph m □ pathGraph m) (S : Set (Fin m × Fin m)))
    (hcard : S.card = 2 * m - 1) : False := by
  classical
  let corners := gridCorners m m (by omega) (by omega)
  have hcorners_sub : corners ⊆ S := fun p hp ↦
    Finset.mem_coe.mp (stressExtremeSet_subset_of_isStressSet hS
      (gridCorners_subset_stressExtremeSet (by omega) (by omega) (Finset.mem_coe.mpr hp)))
  let S' : Finset (Fin m × Fin m) := S \ corners
  have hS'_card : S'.card = 2 * m - 5 := by
    rw [Finset.card_sdiff_of_subset hcorners_sub, card_gridCorners, hcard]
    omega
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨m - 1, by omega⟩
  let I_int : Finset (Fin m) := Finset.univ.filter fun i ↦ i ≠ i₀ ∧ i ≠ i₁
  have hI_card : I_int.card = m - 2 := by
    have hsub : ({i₀, i₁} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have heq : I_int = Finset.univ \ {i₀, i₁} := by
      ext i; simp [I_int]
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]; omega
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hi01]
  have hnot_corner_of_int : ∀ {i j : Fin m}, i ∈ I_int → (i, j) ∉ corners := by
    intro i j hi hmem
    simp only [I_int, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [corners, gridCorners, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [i₀, i₁] at hi
  have hnot_corner_of_int_snd : ∀ {i j : Fin m}, j ∈ I_int → (i, j) ∉ corners := by
    intro i j hj hmem
    simp only [I_int, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [corners, gridCorners, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [i₀, i₁] at hj
  let rowS' : Fin m → Finset (Fin m × Fin m) := fun i ↦ S'.filter fun p ↦ p.1 = i
  let colS' : Fin m → Finset (Fin m × Fin m) := fun j ↦ S'.filter fun p ↦ p.2 = j
  have hcover_int : ∀ {i j : Fin m}, i ∈ I_int → j ∈ I_int → (i, j) ∉ S' →
      (∃ b₁ b₂ : Fin m, (i, b₁) ∈ rowS' i ∧ (i, b₂) ∈ rowS' i ∧
        ((b₁ < j ∧ j < b₂) ∨ (b₂ < j ∧ j < b₁))) ∨
      (∃ a₁ a₂ : Fin m, (a₁, j) ∈ colS' j ∧ (a₂, j) ∈ colS' j ∧
        ((a₁ < i ∧ i < a₂) ∨ (a₂ < i ∧ i < a₁))) := by
    intro i j hi hj hij'
    have hij : (i, j) ∉ S := fun h ↦
      hij' (Finset.mem_sdiff.mpr ⟨h, hnot_corner_of_int hi⟩)
    obtain ⟨⟨a₁, b₁⟩, h1S, ⟨a₂, b₂⟩, h2S, hmem⟩ := isStressSet_iff.mp hS (i, j)
    have hne1 : (i, j) ≠ (a₁, b₁) := fun h ↦ hij (h ▸ h1S)
    have hne2 : (i, j) ≠ (a₂, b₂) := fun h ↦ hij (h ▸ h2S)
    by_cases ha12 : a₁ = a₂
    · subst ha12
      obtain ⟨rfl, hjb⟩ := mem_stressInterval_boxProd_right_iff.mp hmem
      left
      refine ⟨b₁, b₂,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1S, hnot_corner_of_int hi⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h2S, hnot_corner_of_int hi⟩, rfl⟩, ?_⟩
      rcases le_of_mem_stressInterval_pathGraph hjb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨lt_of_le_of_ne h1 (fun h ↦ hne1 (Prod.ext rfl h.symm)),
          lt_of_le_of_ne h2 (fun h ↦ hne2 (Prod.ext rfl h))⟩
      · right
        refine ⟨lt_of_le_of_ne h1 (fun h ↦ hne2 (Prod.ext rfl h.symm)),
          lt_of_le_of_ne h2 (fun h ↦ hne1 (Prod.ext rfl h))⟩
    · by_cases hb12 : b₁ = b₂
      · subst hb12
        obtain ⟨rfl, hia⟩ := mem_stressInterval_boxProd_left_iff.mp hmem
        right
        refine ⟨a₁, a₂,
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1S, hnot_corner_of_int_snd hj⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h2S, hnot_corner_of_int_snd hj⟩, rfl⟩, ?_⟩
        rcases le_of_mem_stressInterval_pathGraph hia with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨lt_of_le_of_ne h1 (fun h ↦ hne1 (Prod.ext h.symm rfl)),
            lt_of_le_of_ne h2 (fun h ↦ hne2 (Prod.ext h rfl))⟩
        · right
          refine ⟨lt_of_le_of_ne h1 (fun h ↦ hne2 (Prod.ext h.symm rfl)),
            lt_of_le_of_ne h2 (fun h ↦ hne1 (Prod.ext h rfl))⟩
      · exfalso
        rcases stressInterval_boxProd_subset_pair ha12 hb12 hmem with h | h
        · exact hne1 h
        · exact hne2 h
  let R : Finset (Fin m) := I_int.filter fun i ↦ 2 ≤ (rowS' i).card
  let C : Finset (Fin m) := I_int.filter fun j ↦ 2 ≤ (colS' j).card
  let Rc : Finset (Fin m) := I_int \ R
  let Cc : Finset (Fin m) := I_int \ C
  have hR_sub : R ⊆ I_int := Finset.filter_subset _ _
  have hC_sub : C ⊆ I_int := Finset.filter_subset _ _
  have hRc_card : Rc.card = m - 2 - R.card := by
    rw [Finset.card_sdiff_of_subset hR_sub, hI_card]
  have hCc_card : Cc.card = m - 2 - C.card := by
    rw [Finset.card_sdiff_of_subset hC_sub, hI_card]
  have hprod_sub : Rc ×ˢ Cc ⊆ S' := by
    rintro ⟨i, j⟩ hp
    have hp_prod := Finset.mem_product.mp hp
    have hi_sdiff := Finset.mem_sdiff.mp hp_prod.1
    have hj_sdiff := Finset.mem_sdiff.mp hp_prod.2
    by_contra hij'
    rcases hcover_int hi_sdiff.1 hj_sdiff.1 hij' with
      ⟨b₁, b₂, hb1, hb2, hord⟩ | ⟨a₁, a₂, ha1, ha2, hord⟩
    · have hb12 : b₁ ≠ b₂ := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ne_of_lt (h1.trans h2)
        · exact (ne_of_lt (h1.trans h2)).symm
      have hge2 : 2 ≤ (rowS' i).card :=
        Finset.one_lt_card.mpr ⟨(i, b₁), hb1, (i, b₂), hb2, fun h ↦ hb12 (Prod.mk.inj h).2⟩
      exact hi_sdiff.2 (Finset.mem_filter.mpr ⟨hi_sdiff.1, hge2⟩)
    · have ha12 : a₁ ≠ a₂ := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ne_of_lt (h1.trans h2)
        · exact (ne_of_lt (h1.trans h2)).symm
      have hge2 : 2 ≤ (colS' j).card :=
        Finset.one_lt_card.mpr ⟨(a₁, j), ha1, (a₂, j), ha2, fun h ↦ ha12 (Prod.mk.inj h).1⟩
      exact hj_sdiff.2 (Finset.mem_filter.mpr ⟨hj_sdiff.1, hge2⟩)
  have hR_bi_sub : R.biUnion rowS' ⊆ S' := by
    intro p hp; rw [Finset.mem_biUnion] at hp; obtain ⟨_, _, hp'⟩ := hp
    exact (Finset.mem_filter.mp hp').1
  have hC_bi_sub : C.biUnion colS' ⊆ S' := by
    intro p hp; rw [Finset.mem_biUnion] at hp; obtain ⟨_, _, hp'⟩ := hp
    exact (Finset.mem_filter.mp hp').1
  have hdisj_prod_R : Disjoint (Rc ×ˢ Cc) (R.biUnion rowS') := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1_prod := Finset.mem_product.mp hp1
    rw [Finset.mem_biUnion] at hp2
    obtain ⟨i, hiR, hpi⟩ := hp2
    rw [← (Finset.mem_filter.mp hpi).2] at hiR
    exact (Finset.mem_sdiff.mp hp1_prod.1).2 hiR
  have hdisj_prod_C : Disjoint (Rc ×ˢ Cc) (C.biUnion colS') := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1_prod := Finset.mem_product.mp hp1
    rw [Finset.mem_biUnion] at hp2
    obtain ⟨j, hjC, hpj⟩ := hp2
    rw [← (Finset.mem_filter.mp hpj).2] at hjC
    exact (Finset.mem_sdiff.mp hp1_prod.2).2 hjC
  have hR_bi_card : (R.biUnion rowS').card = ∑ i ∈ R, (rowS' i).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hi12 ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
      hi12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hC_bi_card : (C.biUnion colS').card = ∑ j ∈ C, (colS' j).card :=
    Finset.card_biUnion fun j₁ _ j₂ _ hj12 ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
      hj12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hk1 : (m - 2 - R.card) * (m - 2 - C.card) + 2 * R.card ≤ S'.card := by
    have hsub := Finset.union_subset hprod_sub hR_bi_sub
    have hunion := Finset.card_union_of_disjoint hdisj_prod_R
    have hsum : 2 * R.card ≤ ∑ i ∈ R, (rowS' i).card := by
      calc 2 * R.card = ∑ _i ∈ R, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ R, (rowS' i).card :=
            Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hle := Finset.card_le_card hsub
    rw [hunion, Finset.card_product, hRc_card, hCc_card, hR_bi_card] at hle
    omega
  have hk2 : (m - 2 - R.card) * (m - 2 - C.card) + 2 * C.card ≤ S'.card := by
    have hsub := Finset.union_subset hprod_sub hC_bi_sub
    have hunion := Finset.card_union_of_disjoint hdisj_prod_C
    have hsum : 2 * C.card ≤ ∑ j ∈ C, (colS' j).card := by
      calc 2 * C.card = ∑ _j ∈ C, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ j ∈ C, (colS' j).card :=
            Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hle := Finset.card_le_card hsub
    rw [hunion, Finset.card_product, hRc_card, hCc_card, hC_bi_card] at hle
    omega
  have hrA : R.card ≤ m - 2 := hI_card ▸ Finset.card_le_card hR_sub
  have hcB : C.card ≤ m - 2 := hI_card ▸ Finset.card_le_card hC_sub
  rcases two_mul_min_le_or_square_crit hrA hcB hk1 hk2 with hge | ⟨_, hr_eq, hc_eq, _⟩
  · omega
  · have hRc1 : Rc.card = 1 := by omega
    have hCc1 : Cc.card = 1 := by omega
    obtain ⟨i_star, hRc_eq⟩ := Finset.card_eq_one.mp hRc1
    obtain ⟨j_star, hCc_eq⟩ := Finset.card_eq_one.mp hCc1
    have hi_star_I : i_star ∈ I_int :=
      (Finset.mem_sdiff.mp (hRc_eq ▸ Finset.mem_singleton_self i_star)).1
    have hj_star_I : j_star ∈ I_int :=
      (Finset.mem_sdiff.mp (hCc_eq ▸ Finset.mem_singleton_self j_star)).1
    have hi_star_not_R : i_star ∉ R :=
      (Finset.mem_sdiff.mp (hRc_eq ▸ Finset.mem_singleton_self i_star)).2
    have hj_star_not_C : j_star ∉ C :=
      (Finset.mem_sdiff.mp (hCc_eq ▸ Finset.mem_singleton_self j_star)).2
    have hstar_mem : (i_star, j_star) ∈ S' :=
      hprod_sub (Finset.mem_product.mpr
        ⟨hRc_eq ▸ Finset.mem_singleton_self _, hCc_eq ▸ Finset.mem_singleton_self _⟩)
    have hprod_one : (m - 2 - R.card) * (m - 2 - C.card) = 1 := by
      have h1 : m - 2 - R.card = 1 := by omega
      have h2 : m - 2 - C.card = 1 := by omega
      rw [h1, h2]
    have hR_sum_eq : ∑ i ∈ R, (rowS' i).card = 2 * R.card := by
      have hsub := Finset.union_subset hprod_sub hR_bi_sub
      have hunion := Finset.card_union_of_disjoint hdisj_prod_R
      have hsum : 2 * R.card ≤ ∑ i ∈ R, (rowS' i).card := by
        calc 2 * R.card = ∑ _i ∈ R, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ i ∈ R, (rowS' i).card :=
              Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hle := Finset.card_le_card hsub
      rw [hunion, Finset.card_product, hRc_card, hCc_card, hR_bi_card, hprod_one] at hle
      omega
    have hC_sum_eq : ∑ j ∈ C, (colS' j).card = 2 * C.card := by
      have hsub := Finset.union_subset hprod_sub hC_bi_sub
      have hunion := Finset.card_union_of_disjoint hdisj_prod_C
      have hsum : 2 * C.card ≤ ∑ j ∈ C, (colS' j).card := by
        calc 2 * C.card = ∑ _j ∈ C, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ j ∈ C, (colS' j).card :=
              Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hle := Finset.card_le_card hsub
      rw [hunion, Finset.card_product, hRc_card, hCc_card, hC_bi_card, hprod_one] at hle
      omega
    have hrow_two : ∀ i ∈ R, (rowS' i).card = 2 := by
      intro i hi
      by_contra hne2
      have hgt2 : 3 ≤ (rowS' i).card := by
        have hge2 := (Finset.mem_filter.mp hi).2
        omega
      have hsum_gt : 2 * R.card < ∑ x ∈ R, (rowS' x).card := by
        rw [← Finset.add_sum_erase R _ hi]
        have herase : 2 * (R.card - 1) ≤ ∑ x ∈ R.erase i, (rowS' x).card := by
          calc 2 * (R.card - 1) = ∑ _x ∈ R.erase i, 2 := by
                simp [Nat.mul_comm, Finset.card_erase_of_mem hi]
            _ ≤ ∑ x ∈ R.erase i, (rowS' x).card :=
                Finset.sum_le_sum fun x hx ↦
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
        have hpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      omega
    have hcol_two : ∀ j ∈ C, (colS' j).card = 2 := by
      intro j hj
      by_contra hne2
      have hgt2 : 3 ≤ (colS' j).card := by
        have hge2 := (Finset.mem_filter.mp hj).2
        omega
      have hsum_gt : 2 * C.card < ∑ x ∈ C, (colS' x).card := by
        rw [← Finset.add_sum_erase C _ hj]
        have herase : 2 * (C.card - 1) ≤ ∑ x ∈ C.erase j, (colS' x).card := by
          calc 2 * (C.card - 1) = ∑ _x ∈ C.erase j, 2 := by
                simp [Nat.mul_comm, Finset.card_erase_of_mem hj]
            _ ≤ ∑ x ∈ C.erase j, (colS' x).card :=
                Finset.sum_le_sum fun x hx ↦
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
        have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨j, hj⟩
        omega
      omega
    let S'' : Finset (Fin m × Fin m) := S'.erase (i_star, j_star)
    have hS''_card : S''.card = 2 * R.card := by
      rw [Finset.card_erase_of_mem hstar_mem]
      omega
    have hR_bi_eq : R.biUnion rowS' = S'' := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨i, hiR, hpi⟩ := hp
        obtain ⟨hpS', hpi_eq⟩ := Finset.mem_filter.mp hpi
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hi_star_not_R ?_, hpS'⟩
        have his : i = i_star := hpi_eq.symm.trans (congrArg Prod.fst heq)
        exact his ▸ hiR
      · rw [hR_bi_card, hR_sum_eq, hS''_card]
    have hC_bi_eq : C.biUnion colS' = S'' := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨j, hjC, hpj⟩ := hp
        obtain ⟨hpS', hpj_eq⟩ := Finset.mem_filter.mp hpj
        refine Finset.mem_erase.mpr ⟨fun heq ↦ hj_star_not_C ?_, hpS'⟩
        have hjs : j = j_star := hpj_eq.symm.trans (congrArg Prod.snd heq)
        exact hjs ▸ hjC
      · rw [hC_bi_card, hC_sum_eq, hS''_card, hr_eq, hc_eq]
    have hS''_mem_RC : ∀ p ∈ S'', p.1 ∈ R ∧ p.2 ∈ C := by
      intro p hp
      have hpR : p ∈ R.biUnion rowS' := hR_bi_eq ▸ hp
      have hpC : p ∈ C.biUnion colS' := hC_bi_eq ▸ hp
      rw [Finset.mem_biUnion] at hpR hpC
      obtain ⟨i, hiR, hpi⟩ := hpR
      obtain ⟨j, hjC, hpj⟩ := hpC
      exact ⟨(Finset.mem_filter.mp hpi).2 ▸ hiR, (Finset.mem_filter.mp hpj).2 ▸ hjC⟩
    let C_lt : Finset (Fin m) := C.filter fun j ↦ j < j_star
    let S''_lt : Finset (Fin m × Fin m) := S''.filter fun p ↦ p.2 < j_star
    have hcount_col : S''_lt.card = 2 * C_lt.card := by
      have hdecomp : S''_lt = C_lt.biUnion colS' := by
        ext p
        simp only [S''_lt, C_lt, colS', Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hpS'', hlt⟩
          refine ⟨p.2, ⟨(hS''_mem_RC p hpS'').2, hlt⟩, Finset.mem_of_mem_erase hpS'', rfl⟩
        · rintro ⟨j, ⟨hjC, hlt⟩, hpS', rfl⟩
          have hp_ne : p ≠ (i_star, j_star) := fun h ↦ by
            rw [h] at hlt
            exact lt_irrefl _ hlt
          exact ⟨Finset.mem_erase.mpr ⟨hp_ne, hpS'⟩, hlt⟩
      rw [hdecomp, Finset.card_biUnion fun j₁ _ j₂ _ hj12 ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hj12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
      calc ∑ j ∈ C_lt, (colS' j).card = ∑ _j ∈ C_lt, 2 :=
            Finset.sum_congr rfl fun j hj ↦ hcol_two j (Finset.mem_filter.mp hj).1
        _ = 2 * C_lt.card := by simp [Nat.mul_comm]
    have hcount_row : S''_lt.card = R.card := by
      let rowLt : Fin m → Finset (Fin m × Fin m) := fun i ↦ (rowS' i).filter fun p ↦ p.2 < j_star
      have hdecomp : S''_lt = R.biUnion rowLt := by
        ext p
        simp only [S''_lt, rowLt, rowS', Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hpS'', hlt⟩
          refine ⟨p.1, (hS''_mem_RC p hpS'').1, ⟨Finset.mem_of_mem_erase hpS'', rfl⟩, hlt⟩
        · rintro ⟨i, hiR, ⟨hpS', rfl⟩, hlt⟩
          have hp_ne : p ≠ (i_star, j_star) := fun h ↦ by
            rw [h] at hlt
            exact lt_irrefl _ hlt
          exact ⟨Finset.mem_erase.mpr ⟨hp_ne, hpS'⟩, hlt⟩
      have hrowLt_one : ∀ i ∈ R, (rowLt i).card = 1 := by
        intro i hiR
        have hiI : i ∈ I_int := hR_sub hiR
        have hi_ne_star : i ≠ i_star := fun h ↦ hi_star_not_R (h ▸ hiR)
        have hnot_S' : (i, j_star) ∉ S' := by
          intro hmem
          have hmem'' : (i, j_star) ∈ S'' :=
            Finset.mem_erase.mpr ⟨fun h ↦ hi_ne_star (Prod.mk.inj h).1, hmem⟩
          exact hj_star_not_C (hS''_mem_RC (i, j_star) hmem'').2
        obtain ⟨u, v, huv, hrow_eq⟩ := Finset.card_eq_two.mp (hrow_two i hiR)
        have hu_mem : u ∈ rowS' i := by
          rw [hrow_eq]
          exact Finset.mem_insert_self u {v}
        have hv_mem : v ∈ rowS' i := by
          rw [hrow_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hu1 : u.1 = i := (Finset.mem_filter.mp hu_mem).2
        have hv1 : v.1 = i := (Finset.mem_filter.mp hv_mem).2
        rcases hcover_int hiI hj_star_I hnot_S' with
          ⟨b₁, b₂, hb1, hb2, hord⟩ | ⟨a₁, a₂, ha1, ha2, hord⟩
        · have hb1_in : (i, b₁) ∈ ({u, v} : Finset (Fin m × Fin m)) := hrow_eq ▸ hb1
          have hb2_in : (i, b₂) ∈ ({u, v} : Finset (Fin m × Fin m)) := hrow_eq ▸ hb2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb1_in hb2_in
          have hb12_ne : b₁ ≠ b₂ := by
            rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ne_of_lt (h1.trans h2)
            · exact (ne_of_lt (h1.trans h2)).symm
          have hpair_eq : ({u, v} : Finset (Fin m × Fin m)) = {(i, b₁), (i, b₂)} := by
            rcases hb1_in with rfl | rfl <;> rcases hb2_in with h | h
            · exact absurd (Prod.mk.inj h).2.symm hb12_ne
            · rw [h]
            · rw [h, Finset.pair_comm]
            · exact absurd (Prod.mk.inj h).2.symm hb12_ne
          dsimp [rowLt]
          rw [hrow_eq, hpair_eq]
          rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hnot2 : ¬(b₂ < j_star) := not_lt_of_ge (le_of_lt h2)
            simp [Finset.filter_insert, Finset.filter_singleton, h1, hnot2]
          · have hnot1 : ¬(b₁ < j_star) := not_lt_of_ge (le_of_lt h2)
            simp [Finset.filter_insert, Finset.filter_singleton, h1, hnot1]
        · exfalso
          have ha1' : (a₁, j_star) ∈ S' := (Finset.mem_filter.mp ha1).1
          have ha2' : (a₂, j_star) ∈ S' := (Finset.mem_filter.mp ha2).1
          have ha1_eq : (a₁, j_star) = (i_star, j_star) := by
            by_contra hne
            exact hj_star_not_C (hS''_mem_RC _ (Finset.mem_erase.mpr ⟨hne, ha1'⟩)).2
          have ha2_eq : (a₂, j_star) = (i_star, j_star) := by
            by_contra hne
            exact hj_star_not_C (hS''_mem_RC _ (Finset.mem_erase.mpr ⟨hne, ha2'⟩)).2
          have ha12 : a₁ = a₂ := (Prod.mk.inj ha1_eq).1.trans (Prod.mk.inj ha2_eq).1.symm
          rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ne_of_lt (h1.trans h2) ha12
          · exact (ne_of_lt (h1.trans h2)).symm ha12
      rw [hdecomp, Finset.card_biUnion fun i₁ _ i₂ _ hi12 ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hi12 ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)]
      calc ∑ i ∈ R, (rowLt i).card = ∑ _i ∈ R, 1 := Finset.sum_congr rfl hrowLt_one
        _ = R.card := by simp
    obtain ⟨t, rfl⟩ := heven
    omega

/-- Whenever `2 ≤ m`, `2 ≤ n`, and it is not the case that `m = n` is odd, the grid
`pathGraph m □ pathGraph n` has stress number `2 * min m n`. -/
theorem stressNumber_pathGraph_boxProd_of_not_eq_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hnot : ¬(m = n ∧ Odd m)) :
    stressNumber (pathGraph m □ pathGraph n) = 2 * min m n := by
  by_cases hmin2 : min m n = 2
  · exact stressNumber_pathGraph_boxProd_of_min_eq_two hm hn hmin2
  · have hm3 : 3 ≤ m := by omega
    have hn3 : 3 ≤ n := by omega
    apply le_antisymm
    · calc stressNumber (pathGraph m □ pathGraph n)
          ≤ min (stressNumber (pathGraph m) * Fintype.card (Fin n))
              (stressNumber (pathGraph n) * Fintype.card (Fin m)) := stressNumber_boxProd_le _ _
        _ = 2 * min m n := by
            simp [stressNumber_pathGraph hm, stressNumber_pathGraph hn, Nat.min_comm]
    · classical
      obtain ⟨S, hS, hcard⟩ := exists_isStressSet_card_eq_stressNumber (pathGraph m □ pathGraph n)
      rw [← hcard]
      let corners := gridCorners m n hm hn
      have hcorners_sub : corners ⊆ S := fun p hp ↦
        Finset.mem_coe.mp (stressExtremeSet_subset_of_isStressSet hS
          (gridCorners_subset_stressExtremeSet hm hn (Finset.mem_coe.mpr hp)))
      let S' : Finset (Fin m × Fin n) := S \ corners
      have hS'_card : S'.card + 4 = S.card := by
        rw [Finset.card_sdiff_of_subset hcorners_sub, card_gridCorners hm hn]
        have h4 : 4 ≤ S.card := card_gridCorners hm hn ▸ Finset.card_le_card hcorners_sub
        omega
      let i₀ : Fin m := ⟨0, by omega⟩
      let i₁ : Fin m := ⟨m - 1, by omega⟩
      let j₀ : Fin n := ⟨0, by omega⟩
      let j₁ : Fin n := ⟨n - 1, by omega⟩
      let I_int : Finset (Fin m) := Finset.univ.filter fun i ↦ i ≠ i₀ ∧ i ≠ i₁
      let J_int : Finset (Fin n) := Finset.univ.filter fun j ↦ j ≠ j₀ ∧ j ≠ j₁
      have hI_card : I_int.card = m - 2 := by
        have hsub : ({i₀, i₁} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have heq : I_int = Finset.univ \ {i₀, i₁} := by ext i; simp [I_int]
        have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]; omega
        rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hi01]
      have hJ_card : J_int.card = n - 2 := by
        have hsub : ({j₀, j₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have heq : J_int = Finset.univ \ {j₀, j₁} := by ext j; simp [J_int]
        have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]; omega
        rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hj01]
      have hnot_corner_fst : ∀ {i : Fin m} {j : Fin n}, i ∈ I_int → (i, j) ∉ corners := by
        intro i j hi hmem
        simp only [I_int, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [corners, gridCorners, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [i₀, i₁] at hi
      have hnot_corner_snd : ∀ {i : Fin m} {j : Fin n}, j ∈ J_int → (i, j) ∉ corners := by
        intro i j hj hmem
        simp only [J_int, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [corners, gridCorners, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [j₀, j₁] at hj
      let rowS' : Fin m → Finset (Fin m × Fin n) := fun i ↦ S'.filter fun p ↦ p.1 = i
      let colS' : Fin n → Finset (Fin m × Fin n) := fun j ↦ S'.filter fun p ↦ p.2 = j
      let R : Finset (Fin m) := I_int.filter fun i ↦ 2 ≤ (rowS' i).card
      let C : Finset (Fin n) := J_int.filter fun j ↦ 2 ≤ (colS' j).card
      let Rc : Finset (Fin m) := I_int \ R
      let Cc : Finset (Fin n) := J_int \ C
      have hR_sub : R ⊆ I_int := Finset.filter_subset _ _
      have hC_sub : C ⊆ J_int := Finset.filter_subset _ _
      have hRc_card : Rc.card = m - 2 - R.card := by
        rw [Finset.card_sdiff_of_subset hR_sub, hI_card]
      have hCc_card : Cc.card = n - 2 - C.card := by
        rw [Finset.card_sdiff_of_subset hC_sub, hJ_card]
      have hprod_sub : Rc ×ˢ Cc ⊆ S' := by
        rintro ⟨i, j⟩ hp
        rw [Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff] at hp
        by_contra hij'
        have hij : (i, j) ∉ S := fun h ↦
          hij' (Finset.mem_sdiff.mpr ⟨h, hnot_corner_fst hp.1.1⟩)
        obtain ⟨⟨a₁, b₁⟩, h1S, ⟨a₂, b₂⟩, h2S, hmem⟩ := isStressSet_iff.mp hS (i, j)
        have hne1 : (i, j) ≠ (a₁, b₁) := fun h ↦ hij (h ▸ h1S)
        have hne2 : (i, j) ≠ (a₂, b₂) := fun h ↦ hij (h ▸ h2S)
        by_cases ha12 : a₁ = a₂
        · have ha2 : i = a₂ :=
            (mem_stressInterval_boxProd_right_iff.mp (ha12 ▸ hmem)).1
          have ha1 : i = a₁ := ha2.trans ha12.symm
          have hge2 : 2 ≤ (rowS' i).card := Finset.one_lt_card.mpr
            ⟨(a₁, b₁), Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨h1S, hnot_corner_fst (ha1 ▸ hp.1.1)⟩, ha1.symm⟩,
             (a₂, b₂), Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨h2S, hnot_corner_fst (ha2 ▸ hp.1.1)⟩, ha2.symm⟩,
             fun heq ↦ by
               have hsame : (a₁, b₁) = (a₂, b₂) := Prod.ext ha12 (Prod.mk.inj heq).2
               rw [hsame, stressInterval_self, Set.mem_singleton_iff] at hmem
               exact hne2 hmem⟩
          exact hp.1.2 (Finset.mem_filter.mpr ⟨hp.1.1, hge2⟩)
        · by_cases hb12 : b₁ = b₂
          · have hb2 : j = b₂ :=
              (mem_stressInterval_boxProd_left_iff.mp (hb12 ▸ hmem)).1
            have hb1 : j = b₁ := hb2.trans hb12.symm
            have hge2 : 2 ≤ (colS' j).card := Finset.one_lt_card.mpr
              ⟨(a₁, b₁), Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨h1S, hnot_corner_snd (hb1 ▸ hp.2.1)⟩, hb1.symm⟩,
               (a₂, b₂), Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨h2S, hnot_corner_snd (hb2 ▸ hp.2.1)⟩, hb2.symm⟩,
               fun heq ↦ ha12 (Prod.mk.inj heq).1⟩
            exact hp.2.2 (Finset.mem_filter.mpr ⟨hp.2.1, hge2⟩)
          · exfalso
            rcases stressInterval_boxProd_subset_pair ha12 hb12 hmem with h | h
            · exact hne1 h
            · exact hne2 h
      have hR_bi_sub : R.biUnion rowS' ⊆ S' := by
        intro p hp; rw [Finset.mem_biUnion] at hp; obtain ⟨_, _, hp'⟩ := hp
        exact (Finset.mem_filter.mp hp').1
      have hC_bi_sub : C.biUnion colS' ⊆ S' := by
        intro p hp; rw [Finset.mem_biUnion] at hp; obtain ⟨_, _, hp'⟩ := hp
        exact (Finset.mem_filter.mp hp').1
      have hdisj_prod_R : Disjoint (Rc ×ˢ Cc) (R.biUnion rowS') := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        obtain ⟨i, hiR, hpi⟩ := Finset.mem_biUnion.mp hp2
        rw [← (Finset.mem_filter.mp hpi).2] at hiR
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp1).1).2 hiR
      have hdisj_prod_C : Disjoint (Rc ×ˢ Cc) (C.biUnion colS') := by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        obtain ⟨j, hjC, hpj⟩ := Finset.mem_biUnion.mp hp2
        rw [← (Finset.mem_filter.mp hpj).2] at hjC
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp1).2).2 hjC
      have hR_bi_card : (R.biUnion rowS').card = ∑ i ∈ R, (rowS' i).card :=
        Finset.card_biUnion fun i₁ _ i₂ _ hi12 ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
          hi12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hC_bi_card : (C.biUnion colS').card = ∑ j ∈ C, (colS' j).card :=
        Finset.card_biUnion fun j₁ _ j₂ _ hj12 ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
          hj12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hk1 : (m - 2 - R.card) * (n - 2 - C.card) + 2 * R.card ≤ S'.card := by
        have hsum : 2 * R.card ≤ ∑ i ∈ R, (rowS' i).card := by
          calc 2 * R.card = ∑ _i ∈ R, 2 := by simp [Nat.mul_comm]
            _ ≤ ∑ i ∈ R, (rowS' i).card := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        have hle := Finset.card_le_card (Finset.union_subset hprod_sub hR_bi_sub)
        rw [Finset.card_union_of_disjoint hdisj_prod_R, Finset.card_product, hRc_card, hCc_card,
          hR_bi_card] at hle
        omega
      have hk2 : (m - 2 - R.card) * (n - 2 - C.card) + 2 * C.card ≤ S'.card := by
        have hsum : 2 * C.card ≤ ∑ j ∈ C, (colS' j).card := by
          calc 2 * C.card = ∑ _j ∈ C, 2 := by simp [Nat.mul_comm]
            _ ≤ ∑ j ∈ C, (colS' j).card := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hle := Finset.card_le_card (Finset.union_subset hprod_sub hC_bi_sub)
        rw [Finset.card_union_of_disjoint hdisj_prod_C, Finset.card_product, hRc_card, hCc_card,
          hC_bi_card] at hle
        omega
      rcases two_mul_min_le_or_square_crit (hI_card ▸ Finset.card_le_card hR_sub)
        (hJ_card ▸ Finset.card_le_card hC_sub) hk1 hk2 with hge | ⟨hAB_eq, _, _, hS'_eq⟩
      · omega
      · have hmn : m = n := by omega
        subst hmn
        have heven : Even m := Nat.not_odd_iff_even.mp fun hodd ↦ hnot ⟨rfl, hodd⟩
        have hm4 : 4 ≤ m := by obtain ⟨t, rfl⟩ := heven; omega
        exact False.elim (even_grid_interior_parity_contradiction hm4 heven hS (by omega))

/-- Exact stress number of the `m × n` grid graph `pathGraph m □ pathGraph n` (`2 ≤ m`, `2 ≤ n`):
`2 * min m n - 1` when `m = n` is odd, and `2 * min m n` otherwise. -/
theorem stressNumber_pathGraph_boxProd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stressNumber (pathGraph m □ pathGraph n) =
      if m = n ∧ Odd m then 2 * min m n - 1 else 2 * min m n := by
  split_ifs with h
  · obtain ⟨rfl, hodd⟩ := h
    have hm3 : 3 ≤ m := by obtain ⟨t, rfl⟩ := hodd; omega
    simpa using stressNumber_pathGraph_boxProd_of_eq_of_odd hm3 hodd
  · exact stressNumber_pathGraph_boxProd_of_not_eq_odd hm hn h

end CartesianProducts

end Papers.arxiv_2502_09153
