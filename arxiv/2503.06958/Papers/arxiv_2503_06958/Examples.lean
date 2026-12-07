module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Oguri, Mao Shinoda, "On the
   stability of the penalty function for the $\mathbb{Z}^2$-hard square shift", arXiv:2503.06958
   (v3), https://arxiv.org/abs/2503.06958v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06958.Penalty

/-!
# Examples of Nearest-Neighbor SFTs and Lemmas 3.1 and 3.2

This module formalizes the canonical examples from Section 2 and the preparatory lemmas from
Section 3 of Chihiro Oguri and Mao Shinoda, *On the stability of the penalty function for a
nearest-neighbor $\mathbb{Z}^2$ subshift of finite type with the single-site fillability*
(`arXiv:2503.06958v3`):

* **Example 2.2 (Hard square shift)**: the $\mathbb{Z}^2$ nearest-neighbor SFT on
  $\mathcal{A} = \{0, 1\}$ (`Bool`) forbidding adjacent `true` symbols (`hardSquareForbidden`,
  `hardSquareShift`, `mem_hardSquareShift_iff`), verification that `false` ($0$) is a safe symbol
  (`isSafeSymbol_false_hardSquareForbidden`), and single-site fillability
  (`isSingleSiteFillable_hardSquareShift`).
* **Example 2.3 ($k$-Checkerboard shift)**: the $\mathbb{Z}^2$ nearest-neighbor SFT on
  $\mathcal{A} = \{0, \ldots, k-1\}$ (`Fin k`) forbidding equal adjacent symbols
  (`checkerboardForbidden`, `checkerboardShift`, `mem_checkerboardShift_iff`), proof that it has no
  safe symbol (`not_isSafeSymbol_checkerboardForbidden`), and proof that it satisfies single-site
  fillability for $k \ge 5$ (`isSingleSiteFillable_checkerboardShift`).
* **Lemma 3.1**: Lipschitz oscillation bound on a level set
  $J \subset X$ where $f|_J = c$ under $\|f - g\|_{\mathrm{Lip}} < \varepsilon$
  (`abs_sub_lt_of_eq_on_of_lipNorm_sub_lt`, `abs_sub_le_of_eq_on_of_lipNorm_sub_lt`), its
  application to $J = f^{-1}\{0\}$ and $J = f^{-1}\{-1\}$, and the counterexample
  (`not_literal_lemma_3_1`) showing strict `<` fails at $x = y \in J$.
* **Lemma 3.2**: inductive single-site SSF replacement along horizontal
  segments $[\alpha, \beta] \times \{i\}$ (`exists_horizSegment_replacement_locallyAdmissible`) and
  vertical segments $\{i\} \times [\alpha, \beta]$
  (`exists_vertSegment_replacement_locallyAdmissible`), across arbitrary finite sets of sites
  (`ssfReplaceFinset`), and counterexamples (`not_literal_lemma_3_2_horiz`,
  `not_literal_lemma_3_2_vert`) showing boundary admissibility on $\partial B$ is necessary for
  local admissibility on $\partial B \cup B$ when $\alpha < \beta$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06958

open Filter Function MeasureTheory Set SymbolicDynamics SymbolicDynamics.FullShift Topology
open scoped ENNReal NNReal

/-! ### 1. Example 2.2: The $\mathbb{Z}^2$ Hard Square Shift -/

/-- The forbidden set $F$ of the $\mathbb{Z}^2$ hard square shift on $\mathcal{A} = \{0, 1\}$
(`Bool`), forbidding adjacent $1$'s (`true`) horizontally and vertically
(Section 2, Example 2.2, p. 4). -/
def hardSquareForbidden : Finset (Pattern Bool (ℤ × ℤ)) :=
  {mkHorizPattern true true, mkVertPattern true true}

theorem hardSquareForbidden_def :
    hardSquareForbidden = {mkHorizPattern true true, mkVertPattern true true} := by rfl

@[simp] theorem mem_hardSquareForbidden_iff {p : Pattern Bool (ℤ × ℤ)} :
    p ∈ hardSquareForbidden ↔ p = mkHorizPattern true true ∨ p = mkVertPattern true true := by
  simp [hardSquareForbidden]

theorem isNearestNeighborForbiddenSet_hardSquareForbidden :
    IsNearestNeighborForbiddenSet hardSquareForbidden := by
  rw [isNearestNeighborForbiddenSet_iff]
  intro p hp
  rcases mem_hardSquareForbidden_iff.mp hp with rfl | rfl
  · exact Or.inl (mkHorizPattern_support true true)
  · exact Or.inr (mkVertPattern_support true true)

/-- The $\mathbb{Z}^2$ **hard square shift** $X_F \subset \{0, 1\}^{\mathbb{Z}^2}$
(Section 2, Example 2.2, p. 4). -/
def hardSquareShift : Subshift Bool (ℤ × ℤ) :=
  Subshift.ofForbidden (hardSquareForbidden : Set (Pattern Bool (ℤ × ℤ)))

theorem hardSquareShift_def :
    hardSquareShift = Subshift.ofForbidden (hardSquareForbidden : Set (Pattern Bool (ℤ × ℤ))) := by
  rfl

/-- Characterization of the hard square shift: configurations $\underline{x} \in
\{0, 1\}^{\mathbb{Z}^2}$ with no adjacent $1$'s horizontally or vertically
(Section 2, Example 2.2, p. 4). -/
theorem mem_hardSquareShift_iff {x : ℤ × ℤ → Bool} :
    x ∈ hardSquareShift ↔
      ∀ u : ℤ × ℤ,
        ¬(x u = true ∧ x (u + e₁) = true) ∧ ¬(x u = true ∧ x (u + e₂) = true) := by
  simp only [hardSquareShift, Subshift.mem_ofForbidden_iff, Finset.mem_coe,
    mem_hardSquareForbidden_iff, forall_eq_or_imp, forall_eq, mkHorizPattern_occursInAt_iff,
    mkVertPattern_occursInAt_iff]
  exact ⟨fun h u => ⟨h.1 u, h.2 u⟩, fun h => ⟨fun u => (h u).1, fun u => (h u).2⟩⟩

/-- The symbol $0$ (`false`) is a safe symbol for the hard square shift
(Section 2, p. 4: "The hard square shift has a safe symbol $0$, as replacing any letter in a
configuration by $0$ yields an admissible configuration"). -/
theorem isSafeSymbol_false_hardSquareForbidden :
    IsSafeSymbol hardSquareForbidden false := by
  rw [isSafeSymbol_iff]
  refine ⟨isNearestNeighborForbiddenSet_hardSquareForbidden, fun u w => ?_⟩
  rw [isLocallyAdmissible_iff]
  intro p hp v hv hocc
  have hex : ∃ h ∈ p.support, v + h = u :=
    (nearestNeighbor_support_subset_neighbors_union_singleton_iff
      isNearestNeighborForbiddenSet_hardSquareForbidden hp u v).mp hv
  rcases mem_hardSquareForbidden_iff.mp hp with rfl | rfl
  · rw [mkHorizPattern_occursInAt_iff] at hocc
    rcases hex with ⟨h, hh, hvu⟩
    rw [mkHorizPattern_support] at hh
    rcases mem_horizEdge_iff.mp hh with rfl | rfl
    · rw [origin_eq_zero, add_zero] at hvu
      subst hvu
      have h1 := hocc.1
      rw [Function.update_self] at h1
      exact Bool.false_ne_true h1
    · subst hvu
      have h2 := hocc.2
      rw [Function.update_self] at h2
      exact Bool.false_ne_true h2
  · rw [mkVertPattern_occursInAt_iff] at hocc
    rcases hex with ⟨h, hh, hvu⟩
    rw [mkVertPattern_support] at hh
    rcases mem_vertEdge_iff.mp hh with rfl | rfl
    · rw [origin_eq_zero, add_zero] at hvu
      subst hvu
      have h1 := hocc.1
      rw [Function.update_self] at h1
      exact Bool.false_ne_true h1
    · subst hvu
      have h2 := hocc.2
      rw [Function.update_self] at h2
      exact Bool.false_ne_true h2

theorem isSingleSiteFillableFor_hardSquareForbidden :
    IsSingleSiteFillableFor hardSquareForbidden :=
  isSafeSymbol_false_hardSquareForbidden.isSingleSiteFillableFor

/-- The hard square shift satisfies the single-site fillability (SSF) property
(Section 2, Example 2.2, p. 4). -/
theorem isSingleSiteFillable_hardSquareShift :
    IsSingleSiteFillable hardSquareShift := by
  rw [isSingleSiteFillable_iff]
  exact ⟨hardSquareForbidden, isSingleSiteFillableFor_hardSquareForbidden, hardSquareShift_def⟩

theorem const_false_mem_hardSquareShift :
    (fun _ : ℤ × ℤ => false) ∈ hardSquareShift := by
  rw [mem_hardSquareShift_iff]
  intro u
  simp

/-! ### 2. Example 2.3: The $\mathbb{Z}^2$ $k$-Checkerboard Shift -/

/-- The forbidden set $F$ of the $\mathbb{Z}^2$ $k$-checkerboard shift on
$\mathcal{A} = \{0, 1, \ldots, k-1\}$ (`Fin k`), forbidding identical symbols at adjacent sites
(Section 2, Example 2.3, p. 4). -/
def checkerboardForbidden (k : ℕ) [NeZero k] : Finset (Pattern (Fin k) (ℤ × ℤ)) :=
  Finset.univ.biUnion fun a : Fin k => {mkHorizPattern a a, mkVertPattern a a}

theorem checkerboardForbidden_def (k : ℕ) [NeZero k] :
    checkerboardForbidden k =
      Finset.univ.biUnion fun a : Fin k => {mkHorizPattern a a, mkVertPattern a a} := by rfl

@[simp] theorem mem_checkerboardForbidden_iff (k : ℕ) [NeZero k]
    {p : Pattern (Fin k) (ℤ × ℤ)} :
    p ∈ checkerboardForbidden k ↔
      ∃ a : Fin k, p = mkHorizPattern a a ∨ p = mkVertPattern a a := by
  simp [checkerboardForbidden]

theorem isNearestNeighborForbiddenSet_checkerboardForbidden (k : ℕ) [NeZero k] :
    IsNearestNeighborForbiddenSet (checkerboardForbidden k) := by
  rw [isNearestNeighborForbiddenSet_iff]
  intro p hp
  rcases (mem_checkerboardForbidden_iff k).mp hp with ⟨a, rfl | rfl⟩
  · exact Or.inl (mkHorizPattern_support a a)
  · exact Or.inr (mkVertPattern_support a a)

/-- The $\mathbb{Z}^2$ **$k$-checkerboard shift** $X_F \subset \{0, \ldots, k-1\}^{\mathbb{Z}^2}$
(Section 2, Example 2.3, p. 4). -/
def checkerboardShift (k : ℕ) [NeZero k] : Subshift (Fin k) (ℤ × ℤ) :=
  Subshift.ofForbidden (checkerboardForbidden k : Set (Pattern (Fin k) (ℤ × ℤ)))

theorem checkerboardShift_def (k : ℕ) [NeZero k] :
    checkerboardShift k =
      Subshift.ofForbidden (checkerboardForbidden k : Set (Pattern (Fin k) (ℤ × ℤ))) := by rfl

/-- Characterization of the $k$-checkerboard shift: configurations $\underline{x} \in
\{0, \ldots, k-1\}^{\mathbb{Z}^2}$ where no two adjacent sites have the same symbol
(Section 2, Example 2.3, p. 4). -/
theorem mem_checkerboardShift_iff (k : ℕ) [NeZero k] {x : ℤ × ℤ → Fin k} :
    x ∈ checkerboardShift k ↔
      ∀ u : ℤ × ℤ, x u ≠ x (u + e₁) ∧ x u ≠ x (u + e₂) := by
  simp only [checkerboardShift, Subshift.mem_ofForbidden_iff, Finset.mem_coe,
    mem_checkerboardForbidden_iff]
  constructor
  · intro h u
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · refine h (mkHorizPattern (x u) (x u)) ⟨x u, Or.inl rfl⟩ u ?_
      rw [mkHorizPattern_occursInAt_iff]
      exact ⟨rfl, heq.symm⟩
    · refine h (mkVertPattern (x u) (x u)) ⟨x u, Or.inr rfl⟩ u ?_
      rw [mkVertPattern_occursInAt_iff]
      exact ⟨rfl, heq.symm⟩
  · rintro h p ⟨a, rfl | rfl⟩ u hocc
    · rw [mkHorizPattern_occursInAt_iff] at hocc
      exact (h u).1 (hocc.1.trans hocc.2.symm)
    · rw [mkVertPattern_occursInAt_iff] at hocc
      exact (h u).2 (hocc.1.trans hocc.2.symm)

/-- The $k$-checkerboard shift does not have a safe symbol for any $k \ge 1$
(Section 2, p. 4: "the $k$-checkerboard shift does not have a safe symbol for any $k \ge 2$,
since changing a letter arbitrarily may create adjacent sites with the same symbol"). -/
theorem not_isSafeSymbol_checkerboardForbidden (k : ℕ) [NeZero k] (a : Fin k) :
    ¬ IsSafeSymbol (checkerboardForbidden k) a := by
  rw [isSafeSymbol_iff]
  rintro ⟨-, hsafe⟩
  have hadm := (isLocallyAdmissible_iff.mp (hsafe origin (fun _ => a)))
  have hmem : mkHorizPattern a a ∈ (checkerboardForbidden k : Set (Pattern (Fin k) (ℤ × ℤ))) := by
    rw [Finset.mem_coe, mem_checkerboardForbidden_iff]
    exact ⟨a, Or.inl rfl⟩
  have hsub : ∀ h ∈ (mkHorizPattern a a).support,
      origin + h ∈ (neighbors origin : Set (ℤ × ℤ)) ∪ {origin} := by
    refine (nearestNeighbor_support_subset_neighbors_union_singleton_iff
      (isNearestNeighborForbiddenSet_checkerboardForbidden k) hmem origin origin).mpr ?_
    exact ⟨origin, by simp, by simp⟩
  refine hadm (mkHorizPattern a a) hmem origin hsub ?_
  rw [mkHorizPattern_occursInAt_iff]
  simp [Function.update_self]

/-- For $k \ge 5$, the $k$-checkerboard shift satisfies single-site fillability (SSF), since a site
has only $4$ neighbors in $\mathbb{Z}^2$ so at least one symbol in $\mathrm{Fin}\ k$ differs from
all $4$ surrounding values (Section 2, p. 4). -/
theorem isSingleSiteFillableFor_checkerboardForbidden {k : ℕ} [NeZero k] (hk : 5 ≤ k) :
    IsSingleSiteFillableFor (checkerboardForbidden k) := by
  rw [isSingleSiteFillableFor_iff]
  refine ⟨isNearestNeighborForbiddenSet_checkerboardForbidden k, fun u w => ?_⟩
  let S : Finset (Fin k) := (neighbors u).image w
  have hcard : S.card < (Finset.univ : Finset (Fin k)).card := by
    calc S.card
        ≤ (neighbors u).card := Finset.card_image_le
      _ = 4 := card_neighbors u
      _ < k := by omega
      _ = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
  obtain ⟨a, -, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, isLocallyAdmissible_iff.mpr fun p hp v hv hocc => ?_⟩
  have hex : ∃ h ∈ p.support, v + h = u :=
    (nearestNeighbor_support_subset_neighbors_union_singleton_iff
      (isNearestNeighborForbiddenSet_checkerboardForbidden k) hp u v).mp hv
  have hadj_e1 : u + e₁ ∈ neighbors u ∧ u - e₁ ∈ neighbors u := by
    rcases u with ⟨u₁, u₂⟩
    simp [mem_neighbors_iff, isAdjacent_iff, l1Norm_apply, e₁_def]
  have hadj_e2 : u + e₂ ∈ neighbors u ∧ u - e₂ ∈ neighbors u := by
    rcases u with ⟨u₁, u₂⟩
    simp [mem_neighbors_iff, isAdjacent_iff, l1Norm_apply, e₂_def]
  rcases (mem_checkerboardForbidden_iff k).mp hp with ⟨c, rfl | rfl⟩
  · rw [mkHorizPattern_occursInAt_iff] at hocc
    rcases hex with ⟨h, hh, hvu⟩
    rw [mkHorizPattern_support] at hh
    rcases mem_horizEdge_iff.mp hh with rfl | rfl
    · rw [origin_eq_zero, add_zero] at hvu
      subst hvu
      have h1 : a = c := by simpa [Function.update_self] using hocc.1
      have hne : v + e₁ ≠ v := by
        rcases v with ⟨v₁, v₂⟩
        simp [e₁_def]
      have h2 : w (v + e₁) = c := by simpa [Function.update_of_ne hne] using hocc.2
      exact haS (Finset.mem_image.mpr ⟨v + e₁, hadj_e1.1, h2.trans h1.symm⟩)
    · have hv_eq : v = u - e₁ := eq_sub_of_add_eq hvu
      subst hv_eq
      have hne : u - e₁ ≠ u := by
        rcases u with ⟨u₁, u₂⟩
        simp [e₁_def]
      have h1 : w (u - e₁) = c := by simpa [Function.update_of_ne hne] using hocc.1
      have h2 : a = c := by simpa [sub_add_cancel, Function.update_self] using hocc.2
      exact haS (Finset.mem_image.mpr ⟨u - e₁, hadj_e1.2, h1.trans h2.symm⟩)
  · rw [mkVertPattern_occursInAt_iff] at hocc
    rcases hex with ⟨h, hh, hvu⟩
    rw [mkVertPattern_support] at hh
    rcases mem_vertEdge_iff.mp hh with rfl | rfl
    · rw [origin_eq_zero, add_zero] at hvu
      subst hvu
      have h1 : a = c := by simpa [Function.update_self] using hocc.1
      have hne : v + e₂ ≠ v := by
        rcases v with ⟨v₁, v₂⟩
        simp [e₂_def]
      have h2 : w (v + e₂) = c := by simpa [Function.update_of_ne hne] using hocc.2
      exact haS (Finset.mem_image.mpr ⟨v + e₂, hadj_e2.1, h2.trans h1.symm⟩)
    · have hv_eq : v = u - e₂ := eq_sub_of_add_eq hvu
      subst hv_eq
      have hne : u - e₂ ≠ u := by
        rcases u with ⟨u₁, u₂⟩
        simp [e₂_def]
      have h1 : w (u - e₂) = c := by simpa [Function.update_of_ne hne] using hocc.1
      have h2 : a = c := by simpa [sub_add_cancel, Function.update_self] using hocc.2
      exact haS (Finset.mem_image.mpr ⟨u - e₂, hadj_e2.2, h1.trans h2.symm⟩)

/-- For $k \ge 5$, the $k$-checkerboard shift satisfies single-site fillability (SSF)
(Section 2, Example 2.3, p. 4). -/
theorem isSingleSiteFillable_checkerboardShift {k : ℕ} [NeZero k] (hk : 5 ≤ k) :
    IsSingleSiteFillable (checkerboardShift k) := by
  rw [isSingleSiteFillable_iff]
  exact ⟨checkerboardForbidden k, isSingleSiteFillableFor_checkerboardForbidden hk,
    checkerboardShift_def k⟩

/-! ### 3. Lemma 3.1: Lipschitz Oscillation Bound on Level Sets -/

/-- **Lemma 3.1 (`\label{lemma:Lip_bound}`, strict form for $x \neq y$)**: Let $J \subset X$ be a
subset of a compact metric space $X$ and $f$ be a Lipschitz continuous function with $f|_J = c$
for some constant $c \in \mathbb{R}$. For $\varepsilon > 0$ and a Lipschitz continuous function $g$
with $\|f - g\|_{\mathrm{Lip}} < \varepsilon$, we have $|g(x) - g(y)| < \varepsilon \, d(x, y)$
for all $x, y \in J$ with $x \neq y$ (Section 3, Lemma 3.1, p. 4). -/
theorem abs_sub_lt_of_eq_on_of_lipNorm_sub_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : Set X} {f g : X → ℝ} {c ε : ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g)
    (hfJ : ∀ x ∈ J, f x = c) (hfg : lipNorm (f - g) < ε) {x y : X} (hx : x ∈ J) (hy : y ∈ J)
    (hxy : x ≠ y) :
    |g x - g y| < ε * dist x y := by
  have : Nonempty X := ⟨x⟩
  have hrew : |g x - g y| = |(f - g) x - (f - g) y| := by
    dsimp
    rw [hfJ x hx, hfJ y hy, ← abs_neg]
    ring_nf
  rw [hrew]
  calc |(f - g) x - (f - g) y|
      ≤ lipNorm (f - g) * dist x y := abs_sub_le_lipNorm_mul_dist (hf.sub hg) x y
    _ < ε * dist x y := mul_lt_mul_of_pos_right hfg (dist_pos.mpr hxy)

/-- **Lemma 3.1 (`\label{lemma:Lip_bound}`, non-strict form for all $x, y \in J$)**: under the
hypotheses of Lemma 3.1, $|g(x) - g(y)| \le \varepsilon \, d(x, y)$ for all $x, y \in J$
(including $x = y$). -/
theorem abs_sub_le_of_eq_on_of_lipNorm_sub_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : Set X} {f g : X → ℝ} {c ε : ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g)
    (hfJ : ∀ x ∈ J, f x = c) (hfg : lipNorm (f - g) < ε) {x y : X} (hx : x ∈ J) (hy : y ∈ J) :
    |g x - g y| ≤ ε * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (abs_sub_lt_of_eq_on_of_lipNorm_sub_lt hf hg hfJ hfg hx hy hxy).le

/-- Counterexample to the literal strict inequality of Lemma 3.1 (`\label{lemma:Lip_bound}`,
`2507_DS_stability.tex:338-346`, `arXiv:2503.06958v3`) at $x = y \in J$: on the compact metric
space $\mathrm{Bool}^{\mathbb{Z}^2}$ with $J = \mathrm{goodSet}\ \mathrm{hardSquareForbidden}$,
$f = g = \mathrm{penaltyFn}\ \mathrm{hardSquareForbidden}$ ($f|_J = 0$), and $\varepsilon = 1 > 0$,
we have $\|f - g\|_{\mathrm{Lip}} = 0 < 1$, yet for $x = y = \mathrm{const}\ \mathrm{false} \in J$
the strict inequality $|g(x) - g(y)| < \varepsilon \, d(x, y)$ reduces to $0 < 0$. -/
theorem not_literal_lemma_3_1 :
    ∃ (J : Set (ℤ × ℤ → Bool)) (f g : (ℤ × ℤ → Bool) → ℝ) (c ε : ℝ),
      IsLipschitz f ∧ IsLipschitz g ∧ (∀ x ∈ J, f x = c) ∧ 0 < ε ∧
      lipNorm (f - g) < ε ∧
      ∃ x ∈ J, ∃ y ∈ J, ¬ (|g x - g y| < ε * dist x y) := by
  let J : Set (ℤ × ℤ → Bool) := goodSet hardSquareForbidden
  let f : (ℤ × ℤ → Bool) → ℝ := penaltyFn hardSquareForbidden
  have hf : IsLipschitz f :=
    isLipschitz_penaltyFn isNearestNeighborForbiddenSet_hardSquareForbidden
  have hlip : lipNorm (f - f) < (1 : ℝ) := by
    rw [sub_self, lipNorm_def, supNorm_def, lipSeminorm_def]
    have hsup : sSup (Set.range fun x : ℤ × ℤ → Bool => |(0 : (ℤ × ℤ → Bool) → ℝ) x|) ≤ 0 := by
      apply Real.sSup_le _ (le_refl 0)
      rintro _ ⟨x, rfl⟩
      simp
    have hsemi : sSup {r : ℝ | ∃ x y : ℤ × ℤ → Bool, x ≠ y ∧
        r = |(0 : (ℤ × ℤ → Bool) → ℝ) x - (0 : (ℤ × ℤ → Bool) → ℝ) y| / dist x y} ≤ 0 := by
      apply Real.sSup_le _ (le_refl 0)
      rintro _ ⟨x, y, _, rfl⟩
      simp
    linarith
  have hx0 : (fun _ : ℤ × ℤ => false) ∈ J := by
    have hmem := const_false_mem_hardSquareShift
    rw [hardSquareShift_def] at hmem
    have hpen : penaltyFn hardSquareForbidden (fun _ : ℤ × ℤ => false) = 0 := by
      have h0 := (mem_ofForbidden_iff_forall_penaltyFn_shift_eq_zero
        (F := hardSquareForbidden) (x := fun _ => false)).mp hmem origin
      simpa using h0
    exact mem_goodSet_iff.mpr hpen
  refine ⟨J, f, f, 0, 1, hf, hf, fun x hx => mem_goodSet_iff.mp hx,
    by norm_num, hlip, fun _ => false, hx0, fun _ => false, hx0, ?_⟩
  simp

/-- Pointwise proximity from $\|f - g\|_{\mathrm{Lip}} < \varepsilon$: for every $x \in X$,
$|f(x) - g(x)| < \varepsilon$ (Section 3, p. 4). -/
theorem abs_sub_lt_of_lipNorm_sub_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {f g : X → ℝ} {ε : ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g)
    (hfg : lipNorm (f - g) < ε) (x : X) :
    |f x - g x| < ε :=
  (abs_le_lipNorm (hf.sub hg) x).trans_lt hfg

/-- General upper bound for any pair $x, y \in X$ when $\|f - g\|_{\mathrm{Lip}} < \varepsilon$:
$g(x) - g(y) \le (f(x) - f(y)) + \varepsilon \, d(x, y)$. -/
theorem sub_le_sub_add_mul_dist_of_lipNorm_sub_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {f g : X → ℝ} {ε : ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g)
    (hfg : lipNorm (f - g) < ε) (x y : X) :
    g x - g y ≤ (f x - f y) + ε * dist x y := by
  have : Nonempty X := ⟨x⟩
  have h1 : (g x - f x) - (g y - f y) ≤ |(f - g) x - (f - g) y| := by
    have heq : (g x - f x) - (g y - f y) = -((f - g) x - (f - g) y) := by
      dsimp; ring
    rw [heq, ← abs_neg]
    exact le_abs_self _
  have h2 : |(f - g) x - (f - g) y| ≤ ε * dist x y :=
    (abs_sub_le_lipNorm_mul_dist (hf.sub hg) x y).trans
      (mul_le_mul_of_nonneg_right hfg.le dist_nonneg)
  linarith

/-- Whenever $f(x) \le f(y)$ (which holds both when $f(x) = f(y)$ as in Lemma 3.1 and when
$f(x) = -1 < 0 = f(y)$ as in Section 3, p. 8, lines 560–569), we have
$g(x) - g(y) \le \varepsilon \, d(x, y)$. -/
theorem sub_le_mul_dist_of_le_of_lipNorm_sub_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {f g : X → ℝ} {ε : ℝ} (hf : IsLipschitz f) (hg : IsLipschitz g)
    (hfg : lipNorm (f - g) < ε) {x y : X} (hfy : f x ≤ f y) :
    g x - g y ≤ ε * dist x y := by
  have h := sub_le_sub_add_mul_dist_of_lipNorm_sub_lt hf hg hfg x y
  linarith

/-! ### 4. Lemma 3.2: Inductive Single-Site SSF Replacement on Segments and Finite Sets -/

section SSFReplacement

variable {A : Type*} [Inhabited A] {F : Finset (Pattern A (ℤ × ℤ))}

/-- Single-site SSF replacement step: given `hSSF : IsSingleSiteFillableFor F`, a configuration
`z : ℤ × ℤ → A`, and a site `u : ℤ × ℤ`, chooses a symbol `a : A` at `u` such that
`Function.update z u a` is locally admissible on $\partial\{u\} \cup \{u\}$. -/
def ssfReplaceSite (hSSF : IsSingleSiteFillableFor F) (z : ℤ × ℤ → A) (u : ℤ × ℤ) :
    ℤ × ℤ → A :=
  Function.update z u (Classical.choose (hSSF.exists_locallyAdmissible_update u z))

theorem ssfReplaceSite_def (hSSF : IsSingleSiteFillableFor F) (z : ℤ × ℤ → A) (u : ℤ × ℤ) :
    ssfReplaceSite hSSF z u =
      Function.update z u (Classical.choose (hSSF.exists_locallyAdmissible_update u z)) := by rfl

theorem isLocallyAdmissible_ssfReplaceSite (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (u : ℤ × ℤ) :
    IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
      ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (ssfReplaceSite hSSF z u) :=
  Classical.choose_spec (hSSF.exists_locallyAdmissible_update u z)

theorem ssfReplaceSite_apply_of_ne (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) {u v : ℤ × ℤ} (hvu : v ≠ u) :
    ssfReplaceSite hSSF z u v = z v := by
  rw [ssfReplaceSite_def]
  exact Function.update_of_ne hvu _ z

theorem not_occursInAt_ssfReplaceSite (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (u : ℤ × ℤ) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F) {v : ℤ × ℤ}
    (hex : ∃ h ∈ p.support, v + h = u) :
    ¬ p.occursInAt (ssfReplaceSite hSSF z u) v :=
  not_occursInAt_of_isLocallyAdmissible_neighbors_update hSSF.isNearestNeighborForbiddenSet
    (isLocallyAdmissible_ssfReplaceSite hSSF z u) hp hex

theorem occursInAt_ssfReplaceSite_imp (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (u : ℤ × ℤ) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F) {v : ℤ × ℤ}
    (hocc : p.occursInAt (ssfReplaceSite hSSF z u) v) :
    p.occursInAt z v :=
  occursInAt_update_imp_occursInAt hSSF.isNearestNeighborForbiddenSet
    (isLocallyAdmissible_ssfReplaceSite hSSF z u) hp hocc

/-- Inductive single-site SSF replacement along a list of sites `L : List (ℤ × ℤ)`
(formalizing the step-by-step construction $z^{(0)}, z^{(1)}, \ldots, z^{(\beta-\alpha)}$ in the
proof of Lemma 3.2, Section 3, p. 6). -/
def ssfReplaceList (hSSF : IsSingleSiteFillableFor F) (z : ℤ × ℤ → A) :
    List (ℤ × ℤ) → (ℤ × ℤ → A)
  | [] => z
  | u :: us => ssfReplaceList hSSF (ssfReplaceSite hSSF z u) us

@[simp] theorem ssfReplaceList_nil (hSSF : IsSingleSiteFillableFor F) (z : ℤ × ℤ → A) :
    ssfReplaceList hSSF z [] = z := by rfl

@[simp] theorem ssfReplaceList_cons (hSSF : IsSingleSiteFillableFor F) (z : ℤ × ℤ → A)
    (u : ℤ × ℤ) (us : List (ℤ × ℤ)) :
    ssfReplaceList hSSF z (u :: us) =
      ssfReplaceList hSSF (ssfReplaceSite hSSF z u) us := by rfl

theorem ssfReplaceList_apply_of_notMem (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (L : List (ℤ × ℤ)) {v : ℤ × ℤ} (hv : v ∉ L) :
    ssfReplaceList hSSF z L v = z v := by
  induction L generalizing z with
  | nil => rfl
  | cons u us ih =>
    rw [List.mem_cons, not_or] at hv
    rw [ssfReplaceList_cons, ih _ hv.2, ssfReplaceSite_apply_of_ne hSSF z hv.1]

theorem occursInAt_ssfReplaceList_imp (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (L : List (ℤ × ℤ)) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F) {v : ℤ × ℤ}
    (hocc : p.occursInAt (ssfReplaceList hSSF z L) v) :
    p.occursInAt z v := by
  induction L generalizing z with
  | nil => exact hocc
  | cons u us ih =>
    exact occursInAt_ssfReplaceSite_imp hSSF z u hp (ih (ssfReplaceSite hSSF z u) hocc)

theorem not_occursInAt_ssfReplaceList_of_mem (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (L : List (ℤ × ℤ)) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F)
    {u v : ℤ × ℤ} (hu : u ∈ L) (hex : ∃ h ∈ p.support, v + h = u) :
    ¬ p.occursInAt (ssfReplaceList hSSF z L) v := by
  induction L generalizing z with
  | nil => cases hu
  | cons w ws ih =>
    rw [List.mem_cons] at hu
    rcases hu with rfl | hmem
    · intro hocc
      have hocc_site := occursInAt_ssfReplaceList_imp hSSF (ssfReplaceSite hSSF z u) ws hp hocc
      exact not_occursInAt_ssfReplaceSite hSSF z u hp hex hocc_site
    · exact ih (ssfReplaceSite hSSF z w) hmem

theorem isLocallyAdmissible_neighbors_ssfReplaceList_of_mem (hSSF : IsSingleSiteFillableFor F)
    (z : ℤ × ℤ → A) (L : List (ℤ × ℤ)) {u : ℤ × ℤ} (hu : u ∈ L) :
    IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
      ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) (ssfReplaceList hSSF z L) := by
  rw [isLocallyAdmissible_iff]
  intro p hp v hv
  have hex : ∃ h ∈ p.support, v + h = u :=
    (nearestNeighbor_support_subset_neighbors_union_singleton_iff
      hSSF.isNearestNeighborForbiddenSet hp u v).mp hv
  exact not_occursInAt_ssfReplaceList_of_mem hSSF z L hp hu hex

/-- Horizontal segment $[\alpha, \beta] \times \{i\} \subset \mathbb{Z}^2$ (Lemma 3.2, p. 6). -/
def horizSegment (α β i : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc α β ×ˢ {i}

theorem horizSegment_def (α β i : ℤ) :
    horizSegment α β i = Finset.Icc α β ×ˢ {i} := by rfl

@[simp] theorem mem_horizSegment_iff {α β i : ℤ} {u : ℤ × ℤ} :
    u ∈ horizSegment α β i ↔ α ≤ u.1 ∧ u.1 ≤ β ∧ u.2 = i := by
  rcases u with ⟨u₁, u₂⟩
  simp [horizSegment]
  omega

/-- Ordered list of sites $(\alpha, i), (\alpha + 1, i), \ldots, (\beta, i)$ enumerating
$[\alpha, \beta] \times \{i\}$ from left to right as in the proof of Lemma 3.2 (p. 6). -/
def horizSegmentList (α β i : ℤ) : List (ℤ × ℤ) :=
  (List.range (β + 1 - α).toNat).map fun j : ℕ => (α + (j : ℤ), i)

@[simp] theorem mem_horizSegmentList_iff {α β i : ℤ} {u : ℤ × ℤ} :
    u ∈ horizSegmentList α β i ↔ u ∈ horizSegment α β i := by
  rcases u with ⟨u₁, u₂⟩
  simp only [horizSegmentList, List.mem_map, List.mem_range, Prod.mk.injEq, mem_horizSegment_iff]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨(u₁ - α).toNat, ?_, ?_, rfl⟩ <;> omega

/-- Vertical segment $\{i\} \times [\alpha, \beta] \subset \mathbb{Z}^2$ (Lemma 3.2, p. 6). -/
def vertSegment (i α β : ℤ) : Finset (ℤ × ℤ) :=
  {i} ×ˢ Finset.Icc α β

theorem vertSegment_def (i α β : ℤ) :
    vertSegment i α β = {i} ×ˢ Finset.Icc α β := by rfl

@[simp] theorem mem_vertSegment_iff {i α β : ℤ} {u : ℤ × ℤ} :
    u ∈ vertSegment i α β ↔ u.1 = i ∧ α ≤ u.2 ∧ u.2 ≤ β := by
  rcases u with ⟨u₁, u₂⟩
  simp [vertSegment]
  omega

/-- Ordered list of sites $(i, \alpha), (i, \alpha + 1), \ldots, (i, \beta)$ enumerating
$\{i\} \times [\alpha, \beta]$ from bottom to top (Lemma 3.2, p. 6). -/
def vertSegmentList (i α β : ℤ) : List (ℤ × ℤ) :=
  (List.range (β + 1 - α).toNat).map fun j : ℕ => (i, α + (j : ℤ))

@[simp] theorem mem_vertSegmentList_iff {i α β : ℤ} {u : ℤ × ℤ} :
    u ∈ vertSegmentList i α β ↔ u ∈ vertSegment i α β := by
  rcases u with ⟨u₁, u₂⟩
  simp only [vertSegmentList, List.mem_map, List.mem_range, Prod.mk.injEq, mem_vertSegment_iff]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    omega
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨(u₂ - α).toNat, ?_, rfl, ?_⟩ <;> omega

/-- **Lemma 3.2 (`\label{lem:replace}`, horizontal segment form)**: For $i \in \mathbb{Z}$, an
interval $[\alpha, \beta] \subset \mathbb{Z}$, and a configuration $z$ on
$\partial([\alpha, \beta] \times \{i\}) \cup ([\alpha, \beta] \times \{i\})$, the inductive SSF
replacement $w$ along $[\alpha, \beta] \times \{i\}$ satisfies:
(1) $w$ agrees with $z$ everywhere outside $[\alpha, \beta] \times \{i\}$ (so on
    $\partial([\alpha, \beta] \times \{i\}) \cup ([\alpha, \beta] \times \{i\})$, $w$ is the
    concatenation $z|_{\partial([\alpha, \beta] \times \{i\})} w|_{[\alpha, \beta] \times \{i\}}$),
(2) for every site $\boldsymbol{u} \in [\alpha, \beta] \times \{i\}$, $w$ is locally admissible on
    $\partial\{\boldsymbol{u}\} \cup \{\boldsymbol{u}\}$ (no forbidden pattern in $F$ intersects
    $[\alpha, \beta] \times \{i\}$),
(3) replacing $[\alpha, \beta] \times \{i\}$ introduces no new bad words anywhere in
    $\mathbb{Z}^2$, and
(4) if $z$ is locally admissible on $\partial([\alpha, \beta] \times \{i\})$, then $w$ is locally
    admissible on $\partial([\alpha, \beta] \times \{i\}) \cup ([\alpha, \beta] \times \{i\})$
(Section 3, Lemma 3.2, p. 6). -/
theorem exists_horizSegment_replacement_locallyAdmissible
    (hSSF : IsSingleSiteFillableFor F) (i α β : ℤ) (z : ℤ × ℤ → A) :
    ∃ w : ℤ × ℤ → A,
      (∀ u ∉ horizSegment α β i, w u = z u) ∧
      (∀ u ∈ horizSegment α β i,
        IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
          ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) w) ∧
      (∀ p ∈ F, ∀ v : ℤ × ℤ, p.occursInAt w v → p.occursInAt z v) ∧
      (IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
        (latticeBoundary (horizSegment α β i) : Set (ℤ × ℤ)) z →
        IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
          ((latticeBoundary (horizSegment α β i) : Set (ℤ × ℤ)) ∪
            (horizSegment α β i : Set (ℤ × ℤ))) w) := by
  let w := ssfReplaceList hSSF z (horizSegmentList α β i)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro u hu
    apply ssfReplaceList_apply_of_notMem hSSF z (horizSegmentList α β i)
    rwa [mem_horizSegmentList_iff]
  · intro u hu
    apply isLocallyAdmissible_neighbors_ssfReplaceList_of_mem hSSF z (horizSegmentList α β i)
    rwa [mem_horizSegmentList_iff]
  · intro p hp v hocc
    exact occursInAt_ssfReplaceList_imp hSSF z (horizSegmentList α β i) hp hocc
  · intro hbd
    rw [isLocallyAdmissible_iff] at hbd ⊢
    intro p hp v hv hocc
    by_cases hex : ∃ h ∈ p.support, v + h ∈ horizSegment α β i
    · rcases hex with ⟨h, hh, hvh⟩
      exact not_occursInAt_ssfReplaceList_of_mem hSSF z (horizSegmentList α β i) hp
        (mem_horizSegmentList_iff.mpr hvh) ⟨h, hh, rfl⟩ hocc
    · push Not at hex
      have hbd_sub : ∀ h ∈ p.support,
          v + h ∈ (latticeBoundary (horizSegment α β i) : Set (ℤ × ℤ)) := by
        intro h hh
        rcases hv h hh with hmem_bd | hmem_seg
        · exact hmem_bd
        · exact False.elim (hex h hh hmem_seg)
      exact hbd p hp v hbd_sub
        (occursInAt_ssfReplaceList_imp hSSF z (horizSegmentList α β i) hp hocc)

/-- **Lemma 3.2 (`\label{lem:replace}`, vertical segment form)**: The same result holds for a
configuration $z$ on $\partial(\{i\} \times [\alpha, \beta]) \cup (\{i\} \times [\alpha, \beta])$
(Section 3, Lemma 3.2, p. 6). -/
theorem exists_vertSegment_replacement_locallyAdmissible
    (hSSF : IsSingleSiteFillableFor F) (i α β : ℤ) (z : ℤ × ℤ → A) :
    ∃ w : ℤ × ℤ → A,
      (∀ u ∉ vertSegment i α β, w u = z u) ∧
      (∀ u ∈ vertSegment i α β,
        IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
          ((neighbors u : Set (ℤ × ℤ)) ∪ {u}) w) ∧
      (∀ p ∈ F, ∀ v : ℤ × ℤ, p.occursInAt w v → p.occursInAt z v) ∧
      (IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
        (latticeBoundary (vertSegment i α β) : Set (ℤ × ℤ)) z →
        IsLocallyAdmissible (F : Set (Pattern A (ℤ × ℤ)))
          ((latticeBoundary (vertSegment i α β) : Set (ℤ × ℤ)) ∪
            (vertSegment i α β : Set (ℤ × ℤ))) w) := by
  let w := ssfReplaceList hSSF z (vertSegmentList i α β)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro u hu
    apply ssfReplaceList_apply_of_notMem hSSF z (vertSegmentList i α β)
    rwa [mem_vertSegmentList_iff]
  · intro u hu
    apply isLocallyAdmissible_neighbors_ssfReplaceList_of_mem hSSF z (vertSegmentList i α β)
    rwa [mem_vertSegmentList_iff]
  · intro p hp v hocc
    exact occursInAt_ssfReplaceList_imp hSSF z (vertSegmentList i α β) hp hocc
  · intro hbd
    rw [isLocallyAdmissible_iff] at hbd ⊢
    intro p hp v hv hocc
    by_cases hex : ∃ h ∈ p.support, v + h ∈ vertSegment i α β
    · rcases hex with ⟨h, hh, hvh⟩
      exact not_occursInAt_ssfReplaceList_of_mem hSSF z (vertSegmentList i α β) hp
        (mem_vertSegmentList_iff.mpr hvh) ⟨h, hh, rfl⟩ hocc
    · push Not at hex
      have hbd_sub : ∀ h ∈ p.support,
          v + h ∈ (latticeBoundary (vertSegment i α β) : Set (ℤ × ℤ)) := by
        intro h hh
        rcases hv h hh with hmem_bd | hmem_seg
        · exact hmem_bd
        · exact False.elim (hex h hh hmem_seg)
      exact hbd p hp v hbd_sub
        (occursInAt_ssfReplaceList_imp hSSF z (vertSegmentList i α β) hp hocc)

/-- Chosen representative list enumerating a finite set $S \subset \mathbb{Z}^2$. -/
private def finsetRepList (S : Finset (ℤ × ℤ)) : List (ℤ × ℤ) :=
  Classical.choose (Quot.exists_rep S.val)

private theorem mem_finsetRepList_iff {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ} :
    u ∈ finsetRepList S ↔ u ∈ S := by
  rw [← Multiset.mem_coe, Finset.mem_def]
  have hrep : ((finsetRepList S : List (ℤ × ℤ)) : Multiset (ℤ × ℤ)) = S.val :=
    Classical.choose_spec (Quot.exists_rep S.val)
  rw [hrep]

/-- Deterministic SSF replacement across an arbitrary finite set of sites
$S \subset \mathbb{Z}^2$. -/
def ssfReplaceFinset (hSSF : IsSingleSiteFillableFor F) (S : Finset (ℤ × ℤ))
    (z : ℤ × ℤ → A) : ℤ × ℤ → A :=
  ssfReplaceList hSSF z (finsetRepList S)

theorem ssfReplaceFinset_apply_of_notMem (hSSF : IsSingleSiteFillableFor F)
    (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ → A) {u : ℤ × ℤ} (hu : u ∉ S) :
    ssfReplaceFinset hSSF S z u = z u := by
  apply ssfReplaceList_apply_of_notMem hSSF z (finsetRepList S)
  rwa [mem_finsetRepList_iff]

theorem occursInAt_ssfReplaceFinset_imp (hSSF : IsSingleSiteFillableFor F)
    (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ → A) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F) {v : ℤ × ℤ}
    (hocc : p.occursInAt (ssfReplaceFinset hSSF S z) v) :
    p.occursInAt z v :=
  occursInAt_ssfReplaceList_imp hSSF z (finsetRepList S) hp hocc

theorem not_occursInAt_ssfReplaceFinset_of_mem (hSSF : IsSingleSiteFillableFor F)
    (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ → A) {p : Pattern A (ℤ × ℤ)} (hp : p ∈ F)
    {u v : ℤ × ℤ} (hu : u ∈ S) (hex : ∃ h ∈ p.support, v + h = u) :
    ¬ p.occursInAt (ssfReplaceFinset hSSF S z) v :=
  not_occursInAt_ssfReplaceList_of_mem hSSF z (finsetRepList S) hp
    (mem_finsetRepList_iff.mpr hu) hex

theorem penaltyFn_shift_ssfReplaceFinset_eq_zero_of_mem (hSSF : IsSingleSiteFillableFor F)
    (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ → A) {u : ℤ × ℤ} (hu : u ∈ S) :
    penaltyFn F (shift u (ssfReplaceFinset hSSF S z)) = 0 := by
  rw [penaltyFn_eq_zero_iff, hasBadWordAtOrigin_shift_iff]
  rintro ⟨p, hp, hocc⟩
  have horig : origin ∈ p.support := by
    rcases (isNearestNeighborForbiddenSet_iff.mp hSSF.isNearestNeighborForbiddenSet) p hp with
      hsupp | hsupp
    · rw [hsupp]; simp
    · rw [hsupp]; simp
  exact not_occursInAt_ssfReplaceFinset_of_mem hSSF S z hp hu
    ⟨origin, horig, by simp⟩ hocc

theorem penaltyFn_shift_le_penaltyFn_shift_ssfReplaceFinset (hSSF : IsSingleSiteFillableFor F)
    (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ → A) (u : ℤ × ℤ) :
    penaltyFn F (shift u z) ≤ penaltyFn F (shift u (ssfReplaceFinset hSSF S z)) := by
  rcases penaltyFn_eq_zero_or_neg_one F (shift u (ssfReplaceFinset hSSF S z)) with h0 | h1
  · rw [h0]
    exact penaltyFn_nonpos F (shift u z)
  · have hbad : HasBadWordAtOrigin F (shift u z) := by
      rw [penaltyFn_eq_neg_one_iff, hasBadWordAtOrigin_shift_iff] at h1
      rcases h1 with ⟨p, hp, hocc⟩
      rw [hasBadWordAtOrigin_shift_iff]
      exact ⟨p, hp, occursInAt_ssfReplaceFinset_imp hSSF S z hp hocc⟩
    rw [h1, penaltyFn_eq_neg_one_iff.mpr hbad]

theorem penaltyFn_shift_ssfReplaceFinset_eq_zero_of_eq_zero (hSSF : IsSingleSiteFillableFor F)
    (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ → A) {u : ℤ × ℤ} (hu : penaltyFn F (shift u z) = 0) :
    penaltyFn F (shift u (ssfReplaceFinset hSSF S z)) = 0 := by
  have hle := penaltyFn_shift_le_penaltyFn_shift_ssfReplaceFinset hSSF S z u
  have hnonpos := penaltyFn_nonpos F (shift u (ssfReplaceFinset hSSF S z))
  linarith

end SSFReplacement

/-- Counterexample to the literal statement of Lemma 3.2 (`\label{lem:replace}`, horizontal form,
`2507_DS_stability.tex:455-461`, `arXiv:2503.06958v3`) without local admissibility of $z$ on
$\partial([\alpha, \beta] \times \{i\})$: on `hardSquareForbidden` (which satisfies
`IsSingleSiteFillableFor hardSquareForbidden`), with $i = 0$, $[\alpha, \beta] = [0, 1]$, and
$z \equiv \mathrm{true}$, both $(0, 1)$ and $(1, 1)$ lie in $\partial([0, 1] \times \{0\})$ and
form a forbidden horizontal pair, so no configuration $w$ agreeing with $z$ on
$\partial([0, 1] \times \{0\})$ (in particular no concatenation
$z|_{\partial([0, 1] \times \{0\})} w$) can be locally admissible on
$\partial([0, 1] \times \{0\}) \cup ([0, 1] \times \{0\})$. -/
theorem not_literal_lemma_3_2_horiz :
    ∃ (i α β : ℤ) (z : ℤ × ℤ → Bool), α ≤ β ∧
      ∀ w : ℤ × ℤ → Bool,
        (∀ u ∈ latticeBoundary (horizSegment α β i), w u = z u) →
        ¬ IsLocallyAdmissible (hardSquareForbidden : Set (Pattern Bool (ℤ × ℤ)))
            ((latticeBoundary (horizSegment α β i) : Set (ℤ × ℤ)) ∪
              (horizSegment α β i : Set (ℤ × ℤ))) w := by
  refine ⟨0, 0, 1, fun _ => true, by omega, fun w hw hadm => ?_⟩
  have h01 : ((0, 1) : ℤ × ℤ) ∈ latticeBoundary (horizSegment 0 1 0) := by
    rw [mem_latticeBoundary_iff]
    refine ⟨by simp, (0, 0), by simp, ?_⟩
    rw [isAdjacent_iff, l1Norm_apply]
    decide
  have h11 : ((1, 1) : ℤ × ℤ) ∈ latticeBoundary (horizSegment 0 1 0) := by
    rw [mem_latticeBoundary_iff]
    refine ⟨by simp, (1, 0), by simp, ?_⟩
    rw [isAdjacent_iff, l1Norm_apply]
    decide
  rw [isLocallyAdmissible_iff] at hadm
  apply hadm (mkHorizPattern true true) (by simp) ((0, 1) : ℤ × ℤ)
  · intro h hh
    rw [mkHorizPattern_support, mem_horizEdge_iff] at hh
    rcases hh with rfl | rfl
    · exact Or.inl (by simp [origin_eq_zero])
    · have hadd : ((0, 1) : ℤ × ℤ) + e₁ = (1, 1) := by decide
      rw [hadd]
      exact Or.inl h11
  · rw [mkHorizPattern_occursInAt_iff]
    have hadd : ((0, 1) : ℤ × ℤ) + e₁ = (1, 1) := by decide
    rw [hadd]
    exact ⟨hw (0, 1) h01, hw (1, 1) h11⟩

/-- Counterexample to the literal statement of Lemma 3.2 (`\label{lem:replace}`, vertical form,
`2507_DS_stability.tex:455-461`, `arXiv:2503.06958v3`) without local admissibility of $z$ on
$\partial(\{i\} \times [\alpha, \beta])$: on `hardSquareForbidden` with $i = 0$,
$[\alpha, \beta] = [0, 1]$, and $z \equiv \mathrm{true}$, both $(1, 0)$ and $(1, 1)$ lie in
$\partial(\{0\} \times [0, 1])$ and form a forbidden vertical pair, so no configuration $w$
agreeing with $z$ on $\partial(\{0\} \times [0, 1])$ can be locally admissible on
$\partial(\{0\} \times [0, 1]) \cup (\{0\} \times [0, 1])$. -/
theorem not_literal_lemma_3_2_vert :
    ∃ (i α β : ℤ) (z : ℤ × ℤ → Bool), α ≤ β ∧
      ∀ w : ℤ × ℤ → Bool,
        (∀ u ∈ latticeBoundary (vertSegment i α β), w u = z u) →
        ¬ IsLocallyAdmissible (hardSquareForbidden : Set (Pattern Bool (ℤ × ℤ)))
            ((latticeBoundary (vertSegment i α β) : Set (ℤ × ℤ)) ∪
              (vertSegment i α β : Set (ℤ × ℤ))) w := by
  refine ⟨0, 0, 1, fun _ => true, by omega, fun w hw hadm => ?_⟩
  have h10 : ((1, 0) : ℤ × ℤ) ∈ latticeBoundary (vertSegment 0 0 1) := by
    rw [mem_latticeBoundary_iff]
    refine ⟨by simp, (0, 0), by simp, ?_⟩
    rw [isAdjacent_iff, l1Norm_apply]
    decide
  have h11 : ((1, 1) : ℤ × ℤ) ∈ latticeBoundary (vertSegment 0 0 1) := by
    rw [mem_latticeBoundary_iff]
    refine ⟨by simp, (0, 1), by simp, ?_⟩
    rw [isAdjacent_iff, l1Norm_apply]
    decide
  rw [isLocallyAdmissible_iff] at hadm
  apply hadm (mkVertPattern true true) (by simp) ((1, 0) : ℤ × ℤ)
  · intro h hh
    rw [mkVertPattern_support, mem_vertEdge_iff] at hh
    rcases hh with rfl | rfl
    · exact Or.inl (by simp [origin_eq_zero])
    · have hadd : ((1, 0) : ℤ × ℤ) + e₂ = (1, 1) := by decide
      rw [hadd]
      exact Or.inl h11
  · rw [mkVertPattern_occursInAt_iff]
    have hadd : ((1, 0) : ℤ × ℤ) + e₂ = (1, 1) := by decide
    rw [hadd]
    exact ⟨hw (1, 0) h10, hw (1, 1) h11⟩

end Papers.arxiv_2503_06958
