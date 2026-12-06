module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.KochenSpeckerRays
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Exact-One Private-Ray Dichotomy on $\mathbf{K}_n^d$ ($d, n \ge 3$)

This module establishes the general-$n$ ray dichotomy (`exact_one_priv_ray_of_kn_pow_coloring`)
needed for the general $n \ge 3$ quantum vs. classical chromatic gap of Section 4.3
(`arXiv:2503.23206v1`, p. 22, citing Ciardo, LICS 2024):

Given any proper $(2n - 2)$-coloring $c : (\mathrm{Fin}\,d \to \mathrm{Fin}\,n) \to
\mathrm{Fin}(2n - 2)$ of $\mathbf{K}_n^d$ ($d, n \ge 3$) normalized so constant tuples satisfy
$c(\mathrm{const}\,a) = a$, each coordinate ray $r \in \mathrm{Fin}\,d$ induces a binary-outcome
table $g_r : \{(a, b) \in \mathrm{Fin}\,n^2 \mid a \neq b\} \to \mathrm{Fin}(2n - 2)$. A ray
table satisfies `HasPrivateColumnExtra n g` when every column-dictated element
$c \in C(g) := \{c \mid \exists a \neq c,\; g(a, c) = c\}$ possesses an extra color $e \ge n$
appearing in row $c$ of $g$ and nowhere outside row $c$.

We prove for all $n \ge 3$ and $d \ge 3$:
1. **No two `HasPrivateColumnExtra` rays**: `not_two_priv_rays_of_kn_cube` (`g₀, g₁` cannot both
   satisfy `HasPrivateColumnExtra`).
2. **At least one `HasPrivateColumnExtra` ray**: `not_zero_priv_rays_of_kn_cube` (`g₀, g₁, g₂`
   cannot all fail `HasPrivateColumnExtra`).
3. **Transpose incompatibility**: `hasPrivateColumnExtra_not_transpose` (`HasPrivateColumnExtra`
   cannot hold simultaneously for `g` and its transpose `fun p => g p.swap`).
4. **Arbitrary-dimension exact-one theorem**: `exact_one_priv_ray_of_kn_pow_coloring` (for every
   $d \ge 3$ and $n \ge 3$, exactly one coordinate ray $r \in \mathrm{Fin}\,d$ satisfies
   `HasPrivateColumnExtra`).

## Main declarations

- `Papers.arxiv_2503_23206.knRayTupleGen`
- `Papers.arxiv_2503_23206.knRayTable`
- `Papers.arxiv_2503_23206.HasPrivateColumnExtra`
- `Papers.arxiv_2503_23206.exact_one_priv_ray_of_kn_cube_coloring`
- `Papers.arxiv_2503_23206.exact_one_priv_ray_of_kn_pow_coloring`
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Generalized Ray Tuples and `HasPrivateColumnExtra` -/

/-- Binary-outcome ray tuple in `Fin d → Fin n` putting `a` on coordinate `r` and `b` on every
other coordinate. -/
@[expose]
def knRayTupleGen {d n : ℕ} (r : Fin d) (a b : Fin n) : Fin d → Fin n :=
  fun k => if k = r then a else b

@[simp]
lemma knRayTupleGen_apply {d n : ℕ} (r : Fin d) (a b : Fin n) (k : Fin d) :
    knRayTupleGen r a b k = if k = r then a else b :=
  rfl

/-- Ray table associated with coordinate `r` of a coloring `c : (Fin d → Fin n) → Fin K`. -/
@[expose]
def knRayTable {d n K : ℕ} (c : (Fin d → Fin n) → Fin K) (r : Fin d) (a b : Fin n) : Fin K :=
  c (knRayTupleGen r a b)

@[simp]
lemma knRayTable_apply {d n K : ℕ} (c : (Fin d → Fin n) → Fin K) (r : Fin d) (a b : Fin n) :
    knRayTable c r a b = c (knRayTupleGen r a b) :=
  rfl

/-- Predicate `HasPrivateColumnExtra n g`: every column-dictated element
`c ∈ C(g) := {c | ∃ a ≠ c, (g a c).1 = c.1}` has an extra color `e : Fin (2 * n - 2)`
(`n ≤ e.1`) appearing in row `c` of `g` (`∃ b ≠ c, g c b = e`) and nowhere outside row `c`
(`∀ a ≠ c, ∀ b ≠ a, g a b ≠ e`). -/
def HasPrivateColumnExtra (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) : Prop :=
  ∀ c : Fin n, (∃ a : Fin n, a ≠ c ∧ (g a c).1 = c.1) →
    ∃ e : Fin (2 * n - 2), n ≤ e.1 ∧
      (∃ b : Fin n, b ≠ c ∧ g c b = e) ∧
      (∀ a : Fin n, a ≠ c → ∀ b : Fin n, b ≠ a → g a b ≠ e)

lemma hasPrivateColumnExtra_def (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) :
    HasPrivateColumnExtra n g ↔
      ∀ c : Fin n, (∃ a : Fin n, a ≠ c ∧ (g a c).1 = c.1) →
        ∃ e : Fin (2 * n - 2), n ≤ e.1 ∧
          (∃ b : Fin n, b ≠ c ∧ g c b = e) ∧
          (∀ a : Fin n, a ≠ c → ∀ b : Fin n, b ≠ a → g a b ≠ e) :=
  Iff.rfl

/-- Validity conditions on a single-ray binary-outcome table `g` extracted from a normalized
proper `(2 * n - 2)`-coloring of `K_n^d`. -/
@[expose]
def ValidRayPair {n : ℕ} (hn : 3 ≤ n) (g : Fin n → Fin n → Fin (2 * n - 2)) : Prop :=
  (∀ a b : Fin n, a ≠ b → ∀ x : Fin n, x ≠ a → x ≠ b →
    g a b ≠ Fin.castLE (by omega) x) ∧
  (∀ a₁ b₁ a₂ b₂ : Fin n, a₁ ≠ b₁ → a₂ ≠ b₂ → a₁ ≠ a₂ → b₁ ≠ b₂ → g a₁ b₁ ≠ g a₂ b₂)

/-- Coordinate ray tables of a normalized proper `(2 * n - 2)`-coloring of `K_n^3` satisfy
`ValidRayPair`. -/
lemma validRayPair_of_kn_cube {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (r : Fin 3) :
    ValidRayPair hn (knRayTable c r) := by
  refine ⟨fun a b _ x hxa hxb => ?_, fun a₁ b₁ a₂ b₂ _ _ ha hb => ?_⟩
  · rw [← hc_const x]
    refine hc_adj _ _ fun k => ?_
    dsimp [knRayTupleGen]
    split_ifs
    · exact hxa.symm
    · exact hxb.symm
  · refine hc_adj _ _ fun k => ?_
    dsimp [knRayTupleGen]
    split_ifs
    · exact ha
    · exact hb

/-- Partition-collapsed binary-outcome ray tables of a normalized proper `(2 * n - 2)`-coloring of
`K_n^d` satisfy `ValidRayPair`. -/
lemma validRayPair_of_partition {d n : ℕ} (hn : 3 ≤ n)
    (c : (Fin d → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin d → Fin n, (∀ k : Fin d, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (P : Fin d → Bool) :
    ValidRayPair hn (fun a b => c (fun k => if P k then a else b)) := by
  refine ⟨fun a b _ x hxa hxb => ?_, fun a₁ b₁ a₂ b₂ _ _ ha hb => ?_⟩
  · rw [← hc_const x]
    refine hc_adj _ _ fun k => ?_
    by_cases hk : P k <;> simp [hk, hxa.symm, hxb.symm]
  · refine hc_adj _ _ fun k => ?_
    by_cases hk : P k <;> simp [hk, ha, hb]

/-- Cross-ray distinctness between distinct coordinate rays `r₁ ≠ r₂` of `K_n^3`. -/
lemma validRayPair_cross_of_kn_cube {n : ℕ}
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) {a₁ b₁ a₂ b₂ : Fin n}
    (ha : a₁ ≠ b₂) (hb : b₁ ≠ a₂) (hbb : b₁ ≠ b₂) :
    knRayTable c r₁ a₁ b₁ ≠ knRayTable c r₂ a₂ b₂ := by
  refine hc_adj _ _ fun k => ?_
  dsimp [knRayTupleGen]
  by_cases h1 : k = r₁
  · subst h1
    simp only [hne, ↓reduceIte]
    exact ha
  · by_cases h2 : k = r₂
    · subst h2
      simp only [h1, ↓reduceIte]
      exact hb
    · simp only [h1, h2, ↓reduceIte]
      exact hbb

/-! ## Section 2: Single-Ray Structure (`C`, `R`, `N`, Row-Lock vs. Column-Lock) -/

/-- Column-dictated indices `C(g) := {c | ∃ a ≠ c, (g a c).1 = c.1}`. -/
@[expose]
def CSet (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun c => ∃ a : Fin n, a ≠ c ∧ (g a c).1 = c.1

/-- Row-dictated indices `R(g) := {r | ∃ b ≠ r, (g r b).1 = r.1}`. -/
@[expose]
def RSet (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun r => ∃ b : Fin n, b ≠ r ∧ (g r b).1 = r.1

/-- Non-row-dictated indices `P(g) := univ \ R(g)`. -/
@[expose]
def PSet (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) : Finset (Fin n) :=
  Finset.univ \ RSet n g

/-- Indices neither row- nor column-dictated `N(g) := P(g) \ C(g)`. -/
@[expose]
def NSet (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) : Finset (Fin n) :=
  PSet n g \ CSet n g

/-- The `n - 2` extra colors `{e : Fin (2 * n - 2) | n ≤ e.1}`. -/
@[expose]
def extraColors (n : ℕ) : Finset (Fin (2 * n - 2)) :=
  Finset.univ.filter fun e => n ≤ e.1

lemma card_extraColors {n : ℕ} (hn : 3 ≤ n) : (extraColors n).card = n - 2 := by
  let emb : Fin n → Fin (2 * n - 2) := Fin.castLE (by omega)
  have hemb_inj : Function.Injective emb := Fin.castLE_injective (by omega)
  have h1 : extraColors n = Finset.univ \ (Finset.univ.image emb) := by
    ext e
    rw [Finset.mem_sdiff, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, extraColors, Finset.mem_filter]
    constructor
    · intro he
      rintro ⟨x, hx⟩
      have hxval : x.1 = e.1 := congrArg Fin.val hx
      omega
    · intro hnot
      by_contra hlt
      have hlt' : e.1 < n := by omega
      exact hnot ⟨⟨e.1, hlt'⟩, Fin.ext rfl⟩
  rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_image_of_injective _ hemb_inj,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

@[simp]
lemma mem_CSet_iff {n : ℕ} {g : Fin n → Fin n → Fin (2 * n - 2)} (c : Fin n) :
    c ∈ CSet n g ↔ ∃ a : Fin n, a ≠ c ∧ (g a c).1 = c.1 := by
  classical
  simp [CSet]

@[simp]
lemma mem_RSet_iff {n : ℕ} {g : Fin n → Fin n → Fin (2 * n - 2)} (r : Fin n) :
    r ∈ RSet n g ↔ ∃ b : Fin n, b ≠ r ∧ (g r b).1 = r.1 := by
  classical
  simp [RSet]

@[simp]
lemma mem_extraColors_iff {n : ℕ} (e : Fin (2 * n - 2)) :
    e ∈ extraColors n ↔ n ≤ e.1 := by
  simp [extraColors]

lemma PSet_def (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) :
    PSet n g = Finset.univ \ RSet n g :=
  rfl

@[simp]
lemma mem_PSet_iff {n : ℕ} {g : Fin n → Fin n → Fin (2 * n - 2)} (a : Fin n) :
    a ∈ PSet n g ↔ a ∉ RSet n g := by
  simp [PSet]

lemma NSet_def (n : ℕ) (g : Fin n → Fin n → Fin (2 * n - 2)) :
    NSet n g = PSet n g \ CSet n g :=
  rfl

@[simp]
lemma mem_NSet_iff {n : ℕ} {g : Fin n → Fin n → Fin (2 * n - 2)} (a : Fin n) :
    a ∈ NSet n g ↔ a ∈ PSet n g ∧ a ∉ CSet n g := by
  simp [NSet]

lemma validRayPair_RSet_disjoint_CSet {n : ℕ} {hn : 3 ≤ n}
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g) :
    Disjoint (RSet n g) (CSet n g) := by
  rw [Finset.disjoint_left]
  intro x hxR hxC
  rw [mem_RSet_iff] at hxR
  rw [mem_CSet_iff] at hxC
  rcases hxR with ⟨b, hbx, hxb_eq⟩
  rcases hxC with ⟨a, hax, hax_eq⟩
  exact hg.2 x b a x hbx.symm hax hax.symm hbx (Fin.ext (hxb_eq.trans hax_eq.symm))

lemma validRayPair_value_dichotomy {n : ℕ} {hn : 3 ≤ n}
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g)
    {a b : Fin n} (hab : a ≠ b) :
    (g a b).1 = a.1 ∨ (g a b).1 = b.1 ∨ g a b ∈ extraColors n := by
  by_cases ha : (g a b).1 = a.1
  · exact Or.inl ha
  · by_cases hb : (g a b).1 = b.1
    · exact Or.inr (Or.inl hb)
    · right; right
      rw [mem_extraColors_iff]
      by_contra hlt
      have hlt' : (g a b).1 < n := by omega
      let x : Fin n := ⟨(g a b).1, hlt'⟩
      have hx_eq : g a b = Fin.castLE (by omega) x := Fin.ext rfl
      have hxa : x ≠ a := fun h => ha (congrArg Fin.val h)
      have hxb : x ≠ b := fun h => hb (congrArg Fin.val h)
      exact hg.1 a b hab x hxa hxb hx_eq

lemma validRayPair_extra_row_or_col {n : ℕ} {hn : 3 ≤ n}
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g)
    {e : Fin (2 * n - 2)} {a₁ b₁ a₂ b₂ : Fin n} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (he1 : g a₁ b₁ = e) (he2 : g a₂ b₂ = e) :
    a₁ = a₂ ∨ b₁ = b₂ := by
  by_contra hnot
  push Not at hnot
  exact hg.2 a₁ b₁ a₂ b₂ h1 h2 hnot.1 hnot.2 (he1.trans he2.symm)

lemma validRayPair_row_locked_or_col_locked {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g) (e : Fin (2 * n - 2)) :
    (∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = r) ∨
    (∃ col : Fin n, (∀ a b : Fin n, a ≠ b → g a b = e → b = col) ∧
      ∃ a₁ a₂ : Fin n, a₁ ≠ col ∧ a₂ ≠ col ∧ a₁ ≠ a₂ ∧ g a₁ col = e ∧ g a₂ col = e) := by
  have hn_pos : 0 < n := by omega
  by_cases hrow : ∃ r : Fin n, ∀ a b : Fin n, a ≠ b → g a b = e → a = r
  · exact Or.inl hrow
  · right
    push Not at hrow
    have hex1 : ∃ a₁ b₁ : Fin n, a₁ ≠ b₁ ∧ g a₁ b₁ = e := by
      by_contra hno
      push Not at hno
      let z0 : Fin n := ⟨0, hn_pos⟩
      obtain ⟨a, b, hab, he, -⟩ := hrow z0
      exact hno a b hab he
    rcases hex1 with ⟨a₁, b₁, hab1, he1⟩
    obtain ⟨a₂, b₂, hab2, he2, ha21⟩ := hrow a₁
    have hb21 : b₁ = b₂ :=
      (validRayPair_extra_row_or_col hg hab1 hab2 he1 he2).resolve_left (Ne.symm ha21)
    subst hb21
    refine ⟨b₁, fun a b hab he => ?_, a₁, a₂, hab1, hab2, Ne.symm ha21, he1, he2⟩
    by_contra hne
    rcases validRayPair_extra_row_or_col hg hab1 hab he1 he with ha1 | hb1
    · rcases validRayPair_extra_row_or_col hg hab2 hab he2 he with ha2 | hb2
      · exact ha21 (ha1.symm ▸ ha2)
      · exact hne hb2.symm
    · exact hne hb1.symm

/-- For a valid single ray `g` satisfying `HasPrivateColumnExtra`, EVERY element of `PSet n g`
possesses a private extra color `e ∈ extraColors n` appearing ONLY in its row (appearing at least
`2` times if the element belongs to `NSet n g`). -/
lemma hasPrivateColumnExtra_PSet_private_extra {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g)
    (hpriv : HasPrivateColumnExtra n g) :
    ∀ a ∈ PSet n g,
      ∃ e ∈ extraColors n,
        (∃ b : Fin n, b ≠ a ∧ g a b = e) ∧
        (∀ x x' : Fin n, x ≠ a → x' ≠ x → g x x' ≠ e) ∧
        (a ∈ NSet n g → 2 ≤ (Finset.univ.filter fun b => b ≠ a ∧ g a b = e).card) := by
  classical
  have hC_priv : ∀ c : Fin n, c ∈ CSet n g → ∃ e ∈ extraColors n,
      (∃ b : Fin n, b ≠ c ∧ g c b = e) ∧ (∀ a ≠ c, ∀ b ≠ a, g a b ≠ e) := by
    intro c hc
    obtain ⟨e, he_n, hb, hout⟩ := hpriv c ((mem_CSet_iff c).mp hc)
    exact ⟨e, (mem_extraColors_iff e).mpr he_n, hb, hout⟩
  choose φC hφC_mem hφC_in hφC_out using hC_priv
  let EC : Finset (Fin (2 * n - 2)) :=
    (CSet n g).attach.image fun p => φC p.1 p.2
  have hEC_sub : EC ⊆ extraColors n := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨c, hc⟩, _, rfl⟩
    exact hφC_mem c hc
  have hEC_inj : Function.Injective (fun p : {c : Fin n // c ∈ CSet n g} => φC p.1 p.2) := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
    by_contra hne
    have hne' : c₁ ≠ c₂ := fun h => hne (Subtype.ext h)
    obtain ⟨b, hbc, hgb⟩ := hφC_in c₁ hc₁
    exact hφC_out c₂ hc₂ c₁ hne' b hbc (hgb.trans hEq)
  have hEC_card : EC.card = (CSet n g).card := by
    rw [Finset.card_image_of_injective _ hEC_inj, Finset.card_attach]
  have hC_le_extra : (CSet n g).card ≤ n - 2 := by
    rw [← hEC_card]
    exact (Finset.card_le_card hEC_sub).trans (card_extraColors hn).le
  have hSrem_card : (extraColors n \ EC).card = (n - 2) - (CSet n g).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEC_sub, card_extraColors hn, hEC_card]
  intro a haP
  by_cases haC : a ∈ CSet n g
  · refine ⟨φC a haC, hφC_mem a haC, hφC_in a haC, ?_, fun haN => ?_⟩
    · intro x x' hxa hx'x
      exact hφC_out a haC x hxa x' hx'x
    · exact absurd haC (Finset.mem_sdiff.mp haN).2
  · have ha_not_R : a ∉ RSet n g := (Finset.mem_sdiff.mp haP).2
    let cols_extra : Finset (Fin n) :=
      Finset.univ.filter fun b => b ≠ a ∧ g a b ∈ extraColors n \ EC
    have hcols_sub : Finset.univ.erase a ⊆ CSet n g ∪ cols_extra := by
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      rw [Finset.mem_union]
      by_cases hbC : b ∈ CSet n g
      · exact Or.inl hbC
      · right
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ b, hba, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · rcases validRayPair_value_dichotomy hg hba.symm with ha_eq | hb_eq | hex
          · exact absurd ((mem_RSet_iff a).mpr ⟨b, hba, ha_eq⟩) ha_not_R
          · exact absurd ((mem_CSet_iff b).mpr ⟨a, hba.symm, hb_eq⟩) hbC
          · exact hex
        · intro heEC
          rcases Finset.mem_image.mp heEC with ⟨⟨c, hc⟩, _, hcEq⟩
          have hac : a ≠ c := fun h => haC (h ▸ hc)
          exact hφC_out c hc a hac b hba hcEq.symm
    have hcols_ge : n - 1 - (CSet n g).card ≤ cols_extra.card := by
      have h1 := Finset.card_le_card hcols_sub
      have h2 : (Finset.univ.erase a : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have h3 := Finset.card_union_le (CSet n g) cols_extra
      omega
    have hlt_card : (extraColors n \ EC).card * 1 < cols_extra.card := by
      rw [hSrem_card, mul_one]
      have h1 : n - 2 - (CSet n g).card < n - 1 - (CSet n g).card := by omega
      exact lt_of_lt_of_le h1 hcols_ge
    obtain ⟨e, he_mem, he_fib⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f := fun b => g a b) (s := cols_extra) (t := extraColors n \ EC)
        (fun b hb => (Finset.mem_filter.mp hb).2.2) hlt_card
    rw [Finset.one_lt_card] at he_fib
    rcases he_fib with ⟨b₁, hb₁, b₂, hb₂, hb12⟩
    rw [Finset.mem_filter] at hb₁ hb₂
    have hb₁a : b₁ ≠ a := (Finset.mem_filter.mp hb₁.1).2.1
    have hb₂a : b₂ ≠ a := (Finset.mem_filter.mp hb₂.1).2.1
    refine ⟨e, (Finset.mem_sdiff.mp he_mem).1, ⟨b₁, hb₁a, hb₁.2⟩,
        fun x x' hxa hx'x hx_eq => ?_, fun _ => ?_⟩
    · have h1 := validRayPair_extra_row_or_col hg hb₁a.symm hx'x.symm hb₁.2 hx_eq
      have h2 := validRayPair_extra_row_or_col hg hb₂a.symm hx'x.symm hb₂.2 hx_eq
      rcases h1 with hax | hb1x
      · exact hxa hax.symm
      · rcases h2 with hax | hb2x
        · exact hxa hax.symm
        · exact hb12 (hb1x.trans hb2x.symm)
    · have hpair : ({b₁, b₂} : Finset (Fin n)) ⊆
          Finset.univ.filter fun b => b ≠ a ∧ g a b = e := by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁a, hb₁.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂a, hb₂.2⟩
      have hc := Finset.card_le_card hpair
      rw [Finset.card_pair hb12] at hc
      exact hc

/-- Single-ray cardinality bound under `HasPrivateColumnExtra`: `|PSet n g| ≤ n - 2` and
`2 ≤ |RSet n g|`. -/
lemma hasPrivateColumnExtra_card_PSet_le {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → Fin n → Fin (2 * n - 2)} (hg : ValidRayPair hn g)
    (hpriv : HasPrivateColumnExtra n g) :
    (PSet n g).card ≤ n - 2 ∧ 2 ≤ (RSet n g).card := by
  classical
  have hP : ∀ a : Fin n, a ∈ PSet n g →
      ∃ e ∈ extraColors n,
        (∃ b : Fin n, b ≠ a ∧ g a b = e) ∧
        (∀ x x' : Fin n, x ≠ a → x' ≠ x → g x x' ≠ e) ∧
        (a ∈ NSet n g → 2 ≤ (Finset.univ.filter fun b => b ≠ a ∧ g a b = e).card) :=
    hasPrivateColumnExtra_PSet_private_extra hn hg hpriv
  choose φ hφ_mem hφ_in hφ_out _ using hP
  let EP : Finset (Fin (2 * n - 2)) := (PSet n g).attach.image fun p => φ p.1 p.2
  have hEP_sub : EP ⊆ extraColors n := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, ha⟩, _, rfl⟩
    exact hφ_mem a ha
  have hEP_inj : Function.Injective (fun p : {a : Fin n // a ∈ PSet n g} => φ p.1 p.2) := by
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hEq
    by_contra hne
    have hne' : a₁ ≠ a₂ := fun h => hne (Subtype.ext h)
    obtain ⟨b, hba, hgb⟩ := hφ_in a₁ ha₁
    exact hφ_out a₂ ha₂ a₁ b hne' hba (hgb.trans hEq)
  have hP_le : (PSet n g).card ≤ n - 2 := by
    calc (PSet n g).card = (PSet n g).attach.card := Finset.card_attach.symm
      _ = EP.card := (Finset.card_image_of_injective _ hEP_inj).symm
      _ ≤ (extraColors n).card := Finset.card_le_card hEP_sub
      _ = n - 2 := card_extraColors hn
  have hR_ge : 2 ≤ (RSet n g).card := by
    have hsum : (PSet n g).card + (RSet n g).card = n := by
      dsimp [PSet]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hle : (RSet n g).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (RSet n g)
      omega
    omega
  exact ⟨hP_le, hR_ge⟩

/-! ## Section 3: At Least One `HasPrivateColumnExtra` Ray (`¬Priv₀ ∧ ¬Priv₁ ∧ ¬Priv₂ → False`) -/

private lemma triple_vertex_kills_outside_and_C {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (u : Fin 3 → Fin n) (hdist : u 0 ≠ u 1 ∧ u 0 ≠ u 2 ∧ u 1 ≠ u 2) :
    (∀ a : Fin n, a ≠ u 0 → a ≠ u 1 → a ≠ u 2 → c u ≠ Fin.castLE (by omega) a) ∧
    (∀ r : Fin 3, u r ∈ CSet n (knRayTable c r) →
      c u ≠ Fin.castLE (by omega) (u r)) := by
  refine ⟨fun a ha0 ha1 ha2 => ?_, fun r hr => ?_⟩
  · rw [← hc_const a]
    refine hc_adj u (fun _ => a) fun k => ?_
    fin_cases k
    · exact ha0.symm
    · exact ha1.symm
    · exact ha2.symm
  · rcases (mem_CSet_iff (u r)).mp hr with ⟨a, har, hEq⟩
    have hu_ne : c u ≠ knRayTable c r a (u r) := by
      refine hc_adj u (knRayTupleGen r a (u r)) fun k => ?_
      dsimp [knRayTupleGen]
      by_cases hk : k = r
      · subst hk; simp [har.symm]
      · simp only [hk, ↓reduceIte]
        fin_cases r <;> fin_cases k
        · exact absurd rfl hk
        · exact hdist.1.symm
        · exact hdist.2.1.symm
        · exact hdist.1
        · exact absurd rfl hk
        · exact hdist.2.2.symm
        · exact hdist.2.1
        · exact hdist.2.2
        · exact absurd rfl hk
    intro heq
    exact hu_ne (heq.trans (Fin.ext hEq.symm))

private lemma not_priv_bad_row_data {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a)
    (r : Fin 3) (hnot : ¬ HasPrivateColumnExtra n (knRayTable c r)) :
    ∃ c₀ ∈ CSet n (knRayTable c r),
      let g := knRayTable c r
      let B : Finset (Fin n) := Finset.univ.filter fun b => b ≠ c₀ ∧ g c₀ b ∈ extraColors n
      let E : Finset (Fin (2 * n - 2)) := B.image fun b => g c₀ b
      (∀ b : Fin n, b ∉ CSet n g → b ∈ B) ∧
      E ⊆ extraColors n ∧
      E.card = B.card ∧
      (∀ b ∈ B, ∃ a ≠ c₀, a ≠ b ∧ g a b = g c₀ b) := by
  classical
  have hg := validRayPair_of_kn_cube hn c hc_adj hc_const r
  unfold HasPrivateColumnExtra at hnot
  push Not at hnot
  obtain ⟨c₀, ⟨a₀, ha0c, ha0_eq⟩, hbad⟩ := hnot
  have hc₀_mem : c₀ ∈ CSet n (knRayTable c r) := (mem_CSet_iff c₀).mpr ⟨a₀, ha0c, ha0_eq⟩
  let g := knRayTable c r
  let B : Finset (Fin n) := Finset.univ.filter fun b => b ≠ c₀ ∧ g c₀ b ∈ extraColors n
  let E : Finset (Fin (2 * n - 2)) := B.image fun b => g c₀ b
  refine ⟨c₀, hc₀_mem, ?_, ?_, ?_, ?_⟩
  · intro b hbC
    have hbc : b ≠ c₀ := fun h => hbC (h ▸ hc₀_mem)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc, ?_⟩
    rcases validRayPair_value_dichotomy hg hbc.symm with hc0_eq | hb_eq | hex
    · exact absurd ((mem_RSet_iff c₀).mpr ⟨b, hbc, hc0_eq⟩)
        (Finset.disjoint_right.mp (validRayPair_RSet_disjoint_CSet hg) hc₀_mem)
    · exact absurd ((mem_CSet_iff b).mpr ⟨c₀, hbc.symm, hb_eq⟩) hbC
    · exact hex
  · intro e he
    rcases Finset.mem_image.mp he with ⟨b, hb, rfl⟩
    exact (Finset.mem_filter.mp hb).2.2
  · refine Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ hEq => ?_
    by_contra hne
    have h1 := (Finset.mem_filter.mp hb₁).2.1
    have h2 := (Finset.mem_filter.mp hb₂).2.1
    obtain ⟨x, hxc, y, hyx, hxy⟩ :=
      hbad (g c₀ b₁) ((mem_extraColors_iff _).mp (Finset.mem_filter.mp hb₁).2.2) ⟨b₁, h1, rfl⟩
    rcases validRayPair_extra_row_or_col hg h1.symm hyx.symm rfl hxy with rfl | hby1
    · exact hxc rfl
    · rcases validRayPair_extra_row_or_col hg h2.symm hyx.symm hEq.symm hxy with rfl | hby2
      · exact hxc rfl
      · exact hne (hby1.trans hby2.symm)
  · intro b hb
    have hbc := (Finset.mem_filter.mp hb).2.1
    have hex_n := (mem_extraColors_iff _).mp (Finset.mem_filter.mp hb).2.2
    obtain ⟨a, hac, b', hba', heq⟩ := hbad (g c₀ b) hex_n ⟨b, hbc, rfl⟩
    rcases validRayPair_extra_row_or_col hg hbc.symm hba'.symm rfl heq with rfl | hbb'
    · exact absurd rfl hac
    · subst hbb'
      exact ⟨a, hac, hba'.symm, heq⟩

/-- **At Least One Private Ray on $\mathbf{K}_n^3$ ($n \ge 3$)**: the three coordinate rays of a
proper normalized $(2n - 2)$-coloring of $\mathbf{K}_n^3$ cannot all fail
`HasPrivateColumnExtra`. -/
lemma not_zero_priv_rays_of_kn_cube {n : ℕ} (hn : 3 ≤ n)
    (c : (Fin 3 → Fin n) → Fin (2 * n - 2))
    (hc_adj : ∀ u v : Fin 3 → Fin n, (∀ k : Fin 3, u k ≠ v k) → c u ≠ c v)
    (hc_const : ∀ a : Fin n, c (fun _ => a) = Fin.castLE (by omega) a) :
    ¬ (¬ HasPrivateColumnExtra n (knRayTable c 0) ∧
       ¬ HasPrivateColumnExtra n (knRayTable c 1) ∧
       ¬ HasPrivateColumnExtra n (knRayTable c 2)) := by
  classical
  rintro ⟨hn0, hn1, hn2⟩
  have hn_pos : 0 < n := by omega
  have hdata : ∀ r : Fin 3, ∃ c₀ : Fin n,
      let g := knRayTable c r
      let B : Finset (Fin n) := Finset.univ.filter fun b => b ≠ c₀ ∧ g c₀ b ∈ extraColors n
      let E : Finset (Fin (2 * n - 2)) := B.image fun b => g c₀ b
      c₀ ∈ CSet n g ∧
      (∀ b : Fin n, b ∉ CSet n g → b ∈ B) ∧
      E ⊆ extraColors n ∧
      (∀ b ∈ B, ∃ a ≠ c₀, a ≠ b ∧ g a b = g c₀ b) := by
    intro r
    have hr : ¬ HasPrivateColumnExtra n (knRayTable c r) := by
      fin_cases r <;> assumption
    obtain ⟨c₀, hc₀, h1, h2, _, h4⟩ := not_priv_bad_row_data hn c hc_adj hc_const r hr
    exact ⟨c₀, hc₀, h1, h2, h4⟩
  choose c₀ hc₀ hB_cov hE_sub hB_two using hdata
  let B_of : Fin 3 → Finset (Fin n) := fun r =>
    Finset.univ.filter fun b => b ≠ c₀ r ∧ knRayTable c r (c₀ r) b ∈ extraColors n
  let E_of : Fin 3 → Finset (Fin (2 * n - 2)) := fun r =>
    (B_of r).image fun b => knRayTable c r (c₀ r) b
  let B : Finset (Fin n) := B_of 0 ∪ B_of 1 ∪ B_of 2
  let E : Finset (Fin (2 * n - 2)) := E_of 0 ∪ E_of 1 ∪ E_of 2
  have hE_sub_all : E ⊆ extraColors n :=
    Finset.union_subset (Finset.union_subset (hE_sub 0) (hE_sub 1)) (hE_sub 2)
  have hcol_consistent : ∀ {r₁ r₂ : Fin 3} {b₁ b₂ : Fin n},
      b₁ ∈ B_of r₁ → b₂ ∈ B_of r₂ →
      knRayTable c r₁ (c₀ r₁) b₁ = knRayTable c r₂ (c₀ r₂) b₂ → b₁ = b₂ := by
    intro r₁ r₂ b₁ b₂ hb₁ hb₂ hEq
    by_contra hne
    by_cases hrr : r₁ = r₂
    · subst hrr
      have h1 := (Finset.mem_filter.mp hb₁).2.1
      have h2 := (Finset.mem_filter.mp hb₂).2.1
      have hg := validRayPair_of_kn_cube hn c hc_adj hc_const r₁
      obtain ⟨a₁, ha₁c, ha₁b, hEq1⟩ := hB_two r₁ b₁ hb₁
      rcases validRayPair_extra_row_or_col hg h2.symm ha₁b rfl (hEq1.trans hEq) with hrow | hbb
      · exact ha₁c hrow.symm
      · exact hne hbb.symm
    · obtain ⟨a₁, ha₁c, ha₁b, hEq1⟩ := hB_two r₁ b₁ hb₁
      obtain ⟨a₂, ha₂c, ha₂b, hEq2⟩ := hB_two r₂ b₂ hb₂
      have hc1 : b₁ ≠ c₀ r₁ := (Finset.mem_filter.mp hb₁).2.1
      have hc2 : b₂ ≠ c₀ r₂ := (Finset.mem_filter.mp hb₂).2.1
      have hcross1 : knRayTable c r₁ (c₀ r₁) b₁ ≠ knRayTable c r₂ (c₀ r₂) b₂ := by
        by_cases hc0b2 : c₀ r₁ ≠ b₂
        · by_cases hb1c2 : b₁ ≠ c₀ r₂
          · exact validRayPair_cross_of_kn_cube c hc_adj hrr hc0b2 hb1c2 hne
          · have hb1eq : b₁ = c₀ r₂ := Classical.not_not.mp hb1c2
            have ha₂ne : b₁ ≠ a₂ := hb1eq ▸ ha₂c.symm
            rw [← hEq2]
            exact validRayPair_cross_of_kn_cube c hc_adj hrr hc0b2 ha₂ne hne
        · have hc0eq : c₀ r₁ = b₂ := Classical.not_not.mp hc0b2
          have ha₁ne : a₁ ≠ b₂ := hc0eq ▸ ha₁c
          rw [← hEq1]
          by_cases hb1c2 : b₁ ≠ c₀ r₂
          · exact validRayPair_cross_of_kn_cube c hc_adj hrr ha₁ne hb1c2 hne
          · have hb1eq : b₁ = c₀ r₂ := Classical.not_not.mp hb1c2
            have ha₂ne : b₁ ≠ a₂ := hb1eq ▸ ha₂c.symm
            rw [← hEq2]
            exact validRayPair_cross_of_kn_cube c hc_adj hrr ha₁ne ha₂ne hne
      exact hcross1 hEq
  have hE_le : E.card ≤ n - 2 :=
    (Finset.card_le_card hE_sub_all).trans (card_extraColors hn).le
  have hB_le_E_with_fn : ∃ f : {e : Fin (2 * n - 2) // e ∈ E} → Fin n,
      (∀ q, ∃ r : Fin 3, f q ∈ B_of r ∧ knRayTable c r (c₀ r) (f q) = q.1) ∧
      (∀ b ∈ B, ∃ q, f q = b) := by
    have hinv : ∀ b ∈ B, ∃ e ∈ E,
        ∃ r : Fin 3, b ∈ B_of r ∧ knRayTable c r (c₀ r) b = e := by
      intro b hb
      simp only [B, Finset.mem_union] at hb
      rcases hb with (hb0 | hb1) | hb2
      · refine ⟨knRayTable c 0 (c₀ 0) b, ?_, 0, hb0, rfl⟩
        simp only [E, E_of, Finset.mem_union, Finset.mem_image]
        left; left; exact ⟨b, hb0, rfl⟩
      · refine ⟨knRayTable c 1 (c₀ 1) b, ?_, 1, hb1, rfl⟩
        simp only [E, E_of, Finset.mem_union, Finset.mem_image]
        left; right; exact ⟨b, hb1, rfl⟩
      · refine ⟨knRayTable c 2 (c₀ 2) b, ?_, 2, hb2, rfl⟩
        simp only [E, E_of, Finset.mem_union, Finset.mem_image]
        right; exact ⟨b, hb2, rfl⟩
    have he_to_b : ∀ e ∈ E, ∃ b ∈ B,
        ∃ r : Fin 3, b ∈ B_of r ∧ knRayTable c r (c₀ r) b = e := by
      intro e he
      simp only [E, Finset.mem_union] at he
      rcases he with (he0 | he1) | he2
      · rcases Finset.mem_image.mp he0 with ⟨b, hb, rfl⟩
        exact ⟨b, by simp [B, hb], 0, hb, rfl⟩
      · rcases Finset.mem_image.mp he1 with ⟨b, hb, rfl⟩
        exact ⟨b, by simp [B, hb], 1, hb, rfl⟩
      · rcases Finset.mem_image.mp he2 with ⟨b, hb, rfl⟩
        exact ⟨b, by simp [B, hb], 2, hb, rfl⟩
    choose f hf_mem hf_wit using he_to_b
    refine ⟨fun q => f q.1 q.2, fun q => hf_wit q.1 q.2, fun b hb => ?_⟩
    obtain ⟨e, heE, r, hbr, heq⟩ := hinv b hb
    have hspec := hf_wit e heE
    obtain ⟨r', hb'r', heq'⟩ := hspec
    have hq_eq : f e heE = b := hcol_consistent hb'r' hbr (heq'.trans heq.symm)
    exact ⟨⟨e, heE⟩, hq_eq⟩
  obtain ⟨f_EB, hf_wit, hf_surj⟩ := hB_le_E_with_fn
  have hB_le_E : B.card ≤ E.card := by
    have hsub : B ⊆ E.attach.image f_EB := fun b hb => by
      rcases hf_surj b hb with ⟨q, rfl⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩
    calc B.card ≤ (E.attach.image f_EB).card := Finset.card_le_card hsub
      _ ≤ E.attach.card := Finset.card_image_le
      _ = E.card := Finset.card_attach
  let T : Finset (Fin n) := Finset.univ \ B
  have hT_card : T.card = n - B.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin]
  have hT_ge2 : 2 ≤ T.card := by omega
  have hT_sub_C : ∀ t ∈ T, ∀ r : Fin 3, t ∈ CSet n (knRayTable c r) := by
    intro t ht r
    by_contra ht_not
    exact (Finset.mem_sdiff.mp ht).2 (by
      have hbr := hB_cov r t ht_not
      simp only [B, Finset.mem_union]
      fin_cases r
      · left; left; exact hbr
      · left; right; exact hbr
      · right; exact hbr)
  have h_e_kills : ∀ (u : Fin 3 → Fin n) (e : Fin (2 * n - 2)), e ∈ E →
      (∀ (r : Fin 3) (b : Fin n), b ∈ B_of r → knRayTable c r (c₀ r) b = e →
        b ∉ ({u 0, u 1, u 2} : Finset (Fin n))) →
      c u ≠ e := by
    intro u e he hb_not hEq
    simp only [E, Finset.mem_union] at he
    have hr_ex : ∃ (r : Fin 3) (b : Fin n), b ∈ B_of r ∧ knRayTable c r (c₀ r) b = e := by
      rcases he with (h0 | h1) | h2
      · rcases Finset.mem_image.mp h0 with ⟨b, hb, rfl⟩; exact ⟨0, b, hb, rfl⟩
      · rcases Finset.mem_image.mp h1 with ⟨b, hb, rfl⟩; exact ⟨1, b, hb, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact ⟨2, b, hb, rfl⟩
    rcases hr_ex with ⟨r, b, hbr, he_eq⟩
    have hb_out := hb_not r b hbr he_eq
    have hbc : b ≠ c₀ r := (Finset.mem_filter.mp hbr).2.1
    obtain ⟨a, hac, hab, he_eq2⟩ := hB_two r b hbr
    have hne_u : c u ≠ knRayTable c r (c₀ r) b ∨ c u ≠ knRayTable c r a b := by
      by_cases hu_c0 : u r = c₀ r
      · right
        refine hc_adj u (knRayTupleGen r a b) fun k => ?_
        dsimp [knRayTupleGen]
        by_cases hk : k = r
        · subst hk; simpa [hu_c0] using hac.symm
        · simp only [hk, ↓reduceIte]
          intro hEqk
          apply hb_out
          rw [← hEqk]
          fin_cases k <;> simp
      · left
        refine hc_adj u (knRayTupleGen r (c₀ r) b) fun k => ?_
        dsimp [knRayTupleGen]
        by_cases hk : k = r
        · subst hk; simpa using hu_c0
        · simp only [hk, ↓reduceIte]
          intro hEqk
          apply hb_out
          rw [← hEqk]
          fin_cases k <;> simp
    rcases hne_u with h1 | h2
    · exact h1 (hEq.trans he_eq.symm)
    · exact h2 (hEq.trans (he_eq.symm.trans he_eq2.symm))
  by_cases hT3 : 3 ≤ T.card
  · let tEmb : Fin T.card ≃ T := (Finset.equivFin T).symm
    let k := T.card
    have hk3 : 3 ≤ k := hT3
    let w : Fin k → Fin 3 → Fin n := fun i r =>
      (tEmb ⟨(i.1 + r.1) % k, Nat.mod_lt _ (by omega)⟩).1
    have hw_in_T : ∀ i r, w i r ∈ T := fun i r => (tEmb _).2
    have hmod_inj : ∀ {x y : ℕ}, x < k → y < k → x % k = y % k → x = y := by
      intro x y hx hy hmod
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    have hmod_shift : ∀ {i j r : ℕ}, i < k → j < k → r < 3 →
        (i + r) % k = (j + r) % k → i = j := by
      intro i j r hi hj hr hmod
      have hz1 : ((i + r : ℕ) : ZMod k) = ((j + r : ℕ) : ZMod k) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      have hz2 : (i : ZMod k) = (j : ZMod k) := by
        simpa [add_left_cancel_iff] using (add_right_cancel (b := (r : ZMod k)) (by
          push_cast at hz1 ⊢; exact hz1))
      have hmod2 : i % k = j % k := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz2
      exact hmod_inj hi hj hmod2
    have hmod_add : ∀ {i a b : ℕ}, i < k → a < 3 → b < 3 →
        (i + a) % k = (i + b) % k → a = b := by
      intro i a b _ ha hb hmod
      have hz1 : ((i + a : ℕ) : ZMod k) = ((i + b : ℕ) : ZMod k) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      have hz2 : (a : ZMod k) = (b : ZMod k) := by
        have hz1' : (i : ZMod k) + (a : ZMod k) = (i : ZMod k) + (b : ZMod k) := by
          simpa using hz1
        exact add_left_cancel hz1'
      have hmod2 : a % k = b % k := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz2
      exact hmod_inj (lt_of_lt_of_le ha hk3) (lt_of_lt_of_le hb hk3) hmod2
    have hw_dist_r : ∀ i : Fin k, w i 0 ≠ w i 1 ∧ w i 0 ≠ w i 2 ∧ w i 1 ≠ w i 2 := by
      intro i
      refine ⟨?_, ?_, ?_⟩ <;> intro hEq <;>
        have h1 := congrArg (fun x : Fin T.card => x.1) (tEmb.injective (Subtype.ext hEq))
      · exact absurd (hmod_add i.2 (by decide) (by decide) h1) (by decide)
      · exact absurd (hmod_add i.2 (by decide) (by decide) h1) (by decide)
      · exact absurd (hmod_add i.2 (by decide) (by decide) h1) (by decide)
    have hw_adj : ∀ i j : Fin k, i ≠ j → ∀ r : Fin 3, w i r ≠ w j r := by
      intro i j hij r hEq
      have h1 := congrArg (fun x : Fin T.card => x.1) (tEmb.injective (Subtype.ext hEq))
      exact hij (Fin.ext (hmod_shift i.2 j.2 r.2 h1))
    have hcw_inj : Function.Injective (fun i => c (w i)) := by
      intro i j hEq
      by_contra hij
      exact hc_adj (w i) (w j) (hw_adj i j hij) hEq
    have hcw_sub : Finset.univ.image (fun i => c (w i)) ⊆ extraColors n \ E := by
      intro col hcol
      rcases Finset.mem_image.mp hcol with ⟨i, _, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · have hkills := triple_vertex_kills_outside_and_C hn c hc_adj hc_const (w i) (hw_dist_r i)
        rw [mem_extraColors_iff]
        by_contra hlt
        have hlt' : (c (w i)).1 < n := by omega
        let a : Fin n := ⟨(c (w i)).1, hlt'⟩
        have ha_eq : c (w i) = Fin.castLE (by omega) a := Fin.ext rfl
        by_cases h0 : a = w i 0
        · rw [h0] at ha_eq; exact hkills.2 0 (hT_sub_C _ (hw_in_T i 0) 0) ha_eq
        · by_cases h1 : a = w i 1
          · rw [h1] at ha_eq; exact hkills.2 1 (hT_sub_C _ (hw_in_T i 1) 1) ha_eq
          · by_cases h2 : a = w i 2
            · rw [h2] at ha_eq; exact hkills.2 2 (hT_sub_C _ (hw_in_T i 2) 2) ha_eq
            · exact hkills.1 a h0 h1 h2 ha_eq
      · intro heE
        exact h_e_kills (w i) (c (w i)) heE (fun r b hbr _ hb_mem =>
          by
            have : b ∈ B := by
              simp only [B, Finset.mem_union]
              fin_cases r
              · left; left; exact hbr
              · left; right; exact hbr
              · right; exact hbr
            rcases by simpa using hb_mem with rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp (hw_in_T i 0)).2 this
            · exact (Finset.mem_sdiff.mp (hw_in_T i 1)).2 this
            · exact (Finset.mem_sdiff.mp (hw_in_T i 2)).2 this) rfl
    have hcard_le := Finset.card_le_card hcw_sub
    rw [Finset.card_image_of_injective _ hcw_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hE_sub_all, card_extraColors hn] at hcard_le
    omega
  · have hT2 : T.card = 2 := by omega
    have hB_card : B.card = n - 2 := by omega
    have hE_card : E.card = n - 2 := by omega
    have hE_eq : E = extraColors n :=
      Finset.eq_of_subset_of_card_le hE_sub_all (by rw [card_extraColors hn, hE_card])
    have hf_inj : Function.Injective f_EB := by
      let f' : {e : Fin (2 * n - 2) // e ∈ E} → {b : Fin n // b ∈ B} := fun q =>
        ⟨f_EB q, by
          obtain ⟨r, hbr, _⟩ := hf_wit q
          simp only [B, Finset.mem_union]
          fin_cases r
          · left; left; exact hbr
          · left; right; exact hbr
          · right; exact hbr⟩
      have hsurj' : Function.Surjective f' := fun ⟨b, hb⟩ => by
        obtain ⟨q, hq⟩ := hf_surj b hb
        exact ⟨q, Subtype.ext hq⟩
      have hcard' : Fintype.card {b : Fin n // b ∈ B} =
          Fintype.card {e : Fin (2 * n - 2) // e ∈ E} := by
        simp [Fintype.card_coe, hB_card, hE_card]
      have hinj' : Function.Injective f' :=
        ((Fintype.bijective_iff_surjective_and_card f').mpr ⟨hsurj', hcard'.symm⟩).1
      intro q₁ q₂ hEq
      exact hinj' (Subtype.ext hEq)
    obtain ⟨x, y, hxy, hT_pair⟩ := Finset.card_eq_two.mp hT2
    have hxT : x ∈ T := by rw [hT_pair]; simp
    have hyT : y ∈ T := by rw [hT_pair]; simp
    have hB_pos : 0 < B.card := by omega
    obtain ⟨z, hzB⟩ := Finset.card_pos.mp hB_pos
    have hxz : x ≠ z := fun h => (Finset.mem_sdiff.mp hxT).2 (h ▸ hzB)
    have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp hyT).2 (h ▸ hzB)
    let u0 : Fin 3 → Fin n := ![x, y, z]
    let u1 : Fin 3 → Fin n := ![y, z, x]
    let u2 : Fin 3 → Fin n := ![z, x, y]
    have h01 : c u0 ≠ c u1 := hc_adj u0 u1 fun k => by
      fin_cases k
      · exact hxy
      · exact hyz
      · exact hxz.symm
    have h02 : c u0 ≠ c u2 := hc_adj u0 u2 fun k => by
      fin_cases k
      · exact hxz
      · exact hxy.symm
      · exact hyz.symm
    have h12 : c u1 ≠ c u2 := hc_adj u1 u2 fun k => by
      fin_cases k
      · exact hyz
      · exact hxz.symm
      · exact hxy
    have hE_z_mem : ∀ {r : Fin 3}, z ∈ B_of r → knRayTable c r (c₀ r) z ∈ E := by
      intro r hz
      simp only [E, E_of, Finset.mem_union, Finset.mem_image]
      fin_cases r
      · left; left; exact ⟨z, hz, rfl⟩
      · left; right; exact ⟨z, hz, rfl⟩
      · right; exact ⟨z, hz, rfl⟩
    have hvals_z : ∀ {r₁ r₂ : Fin 3}, z ∈ B_of r₁ → z ∈ B_of r₂ →
        knRayTable c r₁ (c₀ r₁) z = knRayTable c r₂ (c₀ r₂) z := by
      intro r₁ r₂ hz₁ hz₂
      have he₁E : knRayTable c r₁ (c₀ r₁) z ∈ E := hE_z_mem hz₁
      have he₂E : knRayTable c r₂ (c₀ r₂) z ∈ E := hE_z_mem hz₂
      obtain ⟨r₁', hz₁', he₁'⟩ := hf_wit ⟨knRayTable c r₁ (c₀ r₁) z, he₁E⟩
      obtain ⟨r₂', hz₂', he₂'⟩ := hf_wit ⟨knRayTable c r₂ (c₀ r₂) z, he₂E⟩
      have hf1 : f_EB ⟨knRayTable c r₁ (c₀ r₁) z, he₁E⟩ = z := hcol_consistent hz₁' hz₁ he₁'
      have hf2 : f_EB ⟨knRayTable c r₂ (c₀ r₂) z, he₂E⟩ = z := hcol_consistent hz₂' hz₂ he₂'
      exact congrArg Subtype.val (hf_inj (hf1.trans hf2.symm))
    have h_allowed_pt : ∀ (ui : Fin 3 → Fin n),
        (ui 0 ≠ ui 1 ∧ ui 0 ≠ ui 2 ∧ ui 1 ≠ ui 2) →
        (∃ r : Fin 3, ui r = x) → (∃ r : Fin 3, ui r = y) → (∃ r : Fin 3, ui r = z) →
        (∀ a : Fin n, a = ui 0 ∨ a = ui 1 ∨ a = ui 2 ↔ a = x ∨ a = y ∨ a = z) →
        c ui = Fin.castLE (by omega) z ∨
        (c ui ∈ E ∧ ∃ r : Fin 3, z ∈ B_of r ∧ knRayTable c r (c₀ r) z = c ui) := by
      intro ui hdist ⟨rx, hrx⟩ ⟨ry, hry⟩ _ hxyz_sub
      have hkills := triple_vertex_kills_outside_and_C hn c hc_adj hc_const ui hdist
      by_cases hex : c ui ∈ extraColors n
      · right
        have heE : c ui ∈ E := hE_eq ▸ hex
        refine ⟨heE, ?_⟩
        by_contra hno
        push Not at hno
        apply h_e_kills ui (c ui) heE _ rfl
        intro r b hbr hEq hb_mem
        have hb_or : b = ui 0 ∨ b = ui 1 ∨ b = ui 2 := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hb_mem
        rw [hxyz_sub b] at hb_or
        have hb_in_B : b ∈ B := by
          simp only [B, Finset.mem_union]
          fin_cases r
          · left; left; exact hbr
          · left; right; exact hbr
          · right; exact hbr
        rcases hb_or with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hxT).2 hb_in_B
        · exact (Finset.mem_sdiff.mp hyT).2 hb_in_B
        · exact hno r hbr hEq
      · left
        rw [mem_extraColors_iff] at hex
        have hlt : (c ui).1 < n := by omega
        let a : Fin n := ⟨(c ui).1, hlt⟩
        have ha_eq : c ui = Fin.castLE (by omega) a := Fin.ext rfl
        by_cases ha_in : a = ui 0 ∨ a = ui 1 ∨ a = ui 2
        · rw [hxyz_sub a] at ha_in
          rcases ha_in with hax | hay | haz
          · exfalso
            have huxC : ui rx ∈ CSet n (knRayTable c rx) := hrx ▸ hT_sub_C x hxT rx
            exact hkills.2 rx huxC
              (ha_eq.trans (congrArg (Fin.castLE (by omega)) (hax.trans hrx.symm)))
          · exfalso
            have huyC : ui ry ∈ CSet n (knRayTable c ry) := hry ▸ hT_sub_C y hyT ry
            exact hkills.2 ry huyC
              (ha_eq.trans (congrArg (Fin.castLE (by omega)) (hay.trans hry.symm)))
          · exact ha_eq.trans (congrArg (Fin.castLE (by omega)) haz)
        · exfalso
          push Not at ha_in
          exact hkills.1 a ha_in.1 ha_in.2.1 ha_in.2.2 ha_eq
    have hz_ex : ∃ r : Fin 3, z ∈ B_of r := by
      simp only [B, Finset.mem_union] at hzB
      rcases hzB with (h0 | h1) | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    obtain ⟨r₀, hr₀⟩ := hz_ex
    let ez : Fin (2 * n - 2) := knRayTable c r₀ (c₀ r₀) z
    have hc_two_colors : ∀ (ui : Fin 3 → Fin n),
        (ui 0 ≠ ui 1 ∧ ui 0 ≠ ui 2 ∧ ui 1 ≠ ui 2) →
        (∃ r : Fin 3, ui r = x) → (∃ r : Fin 3, ui r = y) → (∃ r : Fin 3, ui r = z) →
        (∀ a : Fin n, a = ui 0 ∨ a = ui 1 ∨ a = ui 2 ↔ a = x ∨ a = y ∨ a = z) →
        c ui = Fin.castLE (by omega) z ∨ c ui = ez := by
      intro ui hdist hxex hyex hzex hsub
      rcases h_allowed_pt ui hdist hxex hyex hzex hsub with hz_c | ⟨_, r, hr, hr_eq⟩
      · exact Or.inl hz_c
      · exact Or.inr (hr_eq.symm.trans (hvals_z hr hr₀))
    have hez0 : c u0 = Fin.castLE (by omega) z ∨ c u0 = ez :=
      hc_two_colors u0 ⟨hxy, hxz, hyz⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ (fun _ => Iff.rfl)
    have hez1 : c u1 = Fin.castLE (by omega) z ∨ c u1 = ez :=
      hc_two_colors u1 ⟨hyz, hxy.symm, hxz.symm⟩ ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ (fun _ =>
        ⟨fun h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h,
         fun h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)⟩)
    have hez2 : c u2 = Fin.castLE (by omega) z ∨ c u2 = ez :=
      hc_two_colors u2 ⟨hxz.symm, hyz.symm, hxy⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨0, rfl⟩ (fun _ =>
        ⟨fun h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h),
         fun h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h⟩)
    rcases hez0 with h0 | h0 <;> rcases hez1 with h1 | h1 <;> rcases hez2 with h2 | h2
    · exact h01 (h0.trans h1.symm)
    · exact h01 (h0.trans h1.symm)
    · exact h02 (h0.trans h2.symm)
    · exact h12 (h1.trans h2.symm)
    · exact h12 (h1.trans h2.symm)
    · exact h02 (h0.trans h2.symm)
    · exact h01 (h0.trans h1.symm)
    · exact h01 (h0.trans h1.symm)

end Papers.arxiv_2503_23206
