module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09031.Defs

/-!
# Extending the Local Weighting to the Whole Graph (`usegeo`)

Formalization of Section 3 (`\label{usegeo}`, `as2.tex:511-802`) of Nguyen, Scott, and Seymour
(*Asymptotic structure. II. Path-width and additive quasi-isometry*, `arXiv:2509.09031v3`):
`Papers.arxiv_2509_09031.usegeo_general` (aligned with `fixgeo`) and
`Papers.arxiv_2509_09031.usegeo` (Theorem `3.1` with `I.Nonempty` and `IsIntCofinal J I`).
-/

public section
namespace Papers.arxiv_2509_09031
open SimpleGraph
universe u v
section Helpers

variable {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {φ : V → W} {I K J : Set ℤ} {P : IndexedPath G I} {Q : IndexedPath H K} {c : ℕ}

private abbrev IsQI (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W) (c : ℕ) : Prop :=
  G.IsNatGraphQuasiIsometry H (c - 1) c φ

/-! ### 1. Walk lifting, splitting, and metric attainment helpers -/

private lemma adjE1 {X : Type*} {M : SimpleGraph X} {x y : X} (h : M.Adj x y) : M.edist x y ≤ 1 :=
  (M.edist_le h.toWalk).trans_eq (by simp)
private lemma eSum3 {X : Type*} {M : SimpleGraph X} {a b c d : X} :
    M.edist a d ≤ M.edist a b + M.edist b c + M.edist c d :=
  M.edist_triangle.trans (add_le_add M.edist_triangle le_rfl)
private lemma wSum3 {X : Type*} {M : SimpleGraph X} (w : Sym2 X → ℕ) {a b c d : X} :
    M.edistWeight w a d ≤ M.edistWeight w a b + M.edistWeight w b c + M.edistWeight w c d :=
  (M.edistWeight_triangle w a c d).trans (add_le_add (M.edistWeight_triangle w a b c) le_rfl)
private lemma hEdG (hφ : IsQI G H φ c) {u v : V} {m : ℕ} (hm : G.edist u v ≤ m) :
    H.edist (φ u) (φ v) ≤ (((c - 1) * m + c : ℕ) : ℕ∞) :=
  ((isNatGraphQuasiIsometry_iff.mp hφ).1 u v (hm.trans_lt (ENat.natCast_lt_top m))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hm bot_le) le_rfl).trans_eq (by norm_cast))
private lemma gEdH (hφ : IsQI G H φ c) {u v : V} {m : ℕ} (hm : H.edist (φ u) (φ v) ≤ m) :
    G.edist u v ≤ (((c - 1) * m + c : ℕ) : ℕ∞) :=
  ((isNatGraphQuasiIsometry_iff.mp hφ).2.1 u v (hm.trans_lt (ENat.natCast_lt_top m))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hm bot_le) le_rfl).trans_eq (by norm_cast))
private lemma gEdSq {k : ℕ} (hk : 1 ≤ k) (hφ : IsQI G H φ c) {u v : V}
    (hH : H.edist (φ u) (φ v) ≤ ((k * c : ℕ) : ℕ∞)) : G.edist u v ≤ ((k * c ^ 2 : ℕ) : ℕ∞) := by
  have : (c - 1) * (k * c) + k * c = k * c ^ 2 := by
    rcases c with _ | c <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
  have : c ≤ k * c := Nat.le_mul_of_pos_left c hk
  exact (gEdH hφ hH).trans (Nat.cast_le.mpr (by omega))
private lemma walkLift {V₁ V₂ : Type*} {K₁ : SimpleGraph V₁} (K₂ : SimpleGraph V₂)
    {P : V₁ → Prop} (f : ∀ x, P x → V₂)
    (hf : ∀ {x y} (hx : P x) (hy : P y), K₁.Adj x y → K₂.Adj (f x hx) (f y hy))
    (w₁ : Sym2 V₁ → ℕ) (w₂ : Sym2 V₂ → ℕ)
    (hw : ∀ {x y} (hx : P x) (hy : P y), K₁.Adj x y → w₂ s(f x hx, f y hy) = w₁ s(x, y)) :
    ∀ {x y : V₁} (p : K₁.Walk x y) (hp : ∀ z ∈ p.support, P z),
      ∃ q : K₂.Walk (f x (hp x p.start_mem_support)) (f y (hp y p.end_mem_support)),
        q.length = p.length ∧ q.natWeight w₂ = p.natWeight w₁ ∧
        ∀ w ∈ q.support, ∃ z, ∃ hz : P z, w = f z hz
  | x, _, .nil, hp => ⟨.nil, rfl, by simp, fun _ h ↦ ⟨x, hp x (by simp), by simpa using h⟩⟩
  | x, _, .cons (v := y) h r, hp => by
    obtain ⟨q, hl, hwt, hsup⟩ := walkLift K₂ f hf w₁ w₂ hw r fun z hz ↦ hp z (by simp [hz])
    refine ⟨.cons (hf (hp x (by simp)) (hp y (by simp)) h) q, by simp [hl],
      by simp [Walk.natWeight_cons, hw _ _ h, hwt], fun w hw' ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hw'
    exact hw'.elim (fun e ↦ ⟨x, hp x (by simp), e⟩) (hsup w)
private lemma walkSplit : ∀ {x y : V} (p : G.Walk x y) {z : V}, z ∈ p.support →
    ∃ m ≤ p.length, G.edist x z ≤ m ∧ G.edist z y ≤ ((p.length - m : ℕ) : ℕ∞)
  | _, _, .nil, _, hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨0, le_rfl, by simp⟩
  | _, _, .cons h q, _, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz; rcases hz with rfl | hz
    · exact ⟨0, Nat.zero_le _, by simp, (G.edist_le (.cons h q)).trans_eq (by simp)⟩
    · obtain ⟨m, _, h1, h2⟩ := walkSplit q hz
      exact ⟨m + 1, by simp only [Walk.length_cons]; omega, G.edist_triangle.trans
        ((add_le_add (adjE1 h) h1).trans_eq (by push_cast; ring)), by simpa using h2⟩
private lemma setEdSing {x : V} {S : Set V} {n : ℕ} :
    G.vertexSetEdist {x} S ≤ n ↔ ∃ y ∈ S, G.edist x y ≤ n :=
  (G.vertexSetEdist_le_iff_exists n).trans ⟨fun ⟨_, ha, y, hy, hxy⟩ ↦ ⟨y, hy, ha ▸ hxy⟩,
    fun ⟨y, hy, hxy⟩ ↦ ⟨x, rfl, y, hy, hxy⟩⟩
private lemma exWalk {x y : V} {n : ℕ} (h : G.edist x y ≤ n) :
    ∃ p : G.Walk x y, p.length ≤ n := by
  have hr := reachable_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, hp ▸ Nat.cast_le.mp (hr.coe_dist_eq_edist.symm ▸ h)⟩
private lemma exMinWalk {x : V} {S : Set V} {n : ℕ} (h : G.vertexSetEdist {x} S ≤ n) :
    ∃ (d : ℕ) (y : V) (_ : y ∈ S) (p : G.Walk x y),
      d ≤ n ∧ G.vertexSetEdist {x} S = d ∧ p.length = d := by
  classical
  have hex : ∃ d : ℕ, ∃ y ∈ S, G.edist x y ≤ d :=
    let ⟨y, hy, hyx⟩ := setEdSing.mp h; ⟨n, y, hy, hyx⟩
  let d := Nat.find hex; obtain ⟨y, hy, hyx⟩ := Nat.find_spec hex
  have hset : G.vertexSetEdist {x} S = d := le_antisymm
    ((G.vertexSetEdist_le_edist (Set.mem_singleton x) hy).trans hyx) <| by
    rw [vertexSetEdist_singleton_left]; refine le_iInf₂ fun z hz ↦ ?_; by_contra! hlt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
    exact Nat.find_min hex (Nat.cast_lt.mp (hm.symm ▸ hlt)) ⟨z, hz, hm.ge⟩
  obtain ⟨p, hp⟩ := exWalk (n := d) hyx
  exact ⟨d, y, hy, p, Nat.find_min' hex (setEdSing.mp h), hset, le_antisymm hp
    (Nat.cast_le.mp
      ((hset ▸ G.vertexSetEdist_le_edist (Set.mem_singleton x) hy).trans (G.edist_le p)))⟩
private lemma wtLeSup {w : Sym2 V → ℕ} {S : Set V} {M : ℕ}
    (hw : ∀ a b : V, G.Adj a b → a ∈ S → b ∈ S → w s(a, b) ≤ M) :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ S) → p.natWeight w ≤ M * p.length
  | _, _, .nil, _ => by simp
  | x, _, .cons (v := y) h q, hp => by
    have := hw x y h (hp x (by simp)) (hp y (by simp))
    have := wtLeSup hw q fun z hz ↦ hp z (by simp [hz])
    simp only [Walk.natWeight_cons, Walk.length_cons, mul_add, mul_one]; omega
private lemma wtCongr {w₁ w₂ : Sym2 V → ℕ} {S : Set V}
    (hweq : ∀ a b : V, G.Adj a b → a ∈ S → b ∈ S → w₁ s(a, b) = w₂ s(a, b)) :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ S) → p.natWeight w₁ = p.natWeight w₂
  | _, _, .nil, _ => by simp
  | x, _, .cons (v := y) h q, hp => by
    simp [Walk.natWeight_cons, hweq x y h (hp x (by simp)) (hp y (by simp)),
      wtCongr hweq q fun z hz ↦ hp z (by simp [hz])]

/-! ### 2. Partition `(X, Y, Z)` and distance separation claims `(1)` and `(2)` -/

private def extR (c : ℕ) : ℕ := 2 * c * (c + 1)
private def aM (c : ℕ) : ℕ := 2 * (extR c + 2) * c + 1
private abbrev sA (P : IndexedPath G I) (c : ℕ) : Set V :=
  {v : V | G.vertexSetEdist {v} (Set.range P.vert) ≤ extR c}
private abbrev sB (P : IndexedPath G I) (c : ℕ) : Set V := (sA P c)ᶜ
private abbrev sX (φ : V → W) (P : IndexedPath G I) (c : ℕ) : Set W := φ '' sB P c
private abbrev sY (H : SimpleGraph W) (φ : V → W) (P : IndexedPath G I) (c : ℕ) : Set W :=
  {h : W | h ∉ sX φ P c ∧
    H.vertexSetEdist {h} (sX φ P c) ≤ H.vertexSetEdist {h} (Set.range (φ ∘ P.vert))}
private abbrev sXY (H : SimpleGraph W) (φ : V → W) (P : IndexedPath G I) (c : ℕ) : Set W :=
  sX φ P c ∪ sY H φ P c
private abbrev sZ (H : SimpleGraph W) (φ : V → W) (P : IndexedPath G I) (c : ℕ) : Set W :=
  (sXY H φ P c)ᶜ
private abbrev sFar (H : SimpleGraph W) (φ : V → W) (P : IndexedPath G I) (c : ℕ) : Set W :=
  {v : W | (c : ℕ∞) < H.vertexSetEdist {v} (Set.range (φ ∘ P.vert))}
private lemma memSZ {z : W} : z ∈ sZ H φ P c ↔
    z ∉ sX φ P c ∧
      H.vertexSetEdist {z} (Set.range (φ ∘ P.vert)) < H.vertexSetEdist {z} (sX φ P c) := by
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le]; tauto
private lemma edGeGt (hc : 2 ≤ c) (hφ : IsQI G H φ c) {a : V}
    (ha : ∀ i : I, (extR c : ℕ∞) ≤ G.edist a (P.vert i)) (i : I) :
    ((2 * c + 4 : ℕ) : ℕ∞) ≤ H.edist (φ a) (φ (P.vert i)) := by
  by_contra! hlt
  have h1 : extR c ≤ (c - 1) * (2 * c + 3) + c := by
    exact_mod_cast (ha i).trans
      (gEdH hφ (Order.le_of_lt_add_one (hlt.trans_eq (by push_cast; ring))))
  have : (c - 1) * (2 * c + 3) + c < extR c := by
    dsimp only [extR]; zify [show 1 ≤ c by omega]; nlinarith
  omega
private lemma clm1 (hc : 2 ≤ c) (hφ : IsQI G H φ c) {b : V} (hb : b ∈ sB P c) (i : I) :
    ((2 * c + 4 : ℕ) : ℕ∞) ≤ H.edist (φ b) (φ (P.vert i)) :=
  edGeGt hc hφ (fun j ↦ (not_le.mp (show ¬ _ ≤ _ from hb)).le.trans
    (G.vertexSetEdist_le_edist (Set.mem_singleton _) (Set.mem_range_self j))) i
private lemma dichX (hc : 2 ≤ c) (hφ : IsQI G H φ c) (h : W) : H.vertexSetEdist {h} (sX φ P c) ≤ c ∨
    H.vertexSetEdist {h} (Set.range (φ ∘ P.vert)) ≤ ((extR c + 2) * c : ℕ) := by
  obtain ⟨v, hv⟩ := (isNatGraphQuasiIsometry_iff.mp hφ).2.2 h
  by_cases hvB : v ∈ sB P c
  · exact Or.inl ((H.vertexSetEdist_le_edist (Y := sX φ P c) (Set.mem_singleton _)
      ⟨v, hvB, rfl⟩).trans (H.edist_comm.trans_le hv))
  · obtain ⟨_, ⟨i, rfl⟩, hvp⟩ := setEdSing.mp (not_not.mp (show ¬ ¬ _ from hvB))
    have h4 : c + ((c - 1) * extR c + c) ≤ (extR c + 2) * c := by
      have := Nat.mul_le_mul_right (extR c) (by omega : c - 1 ≤ c); nlinarith
    exact Or.inr ((H.vertexSetEdist_le_edist (Y := Set.range (φ ∘ P.vert)) (Set.mem_singleton _)
      ⟨i, rfl⟩).trans (H.edist_triangle.trans ((add_le_add (H.edist_comm.trans_le hv)
        (hEdG hφ hvp)).trans (by exact_mod_cast h4))))
private lemma farXY (hc : 2 ≤ c) (hφ : IsQI G H φ c) {y : W} (hy : y ∈ sXY H φ P c) :
    y ∈ sFar H φ P c := by
  rcases hy with ⟨b, hb, rfl⟩ | ⟨_, hyX⟩
  · refine lt_of_lt_of_le (Nat.cast_lt (α := ℕ∞) |>.mpr (by omega : c < 2 * c + 4)) ?_
    rw [vertexSetEdist_singleton_left]; exact le_iInf₂ fun _ ⟨i, hq⟩ ↦ hq ▸ clm1 hc hφ hb i
  · by_contra hle; rw [Set.mem_ofPred_eq, not_lt] at hle
    obtain ⟨_, ⟨b, hb, rfl⟩, hxb⟩ := setEdSing.mp (hyX.trans hle)
    obtain ⟨_, ⟨i, rfl⟩, hqp⟩ := setEdSing.mp hle
    have h2 := H.edist_triangle.trans ((add_le_add (H.edist_comm.trans_le hxb) hqp).trans_eq
      (by push_cast; ring) : H.edist (φ b) y + H.edist y (φ (P.vert i)) ≤ ((2 * c : ℕ) : ℕ∞))
    exact absurd (Nat.cast_le.mp ((clm1 hc hφ hb i).trans h2)) (by omega)
private abbrev SV (H : SimpleGraph W) (φ : V → W) (P : IndexedPath G I) (c : ℕ) : Type _ :=
  ↥{x : ↥(sFar H φ P c) | x.1 ∈ sXY H φ P c}
private abbrev sH' (H : SimpleGraph W) (φ : V → W) (P : IndexedPath G I) (c : ℕ) :
    SimpleGraph (SV H φ P c) :=
  (H.induce (sFar H φ P c)).induce {x : ↥(sFar H φ P c) | x.1 ∈ sXY H φ P c}
private abbrev toSV (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I) (x : W)
    (hx : x ∈ sXY H φ P c) : SV H φ P c := ⟨⟨x, farXY hc hφ hx⟩, hx⟩
private abbrev toSB (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I) (b : ↥(sB P c)) :
    SV H φ P c := toSV hc hφ P (φ b.1) (Or.inl ⟨b.1, b.2, rfl⟩)
private lemma edLeSH' (a b : SV H φ P c) : H.edist a.1.1 b.1.1 ≤ (sH' H φ P c).edist a b :=
  le_iInf fun p ↦ by
    obtain ⟨q, hql, -⟩ := walkLift H (fun v (_ : True) ↦ v.1.1) (fun _ _ h ↦ h)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ rfl) p (fun _ _ ↦ trivial)
    exact (H.edist_le q).trans_eq (congrArg Nat.cast hql)
private lemma sh'EdWalk (hc : 2 ≤ c) (hφ : IsQI G H φ c) {a b : W} (p : H.Walk a b)
    (hp : ∀ z ∈ p.support, z ∈ sXY H φ P c) :
    (sH' H φ P c).edist (toSV hc hφ P a (hp a p.start_mem_support))
      (toSV hc hφ P b (hp b p.end_mem_support)) ≤ p.length := by
  obtain ⟨q, hql, -⟩ := walkLift (sH' H φ P c) (fun z hz ↦ toSV hc hφ P z hz)
    (fun _ _ h ↦ h) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ rfl) p hp
  exact ((sH' H φ P c).edist_le q).trans_eq (congrArg Nat.cast hql)
private lemma clm2XY (hc : 2 ≤ c) (hφ : IsQI G H φ c) {y : W} (hy : y ∈ sXY H φ P c) :
    ∃ b : ↥(sB P c), (sH' H φ P c).edist (toSV hc hφ P y hy) (toSB hc hφ P b) ≤
      ((extR c + 2) * c : ℕ) := by
  rcases hy with ⟨b, hb, rfl⟩ | ⟨_, hyY⟩; · exact ⟨⟨b, hb⟩, by simp⟩
  have hbd : H.vertexSetEdist {y} (sX φ P c) ≤ ((extR c + 2) * c : ℕ) := (dichX hc hφ y).elim
    (·.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left c (Nat.succ_pos _)))) (hyY.trans ·)
  obtain ⟨d, _, ⟨b, hb, rfl⟩, p, hd, hset, hlen⟩ := exMinWalk hbd
  have hsupp : ∀ z ∈ p.support, z ∈ sXY H φ P c := fun z hz ↦ by
    by_cases hzX : z ∈ sX φ P c; · exact Or.inl hzX
    obtain ⟨m, hm, hyz, hzb⟩ := walkSplit p hz; rw [hlen] at hm hzb
    refine Or.inr ⟨hzX, ((H.vertexSetEdist_le_edist (Y := sX φ P c) (Set.mem_singleton _)
      ⟨b, hb, rfl⟩).trans hzb).trans ?_⟩
    rw [vertexSetEdist_singleton_left]; refine le_iInf₂ fun q hq ↦ ?_
    have hdm : (m : ℕ∞) + (d - m : ℕ) = d := by norm_cast; omega
    exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
      (hdm ▸ (by simpa [hset] using hyY.trans (H.vertexSetEdist_le_edist (Set.mem_singleton _) hq) :
        (d : ℕ∞) ≤ H.edist y q).trans (H.edist_triangle.trans (add_le_add hyz le_rfl)))
  exact ⟨⟨b, hb⟩, (sh'EdWalk hc hφ p hsupp).trans (Nat.cast_le.mpr (hlen ▸ hd))⟩
private lemma clm2Z (hc : 2 ≤ c) (hφ : IsQI G H φ c) {z : W} (hz : z ∈ sZ H φ P c) :
    ∃ (i : I) (p : H.Walk z (φ (P.vert i))),
      p.length ≤ (extR c + 2) * c ∧ ∀ u ∈ p.support, u ∈ sZ H φ P c := by
  obtain ⟨_, hzlt⟩ := memSZ.mp hz
  have hbd : H.vertexSetEdist {z} (Set.range (φ ∘ P.vert)) ≤ ((extR c + 2) * c : ℕ) :=
    (dichX hc hφ z).elim (fun hX ↦ hzlt.le.trans (hX.trans (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left c (Nat.succ_pos _))))) id
  obtain ⟨d, _, ⟨i, rfl⟩, p, hd, hset, hlen⟩ := exMinWalk hbd
  refine ⟨i, p, hlen ▸ hd, fun u hu ↦ ?_⟩
  obtain ⟨m, hm, hzu, huq⟩ := walkSplit p hu; rw [hlen] at hm huq
  have huX : u ∉ sX φ P c := fun hmem ↦ absurd (Nat.cast_lt.mp
    ((by simpa [hset] using hzlt : (d : ℕ∞) < H.vertexSetEdist {z} (sX φ P c)).trans_le
      ((H.vertexSetEdist_le_edist (Set.mem_singleton _) hmem).trans hzu))) (by omega)
  rw [memSZ]; refine ⟨huX, ((H.vertexSetEdist_le_edist (Y := Set.range (φ ∘ P.vert))
    (Set.mem_singleton _) ⟨i, rfl⟩).trans huq).trans_lt
    (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self (d - m))) ?_)⟩
  rw [vertexSetEdist_singleton_left]; refine le_iInf₂ fun x hx ↦ ?_; rw [Nat.cast_succ]
  refine Order.add_one_le_of_lt ?_; have hdm : (m : ℕ∞) + (d - m : ℕ) = d := by norm_cast; omega
  exact (WithTop.add_lt_add_iff_left (ENat.natCast_ne_top m)).mp
    (hdm ▸ (by simpa [hset] using hzlt.trans_le (H.vertexSetEdist_le_edist (Set.mem_singleton _) hx)
      :
      (d : ℕ∞) < H.edist z x).trans_le (H.edist_triangle.trans (add_le_add hzu le_rfl)))

/-! ### 3. Auxiliary graph `F`, map `ψ : V(F) → V(H')`, and claims `(3)` and `(4)` -/

private abbrev BV (P : IndexedPath G I) (c : ℕ) : Type _ := ↥(sB P c)
private abbrev GP (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I) : Type _ :=
  {p : BV P c × BV P c //
    (sH' H φ P c).edist (toSB hc hφ P p.1) (toSB hc hφ P p.2) ≤ (aM c : ℕ∞) ∧
      2 ≤ G.dist p.1.1 p.2.1}
private abbrev AV (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I) : Type _ :=
  BV P c ⊕ Σ p : GP hc hφ P, Fin (G.dist p.1.1.1 p.1.2.1 - 1)
private def auxG (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I) :
    SimpleGraph (AV hc hφ P) where
  Adj := fun u v ↦ match u, v with
    | .inl b₁, .inl b₂ => G.Adj b₁.1 b₂.1
    | .inl b, .inr ⟨p, i⟩ | .inr ⟨p, i⟩, .inl b =>
        (b = p.1.1 ∧ i.1 = 0) ∨ (b = p.1.2 ∧ i.1 + 1 = G.dist p.1.1.1 p.1.2.1 - 1)
    | .inr ⟨p, i⟩, .inr ⟨q, j⟩ => p = q ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> first | exact h.symm | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl _ => exact h.ne rfl | inr _ => rcases h with ⟨_, h1 | h2⟩ <;> omega⟩
private def aRep {hc : 2 ≤ c} {hφ : IsQI G H φ c} {P : IndexedPath G I} : AV hc hφ P → BV P c
  | .inl b => b | .inr ⟨p, _⟩ => p.1.1
private def aPsi (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I) :
    AV hc hφ P → SV H φ P c := fun u ↦ toSB hc hφ P (aRep u)
private lemma memXYofB (hc : 2 ≤ c) (hφ : IsQI G H φ c) {z : W} {b : V} (hb : b ∈ sB P c)
    (hzb : H.edist z (φ b) ≤ c) : z ∈ sXY H φ P c := by
  by_cases hzX : z ∈ sX φ P c; · exact Or.inl hzX
  refine Or.inr ⟨hzX, (H.vertexSetEdist_le_edist (Y := sX φ P c) (Set.mem_singleton _)
    ⟨b, hb, rfl⟩).trans (hzb.trans ?_)⟩
  rw [vertexSetEdist_singleton_left]; refine le_iInf₂ fun _ ⟨i, hq⟩ ↦ ?_; rw [← hq]
  have htri := (clm1 hc hφ hb i).trans
    (H.edist_triangle.trans (add_le_add (H.edist_comm.trans_le hzb) le_rfl))
  exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top c)).mp
    ((by norm_cast; omega : (c : ℕ∞) + c ≤ ((2 * c + 4 : ℕ) : ℕ∞)).trans htri)
private lemma sHEd2c (hc : 2 ≤ c) (hφ : IsQI G H φ c) {b₁ b₂ : BV P c} (hadj : G.Adj b₁.1 b₂.1) :
    (sH' H φ P c).edist (toSB hc hφ P b₁) (toSB hc hφ P b₂) ≤ ((2 * c : ℕ) : ℕ∞) := by
  obtain ⟨S, hS⟩ := exWalk ((hEdG hφ (adjE1 hadj)).trans (Nat.cast_le.mpr (by omega)) :
    H.edist (φ b₁.1) (φ b₂.1) ≤ ((2 * c : ℕ) : ℕ∞))
  have hS_supp : ∀ z ∈ S.support, z ∈ sXY H φ P c := fun z hz ↦ by
    obtain ⟨m, _, h1, h2⟩ := walkSplit S hz; by_cases hmc : m ≤ c
    · exact memXYofB hc hφ b₁.2 (H.edist_comm.trans_le (h1.trans (Nat.cast_le.mpr hmc)))
    · exact memXYofB hc hφ b₂.2 (h2.trans (Nat.cast_le.mpr (by omega)))
  exact (sh'EdWalk hc hφ S hS_supp).trans (Nat.cast_le.mpr hS)
private lemma clm3 (hc : 2 ≤ c) (hφ : IsQI G H φ c) (u v : AV hc hφ P) :
    (sH' H φ P c).edist (aPsi hc hφ P u) (aPsi hc hφ P v) ≤
      (aM c : ℕ∞) * (auxG hc hφ P).edist u v := by
  have hM : 2 * c ≤ aM c := (Nat.mul_le_mul_right c (by omega)).trans (Nat.le_add_right _ 1)
  have hadj : ∀ a b : AV hc hφ P, (auxG hc hφ P).Adj a b →
      (sH' H φ P c).edist (aPsi hc hφ P a) (aPsi hc hφ P b) ≤ (aM c : ℕ∞) := by
    rintro (b₁ | ⟨p, i⟩) (b₂ | ⟨q, j⟩) hab
    · exact (sHEd2c hc hφ hab).trans (Nat.cast_le.mpr hM)
    · rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [simp [aPsi, aRep]; exact edist_comm.trans_le q.2.1]
    · rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [simp [aPsi, aRep]; exact p.2.1]
    · rcases hab with ⟨rfl, _⟩; simp [aPsi, aRep]
  by_cases hr : (auxG hc hφ P).Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hr.coe_dist_eq_edist, ← hp]; clear hp hr
    induction p with
    | nil => simp
    | @cons a b d hab q ih =>
      refine (sH' H φ P c).edist_triangle.trans ((add_le_add (hadj a b hab) ih).trans_eq ?_)
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
  · have hne : (aM c : ℕ∞) ≠ 0 := by dsimp only [aM]; norm_cast
    rw [edist_eq_top_of_not_reachable hr, ENat.mul_top hne]; exact le_top
private lemma gpEd {hc : 2 ≤ c} {hφ : IsQI G H φ c} (p : GP hc hφ P) :
    G.edist p.1.1.1 p.1.2.1 = G.dist p.1.1.1 p.1.2.1 :=
  (by_contra fun hnr ↦ absurd (dist_eq_zero_of_not_reachable hnr) (by have := p.2.2; omega) :
    G.Reachable p.1.1.1 p.1.2.1).coe_dist_eq_edist.symm
private noncomputable def aPot {hc : 2 ≤ c} {hφ : IsQI G H φ c} (b₀ : BV P c) :
    AV hc hφ P → ℕ∞
  | .inl b => G.edist b₀.1 b.1
  | .inr ⟨p, i⟩ => min (G.edist b₀.1 p.1.1.1 + ((i.1 + 1 : ℕ) : ℕ∞))
      (G.edist b₀.1 p.1.2.1 + ((G.dist p.1.1.1 p.1.2.1 - (i.1 + 1) : ℕ) : ℕ∞))
private lemma leMin1 {a b d : ℕ∞} (ha : d ≤ a + 1) (hb : d ≤ b + 1) : d ≤ min a b + 1 := by
  rcases le_total a b with h | h <;>
    [simpa [min_eq_left h] using ha; simpa [min_eq_right h] using hb]
private lemma aPotAdj {hc : 2 ≤ c} {hφ : IsQI G H φ c} (b₀ : BV P c) {u v : AV hc hφ P}
    (hadj : (auxG hc hφ P).Adj u v) : aPot b₀ v ≤ aPot b₀ u + 1 := by
  rcases u with b₁ | ⟨p, i⟩ <;> rcases v with b₂ | ⟨q, j⟩
  · exact G.edist_triangle.trans (add_le_add le_rfl (adjE1 hadj))
  · have hp2 := q.2.2; rcases hadj with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact (min_le_left _ _).trans (by simp [aPot, hj])
    · exact (min_le_right _ _).trans
        (by simp [aPot, show G.dist q.1.1.1 q.1.2.1 - (j.1 + 1) = 1 by omega])
  · have hpe := gpEd p; have hp2 := p.2.2; dsimp only [aPot]; refine leMin1 ?_ ?_ <;>
      rcases hadj with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · exact (le_self_add : _ ≤ _ + (2 : ℕ∞)).trans_eq
        (by simp [hi, add_assoc, one_add_one_eq_two])
    · exact (G.edist_triangle (v := p.1.1.1)).trans_eq
        (by rw [hpe, add_assoc]; congr 1; norm_cast; omega)
    · refine (G.edist_triangle (v := p.1.2.1)).trans_eq ?_
      rw [G.edist_comm (u := p.1.2.1) (v := p.1.1.1), hpe, add_assoc]; congr 1; norm_cast; omega
    · have hd : G.dist p.1.1.1 p.1.2.1 - (i.1 + 1) = 1 := by omega
      exact (le_self_add : _ ≤ _ + (2 : ℕ∞)).trans_eq
        (by rw [hd]; simp [add_assoc, one_add_one_eq_two])
  · rcases hadj with ⟨rfl, hij⟩; have hi := i.2; have hj := j.2; dsimp only [aPot]
    refine leMin1 ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_) <;>
      [rw [add_assoc]; rw [add_assoc]] <;> exact add_le_add le_rfl (by norm_cast; omega)
private lemma gLeAux {hc : 2 ≤ c} {hφ : IsQI G H φ c} (b₀ b₁ : BV P c) :
    G.edist b₀.1 b₁.1 ≤ (auxG hc hφ P).edist (.inl b₀) (.inl b₁) := le_iInf fun p ↦ by
  have hw : ∀ {u v : AV hc hφ P} (q : (auxG hc hφ P).Walk u v),
      aPot b₀ v ≤ aPot b₀ u + q.length := fun q ↦ by
    induction q with
    | nil => simp
    | @cons _ _ _ hxy _ ih =>
      refine ih.trans ((add_le_add (aPotAdj b₀ hxy) le_rfl).trans_eq ?_)
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; ac_rfl
  simpa [aPot] using hw p
private lemma auxAdj {hc : 2 ≤ c} {hφ : IsQI G H φ c} {u v : AV hc hφ P}
    (h : (auxG hc hφ P).Adj u v) : (auxG hc hφ P).edist u v ≤ 1 := adjE1 h
private lemma auxToStart {hc : 2 ≤ c} {hφ : IsQI G H φ c} (p : GP hc hφ P) :
    ∀ (k : ℕ) (hk : k < G.dist p.1.1.1 p.1.2.1 - 1),
      (auxG hc hφ P).edist (.inr ⟨p, ⟨k, hk⟩⟩) (.inl p.1.1) ≤ ((k + 1 : ℕ) : ℕ∞)
  | 0, hk => auxAdj (u := .inr ⟨p, ⟨0, hk⟩⟩) (v := .inl p.1.1) (Or.inl ⟨rfl, rfl⟩)
  | k + 1, hk => ((SimpleGraph.edist_triangle (v := .inr ⟨p, ⟨k, by omega⟩⟩)).trans
      (add_le_add (auxAdj (u := .inr ⟨p, ⟨k + 1, hk⟩⟩) (v := .inr ⟨p, ⟨k, by omega⟩⟩)
        ⟨rfl, Or.inr rfl⟩) (auxToStart p k (by omega)))).trans (by norm_cast; omega)
private lemma auxToEnd {hc : 2 ≤ c} {hφ : IsQI G H φ c} (p : GP hc hφ P) :
    ∀ (m k : ℕ) (hk : k < G.dist p.1.1.1 p.1.2.1 - 1), m = G.dist p.1.1.1 p.1.2.1 - 2 - k →
      (auxG hc hφ P).edist (.inr ⟨p, ⟨k, hk⟩⟩) (.inl p.1.2) ≤ ((m + 1 : ℕ) : ℕ∞)
  | 0, k, hk, _ =>
      auxAdj (u := .inr ⟨p, ⟨k, hk⟩⟩) (v := .inl p.1.2) (Or.inr ⟨rfl, by dsimp; omega⟩)
  | m + 1, k, hk, _ => ((SimpleGraph.edist_triangle (v := .inr ⟨p, ⟨k + 1, by omega⟩⟩)).trans
      (add_le_add (auxAdj (u := .inr ⟨p, ⟨k, hk⟩⟩) (v := .inr ⟨p, ⟨k + 1, by omega⟩⟩)
        ⟨rfl, Or.inl rfl⟩) (auxToEnd p m (k + 1) (by omega) (by omega)))).trans
      (by norm_cast; omega)
private lemma auxInlLe (hc : 2 ≤ c) (hφ : IsQI G H φ c) {b₁ b₂ : BV P c}
    (hH' : (sH' H φ P c).edist (toSB hc hφ P b₁) (toSB hc hφ P b₂) ≤ (aM c : ℕ∞)) :
    (auxG hc hφ P).edist (.inl b₁) (.inl b₂) ≤ ((2 * c * aM c : ℕ) : ℕ∞) := by
  have hM_ge : c ≤ aM c := (Nat.le_mul_of_pos_left c (by omega)).trans (Nat.le_add_right _ 1)
  have hcm : (c - 1) * aM c + aM c = c * aM c := by zify [show 1 ≤ c by omega]; ring
  have h2cM : c * aM c + c * aM c = 2 * c * aM c := by ring
  have hG_le : G.edist b₁.1 b₂.1 ≤ ((2 * c * aM c : ℕ) : ℕ∞) :=
    (gEdH (m := aM c) hφ ((edLeSH' _ _).trans hH')).trans (Nat.cast_le.mpr (by omega))
  have hr := reachable_of_edist_ne_top (hG_le.trans_lt (ENat.natCast_lt_top _)).ne
  have hdist_le : G.dist b₁.1 b₂.1 ≤ 2 * c * aM c :=
    Nat.cast_le.mp (hr.coe_dist_eq_edist.symm ▸ hG_le)
  rcases h01 : G.dist b₁.1 b₂.1 with _ | _ | d
  · obtain rfl : b₁ = b₂ := Subtype.ext (G.edist_eq_zero_iff.mp
      (by rw [← hr.coe_dist_eq_edist, h01]; rfl)); simp
  · exact (auxAdj (u := .inl b₁) (v := .inl b₂) (G.dist_eq_one_iff_adj.mp h01)).trans
      (Nat.cast_le.mpr (Nat.mul_pos (by omega) (by omega)))
  · let p : GP hc hφ P := ⟨(b₁, b₂), hH', by dsimp; omega⟩
    exact ((SimpleGraph.edist_triangle (v := .inr ⟨p, ⟨0, by dsimp [p]; omega⟩⟩)).trans
      (add_le_add (auxAdj (u := .inl b₁) (v := .inr ⟨p, ⟨0, by dsimp [p]; omega⟩⟩)
        (Or.inl ⟨rfl, rfl⟩)) (auxToEnd p d 0 (by dsimp [p]; omega) (by dsimp [p]; omega)))).trans
      (by dsimp [p]; norm_cast; omega)
private lemma auxToRep (hc : 2 ≤ c) (hφ : IsQI G H φ c) (u : AV hc hφ P) :
    (auxG hc hφ P).edist u (.inl (aRep u)) ≤ ((c * aM c : ℕ) : ℕ∞) := by
  cases u with
  | inl _ => simp [aRep]
  | inr q =>
    rcases q with ⟨p, i⟩
    have hM_ge : c ≤ aM c := (Nat.le_mul_of_pos_left c (by omega)).trans (Nat.le_add_right _ 1)
    have hG_le := gEdH (m := aM c) hφ ((edLeSH' _ _).trans p.2.1); rw [gpEd p] at hG_le
    have hdist_le : G.dist p.1.1.1 p.1.2.1 ≤ (c - 1) * aM c + c := Nat.cast_le.mp hG_le
    have hcm : (c - 1) * aM c + aM c = c * aM c := by zify [show 1 ≤ c by omega]; ring
    have hi2 := i.2; exact (auxToStart p i.1 i.2).trans (Nat.cast_le.mpr (by omega))
private lemma clm4 (hc : 2 ≤ c) (hφ : IsQI G H φ c) (u v : AV hc hφ P) :
    (auxG hc hφ P).edist u v ≤ ((2 * c * aM c : ℕ) : ℕ∞) *
      (sH' H φ P c).edist (aPsi hc hφ P u) (aPsi hc hφ P v) + ((4 * c * aM c : ℕ) : ℕ∞) := by
  by_cases hr : (sH' H φ P c).Reachable (aPsi hc hφ P u) (aPsi hc hφ P v)
  · obtain ⟨T, hT⟩ := hr.exists_walk_length_eq_edist
    have hmid : ∀ {a b : SV H φ P c} (w : (sH' H φ P c).Walk a b) (ba bb : BV P c),
        (sH' H φ P c).edist a (toSB hc hφ P ba) ≤ ((extR c + 2) * c : ℕ) →
        (sH' H φ P c).edist b (toSB hc hφ P bb) ≤ ((extR c + 2) * c : ℕ) →
        (auxG hc hφ P).edist (.inl ba) (.inl bb) ≤
          ((2 * c * aM c : ℕ) : ℕ∞) * w.length + ((2 * c * aM c : ℕ) : ℕ∞) := by
      intro a b w; induction w with
      | nil =>
        intro ba bb hxa hzb; have h2c : 2 * ((extR c + 2) * c) ≤ aM c := by dsimp [aM]; linarith
        exact (auxInlLe hc hφ ((SimpleGraph.edist_triangle.trans (add_le_add
          (edist_comm.trans_le hxa) hzb)).trans (by norm_cast; omega))).trans (by simp)
      | @cons x y z hxy q ih =>
        intro ba bb hxa hzb; obtain ⟨by_, hdy⟩ := clm2XY hc hφ y.2
        have h2c : 2 * ((extR c + 2) * c) + 1 ≤ aM c := by dsimp [aM]; linarith
        have hs := auxInlLe hc hφ (b₁ := ba) (b₂ := by_) ((eSum3 (b := x) (c := y)).trans
          ((add_le_add (add_le_add (edist_comm.trans_le hxa) (adjE1 hxy)) hdy).trans
            (by norm_cast; omega)))
        exact (SimpleGraph.edist_triangle.trans (add_le_add hs (ih by_ bb hdy hzb))).trans_eq
          (by simp only [Walk.length_cons]; push_cast; ring)
    have h3 := edist_comm.trans_le (auxToRep hc hφ v)
    have h2 := hmid T (aRep u) (aRep v) (by simp [aPsi]) (by simp [aPsi]); rw [← hT]
    exact ((eSum3 (M := auxG hc hφ P)).trans (add_le_add (add_le_add (auxToRep hc hφ u) h2)
      h3)).trans_eq (by push_cast; ring)
  · have hpos : ((2 * c * aM c : ℕ) : ℕ∞) ≠ 0 := by
      have : 0 < aM c := by dsimp only [aM]; omega
      norm_cast; nlinarith
    rw [edist_eq_top_of_not_reachable hr, ENat.mul_top hpos]; simp
private lemma aPsiQI (hc : 2 ≤ c) (hφ : IsQI G H φ c) :
    (auxG hc hφ P).IsNatGraphQuasiIsometry (sH' H φ P c)
      (4 * c * aM c - 1) (4 * c * aM c) (aPsi hc hφ P) := by
  have hM1 : 1 ≤ aM c := by dsimp only [aM]; omega
  have h2cM : 2 * c * aM c ≤ 4 * c * aM c - 1 := by
    have : 4 ≤ 2 * c * aM c := by nlinarith
    have : 4 * c * aM c = 2 * c * aM c + 2 * c * aM c := by ring
    omega
  have hM_le := (Nat.le_mul_of_pos_left (aM c) (by omega : 0 < 2 * c)).trans h2cM
  refine isNatGraphQuasiIsometry_iff.mpr ⟨fun u v _ ↦ ?_, fun u v _ ↦ ?_, fun y ↦ ?_⟩
  · exact (clm3 hc hφ u v).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM_le) bot_le).trans le_self_add)
  · exact (clm4 hc hφ u v).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2cM) bot_le) le_rfl)
  · obtain ⟨b, hyb⟩ := clm2XY hc hφ y.2
    have h1 : (extR c + 2) * c ≤ 4 * c * aM c := by
      have : 2 * ((extR c + 2) * c) ≤ aM c := by dsimp only [aM]; linarith
      exact (by omega : (extR c + 2) * c ≤ aM c).trans (Nat.le_mul_of_pos_left (aM c) (by omega))
    exact ⟨.inl b, (edist_comm.trans_le hyb).trans (Nat.cast_le.mpr h1)⟩

/-! ### 4. Combined weight `w`, indexed-path walks, and walk crossing splits -/

private noncomputable def cW (hc : 2 ≤ c) (hφ : IsQI G H φ c) (P : IndexedPath G I)
    (w' : Sym2 (SV H φ P c) → ℕ) (w₁ : Sym2 W → ℕ) (c₃ : ℕ) : Sym2 W → ℕ :=
  let _ := Classical.propDecidable
  Sym2.lift ⟨fun x y ↦ if hx : x ∈ sXY H φ P c then
      if hy : y ∈ sXY H φ P c then w' s(toSV hc hφ P x hx, toSV hc hφ P y hy) else c₃
    else if y ∈ sXY H φ P c then c₃ else w₁ s(x, y), fun x y ↦ by
    by_cases hx : x ∈ sXY H φ P c <;> by_cases hy : y ∈ sXY H φ P c <;>
      simp only [hx, hy, ↓reduceDIte, ↓reduceIte] <;> rw [Sym2.eq_swap]⟩
private lemma cW_XY (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c₃ : ℕ} {x y : W} (hx : x ∈ sXY H φ P c) (hy : y ∈ sXY H φ P c) :
    cW hc hφ P w' w₁ c₃ s(x, y) = w' s(toSV hc hφ P x hx, toSV hc hφ P y hy) := by
  simp only [cW, Sym2.lift_mk, dite_eq_left, hx, hy]
private lemma cW_Z (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c₃ : ℕ} {x y : W} (hx : x ∈ sZ H φ P c) (hy : y ∈ sZ H φ P c) :
    cW hc hφ P w' w₁ c₃ s(x, y) = w₁ s(x, y) := by
  classical
  have hx' : x ∉ sXY H φ P c := hx; have hy' : y ∉ sXY H φ P c := hy
  simp only [cW, Sym2.lift_mk, hx', hy', ↓reduceDIte, ↓reduceIte]
private lemma cW_X (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c₃ : ℕ} {x y : W}
    (hcross : (x ∈ sXY H φ P c ∧ y ∈ sZ H φ P c) ∨ (x ∈ sZ H φ P c ∧ y ∈ sXY H φ P c)) :
    cW hc hφ P w' w₁ c₃ s(x, y) = c₃ := by
  classical
  rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hy' : y ∉ sXY H φ P c := hy; simp only [cW, Sym2.lift_mk, hx, hy', ↓reduceDIte]
  · have hx' : x ∉ sXY H φ P c := hx
    simp only [cW, Sym2.lift_mk, hx', hy, ↓reduceDIte, ↓reduceIte]
private lemma cW_Zle (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c₃ : ℕ} (hw₁ : HasWeightSizeLe H w₁ c) :
    ∀ a b : W, H.Adj a b → a ∈ sZ H φ P c → b ∈ sZ H φ P c → cW hc hφ P w' w₁ c₃ s(a, b) ≤ c :=
  fun a b hab ha hb ↦ by rw [cW_Z hc hφ ha hb]; exact (hasWeightSizeLe_iff.mp hw₁) _ hab
private lemma cW_sz (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c' c₃ : ℕ} (hw' : HasWeightSizeLe (sH' H φ P c) w' c')
    (hw₁ : HasWeightSizeLe H w₁ c) (hc' : c' ≤ c₃) (hc3 : c ≤ c₃) :
    HasWeightSizeLe H (cW hc hφ P w' w₁ c₃) c₃ := by
  rw [hasWeightSizeLe_iff]; rintro ⟨x, y⟩ hadj
  by_cases hx : x ∈ sXY H φ P c <;> by_cases hy : y ∈ sXY H φ P c
  · rw [cW_XY hc hφ hx hy]; exact ((hasWeightSizeLe_iff.mp hw') _ hadj).trans hc'
  · rw [cW_X hc hφ (Or.inl ⟨hx, hy⟩)]
  · rw [cW_X hc hφ (Or.inr ⟨hx, hy⟩)]
  · rw [cW_Z hc hφ hx hy]; exact ((hasWeightSizeLe_iff.mp hw₁) _ hadj).trans hc3
private lemma sHWtLe (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c₃ : ℕ} (a b : SV H φ P c) :
    H.edistWeight (cW hc hφ P w' w₁ c₃) a.1.1 b.1.1 ≤ (sH' H φ P c).edistWeight w' a b := by
  rw [edistWeight_def (G := sH' H φ P c)]; refine le_iInf fun p ↦ ?_
  obtain ⟨q, -, hqw, -⟩ := walkLift H (fun v (_ : True) ↦ v.1.1) (fun _ _ h ↦ h) w'
    (cW hc hφ P w' w₁ c₃) (fun {x y} _ _ _ ↦ cW_XY hc hφ x.2 y.2) p (fun _ _ ↦ trivial)
  exact (H.edistWeight_le_natWeight _ q).trans_eq (congrArg Nat.cast hqw)
private lemma sh'WtWalk (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c₃ : ℕ} {a b : W} (p : H.Walk a b)
    (hp : ∀ z ∈ p.support, z ∈ sXY H φ P c) :
    (sH' H φ P c).edistWeight w' (toSV hc hφ P a (hp a p.start_mem_support))
      (toSV hc hφ P b (hp b p.end_mem_support)) ≤ p.natWeight (cW hc hφ P w' w₁ c₃) := by
  obtain ⟨q, -, hqw, -⟩ := walkLift (sH' H φ P c) (fun z hz ↦ toSV hc hφ P z hz)
    (fun _ _ h ↦ h) (cW hc hφ P w' w₁ c₃) w' (fun hx hy _ ↦ (cW_XY hc hφ hx hy).symm) p hp
  exact ((sH' H φ P c).edistWeight_le_natWeight w' q).trans_eq (congrArg Nat.cast hqw)
private lemma exWalkXY (hc : 2 ≤ c) (hφ : IsQI G H φ c) {w' : Sym2 (SV H φ P c) → ℕ}
    {w₁ : Sym2 W → ℕ} {c' c₃ m : ℕ} (hw' : HasWeightSizeLe (sH' H φ P c) w' c')
    {a b : SV H φ P c} (hab : (sH' H φ P c).edist a b ≤ m) :
    ∃ R : H.Walk a.1.1 b.1.1, (∀ z ∈ R.support, z ∈ sXY H φ P c) ∧
      R.natWeight (cW hc hφ P w' w₁ c₃) ≤ m * c' := by
  obtain ⟨S, hS⟩ := exWalk hab
  obtain ⟨R, -, hRw, hRs⟩ := walkLift H (fun v (_ : True) ↦ v.1.1) (fun _ _ h ↦ h) w'
    (cW hc hφ P w' w₁ c₃) (fun {x y} _ _ _ ↦ cW_XY hc hφ x.2 y.2) S (fun _ _ ↦ trivial)
  exact ⟨R, fun q hq ↦ let ⟨v, _, hv⟩ := hRs q hq; hv ▸ v.2,
    hRw.symm ▸ (S.natWeight_le_mul_length (hasWeightSizeLe_iff.mp hw')).trans
      ((Nat.mul_le_mul_left c' hS).trans_eq (by ring))⟩
private lemma exIPWalk (Q : IndexedPath H K) (hK : IsIntInterval K) (w : Sym2 W → ℕ) :
    ∀ (n : ℕ) (a b : ℤ) (ha : a ∈ K) (hb : b ∈ K), b - a = n →
      ∃ p : H.Walk (Q.vert ⟨a, ha⟩) (Q.vert ⟨b, hb⟩),
        p.natWeight w = Q.segmentWeight w a b ∧ ∀ z ∈ p.support, ∃ t : K, z = Q.vert t
  | 0, a, b, ha, hb, _ => by
    obtain rfl : a = b := by omega
    exact ⟨.nil, by simp, fun z hz ↦ ⟨⟨a, ha⟩, by simpa using hz⟩⟩
  | n + 1, a, b, ha, hb, _ => by
    have ha1 : a + 1 ∈ K := hK.mem_of_le ha hb (by omega) (by omega)
    obtain ⟨q, hqw, hqs⟩ := exIPWalk Q hK w n (a + 1) b ha1 hb (by omega)
    refine ⟨.cons (Q.adj_succ ha ha1) q, by rw [Walk.natWeight_cons, hqw,
      ← Q.segmentWeight_add_one w ha ha1, Q.segmentWeight_add w (by omega) (by omega)],
      fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun e ↦ ⟨⟨a, ha⟩, e⟩) (hqs z)
private lemma firstAorB (P : IndexedPath G I) (c : ℕ) :
    ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ sB P c) ∨ x ∈ sA P c ∨
      ∃ (b₁ a₁ : V) (p₁ : G.Walk x b₁) (_ : G.Adj b₁ a₁) (p₂ : G.Walk a₁ y),
        b₁ ∈ sB P c ∧ a₁ ∈ sA P c ∧ (∀ z ∈ p₁.support, z ∈ sB P c) ∧
        p₁.length + 1 + p₂.length = p.length
  | x, _, .nil => by_cases (fun hx : x ∈ sA P c ↦ Or.inr (Or.inl hx)) fun hx ↦
    Or.inl fun z hz ↦ by simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
  | x, _, .cons (v := z) h q => by
    by_cases hx : x ∈ sA P c; · exact Or.inr (Or.inl hx)
    rcases firstAorB P c q with hqB | hzA | ⟨b₁, a₁, q₁, hadj, q₂, hb₁, ha₁, hq₁, hlen⟩
    · exact Or.inl fun w hw ↦ by
        rw [Walk.support_cons, List.mem_cons] at hw; exact hw.elim (· ▸ hx) (hqB w)
    · exact Or.inr (Or.inr ⟨x, z, .nil, h, q, hx, hzA, fun w hw ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hx,
        by simp [Walk.length_cons]; omega⟩)
    · exact Or.inr (Or.inr ⟨b₁, a₁, .cons h q₁, hadj, q₂, hb₁, ha₁, fun w hw ↦ by
        rw [Walk.support_cons, List.mem_cons] at hw; exact hw.elim (· ▸ hx) (hq₁ w),
        by simp [Walk.length_cons]; omega⟩)
private noncomputable def xCnt (S : Set W) : ∀ {x y : W}, H.Walk x y → ℕ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ q =>
    let _ := Classical.propDecidable
    (if (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S) then 1 else 0) + xCnt S q
private lemma xCnt_app (S : Set W) : ∀ {x y z : W} (p : H.Walk x y) (q : H.Walk y z),
    xCnt S (p.append q) = xCnt S p + xCnt S q
  | _, _, _, .nil, _ => by simp [xCnt]
  | _, _, _, .cons _ p, q => by simp [Walk.cons_append, xCnt, xCnt_app S p q, add_assoc]
private lemma xCnt_rev (S : Set W) : ∀ {x y : W} (p : H.Walk x y), xCnt S p.reverse = xCnt S p
  | _, _, .nil => rfl
  | x, _, .cons (v := y) _ q => by
    rw [Walk.reverse_cons, xCnt_app, xCnt_rev S q]
    dsimp only [xCnt]; split_ifs with h1 h2 h2 <;> [omega; tauto; tauto; omega]
private lemma xCnt_zero (S P : Set W) (hP : P ⊆ S ∨ P ⊆ Sᶜ) :
    ∀ {x y : W} (p : H.Walk x y), (∀ z ∈ p.support, z ∈ P) → xCnt S p = 0
  | _, _, .nil, _ => rfl
  | x, _, .cons (v := y) _ q, hp => by
    dsimp only [xCnt]; have hx := hp x (by simp); have hy := hp y (by simp)
    have ih := xCnt_zero S P hP q fun z hz ↦ hp z (by simp [hz])
    split_ifs with h
    · exact hP.elim (fun h1 ↦ absurd (h1 hx) (by tauto)) (fun h2 ↦ absurd (h2 hx) (by tauto))
    · exact Nat.zero_add _ ▸ ih
private lemma allMemOrNot (S : Set W) : ∀ {x y : W} (p : H.Walk x y),
    xCnt S p = 0 → (∀ z ∈ p.support, z ∈ S) ∨ (∀ z ∈ p.support, z ∉ S)
  | x, _, .nil, _ => by by_cases hx : x ∈ S <;> [left; right] <;> simpa using hx
  | x, _, .cons (v := y) _ q, hp => by
    dsimp only [xCnt] at hp; split_ifs at hp with h; · omega
    refine (allMemOrNot S q (by omega)).imp (fun hS z hz ↦ ?_) (fun hSc z hz ↦ ?_)
    · rw [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun e ↦ e ▸ by_contra fun hx ↦ h (Or.inr ⟨hx, hS y q.start_mem_support⟩))
        (hS z)
    · rw [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun e hx ↦ h (Or.inl ⟨e ▸ hx, hSc y q.start_mem_support⟩)) (hSc z)
private lemma splitCross (S : Set W) (w : Sym2 W → ℕ) :
    ∀ {u v : W} (p : H.Walk u v), 0 < xCnt S p →
      ∃ (x y : W) (p₁ : H.Walk u x) (_ : H.Adj x y) (p₂ : H.Walk y v),
        ((x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S)) ∧
        p₁.natWeight w + w s(x, y) + p₂.natWeight w = p.natWeight w ∧
        xCnt S p₁ + 1 + xCnt S p₂ = xCnt S p
  | _, _, .nil, hp => by simp [xCnt] at hp
  | a, _, .cons (v := b) h q, hp => by
    dsimp only [xCnt] at hp; split_ifs at hp with hcr
    · refine ⟨a, b, .nil, h, q, hcr, by simp, ?_⟩; dsimp only [xCnt]; split_ifs; simp
    · obtain ⟨x, y, q₁, hadj, q₂, hprop, hwt, hcnt⟩ := splitCross S w q (by omega)
      refine ⟨x, y, .cons h q₁, hadj, q₂, hprop, by simp [Walk.natWeight_cons]; omega, ?_⟩
      dsimp only [xCnt]; split_ifs; omega

end Helpers

/-! ### 5. Main theorems `usegeo_general` and `usegeo` (`as2.tex` Theorem 3.1) -/

/-- Parameter-aligned global weight-extension theorem (`as2.tex`, Theorem `usegeo`, without the
unused nonemptiness and cofinality assumptions on `I` and `J`, matching `fixgeo`'s outputs). -/
theorem usegeo_general {C_class : ∀ {W : Type u}, SimpleGraph W → Prop} {κ : ℕ → ℕ}
    (hhered : IsHereditaryClass C_class) (hbound : IsAdditiveBounder.{u, v} C_class κ)
    (c : ℕ) (hc : 2 ≤ c) :
    ∃ c₀ : ℕ, ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W}
      {I K J : Set ℤ} (P : IndexedPath G I) (Q : IndexedPath H K) (hJI : J ⊆ I) (k : J → K)
      (w₁ : Sym2 W → ℕ),
      G.IsNatGraphQuasiIsometry H (c - 1) c φ →
      IsIndexedGeodesic P →
      StrictMono (fun j : J ↦ (k j).1) →
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) →
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ c) →
      (∀ i : I, ∃ j : J, (j.1 - i.1).natAbs ≤ c ∧ H.edist (φ (P.vert i)) (Q.vert (k j)) < c) →
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ c) →
      HasWeightSizeLe H w₁ c →
      IsWeightedPathGeodesic w₁ Q →
      (∀ ⦃i j : J⦄, i.1 ≤ j.1 →
        H.edistWeight w₁ (Q.vert (k i)) (Q.vert (k j)) = (j.1 - i.1).natAbs) →
      C_class (H.induce {v : W | (c : ℕ∞) < H.vertexSetEdist {v} (Set.range (φ ∘ P.vert))}) →
      ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w c₀ ∧ G.IsWeightedGraphQuasiIsometry H w 1 c₀ φ := by
  let r := extR c; let M := aM c; let C_F := 4 * c * M; let c' := max (κ C_F) 1
  let c₂ := max (2 * (r + 2) * c ^ 2 + 2 * (r + 2) * c * c' + c') (4 * (r + 3) * c ^ 2)
  let c₃ := c₂ + c * (2 * (r + 2) * c + 2) + (r + 2) * c * c' + (r + 2) * c ^ 2
  let c₀ := max (max ((r + 2) * c ^ 2) ((r + 2) * c * c'))
    (max c₂ (4 * c * c' + 2 * c ^ 2 + 2 * r + 2 * c * r * c₃))
  refine ⟨c₀, fun {V W G H φ I K J} P Q hJI k w₁ hφ hP hk_mono _ _ hIJ_close hQK_close
    hw₁_size hQ_wgeo hQ_kdist hfarC ↦ ?_⟩
  have hsubC : C_class (sH' H φ P c) :=
    (isHereditaryClass_iff C_class).mp hhered (H.induce (sFar H φ P c)) _ hfarC
  have hCF_pos : 1 ≤ C_F := Nat.mul_pos (by omega) (by dsimp [C_F, M, aM]; omega)
  obtain ⟨w', hw'_size, hw'_qi⟩ :=
    (isAdditiveBounder_iff C_class κ).mp hbound C_F hCF_pos hsubC (aPsiQI hc hφ)
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hw' : HasWeightSizeLe (sH' H φ P c) w' c' := hw'_size.mono (le_max_left _ _)
  have hw'_qi' : (auxG hc hφ P).IsWeightedGraphQuasiIsometry (sH' H φ P c) w' 1 c'
      (aPsi hc hφ P) := hw'_qi.mono le_rfl (le_max_left _ _)
  have hc2_xy : 2 * (r + 2) * c ^ 2 + 2 * (r + 2) * c * c' + c' ≤ c₂ := le_max_left _ _
  have hc_c2 : c ≤ c₂ := ((Nat.le_mul_self c).trans (Nat.le_mul_of_pos_left _
    (by omega : 0 < 4 * (r + 3))) |>.trans_eq (by ring)).trans (le_max_right _ _)
  have hc2_c3 : c₂ ≤ c₃ := by dsimp [c₃]; omega
  have hc3_pos : 1 ≤ c₃ := (by omega : 1 ≤ c).trans (hc_c2.trans hc2_c3)
  have hr_ge : 1 ≤ 2 * c * r := by
    dsimp [r, extR]; exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hc3_le_c0 : c₃ ≤ c₀ := ((Nat.le_mul_of_pos_left c₃ hr_ge).trans (by omega :
    2 * c * r * c₃ ≤ 4 * c * c' + 2 * c ^ 2 + 2 * r + 2 * c * r * c₃)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let w := cW hc hφ P w' w₁ c₃
  have hw_size3 : HasWeightSizeLe H w c₃ := cW_sz hc hφ hw' hw₁_size
    (((Nat.le_add_left c' _).trans hc2_xy).trans hc2_c3) (hc_c2.trans hc2_c3)
  have hmemZ : ∀ {z : W}, H.vertexSetEdist {z} (Set.range (φ ∘ P.vert)) ≤ c → z ∈ sZ H φ P c :=
    fun hz hxy ↦ absurd (farXY hc hφ hxy) (not_lt.mpr hz)
  have hclaim5 : ∀ i j : I, H.edistWeight w (φ (P.vert i)) (φ (P.vert j)) ≤
      (((j.1 - i.1).natAbs + 2 * c ^ 2 : ℕ) : ℕ∞) := fun i j ↦ by
    have hpi : ∀ r' : I, ∀ j' : J, H.edist (φ (P.vert r')) (Q.vert (k j')) < c →
        H.edistWeight w (φ (P.vert r')) (Q.vert (k j')) ≤ ((c * (c - 1) : ℕ) : ℕ∞) := by
      intro r' j' hrj; have hr := reachable_of_edist_ne_top (hrj.trans_le le_top).ne
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hplen : p.length ≤ c - 1 :=
        Nat.le_pred_of_lt (hp ▸ Nat.cast_lt.mp (hr.coe_dist_eq_edist.symm ▸ hrj))
      have hpZ : ∀ z ∈ p.support, z ∈ sZ H φ P c := fun z hz ↦ by
        obtain ⟨m, _, h1, _⟩ := walkSplit p hz
        exact hmemZ ((H.vertexSetEdist_le_edist (Y := Set.range (φ ∘ P.vert)) (Set.mem_singleton _)
          ⟨r', rfl⟩).trans ((H.edist_comm.trans_le h1).trans (Nat.cast_le.mpr (by omega))))
      exact (H.edistWeight_le_natWeight w p).trans (Nat.cast_le.mpr
        ((wtLeSup (cW_Zle hc hφ hw₁_size) p hpZ).trans (Nat.mul_le_mul_left c hplen)))
    have hQ_sub : ∀ a b : J, a.1 ≤ b.1 →
        H.edistWeight w (Q.vert (k a)) (Q.vert (k b)) ≤ (((b.1 - a.1).natAbs : ℕ) : ℕ∞) := by
      intro a b hab; obtain ⟨hK_int, hK_geo⟩ := isWeightedPathGeodesic_iff.mp hQ_wgeo
      have hkab : (k a).1 ≤ (k b).1 := hk_mono.monotone hab
      obtain ⟨q, hq_w1, hq_sup⟩ := exIPWalk Q hK_int w₁ ((k b).1 - (k a).1).toNat
        (k a).1 (k b).1 (k a).2 (k b).2 (by omega)
      have hqZ : ∀ z ∈ q.support, z ∈ sZ H φ P c := fun z hz ↦ by
        obtain ⟨t, rfl⟩ := hq_sup z hz; obtain ⟨j₀, hj₀⟩ := hQK_close t
        exact hmemZ ((H.vertexSetEdist_le_edist (Y := Set.range (φ ∘ P.vert))
          (Set.mem_singleton _) ⟨⟨j₀.1, hJI j₀.2⟩, rfl⟩).trans hj₀)
      exact (H.edistWeight_le_natWeight w q).trans_eq (by
        rw [wtCongr (fun _ _ _ ha hb ↦ cW_Z hc hφ ha hb) q hqZ, hq_w1]
        exact (hK_geo hkab).symm.trans (hQ_kdist hab))
    obtain ⟨i', hi'1, hi'2⟩ := hIJ_close i; obtain ⟨j', hj'1, hj'2⟩ := hIJ_close j
    have hmid : H.edistWeight w (Q.vert (k i')) (Q.vert (k j')) ≤
        (((j'.1 - i'.1).natAbs : ℕ) : ℕ∞) := by
      rcases le_total i'.1 j'.1 with hij | hji; · exact hQ_sub i' j' hij
      rw [H.edistWeight_comm, show (j'.1 - i'.1).natAbs = (i'.1 - j'.1).natAbs by omega]
      exact hQ_sub j' i' hji
    have hji' : (j'.1 - i'.1).natAbs ≤ (j.1 - i.1).natAbs + 2 * c := by omega
    have hmul : c * (c - 1) + c = c ^ 2 := by zify [show 1 ≤ c by omega]; ring
    exact (wSum3 w).trans ((add_le_add (add_le_add (hpi i i' hi'2) hmid)
      ((H.edistWeight_comm w _ _).trans_le (hpi j j' hj'2))).trans (by norm_cast; omega))
  have hadj_BA : ∀ {b a : V}, b ∈ sB P c → G.Adj b a →
      H.edistWeight w (φ b) (φ a) ≤ ((c' * (2 * c - 1) : ℕ) : ℕ∞) := fun {b a} hb hadj ↦ by
    have hG1 := adjE1 hadj
    obtain ⟨S, hS⟩ := exWalk ((hEdG hφ hG1).trans (Nat.cast_le.mpr (by omega)) :
      H.edist (φ b) (φ a) ≤ ((2 * c - 1 : ℕ) : ℕ∞))
    have hS_supp : ∀ z ∈ S.support, z ∈ sXY H φ P c := fun z hz ↦ by
      by_cases hzX : z ∈ sX φ P c; · exact Or.inl hzX
      obtain ⟨m, _, hzb, hza⟩ := walkSplit S hz; rw [H.edist_comm] at hzb hza
      refine Or.inr ⟨hzX, (H.vertexSetEdist_le_edist (Y := sX φ P c) (Set.mem_singleton _)
        ⟨b, hb, rfl⟩).trans (hzb.trans ?_)⟩
      rw [vertexSetEdist_singleton_left]; refine le_iInf₂ fun _ ⟨i, hq⟩ ↦ ?_; rw [← hq]
      have ha_ext : ∀ j : I, (extR c : ℕ∞) ≤ G.edist a (P.vert j) := fun j ↦
        Order.le_of_lt_add_one (((not_le.mp (show ¬ _ ≤ _ from hb)).trans_le
          (G.vertexSetEdist_le_edist (Set.mem_singleton _) (Set.mem_range_self j))).trans_le
          ((G.edist_triangle.trans (add_le_add hG1 le_rfl)).trans_eq (add_comm _ _)))
      have htri := (edGeGt hc hφ ha_ext i).trans
        (H.edist_triangle.trans (add_le_add hza le_rfl))
      exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top _)).mp
        ((by norm_cast; omega : ((S.length - m : ℕ) : ℕ∞) + m ≤ ((2 * c + 4 : ℕ) : ℕ∞)).trans
          htri)
    exact (sHWtLe hc hφ _ _).trans (((sH' H φ P c).edistWeight_le_mul_edist_of_pos hc'1
      (hasWeightSizeLe_iff.mp hw') _ _).trans ((mul_le_mul_of_nonneg_left
        ((sh'EdWalk hc hφ S hS_supp).trans (Nat.cast_le.mpr hS)) bot_le).trans_eq
        (by push_cast; ring)))
  have hclaim7 : ∀ {a₁ a₂ : V} (T : H.Walk (φ a₁) (φ a₂)), (∀ z ∈ T.support, z ∈ sZ H φ P c) →
      G.edist a₁ a₂ ≤ ((T.natWeight w + 4 * (r + 3) * c ^ 2 : ℕ) : ℕ∞) := fun T hTZ ↦ by
    have hT_eq : T.natWeight w₁ = T.natWeight w :=
      (wtCongr (fun _ _ _ ha hb ↦ cW_Z hc hφ ha hb) T hTZ).symm
    have hZ_end : ∀ {a : V}, φ a ∈ sZ H φ P c → ∃ (i : I) (j : J), (j.1 - i.1).natAbs ≤ c ∧
        G.edist a (P.vert i) ≤ (((r + 2) * c ^ 2 : ℕ) : ℕ∞) ∧
        H.edistWeight w₁ (φ a) (Q.vert (k j)) ≤ (((r + 3) * c ^ 2 : ℕ) : ℕ∞) := fun {a} haZ ↦ by
      obtain ⟨i, p, hp_len, _⟩ := clm2Z hc hφ haZ; obtain ⟨j, hj1, hj2⟩ := hIJ_close i
      have hH_ap : H.edist (φ a) (φ (P.vert i)) ≤ (((r + 2) * c : ℕ) : ℕ∞) :=
        (H.edist_le p).trans (Nat.cast_le.mpr hp_len)
      have hH_aj : H.edist (φ a) (Q.vert (k j)) ≤ (((r + 3) * c : ℕ) : ℕ∞) :=
        H.edist_triangle.trans ((add_le_add hH_ap hj2.le).trans_eq (by push_cast; ring))
      exact ⟨i, j, hj1, gEdSq (by omega : 1 ≤ r + 2) hφ hH_ap,
        (H.edistWeight_le_mul_edist_of_pos (by omega) (hasWeightSizeLe_iff.mp hw₁_size) _ _
          ).trans ((mul_le_mul_of_nonneg_left hH_aj bot_le).trans_eq (by push_cast; ring))⟩
    obtain ⟨i₁, j₁, hj₁_abs, hG₁, hW₁⟩ := hZ_end (hTZ _ T.start_mem_support)
    obtain ⟨i₂, j₂, hj₂_abs, hG₂, hW₂⟩ := hZ_end (hTZ _ T.end_mem_support)
    have hQ_dist : H.edistWeight w₁ (Q.vert (k j₁)) (Q.vert (k j₂)) =
        (((j₂.1 - j₁.1).natAbs : ℕ) : ℕ∞) := by
      rcases le_total j₁.1 j₂.1 with h12 | h21; · exact hQ_kdist h12
      rw [H.edistWeight_comm, show (j₂.1 - j₁.1).natAbs = (j₁.1 - j₂.1).natAbs by omega]
      exact hQ_kdist h21
    have hj₁₂ : (j₂.1 - j₁.1).natAbs ≤ T.natWeight w + 2 * (r + 3) * c ^ 2 := Nat.cast_le.mp
      (hQ_dist ▸ (wSum3 w₁).trans ((add_le_add (add_le_add ((H.edistWeight_comm w₁ _ _).trans_le
        hW₁) (H.edistWeight_le_natWeight w₁ T)) hW₂).trans_eq (by rw [hT_eq]; push_cast; ring)))
    have hij₁₂ : (i₂.1 - i₁.1).natAbs ≤ (j₂.1 - j₁.1).natAbs + 2 * c := by omega
    have hc_sq : 2 * c ≤ 2 * c ^ 2 :=
      (Nat.mul_le_mul_left 2 (Nat.le_mul_self c)).trans_eq (by ring)
    have h4 : 4 * (r + 3) * c ^ 2 =
        (r + 2) * c ^ 2 + (r + 2) * c ^ 2 + 2 * (r + 3) * c ^ 2 + 2 * c ^ 2 := by ring
    exact eSum3.trans ((add_le_add (add_le_add hG₁ (le_of_eq
      ((isIndexedGeodesic_iff.mp hP).2 i₁ i₂))) (G.edist_comm.trans_le hG₂)).trans
      (by norm_cast; omega))
  have hallB : ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ sB P c) →
      H.edistWeight w (φ x) (φ y) ≤ (p.length : ℕ∞) + c' := fun p hp ↦ by
    obtain ⟨q, hql, -⟩ := walkLift (auxG hc hφ P) (fun z hz ↦ (.inl ⟨z, hz⟩ : AV hc hφ P))
      (fun _ _ h ↦ h) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ ↦ rfl) p hp
    have hF_le : (auxG hc hφ P).edist (.inl ⟨_, hp _ p.start_mem_support⟩)
        (.inl ⟨_, hp _ p.end_mem_support⟩) ≤ p.length :=
      ((auxG hc hφ P).edist_le q).trans_eq (congrArg Nat.cast hql)
    have hqi := (isWeightedGraphQuasiIsometry_iff.mp hw'_qi').1 _ _
      (hF_le.trans_lt (ENat.natCast_lt_top p.length))
    rw [Nat.cast_one, one_mul] at hqi
    exact (sHWtLe hc hφ _ _).trans (hqi.trans (add_le_add hF_le le_rfl))
  have hprefixA : ∀ {x y : V} (p : G.Walk x y), (∀ z ∈ p.support, z ∈ sB P c) ∨
      ∃ (a : V) (p₂ : G.Walk a y), a ∈ sA P c ∧ p₂.length ≤ p.length ∧
        H.edistWeight w (φ x) (φ a) ≤
          ((p.length - p₂.length : ℕ) : ℕ∞) + ((2 * c * c' : ℕ) : ℕ∞) := fun p ↦ by
    rcases firstAorB P c p with hpB | hxA | ⟨b₁, a₁, p₁, hadj, p₂, _, ha₁, hp₁, hlen⟩
    · exact Or.inl hpB
    · exact Or.inr ⟨_, p, hxA, le_rfl, by simp⟩
    · refine Or.inr ⟨a₁, p₂, ha₁, by omega, ?_⟩
      have hsum_c : c' + c' * (2 * c - 1) = 2 * c * c' := by zify [show 1 ≤ 2 * c by omega]; ring
      exact (H.edistWeight_triangle w _ _ _).trans ((add_le_add (hallB p₁ hp₁)
        (hadj_BA (hp₁ b₁ p₁.end_mem_support) hadj)).trans (by norm_cast; omega))
  have hclaim8 : ∀ (n : ℕ) {u v : V} (T : H.Walk (φ u) (φ v)),
      xCnt (sXY H φ P c) T = n → G.edist u v ≤ ((T.natWeight w + c₂ : ℕ) : ℕ∞) := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro u v T hn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rcases allMemOrNot (sXY H φ P c) T hn with hTXY | hTZ
      · have huXY := hTXY (φ u) T.start_mem_support; have hvXY := hTXY (φ v) T.end_mem_support
        obtain ⟨b₁, hsub₁⟩ := clm2XY hc hφ huXY; obtain ⟨b₂, hsub₂⟩ := clm2XY hc hφ hvXY
        have hG₁ := gEdSq (by omega : 1 ≤ r + 2) hφ ((edLeSH' _ _).trans hsub₁)
        have hG₂ := G.edist_comm.trans_le
          (gEdSq (by omega : 1 ≤ r + 2) hφ ((edLeSH' _ _).trans hsub₂))
        have hbw : ∀ {a b : SV H φ P c}, (sH' H φ P c).edist a b ≤ ((r + 2) * c : ℕ) →
            (sH' H φ P c).edistWeight w' a b ≤ (((r + 2) * c * c' : ℕ) : ℕ∞) := fun hab ↦
          ((sH' H φ P c).edistWeight_le_mul_edist_of_pos hc'1
            (hasWeightSizeLe_iff.mp hw') _ _).trans
            ((mul_le_mul_of_nonneg_left hab bot_le).trans_eq (by push_cast; ring))
        have hsub_b : (sH' H φ P c).edistWeight w' (aPsi hc hφ P (.inl b₁))
            (aPsi hc hφ P (.inl b₂)) ≤ ((T.natWeight w + 2 * (r + 2) * c * c' : ℕ) : ℕ∞) :=
          (wSum3 w').trans ((add_le_add (add_le_add (((sH' H φ P c).edistWeight_comm w' _ _
            ).trans_le (hbw hsub₁)) (sh'WtWalk hc hφ (w₁ := w₁) (c₃ := c₃) T hTXY))
              (hbw hsub₂)).trans_eq (by push_cast; ring))
        have hqi := (isWeightedGraphQuasiIsometry_iff.mp hw'_qi').2.1
          (.inl b₁) (.inl b₂) (hsub_b.trans_lt (ENat.natCast_lt_top _))
        rw [Nat.cast_one, one_mul] at hqi
        have hmul : (r + 2) * c ^ 2 + (r + 2) * c ^ 2 = 2 * (r + 2) * c ^ 2 := by ring
        exact eSum3.trans ((add_le_add (add_le_add hG₁ ((gLeAux b₁ b₂).trans (hqi.trans
          (add_le_add hsub_b le_rfl)))) hG₂).trans (by norm_cast; omega))
      · exact (hclaim7 T hTZ).trans (Nat.cast_le.mpr (by omega))
    · obtain ⟨x, y, T₁, hadj, T₂, hprop, hwt_split, hcnt_split⟩ :=
        splitCross (sXY H φ P c) w T (hn.symm ▸ hnpos)
      have hw_edge : w s(x, y) = c₃ := cW_X hc hφ hprop
      have hstep : ∀ {u' v' : V} {px pz : W} (S₁ : H.Walk (φ u') px) (S₂ : H.Walk pz (φ v')),
          px ∈ sXY H φ P c → pz ∈ sZ H φ P c → H.Adj px pz →
          xCnt (sXY H φ P c) S₁ + 1 + xCnt (sXY H φ P c) S₂ = n →
          S₁.natWeight w + c₃ + S₂.natWeight w = T.natWeight w →
          G.edist u' v' ≤ ((T.natWeight w + c₂ : ℕ) : ℕ∞) :=
        fun S₁ S₂ hpXY hpZ hp_adj hcnt_eq hwt_eq ↦ by
        obtain ⟨b, hsub_b⟩ := clm2XY hc hφ hpXY
        obtain ⟨i, R_z, hRz_len, hRz_Z⟩ := clm2Z hc hφ hpZ
        obtain ⟨R_xy, hRxy_supp, hRxy_wt⟩ := exWalkXY hc hφ (w₁ := w₁) (c₃ := c₃) hw' hsub_b
        have hRxy_wt' : R_xy.natWeight w ≤ (r + 2) * c * c' := hRxy_wt
        have hRz_wt : R_z.natWeight w ≤ (r + 2) * c ^ 2 :=
          (wtLeSup (cW_Zle hc hφ hw₁_size) R_z hRz_Z).trans
            ((Nat.mul_le_mul_left c hRz_len).trans_eq (by ring))
        have hH_bi : H.edist (φ b.1) (φ (P.vert i)) ≤ ((2 * (r + 2) * c + 1 : ℕ) : ℕ∞) :=
          eSum3.trans ((add_le_add (add_le_add
            (H.edist_comm.trans_le ((edLeSH' _ _).trans hsub_b))
            (adjE1 hp_adj)) ((H.edist_le R_z).trans (Nat.cast_le.mpr hRz_len))).trans_eq
            (by push_cast; ring))
        have h1 : (c - 1) * (2 * (r + 2) * c + 1) ≤ c * (2 * (r + 2) * c + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : c * (2 * (r + 2) * c + 1) + c = c * (2 * (r + 2) * c + 2) := by ring
        have hG_bi : G.edist b.1 (P.vert i) ≤ ((c * (2 * (r + 2) * c + 2) : ℕ) : ℕ∞) :=
          (gEdH hφ hH_bi).trans (Nat.cast_le.mpr (by omega))
        let R₁ := S₁.append R_xy; let R₂ := R_z.reverse.append S₂
        have hC1 : xCnt (sXY H φ P c) R₁ < n := by
          rw [xCnt_app, xCnt_zero _ (sXY H φ P c) (Or.inl Set.Subset.rfl) R_xy hRxy_supp]; omega
        have hC2 : xCnt (sXY H φ P c) R₂ < n := by
          rw [xCnt_app, xCnt_zero _ (sZ H φ P c) (Or.inr Set.Subset.rfl)
            R_z.reverse fun q hq ↦ hRz_Z q (by simpa using hq)]; omega
        have hRwt : R₁.natWeight w + R₂.natWeight w + c₃ ≤
            T.natWeight w + (r + 2) * c * c' + (r + 2) * c ^ 2 := by
          dsimp [R₁, R₂]; simp only [Walk.natWeight_append, Walk.natWeight_reverse]; omega
        exact eSum3.trans ((add_le_add (add_le_add (ih _ hC1 R₁ rfl) hG_bi)
          (ih _ hC2 R₂ rfl)).trans (by norm_cast; omega))
      rcases hprop with ⟨hxXY, hyZ⟩ | ⟨hxZ, hyXY⟩
      · exact hstep T₁ T₂ hxXY hyZ hadj (hn ▸ hcnt_split) (hw_edge ▸ hwt_split)
      · rw [G.edist_comm]; exact hstep T₂.reverse T₁.reverse hyXY hxZ hadj.symm
          (by rw [xCnt_rev, xCnt_rev]; omega) (by simp only [Walk.natWeight_reverse]; omega)
  have ha_p_bd : ∀ a ∈ sA P c, ∃ i : I, G.edist a (P.vert i) ≤ r ∧
      H.edistWeight w (φ a) (φ (P.vert i)) ≤ ((c * r * c₃ : ℕ) : ℕ∞) := fun a ha ↦ by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := setEdSing.mp ha
    have hr_c : c ≤ r := by
      dsimp [r, extR]
      exact (show c ≤ 2 * c by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmul : (c - 1) * r + c ≤ c * r := by
      have : (c - 1) * r + r = c * r := by zify [show 1 ≤ c by omega]; ring
      omega
    exact ⟨i, hi, (H.edistWeight_le_mul_edist_of_pos hc3_pos
        (hasWeightSizeLe_iff.mp hw_size3) _ _).trans
      ((mul_le_mul_of_nonneg_left ((hEdG hφ hi).trans (Nat.cast_le.mpr hmul)) bot_le).trans_eq
        (by push_cast; ring))⟩
  refine ⟨w, hw_size3.mono hc3_le_c0, isWeightedGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro u v huv; rw [Nat.cast_one, one_mul]; have hr_uv := reachable_of_edist_ne_top huv.ne
    obtain ⟨T, hT⟩ := hr_uv.exists_walk_length_eq_dist; rw [← hr_uv.coe_dist_eq_edist, ← hT]
    refine (?_ : H.edistWeight w (φ u) (φ v) ≤ (T.length : ℕ∞) +
      ((4 * c * c' + 2 * c ^ 2 + 2 * r + 2 * c * r * c₃ : ℕ) : ℕ∞)).trans
      (add_le_add le_rfl (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))))
    rcases hprefixA T with hTB | ⟨a₁, p₂, ha₁, hp₂_le, hu_a₁⟩
    · have : c' ≤ 4 * c * c' := Nat.le_mul_of_pos_left c' (by omega)
      exact (hallB T hTB).trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))
    · rcases hprefixA p₂.reverse with hp₂B | ⟨a₂, q₂, ha₂, hq₂_le, hv_a₂⟩
      · exact absurd ha₁ (hp₂B a₁ p₂.reverse.end_mem_support)
      · have hq₂_len : q₂.length ≤ p₂.length := by simpa using hq₂_le
        have hv_a₂' : H.edistWeight w (φ a₂) (φ v) ≤
            ((p₂.length - q₂.length : ℕ) : ℕ∞) + ((2 * c * c' : ℕ) : ℕ∞) := by
          rw [H.edistWeight_comm]; simpa using hv_a₂
        obtain ⟨i₁, hi₁, ha₁_p⟩ := ha_p_bd a₁ ha₁; obtain ⟨i₂, hi₂, ha₂_p⟩ := ha_p_bd a₂ ha₂
        have hG_p₁₂ : G.edist (P.vert i₁) (P.vert i₂) ≤ ((q₂.length + 2 * r : ℕ) : ℕ∞) :=
          eSum3.trans ((add_le_add (add_le_add (G.edist_comm.trans_le hi₁)
            (by simpa using G.edist_le q₂.reverse)) hi₂).trans_eq (by push_cast; ring))
        have hidx : (i₂.1 - i₁.1).natAbs ≤ q₂.length + 2 * r :=
          Nat.cast_le.mp ((isIndexedGeodesic_iff.mp hP).2 i₁ i₂ ▸ hG_p₁₂)
        have hp₁₂ := hclaim5 i₁ i₂
        have h2j : c * r * c₃ + c * r * c₃ = 2 * c * r * c₃ := by ring
        have h4cc : 2 * c * c' + 2 * c * c' = 4 * c * c' := by ring
        have ha₁₂ : H.edistWeight w (φ a₁) (φ a₂) ≤
            ((q₂.length + 2 * r + 2 * c ^ 2 + 2 * c * r * c₃ : ℕ) : ℕ∞) :=
          (wSum3 w).trans ((add_le_add (add_le_add ha₁_p hp₁₂)
            ((H.edistWeight_comm w _ _).trans_le ha₂_p)).trans (by norm_cast; omega))
        exact (wSum3 w).trans ((add_le_add (add_le_add hu_a₁ ha₁₂) hv_a₂').trans
          (by norm_cast; omega))
  · intro u v huv; rw [Nat.cast_one, one_mul]
    obtain ⟨T, _, hT⟩ :=
      (edistWeight_lt_top_iff.mp huv).exists_isPath_natWeight_eq_edistWeight (w := w)
    have h8 := hclaim8 (xCnt (sXY H φ P c) T) T rfl; push_cast at h8; rw [hT] at h8
    exact h8.trans
      (add_le_add le_rfl (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))))
  · intro v; by_cases hv : v ∈ sXY H φ P c
    · obtain ⟨b, hsub⟩ := clm2XY hc hφ hv
      obtain ⟨R_xy, -, hRxy_wt⟩ :=
        exWalkXY hc hφ (w₁ := w₁) (c₃ := c₃) hw' (edist_comm.trans_le hsub)
      exact ⟨b.1, (H.edistWeight_le_natWeight w R_xy).trans
        (Nat.cast_le.mpr (hRxy_wt.trans ((le_max_right _ _).trans (le_max_left _ _))))⟩
    · obtain ⟨i, R_z, hRz_len, hRz_Z⟩ := clm2Z hc hφ (hv : v ∈ sZ H φ P c)
      refine ⟨P.vert i, (H.edistWeight_le_natWeight w R_z.reverse).trans (Nat.cast_le.mpr ?_)⟩
      rw [Walk.natWeight_reverse]
      exact ((wtLeSup (cW_Zle hc hφ hw₁_size) R_z hRz_Z).trans
        ((Nat.mul_le_mul_left c hRz_len).trans_eq (by ring))).trans
        ((le_max_left _ _).trans (le_max_left _ _))

/-- Global weight-extension theorem (`as2.tex`, Theorem `3.1` / `\label{usegeo}`). -/
theorem usegeo {C_class : ∀ {W : Type u}, SimpleGraph W → Prop} {κ : ℕ → ℕ}
    (hhered : IsHereditaryClass C_class) (hbound : IsAdditiveBounder.{u, v} C_class κ)
    (c : ℕ) (hc : 2 ≤ c) :
    ∃ c₀ : ℕ, ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W}
      {I K J : Set ℤ} (P : IndexedPath G I) (Q : IndexedPath H K) (hJI : J ⊆ I) (k : J → K)
      (w₁ : Sym2 W → ℕ),
      G.IsNatGraphQuasiIsometry H (c - 1) c φ →
      IsIndexedGeodesic P →
      I.Nonempty →
      IsIntCofinal J I →
      StrictMono (fun j : J ↦ (k j).1) →
      (∀ t : K, ∃ i j : J, (k i).1 ≤ t.1 ∧ t.1 ≤ (k j).1) →
      (∀ j : J, H.edist (φ (P.vert ⟨j.1, hJI j.2⟩)) (Q.vert (k j)) ≤ c) →
      (∀ i : I, ∃ j : J, (j.1 - i.1).natAbs ≤ c ∧ H.edist (φ (P.vert i)) (Q.vert (k j)) < c) →
      (∀ v : K, ∃ j : J, H.edist (Q.vert v) (φ (P.vert ⟨j.1, hJI j.2⟩)) ≤ c) →
      HasWeightSizeLe H w₁ c →
      IsWeightedPathGeodesic w₁ Q →
      (∀ ⦃i j : J⦄, i.1 < j.1 →
        H.edistWeight w₁ (Q.vert (k i)) (Q.vert (k j)) = (j.1 - i.1).natAbs) →
      C_class (H.induce {v : W | (c : ℕ∞) < H.vertexSetEdist {v} (Set.range (φ ∘ P.vert))}) →
      ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w c₀ ∧ G.IsWeightedGraphQuasiIsometry H w 1 c₀ φ := by
  obtain ⟨c₀, hc₀⟩ := usegeo_general hhered hbound c hc
  exact ⟨c₀, fun P Q hJI k w₁ hφ hP _ _ hk_mono hU hPQ hIJ hQK hw₁ hQw hQk hC ↦
    hc₀ P Q hJI k w₁ hφ hP hk_mono hU hPQ hIJ hQK hw₁ hQw (fun i j hij ↦ (eq_or_lt_of_le hij).elim
      (fun heq ↦ by obtain rfl : i = j := Subtype.ext heq; simp) (hQk ·)) hC⟩

end Papers.arxiv_2509_09031
