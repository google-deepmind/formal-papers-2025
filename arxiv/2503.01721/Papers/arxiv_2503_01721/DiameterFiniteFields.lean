module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2503_01721.LengthTwoPaths
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Diameter and Connectedness of Representation Graphs over Finite Fields
Formalizes Sections 3.2 and 3.7 (`main.tex:410–504, 833–931`) of Nico Lorenz and Marc Christian
Zimmermann, *Diameter and Girth of Representation Graphs of Quadratic Forms* (`arXiv:2503.01721v1`):
- **Anisotropic binary forms (Lemmas 3.14–3.15, Table 2)**:
  `three_le_ediam_repGraph_anisotropic_dim_two`, `ediam_repGraph_le_three_anisotropic_dim_two`, and
  `ediam_repGraph_anisotropic_dim_two`.
- **Dimensions `3` and `≥ 4`, and `u(F) = 2` (Lemmas 3.16–3.17, Remark 3.18)**:
  `edist_and_ediam_repGraph_dim_three_of_uInvariant_eq_two`,
  `ediam_repGraph_of_finrank_ge_four_of_uInvariant_eq_two`,
  `edist_and_ediam_repGraph_dim_three` (including `𝔽_3`), and `ediam_repGraph_of_finrank_ge_four`.
- **Main classification theorems (Theorem 3.1, Table 2, Theorem 3.3)**:
  `ediam_repGraph_finite_field_classification` and `connected_repGraph_finite_field_iff`.
- **Conjecture 3.2 and small hyperbolic planes**: `HyperbolicPlaneDiameterConjecture` (`|F| ≥ 11`),
  and unconditional proofs for `|F| ∈ {5, 7, 9}` (`ediam = 4`) and `|F| = 8` (`ediam = 3`,
  correcting the `f ≤ 9` range in Conjecture 3.2 of `arXiv:2503.01721v1`; see `README.md`
  `## Formalization Notes`).
-/
public section

namespace Papers.arxiv_2503_01721
open QuadraticMap
open scoped Pointwise

/-! ### 1. Similarity Transport, Ring Isomorphisms, Graph Helpers, and Dimension 1 -/

section HelpersAndDimOne
private lemma ediam_eq_top_of_not_connected {V : Type*} [Zero V] {G : SimpleGraph V}
    (hnc : ¬ G.Connected) : G.ediam = ⊤ := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hnc; push Not at hnc
  obtain ⟨v, hv⟩ := hnc 0
  have htop : G.edist 0 v = ⊤ :=
    by_contra fun hne ↦ hv (SimpleGraph.edist_ne_top_iff_reachable.mp hne)
  exact top_unique (htop ▸ SimpleGraph.edist_le_ediam)

private lemma ediam_ge_of_edist_zero_gt {V : Type*} [Zero V] {G : SimpleGraph V} {v : V} {n : ℕ}
    (hgt : ¬ G.edist 0 v ≤ n) : ((n + 1 : ℕ) : ℕ∞) ≤ G.ediam := by
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (G := G) (u := 0) (v := v))
  rcases eq_top_or_lt_top (G.edist 0 v) with htop | hlt
  · rw [htop]; exact le_top
  · lift G.edist 0 v to ℕ using hlt.ne with m; norm_cast at hgt ⊢; omega

private lemma not_edist_repGraph_zero_le_one {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {q : QuadraticForm F V} {a : F} {v : V}
    (hv0 : v ≠ 0) (hv1 : v ∉ valueSet q a) : ¬ (repGraph q a).edist 0 v ≤ 1 := by
  intro hle
  obtain ⟨P, hP⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (by decide) hle)).exists_walk_length_eq_edist
  have hlen : P.length ≤ 1 := Nat.cast_le.mp (hP ▸ hle)
  cases P with
  | nil => exact hv0 rfl
  | @cons _ u _ hadj Q => cases Q with
    | nil =>
      apply hv1; simpa [mem_valueSet, zero_sub, QuadraticMap.map_neg] using (repGraph_adj.mp hadj).2
    | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega

private lemma charP_two_of_two_eq_zero {F : Type*} [Field F] (h2 : (2 : F) = 0) : CharP F 2 :=
  ⟨fun n ↦ by
    have h2nat : ((2 : ℕ) : F) = 0 := by exact_mod_cast h2
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [Nat.cast_mul, h2nat, zero_mul, true_iff]; exact Nat.dvd_mul_right 2 k
    · simp only [Nat.cast_add, Nat.cast_mul, h2nat, zero_mul, zero_add, Nat.cast_one]
      exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ by omega⟩⟩

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Finite F]
    {p : ℕ} (k : ℕ) (hp : Nat.Prime p) (hcard : Nat.card F = p ^ k) : CharP F p := by
  cases nonempty_fintype F; obtain ⟨q, _, m, hq_prime, hcardq⟩ := FiniteField.card' F
  have hpow : q ^ (m : ℕ) = p ^ k := by rw [← hcardq, ← Nat.card_eq_fintype_card, hcard]
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp
    (hq_prime.dvd_of_dvd_pow (hpow ▸ dvd_pow_self q m.ne_zero))
  rwa [← hqeq]

private lemma polarBilin_nondegenerate_of_isNondegeneratePolar {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) :
    q.polarBilin.Nondegenerate :=
  ⟨fun x hx ↦ (isNondegeneratePolar_iff.mp hq) x hx,
   fun y hy ↦ (isNondegeneratePolar_iff.mp hq) y fun x ↦ by
     rw [QuadraticMap.polar_comm (⇑q)]; exact hy x⟩

private lemma linearIndependent_singleton_of_ne_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {v : V} (hv : v ≠ 0) :
    LinearIndependent F (![v] : Fin 1 → V) :=
  Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; exact (smul_eq_zero.mp (by simpa using hg)).resolve_right hv

private lemma span_singleton_eq_top_of_finrank_eq_one {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hdim : Module.finrank F V = 1) {v : V} (hv : v ≠ 0) :
    Submodule.span F ({v} : Set V) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [hdim, ← show Submodule.span F (Set.range (![v] : Fin 1 → V)) =
    Submodule.span F ({v} : Set V) by simp,
    finrank_span_eq_card (linearIndependent_singleton_of_ne_zero hv), Fintype.card_fin]

private lemma eq_zero_of_isNondegeneratePolar_of_finrank_eq_one {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 1)
    {v : V} (hqv : q v = 0) : v = 0 := by
  by_contra hv0; refine hv0 ((isNondegeneratePolar_iff.mp hq) v fun y ↦ ?_)
  rcases Submodule.mem_span_singleton.mp
    ((span_singleton_eq_top_of_finrank_eq_one hdim hv0) ▸ Submodule.mem_top : y ∈ _) with ⟨c, rfl⟩
  rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hqv]; simp

/-- For a round quadratic form `q` and `a ∈ unitRepSet q`, `G_{q, a}` and `G_{q, 1}` are
isomorphic, hence have the same extended diameter and connectedness. -/
theorem ediam_and_connected_eq_one_of_isRound {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hround : q.IsRound) {a : F} (ha : a ∈ unitRepSet q) :
    (repGraph q a).ediam = (repGraph q 1).ediam ∧
      ((repGraph q a).Connected ↔ (repGraph q 1).Connected) := by
  obtain ⟨ha0, ha_rep⟩ := mem_unitRepSet.mp ha; let u : Fˣ := Units.mk0 a ha0
  have hu_rep : u ∈ QuadraticMap.unitValueSet q :=
    QuadraticMap.mem_unitValueSet.mpr ((QuadraticMap.represents_iff q (u : F)).mpr ha_rep)
  obtain ⟨φ⟩ := nonempty_repGraphIso_of_similarity
    (hround.mem_similarityFactorGroup_iff.mpr hu_rep) (1 : F)
  have hua : (u : F) * 1 = a := by simp [u]
  rw [hua] at φ; exact ⟨SimpleGraph.Iso.ediam_eq φ, φ.symm.connected_iff⟩

/-- A ring isomorphism `e : F ≃+* K` induces a graph isomorphism
`repGraph (hyperbolicPlane₂ F) 1 ≃g repGraph (hyperbolicPlane₂ K) 1` and preserves `ediam`. -/
theorem ediam_hyperbolicPlane₂_eq_of_ringEquiv {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    (repGraph (hyperbolicPlane₂ F) 1).ediam = (repGraph (hyperbolicPlane₂ K) 1).ediam := by
  let fAdd : (Fin 2 → F) ≃+ (Fin 2 → K) := AddEquiv.piCongrRight fun _ ↦ e.toAddEquiv
  let φ : SimpleGraph.addCayley (valueSet (hyperbolicPlane₂ F) 1) ≃g
      SimpleGraph.addCayley (valueSet (hyperbolicPlane₂ K) 1) :=
    SimpleGraph.addCayleyIsoOfImageEq fAdd <| by
      ext y; simp only [Set.mem_image, mem_valueSet, hyperbolicPlane₂_apply]
      refine ⟨?_, fun hy ↦ ⟨fun i ↦ e.symm (y i), ?_, funext fun i ↦ e.apply_symm_apply (y i)⟩⟩
      · rintro ⟨x, hx, rfl⟩; change e (x 0) * e (x 1) = 1; rw [← map_mul, hx, map_one]
      · rw [← map_mul, hy, map_one]
  rw [repGraph_def, repGraph_def]; exact SimpleGraph.Iso.ediam_eq φ.symm

/-- **Section 3.1 & Table 2 (dimension `1`)**: complete diameter and connectedness classification
for a polar-nondegenerate `1`-dimensional quadratic form `q` over a finite field `F`. -/
theorem ediam_and_connected_repGraph_dim_one {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 1)
    (a : F) :
    (a = 0 ∨ a ∉ unitRepSet q ∨ ¬ Nat.Prime (Nat.card F) →
      (repGraph q a).ediam = ⊤ ∧ ¬ (repGraph q a).Connected) ∧
    (∀ p : ℕ, Nat.Prime p → Nat.card F = p → a ∈ unitRepSet q →
      (repGraph q a).ediam = ((p - 1) / 2 : ℕ) ∧ (repGraph q a).Connected) := by
  have h2ne : (2 : F) ≠ 0 := fun h2 ↦ by
    have := charP_two_of_two_eq_zero h2
    obtain ⟨k, hk⟩ := even_finrank_of_nondegeneratePolar_of_charTwo hq; omega
  let _ : Invertible (2 : F) := invertibleOfNonzero h2ne
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (M := V) (by omega)
  obtain ⟨v₀, hv₀0⟩ := exists_ne (0 : V)
  have hqv₀ : q v₀ ≠ 0 :=
    fun hq0 ↦ hv₀0 (eq_zero_of_isNondegeneratePolar_of_finrank_eq_one hq hdim hq0)
  let B : Module.Basis (Fin 1) F V := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_singleton_of_ne_zero hv₀0) (by simp [hdim])
  set b := q v₀
  have hvec : ∀ x : V, x = B.equivFun x 0 • v₀ := fun x ↦ by
    have hB0 : B 0 = v₀ := by simp [B]
    conv_lhs => rw [← B.sum_equivFun x]; rw [Fin.sum_univ_one, hB0]; rfl
  have heq : q.Equivalent (QuadraticMap.weightedSumSquares F ![b]) :=
    ⟨{ toLinearEquiv := B.equivFun
       map_app' := fun x ↦ by
         change QuadraticMap.weightedSumSquares F ![b] (B.equivFun x) = q x
         conv_rhs => rw [hvec x]
         simp [QuadraticMap.weightedSumSquares_apply, q.map_smul, b, mul_comm] }⟩
  obtain ⟨φ⟩ := nonempty_repGraphIso_of_equivalent heq a
  rw [SimpleGraph.Iso.ediam_eq φ.symm, φ.connected_iff]
  have hrep_iff : a ∈ unitRepSet q ↔ a ≠ 0 ∧ IsSquare (a * b) := by
    rw [mem_unitRepSet]; refine and_congr_right' ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩; rw [hvec x, q.map_smul, smul_eq_mul] at hx
      exact ⟨B.equivFun x 0 * b, by linear_combination -b * (hx : _ = a)⟩
    · rintro ⟨r, hr⟩; refine ⟨(r * b⁻¹) • v₀, ?_⟩; rw [q.map_smul, smul_eq_mul]
      calc r * b⁻¹ * (r * b⁻¹) * b = (r * r) * (b⁻¹ * b) * b⁻¹ := by ring
        _ = a * (b * b⁻¹) := by rw [← hr, inv_mul_cancel₀ hqv₀]; ring
        _ = a := by rw [mul_inv_cancel₀ hqv₀, mul_one]
  refine ⟨fun hcond ↦ ?_, fun p hp hcard hmem ↦ ?_⟩
  · have hnc : ¬ (repGraph (QuadraticMap.weightedSumSquares F ![b]) a).Connected := by
      have haniso0 : (QuadraticMap.weightedSumSquares F ![b]).Anisotropic := fun x hx ↦ by
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
          Matrix.cons_val_zero, smul_eq_mul] at hx
        ext i; fin_cases i; exact mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hqv₀)
      by_cases ha0 : a = 0
      · subst ha0; rw [(ediam_repGraph_zero_of_anisotropic haniso0).1]
        exact SimpleGraph.not_connected_bot
      · rcases hcond with rfl | hnot | hnp
        · exact absurd rfl ha0
        · rw [repGraph_weightedSumSquares_one_eq_bot_of_not_isSquare
            (fun hsq ↦ hnot (hrep_iff.mpr ⟨ha0, hsq⟩))]; exact SimpleGraph.not_connected_bot
        · by_cases hsq : IsSquare (a * b)
          · cases nonempty_fintype F; obtain ⟨q₀, _, m, hq₀_prime, hcardq⟩ := FiniteField.card' F
            have : Fact q₀.Prime := ⟨hq₀_prime⟩
            have hnat : Nat.card F = q₀ ^ (m : ℕ) := Nat.card_eq_fintype_card.trans hcardq
            rw [(natCard_connectedComponent_weightedSumSquares_one_of_finite hnat hqv₀ ha0 hsq).2]
            intro hm1; rw [hm1, pow_one] at hnat; exact hnp (hnat ▸ hq₀_prime)
          · rw [repGraph_weightedSumSquares_one_eq_bot_of_not_isSquare hsq]
            exact SimpleGraph.not_connected_bot
    exact ⟨ediam_eq_top_of_not_connected hnc, hnc⟩
  · obtain ⟨ha0, hsq⟩ := hrep_iff.mp hmem; have : Fact p.Prime := ⟨hp⟩
    exact ⟨ediam_repGraph_weightedSumSquares_one_prime hcard hqv₀ ha0 hsq,
      (natCard_connectedComponent_weightedSumSquares_one_of_finite
        (by simpa using hcard : Nat.card F = p ^ 1) hqv₀ ha0 hsq).2.mpr rfl⟩
end HelpersAndDimOne

/-! ### 2. Anisotropic Binary Forms (`Lemmas 3.14 & 3.15` and Small Fields) -/

section AnisotropicBinary

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] in
private lemma card_valueSet_aniso_two [Fintype F]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) {b : F} (hb : b ≠ 0) [Fintype ↑(valueSet q b)] :
    (valueSet q b).toFinset.card = Fintype.card F + 1 := by
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card,
    (natCard_valueSet_anisotropic_dim_two hq haniso hdim).2 b hb, Nat.card_eq_fintype_card]

omit [Finite F] in
private lemma one_mem_artinSchreier_of_card_four [Fintype F]
    (hchar2 : CharP F 2) (hcard : Fintype.card F = 4) :
    (1 : F) ∈ (ExpChar.artinSchreierHom F 2).range := by
  classical
  have hlt : ({0, 1} : Finset F).card < Fintype.card F := by
    have hle : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two; omega
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ ({0, 1} : Finset F) := by
    by_contra! hall; rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hlt; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hx4 : x ^ 4 = x := by have h1 := FiniteField.pow_card x; rwa [hcard] at h1
  have hy_eq : ExpChar.artinSchreierHom F 2 x = x ^ 2 - x := ExpChar.artinSchreierHom_apply F 2 x
  have hy0 : ExpChar.artinSchreierHom F 2 x ≠ 0 := fun h0 ↦
    (mul_eq_zero.mp (by linear_combination h0 - hy_eq : x * (x - 1) = 0)).elim hx.1
      (fun h ↦ hx.2 (sub_eq_zero.mp h))
  have hy2 : ExpChar.artinSchreierHom F 2 x * ExpChar.artinSchreierHom F 2 x =
      ExpChar.artinSchreierHom F 2 x := by
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    rw [hy_eq]; linear_combination hx4 - (x ^ 3 - x) * h2
  exact ⟨x, mul_left_cancel₀ hy0 (hy2.trans (mul_one _).symm)⟩

/-- **Lemma 3.14 (`main.tex:836–839`)**: over a finite field `F` with `|F| ≥ 7`, if `q`
is a `2`-dimensional anisotropic quadratic form and `a ≠ 0`, then `ediam(G_{q, a}) ≥ 3`. -/
theorem three_le_ediam_repGraph_anisotropic_dim_two
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) (hcard : 7 ≤ Nat.card F) {a : F} (ha : a ≠ 0) :
    (3 : ℕ∞) ≤ (repGraph q a).ediam := by
  classical
  cases nonempty_fintype F; have _ : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
  have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hcardV : Fintype.card V = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]
  obtain ⟨_, hadd_ne2, hadd_2, _, _⟩ :=
    natCard_add_valueSet_of_anisotropic_or_eq hq hdim ha ha (Or.inl haniso)
  have hk_eq : binaryUnitCard q = Fintype.card F + 1 := by
    rw [binaryUnitCard_of_anisotropic haniso, hcardF]
  have hV2_2 : 2 * (valueSet q a + valueSet q a).toFinset.card ≤ (Fintype.card F + 1) ^ 2 + 2 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; by_cases h2 : (2 : F) = 0
    · have h := hadd_2 rfl h2; rw [hk_eq, Nat.add_sub_cancel] at h
      have hdiv := Nat.mul_div_le ((Fintype.card F + 1) * Fintype.card F) 2; rw [h]; nlinarith
    · have h := (hadd_ne2 rfl h2).2; rw [hk_eq] at h; omega
  let S : Finset V := (valueSet q a).toFinset ∪ (valueSet q a + valueSet q a).toFinset
  have hS_lt : S.card < Fintype.card V := by
    have hunion := Finset.card_union_le
      (valueSet q a).toFinset (valueSet q a + valueSet q a).toFinset
    rw [card_valueSet_aniso_two hq haniso hdim ha] at hunion
    have hf7 : 7 ≤ Fintype.card F := hcardF ▸ hcard; rw [hcardV]; nlinarith
  obtain ⟨v, hv_not⟩ : ∃ v : V, v ∉ S := by
    by_contra! hall; rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hS_lt; omega
  have hv0 : v ≠ 0 := by
    rintro rfl; apply hv_not; refine Finset.mem_union_right _ (Set.mem_toFinset.mpr ?_)
    obtain ⟨u, hu⟩ := (Nat.card_pos_iff.mp (by
      rw [(natCard_valueSet_anisotropic_dim_two hq haniso hdim).2 a ha]; omega)).1
    exact Set.mem_add.mpr ⟨u, hu, -u, neg_mem_valueSet hu, add_neg_cancel u⟩
  refine ediam_ge_of_edist_zero_gt (v := v) (n := 2) ?_
  simp only [Nat.cast_ofNat]; rw [edist_repGraph_zero_le_two_iff]; rintro (rfl | h1 | h2)
  · exact hv0 rfl
  · exact hv_not (Finset.mem_union_left _ (Set.mem_toFinset.mpr h1))
  · exact hv_not (Finset.mem_union_right _ (Set.mem_toFinset.mpr h2))

/-- **Lemma 3.15 (`main.tex:852–855`)**: over any finite field `F`, if `q` is a
`2`-dimensional anisotropic quadratic form and `a ≠ 0`, then `ediam(G_{q, a}) ≤ 3`. -/
theorem ediam_repGraph_le_three_anisotropic_dim_two
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) :
    (repGraph q a).ediam ≤ 3 := by
  classical
  have ha_mem : a ∈ unitRepSet q :=
    (unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)).symm ▸ ha
  rw [(ediam_and_connected_eq_one_of_isRound
    (binary_dichotomy_and_isRound_of_finite hq hdim).2 ha_mem).1]
  cases nonempty_fintype F; have _ : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
  have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hcardV : Fintype.card V = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]
  have hk_eq : binaryUnitCard q = Fintype.card F + 1 := by
    rw [binaryUnitCard_of_anisotropic haniso, hcardF]
  rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
  by_cases hv0 : v = 0
  · subst hv0; simp
  · by_cases hqv1 : q v = 1
    · exact (edist_repGraph_zero_le_two_iff.mpr (Or.inr (Or.inl hqv1))).trans (by norm_num)
    · have hqv0 : q v ≠ 0 := fun h0 ↦ hv0 (haniso v h0)
      set x := q v
      let A : Finset V := (valueSet q 1 + valueSet q 1).toFinset
      let B : Finset V := (valueSet q x + valueSet q 1).toFinset
      obtain ⟨_, h11_ne2, h11_2, _, _⟩ :=
        natCard_add_valueSet_of_anisotropic_or_eq hq hdim one_ne_zero one_ne_zero (Or.inl haniso)
      obtain ⟨hx1_nsq, _, _, hx1_sq, hx1_2⟩ :=
        natCard_add_valueSet_of_anisotropic_or_eq hq hdim hqv0 one_ne_zero (Or.inl haniso)
      have hA_card : A.card = Nat.card ↑(valueSet q 1 + valueSet q 1) :=
        (Set.toFinset_card _).trans Nat.card_eq_fintype_card.symm
      have hB_card : B.card = Nat.card ↑(valueSet q x + valueSet q 1) :=
        (Set.toFinset_card _).trans Nat.card_eq_fintype_card.symm
      have hA_2 : (Fintype.card F + 1) * Fintype.card F + 1 ≤ 2 * A.card := by
        rw [hA_card]; by_cases h2 : (2 : F) = 0
        · have h := h11_2 rfl h2; rw [hk_eq, Nat.add_sub_cancel] at h; omega
        · obtain ⟨hdvd, h⟩ := h11_ne2 rfl h2; rw [hk_eq] at hdvd h
          have hmul := Nat.mul_div_cancel' hdvd; rw [h]; nlinarith
      have hB_2 : (Fintype.card F + 1) ^ 2 ≤ 2 * B.card + 1 := by
        rw [hB_card]; by_cases h2 : (2 : F) = 0
        · have h := hx1_2 hqv1 h2; rw [hk_eq] at h
          rw [show (Fintype.card F + 1) * (Fintype.card F + 1 + 1) =
            (Fintype.card F + 1) ^ 2 + (Fintype.card F + 1) by ring] at h; omega
        · by_cases hsq : IsSquare (x * 1)
          · have h := hx1_sq hsq hqv1 h2; rw [hk_eq] at h
            rw [show (Fintype.card F + 1) * (Fintype.card F + 1 + 2) =
              (Fintype.card F + 1) ^ 2 + 2 * (Fintype.card F + 1) by ring] at h; omega
          · have h := (hx1_nsq hsq).2; rw [hk_eq] at h; omega
      have hinter_ne : (A ∩ B).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hunion := Finset.card_union_add_card_inter A B
        rw [hemp, Finset.card_empty, add_zero] at hunion
        have hleV := Finset.card_le_univ (A ∪ B); rw [hunion, hcardV] at hleV
        have hf2 : 2 ≤ Fintype.card F := Fintype.one_lt_card; nlinarith
      obtain ⟨w, hwAB⟩ := hinter_ne; rcases Finset.mem_inter.mp hwAB with ⟨hwA, hwB⟩
      rcases Set.mem_add.mp (Set.mem_toFinset.mp hwB) with ⟨v', hv', u, hu, hw_eq⟩
      have hv'0 : v' ≠ 0 := fun h0 ↦ hqv0 (by rw [← (hv' : q v' = x), h0, map_zero])
      rw [edist_repGraph_eq_of_map_sub_eq hq 1 ((sub_zero v).symm ▸ hv0)
        ((sub_zero v').symm ▸ hv'0) (by simpa [x] using hv'.symm)]
      exact edist_repGraph_zero_le_three_of_add_mem_add_valueSet hu
        (hw_eq ▸ Set.mem_toFinset.mp hwA)

/-- **Section 3.1 & Table 2 (`|F| = 2`, anisotropic binary form)**: over a field with `2`
elements, `G_{q, a} = ⊤` (`K_4`) and `ediam(G_{q, a}) = 1` for every `a ≠ 0`. -/
theorem ediam_repGraph_anisotropic_dim_two_card_two
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) (hcard : Nat.card F = 2) {a : F} (ha : a ≠ 0) :
    repGraph q a = ⊤ ∧ (repGraph q a).ediam = 1 := by
  classical
  cases nonempty_fintype F; have _ : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
  have hcardF : Fintype.card F = 2 := Nat.card_eq_fintype_card.symm.trans hcard
  have hcardV : Fintype.card V = 4 := by
    rw [Module.card_eq_pow_finrank (K := F), hdim, hcardF]; norm_num
  have hV_eq : (valueSet q a).toFinset = Finset.univ.erase (0 : V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun h0 ↦ ha (by rw [← (Set.mem_toFinset.mp hx : q x = a), h0, map_zero]),
       Finset.mem_univ _⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV,
      card_valueSet_aniso_two hq haniso hdim ha, hcardF]
  have htop : repGraph q a = ⊤ := by
    ext x y; simp only [repGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro hne; exact Set.mem_toFinset.mp
      (hV_eq ▸ Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, Finset.mem_univ _⟩)
  refine ⟨htop, ?_⟩; rw [htop]
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact SimpleGraph.ediam_top

/-- **Table 2 (`|F| ∈ {3, 4}`, anisotropic binary form)**: over a finite field of cardinality `3`
or `4`, every `2`-dimensional anisotropic quadratic form satisfies `ediam(G_{q, a}) = 2` for
`a ≠ 0`. -/
theorem ediam_repGraph_anisotropic_dim_two_card_three_or_four
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) (hcard : Nat.card F = 3 ∨ Nat.card F = 4)
    {a : F} (ha : a ≠ 0) :
    (repGraph q a).ediam = 2 := by
  classical
  have ha_mem : a ∈ unitRepSet q :=
    (unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)).symm ▸ ha
  rw [(ediam_and_connected_eq_one_of_isRound
    (binary_dichotomy_and_isRound_of_finite hq hdim).2 ha_mem).1]
  cases nonempty_fintype F; have _ : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
  have hcardF : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
  have hcardV : Fintype.card V = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]
  have hV1 := card_valueSet_aniso_two hq haniso hdim one_ne_zero
  have hge2 : (2 : ℕ∞) ≤ (repGraph q 1).ediam := by
    have hltV : (insert (0 : V) (valueSet q 1).toFinset).card < Fintype.card V := by
      have hle := Finset.card_insert_le (0 : V) (valueSet q 1).toFinset
      have hf3 : 3 ≤ Fintype.card F := by omega
      rw [hV1] at hle; rw [hcardV]; nlinarith
    obtain ⟨v, hv_not⟩ : ∃ v : V, v ∉ insert (0 : V) (valueSet q 1).toFinset := by
      by_contra! hall; rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hltV; omega
    exact ediam_ge_of_edist_zero_gt (v := v) (n := 1) <| not_edist_repGraph_zero_le_one
      (fun h0 ↦ hv_not (Finset.mem_insert.mpr (Or.inl h0)))
      (fun h1 ↦ hv_not (Finset.mem_insert.mpr (Or.inr (Set.mem_toFinset.mpr h1))))
  have hle2 : (repGraph q 1).ediam ≤ 2 := by
    obtain ⟨_, h11_ne2, h11_2, _, _⟩ :=
      natCard_add_valueSet_of_anisotropic_or_eq hq hdim one_ne_zero one_ne_zero (Or.inl haniso)
    have hk_eq : binaryUnitCard q = Fintype.card F + 1 := by
      rw [binaryUnitCard_of_anisotropic haniso, ← hcardF]
    rcases hcard with h3 | h4
    · have h2ne : (2 : F) ≠ 0 := fun h2 ↦ by
        have := charP_two_of_two_eq_zero h2
        obtain ⟨m, _, hm⟩ := FiniteField.card F 2; rw [hcardF, h3] at hm
        have hdvd : 2 ∣ 3 := hm ▸ dvd_pow_self 2 m.ne_zero; omega
      have h := (h11_ne2 rfl h2ne).2; rw [hk_eq, hcardF, h3] at h
      have huniv : (valueSet q 1 + valueSet q 1).toFinset = Finset.univ := Finset.eq_univ_of_card _
        (by rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, h, hcardV, hcardF, h3]; norm_num)
      rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦
        edist_repGraph_zero_le_two_of_mem_add_valueSet
          (Set.mem_toFinset.mp (huniv ▸ Finset.mem_univ v))
    · have hchar2 : CharP F 2 :=
        charP_of_card_eq_prime_pow 2 Nat.prime_two (by rw [h4]; norm_num)
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      have hV2 : (valueSet q 1 + valueSet q 1).toFinset.card = 11 := by
        have h := h11_2 rfl h2; rw [hk_eq, hcardF, h4] at h
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, h]
      have hdisj : Disjoint (valueSet q 1).toFinset (valueSet q 1 + valueSet q 1).toFinset := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have h1 : q w = 1 := Set.mem_toFinset.mp hw1
        have harf := (exists_mem_add_valueSet_one_eq_iff_arfInvariant hq hdim ⟨w, h1⟩
          one_ne_zero).mp ⟨w, Set.mem_toFinset.mp hw2, h1⟩
        obtain ⟨b, ⟨iso_b⟩⟩ :=
          equivalent_binaryQuadForm_one_of_finrank_eq_two_of_charTwo hq hdim h1
        have h4b : (4 : F) * 1 * b ≠ 1 := by rw [show (4 : F) = 2 * 2 by ring, h2]; simp
        have hsymp_q := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
          (polarBilin_nondegenerate_of_isNondegeneratePolar hq)
        have hsymp_b := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate
          (polarBilin_nondegenerate_of_isNondegeneratePolar
            (isNondegeneratePolar_binaryQuadForm h4b))
        have harf_b := QuadraticForm.arfInvariant_eq_of_isometryEquiv hsymp_q hsymp_b iso_b
        rw [arfInvariant_binaryQuadForm 1 b hsymp_b, one_mul] at harf_b
        have hb_mem : b ∈ (ExpChar.artinSchreierHom F 2).range := by
          have harf1 : q.arfInvariant hsymp_q = QuotientAddGroup.mk (1 : F) := by
            rw [QuadraticForm.arfInvariant_eq_of_isometryEquiv hsymp_q _ (.refl q)]
            simpa using harf
          have hsub := sub_mem (QuotientAddGroup.eq.mp (harf_b.symm.trans harf1))
            (one_mem_artinSchreier_of_card_four hchar2 (hcardF.trans h4))
          rwa [add_sub_cancel_right (-b) 1, CharTwo.neg_eq] at hsub
        have heq_hyp : q.Equivalent (hyperbolicPlane₂ F) :=
          Equivalent.trans ⟨iso_b⟩
            (binaryQuadForm_one_equivalent_hyperbolicPlane₂_of_mem_artinSchreier hb_mem)
        exact one_ne_zero (congrFun (heq_hyp.anisotropic_iff.mp haniso ![1, 0] (by simp)) 0)
      have hunion : (valueSet q 1).toFinset ∪ (valueSet q 1 + valueSet q 1).toFinset =
          Finset.univ := Finset.eq_univ_of_card _
        (by rw [Finset.card_union_of_disjoint hdisj, hV1, hV2, hcardV, hcardF, h4]; norm_num)
      rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hv1 | hv2
      · exact edist_repGraph_zero_le_two_iff.mpr (Or.inr (Or.inl (Set.mem_toFinset.mp hv1)))
      · exact edist_repGraph_zero_le_two_of_mem_add_valueSet (Set.mem_toFinset.mp hv2)
  exact le_antisymm hle2 hge2

/-- **Table 2 (`|F| = 5`, anisotropic binary form)**: over a field with `5` elements, every
`2`-dimensional anisotropic quadratic form satisfies `ediam(G_{q, a}) = 3` for `a ≠ 0`. -/
theorem ediam_repGraph_anisotropic_dim_two_card_five
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) (hcard : Nat.card F = 5) {a : F} (ha : a ≠ 0) :
    (repGraph q a).ediam = 3 := by
  have ha_mem : a ∈ unitRepSet q :=
    (unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)).symm ▸ ha
  rw [(ediam_and_connected_eq_one_of_isRound
    (binary_dichotomy_and_isRound_of_finite hq hdim).2 ha_mem).1]
  refine le_antisymm (ediam_repGraph_le_three_anisotropic_dim_two hq haniso hdim one_ne_zero) ?_
  have hchar5 : CharP F 5 :=
    charP_of_card_eq_prime_pow 1 (by decide : Nat.Prime 5) (by simpa using hcard)
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  have h2ne : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination (3 : F) * h2 - h5)
  let _ : Invertible (2 : F) := invertibleOfNonzero h2ne
  have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
  have hH_reg : (hyperbolicPlane₂ F).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_hyperbolicPlane₂ F)
  have hdiscr_ne : TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) ≠ 0 := fun h0 ↦ by
    have hH_discr : TauCeti.RegularFormClass.discr
        (TauCeti.formClass (hyperbolicPlane₂ F) hH_reg) = 0 := by
      rw [discr_formClass_hyperbolicPlane₂ F hH_reg, TauCeti.squareClass_eq_zero_iff (-1 : Fˣ),
        ← Units.isSquare_coe_iff]
      exact ⟨2, by simp only [Units.val_neg, Units.val_one]; linear_combination -h5⟩
    have heq : q.Equivalent (hyperbolicPlane₂ F) :=
      (QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q hreg _ hH_reg).mpr
        ⟨hdim.trans (Module.finrank_fin_fun F).symm, h0.trans hH_discr.symm⟩
    exact one_ne_zero (congrFun (heq.anisotropic_iff.mp haniso ![1, 0] (by simp)) 0)
  obtain ⟨d, hd⟩ : ∃ d : Fˣ,
      TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) = TauCeti.squareClass d :=
    ⟨Additive.toMul (Quotient.out (TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg))),
      (TauCeti.squareClass_toMul_out _).symm⟩
  have hd_nsq : ¬ IsSquare (d : F) := fun hsq ↦
    hdiscr_ne (hd.trans ((TauCeti.squareClass_eq_zero_iff d).mpr (Units.isSquare_coe_iff.mp hsq)))
  have h2mem : (2 : F) ∈ unitRepSet q :=
    (unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)).symm ▸ h2ne
  obtain ⟨_, v, hv⟩ := mem_unitRepSet.mp h2mem
  have hrep1 : ∃ u : V, q u = 1 :=
    (mem_unitRepSet.mp ((unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)).symm ▸
      one_ne_zero : (1 : F) ∈ unitRepSet q)).2
  refine ediam_ge_of_edist_zero_gt (v := v) (n := 2) ?_
  simp only [Nat.cast_ofNat]; rw [edist_repGraph_zero_le_two_iff]; rintro (rfl | hv1 | hmem)
  · exact h2ne (by rw [← hv, map_zero])
  · exact one_ne_zero (by linear_combination -((hv1 : q v = 1).symm.trans hv))
  · obtain ⟨s, hs⟩ := (exists_mem_add_valueSet_one_eq_iff_isSquare hq hdim hrep1 h2ne).mp
      ⟨v, hmem, hv⟩ d hd
    apply hd_nsq; refine ⟨s * (2 : F)⁻¹, ?_⟩
    have hi := mul_inv_cancel₀ h2ne
    linear_combination (2 : F)⁻¹ ^ 2 * hs - (d : F) * (1 + 2 * (2 : F)⁻¹) * hi

private lemma card_finiteField_ne_six : Nat.card F ≠ 6 := by
  intro h6; cases nonempty_fintype F
  obtain ⟨p, _, m, hp, hcardp⟩ := FiniteField.card' F
  have hpow : p ^ (m : ℕ) = 6 := by rw [← hcardp, ← Nat.card_eq_fintype_card, h6]
  have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) (hpow ▸ dvd_pow_self p m.ne_zero)
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have hm2 : 2 ≤ (m : ℕ) := by
    by_contra! hlt; have hm1' : (m : ℕ) = 1 := by omega
    rw [hm1', pow_one] at hpow; subst hpow; exact absurd hp (by decide)
  have h2pow : p ^ 2 ∣ 6 := hpow ▸ pow_dvd_pow p hm2
  interval_cases p <;> first | exact absurd hp (by decide) | norm_num at h2pow

/-- **Theorem 3.1 / Table 2 (anisotropic binary forms)**: complete diameter formula for
`2`-dimensional anisotropic quadratic forms over finite fields (`a ≠ 0`). -/
theorem ediam_repGraph_anisotropic_dim_two
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) {a : F} (ha : a ≠ 0) :
    (Nat.card F = 2 → (repGraph q a).ediam = 1) ∧
    (Nat.card F = 3 ∨ Nat.card F = 4 → (repGraph q a).ediam = 2) ∧
    (5 ≤ Nat.card F → (repGraph q a).ediam = 3) := by
  refine ⟨fun h2 ↦ (ediam_repGraph_anisotropic_dim_two_card_two hq haniso hdim h2 ha).2,
    fun h34 ↦ ediam_repGraph_anisotropic_dim_two_card_three_or_four hq haniso hdim h34 ha,
    fun h5 ↦ ?_⟩
  by_cases heq5 : Nat.card F = 5
  · exact ediam_repGraph_anisotropic_dim_two_card_five hq haniso hdim heq5 ha
  · have hne6 : Nat.card F ≠ 6 := card_finiteField_ne_six
    exact le_antisymm (ediam_repGraph_le_three_anisotropic_dim_two hq haniso hdim ha)
      (three_le_ediam_repGraph_anisotropic_dim_two hq haniso hdim (by omega) ha)
end AnisotropicBinary

/-! ### 3. Dimensions `3` and `≥ 4`, and Fields with `u(F) = 2` (`Lemmas 3.16–3.17`, Remark 3.18) -/

section DimThreeAndFour

/-- Over any field `F` with `Field.uInvariant F ≤ 2`, every polar-nondegenerate quadratic form `q`
on a finite-dimensional space `V` of dimension `≥ 2` represents every element `b : F`. -/
theorem represents_of_uInvariant_le_two_of_finrank_ge_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hu : Field.uInvariant F ≤ 2) {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : 2 ≤ Module.finrank F V) (b : F) :
    ∃ u : V, q u = b := by
  let Q : QuadraticForm F (V × (Fin 1 → F)) :=
    q.prod (QuadraticMap.weightedSumSquares F ![-b])
  have hfin : 3 ≤ Module.finrank F (V × (Fin 1 → F)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
  obtain ⟨⟨v, t⟩, hvt0, hQvt⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp
    (Field.not_anisotropic_of_uInvariant_lt_finrank Q (lt_of_le_of_lt hu (Nat.cast_lt.mpr hfin)))
  simp only [Q, QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply,
    Fin.sum_univ_one, Matrix.cons_val_zero, smul_eq_mul] at hQvt
  by_cases ht0 : t 0 = 0
  · have hv0 : v ≠ 0 := fun hv ↦ hvt0 (Prod.ext hv (funext fun i ↦ by fin_cases i; exact ht0))
    rw [ht0, zero_mul, mul_zero, add_zero] at hQvt
    obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hQvt
    refine ⟨b • v + w, ?_⟩
    simp [QuadraticMap.map_add (⇑q), q.map_smul, hQvt, hwq, QuadraticMap.polar_smul_left, hvw]
  · refine ⟨(t 0)⁻¹ • v, ?_⟩; rw [q.map_smul, smul_eq_mul]
    have hqv : q v = b * (t 0 * t 0) := by linear_combination hQvt
    calc (t 0)⁻¹ * (t 0)⁻¹ * q v = ((t 0)⁻¹ * t 0) * ((t 0)⁻¹ * t 0) * b := by rw [hqv]; ring
      _ = b := by rw [inv_mul_cancel₀ ht0]; ring

/-- Over any field `F`, a polar-nondegenerate quadratic form on a finite-dimensional space of odd
dimension forces `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_nondegeneratePolar_of_odd_finrank {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hodd : Odd (Module.finrank F V)) :
    (2 : F) ≠ 0 := fun h2 ↦ by
  have := charP_two_of_two_eq_zero h2
  obtain ⟨k, hk⟩ := even_finrank_of_nondegeneratePolar_of_charTwo hq
  rcases hodd with ⟨m, hm⟩; omega

private lemma isNondegeneratePolar_restrict_orthogonal {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) {W : Submodule F V}
    (hW : IsNondegeneratePolar (q.restrict W)) :
    IsNondegeneratePolar (q.restrict (LinearMap.BilinForm.orthogonal q.polarBilin W)) := by
  have hcompl := isCompl_orthogonal_of_nondegeneratePolar_restrict hW
  rw [isNondegeneratePolar_iff] at hq ⊢; intro z hz; apply Subtype.ext; refine hq z.1 fun x ↦ ?_
  rcases Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
    x ∈ W ⊔ LinearMap.BilinForm.orthogonal q.polarBilin W) with ⟨r, hr, p, hp, rfl⟩
  have hzr : QuadraticMap.polar q r z.1 = 0 := z.2 r hr
  have hzp : QuadraticMap.polar q z.1 p = 0 := hz ⟨p, hp⟩
  rw [QuadraticMap.polar_add_right, QuadraticMap.polar_comm (⇑q) z.1 r, hzr, hzp, add_zero]

private lemma finrank_orthogonal_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} {W : Submodule F V}
    (hW : IsNondegeneratePolar (q.restrict W)) :
    Module.finrank F (LinearMap.BilinForm.orthogonal q.polarBilin W) + Module.finrank F W =
      Module.finrank F V := by
  have hcompl := isCompl_orthogonal_of_nondegeneratePolar_restrict hW
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W
    (LinearMap.BilinForm.orthogonal q.polarBilin W)
  rw [hcompl.codisjoint.eq_top, finrank_top, hcompl.disjoint.eq_bot, finrank_bot, add_zero] at hsum
  omega

private lemma linearIndependent_hyperbolic_orth {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Invertible (2 : F)]
    {q : QuadraticForm F V} {v w u₀ : V}
    (hvq : q v = 0) (hwq : q w = 0) (hvw : QuadraticMap.polar q v w = 1)
    (hvu : QuadraticMap.polar q v u₀ = 0) (hwu : QuadraticMap.polar q w u₀ = 0)
    (huq : q u₀ ≠ 0) :
    LinearIndependent F ![v, w, u₀] := by
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hg' : g 0 • v + g 1 • w + g 2 • u₀ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hg
  have h1 := congrArg (fun z ↦ QuadraticMap.polar q z w) hg'
  have h2 := congrArg (fun z ↦ QuadraticMap.polar q v z) hg'
  have h3' := congrArg (fun z ↦ QuadraticMap.polar q z u₀) hg'
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    QuadraticMap.polar_zero_left, QuadraticMap.polar_zero_right,
    QuadraticMap.polar_comm (⇑q) u₀ w, hvq, hwq, hvw, hvu, hwu,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_zero, add_zero, zero_add] at h1 h2 h3'
  intro i; fin_cases i
  · simpa using h1
  · simpa using h2
  · exact (mul_eq_zero.mp (by linear_combination h3' : g 2 * (2 * q u₀) = 0)).resolve_right
      (mul_ne_zero h2ne huq)

private lemma hyperbolic_orth_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} {v w u₀ : V}
    (hvq : q v = 0) (hwq : q w = 0) (hvw : QuadraticMap.polar q v w = 1)
    (hvu : QuadraticMap.polar q v u₀ = 0) (hwu : QuadraticMap.polar q w u₀ = 0)
    (c₀ c₁ c₂ : F) :
    q (c₀ • v + c₁ • w + c₂ • u₀) = c₀ * c₁ + c₂ ^ 2 * q u₀ := by
  simp only [QuadraticMap.map_add (⇑q), q.map_smul, hvq, hwq,
    QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hvw, hvu, hwu,
    smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  ring

private lemma exists_orthogonal_unit_in_dim_three {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 3)
    {v w : V} (hvq : q v = 0) (hwq : q w = 0) (hvw : QuadraticMap.polar q v w = 1) :
    ∃ u₀ : V, u₀ ≠ 0 ∧ QuadraticMap.polar q v u₀ = 0 ∧ QuadraticMap.polar q w u₀ = 0 ∧
      q u₀ ≠ 0 := by
  let H := Submodule.span F ({v, w} : Set V)
  let eH : (hyperbolicPlane₂ F).IsometryEquiv (q.restrict H) :=
    isometryEquivHyperbolicPlane₂OfPair hvq hwq hvw
  have hH_nd : IsNondegeneratePolar (q.restrict H) :=
    (Equivalent.isNondegeneratePolar_iff ⟨eH⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
  let P := LinearMap.BilinForm.orthogonal q.polarBilin H
  have hP_dim : Module.finrank F P = 1 := by
    have hsum := finrank_orthogonal_eq (q := q) hH_nd
    rw [eH.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_fin_fun F), hdim] at hsum
    change Module.finrank F P + 2 = 3 at hsum; omega
  have hP_pos : 0 < Module.finrank F P := by omega
  obtain ⟨⟨u₀, hu₀P⟩, hu₀_ne⟩ := @exists_ne P (Module.nontrivial_of_finrank_pos hP_pos) 0
  refine ⟨u₀, fun h0 ↦ hu₀_ne (Subtype.ext h0), hu₀P v (Submodule.subset_span (by simp)),
    hu₀P w (Submodule.subset_span (by simp)), fun h0 ↦ hu₀_ne <|
      eq_zero_of_isNondegeneratePolar_of_finrank_eq_one
        (isNondegeneratePolar_restrict_orthogonal hq hH_nd) hP_dim (v := ⟨u₀, hu₀P⟩) h0⟩

private lemma ediam_ge_two_of_not_anisotropic {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {q : QuadraticForm F V} (hna : ¬ q.Anisotropic)
    {a : F} (ha : a ≠ 0) : (2 : ℕ∞) ≤ (repGraph q a).ediam := by
  obtain ⟨v₀, hv₀0, hqv₀⟩ := (QuadraticMap.not_anisotropic_iff_exists q).mp hna
  exact ediam_ge_of_edist_zero_gt (v := v₀) (n := 1)
    (not_edist_repGraph_zero_le_one hv₀0 (fun h1 ↦ ha (hqv₀.symm.trans h1).symm))

private lemma discr_dim_three_eq_neg_iff_exists_sq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Invertible (2 : F)]
    {q : QuadraticForm F V} (hreg : q.Nondegenerate) (hdim : Module.finrank F V = 3)
    {v w u₀ : V} (hvq : q v = 0) (hwq : q w = 0) (hvw : QuadraticMap.polar q v w = 1)
    (hvu : QuadraticMap.polar q v u₀ = 0) (hwu : QuadraticMap.polar q w u₀ = 0)
    {c : F} (hc : c ≠ 0) (huq : q u₀ = c) {a : F} (ha : a ≠ 0) :
    (TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        TauCeti.squareClass (Units.mk0 (-a) (neg_ne_zero.mpr ha))) ↔
      ∃ s : F, s ^ 2 * c = a := by
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  let H := Submodule.span F ({v, w} : Set V)
  let eH : (hyperbolicPlane₂ F).IsometryEquiv (q.restrict H) :=
    isometryEquivHyperbolicPlane₂OfPair hvq hwq hvw
  have hH_nd : IsNondegeneratePolar (q.restrict H) :=
    (Equivalent.isNondegeneratePolar_iff ⟨eH⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
  let P := LinearMap.BilinForm.orthogonal q.polarBilin H
  have hu₀P : u₀ ∈ P := fun x hx ↦ by
    rcases Submodule.mem_span_pair.mp hx with ⟨r, s, rfl⟩; simp [hvu, hwu]
  have hu₀P_ne : (⟨u₀, hu₀P⟩ : P) ≠ 0 :=
    fun h0 ↦ hc (by rw [← huq, show u₀ = 0 from congrArg Subtype.val h0, map_zero])
  have hP_dim : Module.finrank F P = 1 := by
    have hsum := finrank_orthogonal_eq (q := q) hH_nd
    rw [eH.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_fin_fun F), hdim] at hsum
    change Module.finrank F P + 2 = 3 at hsum; omega
  let BP : Module.Basis (Fin 1) F P := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_singleton_of_ne_zero hu₀P_ne) (by simp [hP_dim])
  let eP : (QuadraticMap.weightedSumSquares F ![c]).IsometryEquiv (q.restrict P) :=
    { toLinearEquiv := BP.equivFun.symm
      map_app' := fun x ↦ by
        have hx : BP.equivFun.symm x = x 0 • ⟨u₀, hu₀P⟩ := by
          rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_one]; simp [BP]
        change q (BP.equivFun.symm x : V) = QuadraticMap.weightedSumSquares F ![c] x
        rw [hx]; simp [QuadraticMap.weightedSumSquares_apply, q.map_smul, huq, mul_comm] }
  have heq : q.Equivalent ((hyperbolicPlane₂ F).prod (QuadraticMap.weightedSumSquares F ![c])) :=
    ⟨(isometryEquivProdOrthogonal q H hH_nd).symm.trans (eH.symm.prod eP.symm)⟩
  have hH_reg : (hyperbolicPlane₂ F).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_hyperbolicPlane₂ F)
  have hc_reg : (QuadraticMap.weightedSumSquares F ![c]).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp
      (isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero h2ne hc))
  have hdiscr : TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
      TauCeti.squareClass (Units.mk0 (-c) (neg_ne_zero.mpr hc)) := by
    rw [(TauCeti.formClass_eq_iff q hreg _ (hH_reg.prod hc_reg)).mpr heq,
      TauCeti.formClass_prod _ hH_reg _ hc_reg, TauCeti.RegularFormClass.discr_add,
      discr_formClass_hyperbolicPlane₂ F hH_reg, discr_formClass_weightedSumSquares_one hc hc_reg,
      ← TauCeti.squareClass_mul]
    congr 1; exact Units.ext (by simp)
  rw [hdiscr, eq_comm, TauCeti.squareClass_eq_iff_isSquare_mul]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨(r : F) * c⁻¹, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hr_val : (-a) * (-c) = (r : F) * (r : F) := by
      simpa [Units.val_mul] using congrArg Units.val hr
    have hc1 := mul_inv_cancel₀ hc
    linear_combination -(c⁻¹ ^ 2 * c) * hr_val + a * (c * c⁻¹ + 1) * hc1
  · refine ⟨Units.mk0 (s * c) (mul_ne_zero (fun h0 ↦ ha (by rw [← hs, h0]; simp)) hc),
      Units.ext ?_⟩
    simp only [Units.val_mul, Units.val_mk0]; rw [← hs]; ring

private lemma not_anisotropic_of_uInvariant_eq_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (hu : Field.uInvariant F = 2) (q : QuadraticForm F V) (hdim : 3 ≤ Module.finrank F V) :
    ¬ q.Anisotropic :=
  Field.not_anisotropic_of_uInvariant_lt_finrank q
    (hu ▸ (Nat.cast_lt.mpr (by omega : 2 < Module.finrank F V) :
      (2 : ℕ∞) < (Module.finrank F V : ℕ∞)))

/-- **Lemma 3.16 & Remark 3.18 (`main.tex:870–878, 925–931`, fields with `u(F) = 2`)**:
over any field `F` with `Field.uInvariant F = 2`, if `q` is polar-nondegenerate of dimension `3`
and `a ≠ 0`, then:
1. `2 < (repGraph q a).edist 0 v` iff `q v = 0`, `v ≠ 0`, and `det(q) ≠ -a`;
2. `ediam(G_{q, a}) = 2` if `det(q) = -a`, and `ediam(G_{q, a}) = 3` if `det(q) ≠ -a` and
   `Infinite F ∨ 5 ≤ Nat.card F`. -/
theorem edist_and_ediam_repGraph_dim_three_of_uInvariant_eq_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hu : Field.uInvariant F = 2) {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : Module.finrank F V = 3) {a : F} (ha : a ≠ 0) :
    let h2ne : (2 : F) ≠ 0 :=
      two_ne_zero_of_nondegeneratePolar_of_odd_finrank hq ⟨1, by omega⟩
    let _ : Invertible (2 : F) := invertibleOfNonzero h2ne
    let hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
    let detEq : Prop :=
      TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        TauCeti.squareClass (Units.mk0 (-a) (neg_ne_zero.mpr ha))
    (∀ v : V, (2 : ℕ∞) < (repGraph q a).edist 0 v ↔ q v = 0 ∧ v ≠ 0 ∧ ¬ detEq) ∧
    (detEq → (repGraph q a).ediam = 2) ∧
    (¬ detEq → (Infinite F ∨ 5 ≤ Nat.card F) → (repGraph q a).ediam = 3) := by
  intro h2ne instInv hreg detEq
  have hdist_char : ∀ v : V, (2 : ℕ∞) < (repGraph q a).edist 0 v ↔ q v = 0 ∧ v ≠ 0 ∧ ¬ detEq := by
    intro v; rw [not_le.symm, edist_repGraph_zero_le_two_iff]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · by_cases hqv : q v = 0
      · have hv1 : v ∉ valueSet q a := fun h1 ↦ ha (hqv.symm.trans h1).symm
        simp only [hv0, hqv, hv1, false_or, ne_eq, not_false_eq_true, true_and]
        obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hqv
        obtain ⟨u₀, _, hvu, hwu, huq⟩ :=
          exists_orthogonal_unit_in_dim_three hq hdim hqv hwq hvw
        have hdet_iff := discr_dim_three_eq_neg_iff_exists_sq hreg hdim
          hqv hwq hvw hvu hwu huq rfl ha
        refine not_iff_not.mpr (hdet_iff.trans ⟨?_, ?_⟩).symm
        · rintro ⟨s, hs⟩; let u := s • u₀
          have hqu : q u = a := by rw [q.map_smul, smul_eq_mul, ← _root_.sq]; exact hs
          have hvu_mem : v + u ∈ valueSet q a := by
            simp [mem_valueSet, QuadraticMap.map_add (⇑q), hqv, hqu, u,
              QuadraticMap.polar_smul_right, hvu]
          exact Set.mem_add.mpr ⟨v + u, hvu_mem, -u, neg_mem_valueSet hqu, add_neg_cancel_right v u⟩
        · intro hmem; rcases Set.mem_add.mp hmem with ⟨x, hx, y, hy, hxy⟩
          simp only [mem_valueSet] at hx hy
          let B : Module.Basis (Fin 3) F V := basisOfLinearIndependentOfCardEqFinrank
            (linearIndependent_hyperbolic_orth hqv hwq hvw hvu hwu huq) (by simp [hdim])
          have hB : B 0 = v ∧ B 1 = w ∧ B 2 = u₀ := ⟨by simp [B], by simp [B], by simp [B]⟩
          set α := B.equivFun x 0; set β := B.equivFun y 0
          set lam := B.equivFun x 1; set mu := B.equivFun x 2
          have hv_coord : B.equivFun v = Pi.single 0 1 := by
            ext i; rw [← hB.1, B.equivFun_self, Pi.single_apply]; simp [eq_comm]
          have hc : ∀ i : Fin 3, B.equivFun x i + B.equivFun y i = (Pi.single 0 1 : Fin 3 → F) i :=
            fun i ↦ by have h := congrArg (fun z ↦ B.equivFun z i) hxy; rwa [map_add, hv_coord] at h
          have hc0 : α + β = 1 := by simpa [α, β] using hc 0
          have hc1 : B.equivFun y 1 = -lam :=
            eq_neg_of_add_eq_zero_right (by simpa [lam] using hc 1)
          have hc2 : B.equivFun y 2 = -mu :=
            eq_neg_of_add_eq_zero_right (by simpa [mu] using hc 2)
          have hx_exp : x = α • v + lam • w + mu • u₀ := by
            conv_lhs => rw [← B.sum_equivFun x]
            rw [Fin.sum_univ_three, hB.1, hB.2.1, hB.2.2]
          have hy_exp : y = β • v + (-lam) • w + (-mu) • u₀ := by
            conv_lhs => rw [← B.sum_equivFun y]
            rw [Fin.sum_univ_three, hB.1, hB.2.1, hB.2.2, hc1, hc2]
          have hqx_eq : α * lam + mu ^ 2 * q u₀ = a := by
            rw [← hyperbolic_orth_apply hqv hwq hvw hvu hwu, ← hx_exp]; exact hx
          have hqy_eq : -β * lam + mu ^ 2 * q u₀ = a := by
            have h := hyperbolic_orth_apply hqv hwq hvw hvu hwu β (-lam) (-mu)
            rw [← hy_exp, hy] at h; linear_combination -h
          have hlam0 : lam = 0 := by
            have hsub : (α + β) * lam = 0 := by linear_combination hqx_eq - hqy_eq
            rwa [hc0, one_mul] at hsub
          refine ⟨mu, ?_⟩; rwa [hlam0, mul_zero, zero_add] at hqx_eq
      · simp only [hv0, hqv, false_and, iff_false, not_not]; right; right
        set b := q v; let W := Submodule.span F ({v} : Set V)
        have hW_nd : IsNondegeneratePolar (q.restrict W) := by
          rw [isNondegeneratePolar_iff]; intro z hz
          rcases Submodule.mem_span_singleton.mp z.2 with ⟨t, ht⟩
          have hzv : QuadraticMap.polar q z.1 v = 0 := hz ⟨v, Submodule.mem_span_singleton_self v⟩
          rw [← ht, QuadraticMap.polar_smul_left, QuadraticMap.polar_self, nsmul_eq_mul,
            Nat.cast_ofNat, smul_eq_mul] at hzv
          exact Subtype.ext (by
            simp [← ht, (mul_eq_zero.mp hzv).resolve_right (mul_ne_zero h2ne hqv)])
        let P := LinearMap.BilinForm.orthogonal q.polarBilin W
        have hP_ge2 : 2 ≤ Module.finrank F P := by
          have hsum := finrank_orthogonal_eq (q := q) hW_nd
          have hW_le : Module.finrank F W ≤ 1 := by
            simpa [W] using (finrank_span_le_card ({v} : Set V))
          change Module.finrank F P + Module.finrank F W = Module.finrank F V at hsum; omega
        set half : F := (2 : F)⁻¹; have h2half : 2 * half = 1 := mul_inv_cancel₀ h2ne
        set t := a - b * half ^ 2
        obtain ⟨⟨w, hwP⟩, hqw⟩ := represents_of_uInvariant_le_two_of_finrank_ge_two hu.le
          (isNondegeneratePolar_restrict_orthogonal hq hW_nd) hP_ge2 t
        have hvw_orth : QuadraticMap.polar q v w = 0 := hwP v (Submodule.mem_span_singleton_self v)
        have hq_plus : q (half • v + w) = a := by
          simp only [QuadraticMap.map_add (⇑q), q.map_smul, QuadraticMap.polar_smul_left,
            hvw_orth, smul_eq_mul, show q w = t from hqw]; dsimp only [b, t]; ring
        have hq_minus : q (half • v - w) = a := by
          simp only [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg, q.map_smul,
            QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_left, hvw_orth,
            smul_eq_mul, show q w = t from hqw]; dsimp only [b, t]; ring
        refine Set.mem_add.mpr ⟨half • v + w, hq_plus, half • v - w, hq_minus, ?_⟩
        calc (half • v + w) + (half • v - w) = (half + half) • v := by module
          _ = v := by rw [show half + half = 1 by linear_combination h2half, one_smul]
  have hna_orig := not_anisotropic_of_uInvariant_eq_two hu q (by omega)
  have hge2 : (2 : ℕ∞) ≤ (repGraph q a).ediam := ediam_ge_two_of_not_anisotropic hna_orig ha
  refine ⟨hdist_char, fun hdet ↦ ?_, fun hndet hcard ↦ ?_⟩
  · refine le_antisymm ?_ hge2
    rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
    by_contra! hgt; exact ((hdist_char v).mp hgt).2.2 hdet
  · obtain ⟨v₀, hv₀0, hqv₀⟩ := (QuadraticMap.not_anisotropic_iff_exists q).mp hna_orig
    have hge3 : (3 : ℕ∞) ≤ (repGraph q a).ediam := ediam_ge_of_edist_zero_gt (v := v₀) (n := 2)
      (not_le.mpr ((hdist_char v₀).mpr ⟨hqv₀, hv₀0, hndet⟩))
    have hle3 : (repGraph q a).ediam ≤ 3 := by
      rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
      by_cases hqv : q v = 0
      · obtain ⟨W, hvW, ⟨e⟩⟩ := exists_submodule_equivalent_hyperbolicPlane₂ hq hna_orig v
        let φ := repGraphIsoOfIsometryEquiv e a
        let emb : repGraph (q.restrict W) a →g repGraph q a :=
          { toFun := Subtype.val
            map_rel' := fun hxy ↦ repGraph_adj.mpr
              ⟨fun h ↦ (repGraph_adj.mp hxy).1 (Subtype.ext h), (repGraph_adj.mp hxy).2⟩ }
        calc (repGraph q a).edist 0 v = (repGraph q a).edist (emb 0) (emb ⟨v, hvW⟩) := rfl
          _ ≤ (repGraph (q.restrict W) a).edist 0 ⟨v, hvW⟩ := emb.edist_le 0 ⟨v, hvW⟩
          _ = (repGraph (hyperbolicPlane₂ F) a).edist (φ 0) (φ ⟨v, hvW⟩) := by rw [← φ.edist_eq]
          _ ≤ 3 := by
              have h0 : φ 0 = 0 := map_zero e.toLinearEquiv.toAddEquiv
              rw [h0]; exact ((hyperbolicPlane₂_connected_iff_and_ediam_le_four ha).2 hcard).1 _
                ((e.map_app ⟨v, hvW⟩).trans hqv)
      · exact (le_of_not_gt fun hgt ↦ hqv ((hdist_char v).mp hgt).1).trans (by norm_num)
    exact le_antisymm hle3 hge3

/-- **Lemma 3.16 & `𝔽_3` completion (`main.tex:870–878, 474–476`)**:
over any finite field `F`, if `q` is polar-nondegenerate of dimension `3` and `a ≠ 0`, then:
1. `2 < (repGraph q a).edist 0 v` iff `q v = 0`, `v ≠ 0`, and `det(q) ≠ -a`;
2. `ediam(G_{q, a}) = 2` if `det(q) = -a` and `ediam(G_{q, a}) = 3` otherwise (including the
   `F ≅ 𝔽_3` case via `(1, 0, 0) = (2, 2, 0) + (1, 2, 1) + (1, 2, 2) ∈ V_1 + V_1 + V_1`). -/
theorem edist_and_ediam_repGraph_dim_three {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : Module.finrank F V = 3)
    {a : F} (ha : a ≠ 0) :
    let h2ne : (2 : F) ≠ 0 :=
      two_ne_zero_of_nondegeneratePolar_of_odd_finrank hq ⟨1, by omega⟩
    let _ : Invertible (2 : F) := invertibleOfNonzero h2ne
    let hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
    let detEq : Prop :=
      TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        TauCeti.squareClass (Units.mk0 (-a) (neg_ne_zero.mpr ha))
    (∀ v : V, (2 : ℕ∞) < (repGraph q a).edist 0 v ↔ q v = 0 ∧ v ≠ 0 ∧ ¬ detEq) ∧
    (detEq → (repGraph q a).ediam = 2) ∧
    (¬ detEq → (repGraph q a).ediam = 3) := by
  classical
  intro h2ne instInv hreg detEq
  have hu : Field.uInvariant F = 2 := Field.uInvariant_of_finite F
  obtain ⟨hdist, hed2, hed3⟩ :=
    edist_and_ediam_repGraph_dim_three_of_uInvariant_eq_two hu hq hdim ha
  refine ⟨hdist, hed2, fun hndet ↦ ?_⟩
  by_cases h5 : 5 ≤ Nat.card F
  · exact hed3 hndet (Or.inr h5)
  · cases nonempty_fintype F
    obtain ⟨p, hcharp, m, hp_prime, hcardp⟩ := FiniteField.card' F
    have hp2_le : 2 ≤ p := hp_prime.two_le
    have hp3 : 3 ≤ p := by
      have hp2 : p ≠ 2 := by
        rintro rfl; have : CharP F 2 := hcharp; exact h2ne CharTwo.two_eq_zero
      omega
    have hm1 : 1 ≤ (m : ℕ) := m.pos
    have hcard3 : Nat.card F = 3 := by
      have hlt5 : p ^ (m : ℕ) < 5 := by rw [Nat.card_eq_fintype_card, hcardp] at h5; omega
      have hm1' : (m : ℕ) = 1 := by
        by_contra hne1
        have h3_le := le_trans (Nat.pow_le_pow_left hp3 2)
          (Nat.pow_le_pow_right hp_prime.one_lt.le (by omega : 2 ≤ (m : ℕ)))
        norm_num at h3_le; omega
      rw [hm1', pow_one] at hlt5
      have hp_eq3 : p = 3 := by
        have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp_prime) (by decide)
        omega
      rw [Nat.card_eq_fintype_card, hcardp, hm1', pow_one, hp_eq3]
    have hchar3 : CharP F 3 :=
      charP_of_card_eq_prime_pow 1 (by decide : Nat.Prime 3) (by simpa using hcard3)
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    obtain ⟨v₀, hv₀0, hqv₀⟩ := (QuadraticMap.not_anisotropic_iff_exists q).mp
      (not_anisotropic_of_uInvariant_eq_two hu q (by omega))
    have hge3 : (3 : ℕ∞) ≤ (repGraph q a).ediam :=
      ediam_ge_of_edist_zero_gt (v := v₀) (n := 2) (not_le.mpr ((hdist v₀).mpr ⟨hqv₀, hv₀0, hndet⟩))
    have hle3 : (repGraph q a).ediam ≤ 3 := by
      rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
      by_cases hqv : q v = 0
      · by_cases hv0 : v = 0
        · subst hv0; simp
        · obtain ⟨w, hwq, hvw⟩ := exists_hyperbolicPair hq hv0 hqv
          obtain ⟨u₀, _, hvu, hwu, huq⟩ :=
            exists_orthogonal_unit_in_dim_three hq hdim hqv hwq hvw
          have hqu₀_eq : q u₀ = 2 * a := by
            have hpow3 : (q u₀ * a⁻¹) ^ 3 = q u₀ * a⁻¹ := by
              have h := FiniteField.pow_card (q u₀ * a⁻¹)
              rwa [← Nat.card_eq_fintype_card, hcard3] at h
            have hfac : (q u₀ * a⁻¹) * (q u₀ * a⁻¹ - 1) * (q u₀ * a⁻¹ - 2) = 0 := by
              linear_combination hpow3 - ((q u₀ * a⁻¹) ^ 2 - q u₀ * a⁻¹) * h3
            rcases mul_eq_zero.mp hfac with h01 | h2
            · rcases mul_eq_zero.mp h01 with h0 | h1
              · exact absurd ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero ha)) huq
              · have ha' : q u₀ = a := by
                  calc q u₀ = (q u₀ * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
                    _ = a := by rw [sub_eq_zero.mp h1, one_mul]
                exact absurd ((discr_dim_three_eq_neg_iff_exists_sq hreg hdim
                  hqv hwq hvw hvu hwu huq rfl ha).mpr ⟨1, by simpa using ha'⟩) hndet
            · calc q u₀ = (q u₀ * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
                _ = 2 * a := by rw [sub_eq_zero.mp h2]
          let z₁ : V := (2 : F) • v + (2 * a) • w + (0 : F) • u₀
          let z₂ : V := (1 : F) • v + (2 * a) • w + (1 : F) • u₀
          let z₃ : V := (1 : F) • v + (2 * a) • w + (2 : F) • u₀
          have hqz₁ : q z₁ = a := by
            rw [hyperbolic_orth_apply hqv hwq hvw hvu hwu]; linear_combination a * h3
          have hqz₂ : q z₂ = a := by
            rw [hyperbolic_orth_apply hqv hwq hvw hvu hwu, hqu₀_eq]; linear_combination a * h3
          have hqz₃ : q z₃ = a := by
            rw [hyperbolic_orth_apply hqv hwq hvw hvu hwu, hqu₀_eq]; linear_combination 3 * a * h3
          have hv_sum : v + (-z₁) = z₂ + z₃ := by
            have h0 : (3 : F) • v + (6 * a) • w + (3 : F) • u₀ = 0 := by
              rw [show (6 * a : F) = (2 * a) * 3 by ring, mul_smul, h3]; simp
            calc v + (-z₁) = (v + (-z₁)) + ((3 : F) • v + (6 * a) • w + (3 : F) • u₀) := by
                  rw [h0, add_zero]
              _ = z₂ + z₃ := by simp only [z₁, z₂, z₃]; module
          exact edist_repGraph_zero_le_three_of_add_mem_add_valueSet
            (neg_mem_valueSet hqz₁) (hv_sum ▸ Set.mem_add.mpr ⟨z₂, hqz₂, z₃, hqz₃, rfl⟩)
      · exact (le_of_not_gt fun hgt ↦ hqv ((hdist v).mp hgt).1).trans (by norm_num)
    exact le_antisymm hle3 hge3

/-- **Lemma 3.17 & Remark 3.18 (`main.tex:909–912, 925–931`, fields with `u(F) = 2`)**:
over any field `F` with `Field.uInvariant F = 2`, if `q` is polar-nondegenerate on a
finite-dimensional space `V` of dimension `≥ 4`, then `ediam(G_{q, a}) = 2` for every `a : F`. -/
theorem ediam_repGraph_of_finrank_ge_four_of_uInvariant_eq_two {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hu : Field.uInvariant F = 2) {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    (hdim : 4 ≤ Module.finrank F V) (a : F) :
    (repGraph q a).ediam = 2 := by
  have hna := not_anisotropic_of_uInvariant_eq_two hu q (by omega)
  by_cases ha0 : a = 0
  · subst ha0; exact (ediam_repGraph_zero_of_not_anisotropic hq hna).1
  · refine le_antisymm ?_ (ediam_ge_two_of_not_anisotropic hna ha0)
    rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
    obtain ⟨W, hvW, ⟨e⟩⟩ := exists_submodule_equivalent_hyperbolicPlane₂ hq hna v
    have hW_nd : IsNondegeneratePolar (q.restrict W) :=
      (Equivalent.isNondegeneratePolar_iff ⟨e.symm⟩).mp (isNondegeneratePolar_hyperbolicPlane₂ F)
    have hP_dim : 2 ≤ Module.finrank F (LinearMap.BilinForm.orthogonal q.polarBilin W) := by
      have := finrank_orthogonal_eq (q := q) hW_nd
      rw [e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)] at this; omega
    obtain ⟨⟨u, huP⟩, hqu⟩ := represents_of_uInvariant_le_two_of_finrank_ge_two hu.le
      (isNondegeneratePolar_restrict_orthogonal hq hW_nd) hP_dim a
    let z := e ⟨v, hvW⟩
    let w₁ : V := (e.symm ![z 0, 0] : V); let w₂ : V := (e.symm ![0, z 1] : V)
    have hqw₁ : q w₁ = 0 := by change q.restrict W (e.symm ![z 0, 0]) = 0; rw [e.symm.map_app]; simp
    have hqw₂ : q w₂ = 0 := by change q.restrict W (e.symm ![0, z 1]) = 0; rw [e.symm.map_app]; simp
    have hw_sum : w₁ + w₂ = v := by
      have h := congrArg (fun x : Fin 2 → F ↦ (e.symm x : V))
        (by ext i; fin_cases i <;> simp : (![z 0, 0] : Fin 2 → F) + ![0, z 1] = z)
      rw [map_add] at h; simpa [w₁, w₂, z] using h
    have hw1u : QuadraticMap.polar q w₁ u = 0 := huP w₁ (e.symm ![z 0, 0]).2
    have hw2u : QuadraticMap.polar q w₂ u = 0 := huP w₂ (e.symm ![0, z 1]).2
    exact edist_repGraph_zero_le_two_of_mem_add_valueSet (Set.mem_add.mpr
      ⟨w₁ + u, by simp [mem_valueSet, QuadraticMap.map_add (⇑q), hqw₁, hw1u, show q u = a from hqu],
        w₂ - u, by simp [mem_valueSet, sub_eq_add_neg, QuadraticMap.map_add (⇑q),
          QuadraticMap.map_neg, hqw₂, hw2u, show q u = a from hqu],
        by rw [add_add_sub_cancel, hw_sum]⟩)

/-- **Lemma 3.17 (`main.tex:909–912`)**: over any finite field `F`, if `q` is
polar-nondegenerate on a finite-dimensional space `V` of dimension `≥ 4`, then `ediam(G_{q, a}) = 2`
for every `a : F`. -/
theorem ediam_repGraph_of_finrank_ge_four {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim : 4 ≤ Module.finrank F V)
    (a : F) :
    (repGraph q a).ediam = 2 :=
  ediam_repGraph_of_finrank_ge_four_of_uInvariant_eq_two (Field.uInvariant_of_finite F) hq hdim a
end DimThreeAndFour

/-! ### 4. Main Finite-Field Diameter and Connectedness Theorems (`Theorems 3.1 & 3.3`) -/

section MainFiniteFieldTheorems

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [Finite F] [FiniteDimensional F V] in
private lemma not_equiv_hyperbolicPlane₂_of_finrank_ne_two
    {q : QuadraticForm F V} (hdim : Module.finrank F V ≠ 2) :
    ¬ q.Equivalent (hyperbolicPlane₂ F) := fun ⟨e⟩ ↦ by
  have h := e.toLinearEquiv.finrank_eq; rw [Module.finrank_fin_fun] at h; omega

/-- **Theorem 3.1 (`main.tex:417–461`, Table 2)**: complete classification of
`ediam(G_{q, a})` for any polar-nondegenerate quadratic form `q` on a finite-dimensional vector
space `V` (`dim(V) ≥ 1`) over a finite field `F`. -/
theorem ediam_repGraph_finite_field_classification
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim1 : 1 ≤ Module.finrank F V)
    (a : F) :
    (a = 0 → ¬ q.Anisotropic → (repGraph q a).ediam = 2) ∧
    (a = 0 → q.Anisotropic → (repGraph q a).ediam = ⊤) ∧
    (a ≠ 0 → Module.finrank F V = 1 →
      (∀ p : ℕ, Nat.Prime p → Nat.card F = p → a ∈ unitRepSet q →
        (repGraph q a).ediam = ((p - 1) / 2 : ℕ)) ∧
      ((a ∉ unitRepSet q ∨ ¬ Nat.Prime (Nat.card F)) → (repGraph q a).ediam = ⊤)) ∧
    (a ≠ 0 → Module.finrank F V = 2 → ¬ q.Anisotropic →
      (Nat.card F ≤ 4 → (repGraph q a).ediam = ⊤) ∧
      (5 ≤ Nat.card F → (repGraph q a).ediam = 3 ∨ (repGraph q a).ediam = 4)) ∧
    (a ≠ 0 → Module.finrank F V = 2 → q.Anisotropic →
      (Nat.card F = 2 → (repGraph q a).ediam = 1) ∧
      (Nat.card F = 3 ∨ Nat.card F = 4 → (repGraph q a).ediam = 2) ∧
      (5 ≤ Nat.card F → (repGraph q a).ediam = 3)) ∧
    (∀ (ha : a ≠ 0) (hdim3 : Module.finrank F V = 3),
      let h2ne : (2 : F) ≠ 0 :=
        two_ne_zero_of_nondegeneratePolar_of_odd_finrank hq ⟨1, by omega⟩
      let _ : Invertible (2 : F) := invertibleOfNonzero h2ne
      let hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
      (TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
          TauCeti.squareClass (Units.mk0 (-a) (neg_ne_zero.mpr ha)) →
        (repGraph q a).ediam = 2) ∧
      (TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) ≠
          TauCeti.squareClass (Units.mk0 (-a) (neg_ne_zero.mpr ha)) →
        (repGraph q a).ediam = 3)) ∧
    (a ≠ 0 → 4 ≤ Module.finrank F V → (repGraph q a).ediam = 2) := by
  refine ⟨by rintro rfl hna; exact (ediam_repGraph_zero_of_not_anisotropic hq hna).1,
    by rintro rfl haniso
       have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (M := V) (by omega)
       exact (ediam_repGraph_zero_of_anisotropic haniso).2,
    fun _ hdim ↦ let ⟨hdisc, hconn⟩ := ediam_and_connected_repGraph_dim_one hq hdim a
      ⟨fun p hp hc hm ↦ (hconn p hp hc hm).1, fun hcond ↦ (hdisc (Or.inr hcond)).1⟩,
    fun ha0 hdim hna ↦ ?_,
    fun ha0 hdim haniso ↦ ediam_repGraph_anisotropic_dim_two hq haniso hdim ha0,
    fun ha0 hdim3 ↦ let ⟨_, h2, h3⟩ := edist_and_ediam_repGraph_dim_three hq hdim3 ha0; ⟨h2, h3⟩,
    fun _ hdim4 ↦ ediam_repGraph_of_finrank_ge_four hq hdim4 a⟩
  obtain ⟨φ⟩ := nonempty_repGraphIso_of_equivalent
    ((binary_dichotomy_and_isRound_of_finite hq hdim).1.resolve_left hna) a
  rw [SimpleGraph.Iso.ediam_eq φ.symm]
  obtain ⟨hconn_iff, hbounds⟩ := hyperbolicPlane₂_connected_iff_and_ediam_le_four ha0
  refine ⟨fun hle4 ↦ ediam_eq_top_of_not_connected fun hc ↦ by
    rcases hconn_iff.mp hc with hinf | h5; exacts [not_finite F, by omega], fun h5 ↦ ?_⟩
  have hge3 := three_le_ediam_hyperbolicPlane₂ (F := F) ha0
  have hle4 := (hbounds (Or.inr h5)).2
  lift (repGraph (hyperbolicPlane₂ F) a).ediam to ℕ using
    ne_top_of_le_ne_top (by decide) hle4 with n
  norm_cast at hge3 hle4 ⊢; omega

/-- **Theorem 3.3 (`main.tex:496–504`)**: over a finite field `F`, for a
polar-nondegenerate quadratic form `q` on a finite-dimensional space `V` (`dim(V) ≥ 1`),
`repGraph q a` is connected except in the three cases:
1. `a = 0` and `q` is anisotropic;
2. `dim(V) = 1` and either `a ∉ unitRepSet q` or `|F|` is not prime;
3. `a ≠ 0`, `|F| ≤ 4`, and `q` is equivalent to `hyperbolicPlane₂ F`. -/
theorem connected_repGraph_finite_field_iff
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hdim1 : 1 ≤ Module.finrank F V)
    (a : F) :
    (repGraph q a).Connected ↔
      ¬ ((a = 0 ∧ q.Anisotropic) ∨
        (Module.finrank F V = 1 ∧ (a ∉ unitRepSet q ∨ ¬ Nat.Prime (Nat.card F))) ∨
        (a ≠ 0 ∧ Nat.card F ≤ 4 ∧ q.Equivalent (hyperbolicPlane₂ F))) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  rw [(⟨fun hc ↦ hc.ediam_ne_top, fun hne ↦
    (SimpleGraph.connected_iff_exists_forall_reachable (repGraph q a)).mpr
      ⟨0, fun v ↦ SimpleGraph.edist_ne_top_iff_reachable.mp
        fun htop ↦ hne (top_unique (htop ▸ SimpleGraph.edist_le_ediam))⟩⟩ :
    (repGraph q a).Connected ↔ (repGraph q a).ediam ≠ ⊤)]
  obtain ⟨ha0_iso, ha0_aniso, hdim_one, hdim_two_hyp, hdim_two_aniso, hdim_three, hdim_four⟩ :=
    ediam_repGraph_finite_field_classification hq hdim1 a
  have hne_top_nat : ∀ n : ℕ, (repGraph q a).ediam = n → (repGraph q a).ediam ≠ ⊤ :=
    fun n hn ↦ hn ▸ ENat.natCast_ne_top n
  by_cases ha0 : a = 0
  · subst ha0; by_cases haniso : q.Anisotropic
    · simp [ha0_aniso rfl haniso, haniso]
    · obtain ⟨v, hv0, hqv⟩ := (QuadraticMap.not_anisotropic_iff_exists q).mp haniso
      have hdim_ne1 : Module.finrank F V ≠ 1 :=
        fun h1 ↦ hv0 (eq_zero_of_isNondegeneratePolar_of_finrank_eq_one hq h1 hqv)
      simp [ha0_iso rfl haniso, haniso, hdim_ne1]
  · simp only [ha0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    rcases (show Module.finrank F V = 1 ∨ Module.finrank F V = 2 ∨ 3 ≤ Module.finrank F V by omega)
      with hd1 | hd2 | hd34
    · simp only [hd1, true_and, not_equiv_hyperbolicPlane₂_of_finrank_ne_two (q := q) (by omega),
        and_false, or_false]
      by_cases hcond : a ∉ unitRepSet q ∨ ¬ Nat.Prime (Nat.card F)
      · exact iff_of_false (not_not.mpr ((hdim_one ha0 hd1).2 hcond)) (not_not.mpr hcond)
      · rw [not_or] at hcond; obtain ⟨hmem, hpr⟩ := hcond
        have hmem' : a ∈ unitRepSet q := not_not.mp hmem
        exact iff_of_true
          (hne_top_nat _ ((hdim_one ha0 hd1).1 (Nat.card F) (not_not.mp hpr) rfl hmem'))
          (by simp [hmem', hpr])
    · by_cases haniso : q.Anisotropic
      · have hnot_hyp : ¬ q.Equivalent (hyperbolicPlane₂ F) := fun heq ↦
          one_ne_zero (congrFun (heq.anisotropic_iff.mp haniso ![1, 0] (by simp)) 0)
        simp only [hd2, hnot_hyp, and_false, or_false]
        cases nonempty_fintype F
        have h1lt := Fintype.one_lt_card (α := F)
        have hf2 : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; omega
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (repGraph q a).ediam = n := by
          rcases (show Nat.card F = 2 ∨ (Nat.card F = 3 ∨ Nat.card F = 4) ∨ 5 ≤ Nat.card F by omega)
            with h | h | h
          · exact ⟨1, (hdim_two_aniso ha0 hd2 haniso).1 h⟩
          · exact ⟨2, (hdim_two_aniso ha0 hd2 haniso).2.1 h⟩
          · exact ⟨3, (hdim_two_aniso ha0 hd2 haniso).2.2 h⟩
        exact iff_of_true (hne_top_nat n hn) (by simp)
      · have heq := (binary_dichotomy_and_isRound_of_finite hq hd2).1.resolve_left haniso
        simp only [hd2, heq, and_true]
        by_cases hle4 : Nat.card F ≤ 4
        · simp [(hdim_two_hyp ha0 hd2 haniso).1 hle4, hle4]
        · rcases (hdim_two_hyp ha0 hd2 haniso).2 (by omega) with h | h <;> simp [h, hle4]
    · simp only [show Module.finrank F V ≠ 1 by omega, false_and, false_or,
        not_equiv_hyperbolicPlane₂_of_finrank_ne_two (q := q) (by omega), and_false]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (repGraph q a).ediam = n := by
        rcases (show Module.finrank F V = 3 ∨ 4 ≤ Module.finrank F V by omega) with hd3 | hd4
        · have h2ne := two_ne_zero_of_nondegeneratePolar_of_odd_finrank hq ⟨1, by omega⟩
          let _ : Invertible (2 : F) := invertibleOfNonzero h2ne
          let hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
          obtain ⟨h2, h3⟩ := hdim_three ha0 hd3
          exact if hdet : TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
              TauCeti.squareClass (Units.mk0 (-a) (neg_ne_zero.mpr ha0)) then
            ⟨2, h2 hdet⟩ else ⟨3, h3 hdet⟩
        · exact ⟨2, hdim_four ha0 hd4⟩
      exact iff_of_true (hne_top_nat n hn) (by simp)
end MainFiniteFieldTheorems

/-! ### 5. Conjecture 3.2 and Small-Field Hyperbolic-Plane Diameters (`|F| ∈ {5, 7, 8, 9}`) -/

section ConjectureAndSmallHyperbolicPlanes

/-- **Conjecture 3.2 (`main.tex:485–492`, large-field branch)**: for every finite field `F` with
`11 ≤ Nat.card F` and every `a ≠ 0`, `ediam(G_{ℍ, a}) = 3`. See Lorenz & Zimmermann, *Diameter
and Girth of Representation Graphs of Quadratic Forms* (`arXiv:2503.01721v1`, Conjecture 3.2);
the small fields `|F| ∈ {5, 7, 8, 9}` are proved unconditionally below (`|F| = 8` gives `3`). -/
@[expose, nolint defsWithUnderscore] def HyperbolicPlaneDiameterConjecture.{u} : Prop :=
  ∀ (F : Type u) [Field F] [Finite F], 11 ≤ Nat.card F →
    ∀ a : F, a ≠ 0 → (repGraph (hyperbolicPlane₂ F) a).ediam = 3

/-- Definitional unfolding of `HyperbolicPlaneDiameterConjecture`. -/
theorem hyperbolicPlaneDiameterConjecture_def.{u} :
    HyperbolicPlaneDiameterConjecture.{u} =
      ∀ (F : Type u) [Field F] [Finite F], 11 ≤ Nat.card F →
        ∀ a : F, a ≠ 0 → (repGraph (hyperbolicPlane₂ F) a).ediam = 3 := rfl

private lemma hyperbolicPlane₂_mem_add_valueSet_one_iff_isSquare {F : Type*} [Field F]
    [Invertible (2 : F)] {z : Fin 2 → F} (hz0 : z ≠ 0) :
    z ∈ valueSet (hyperbolicPlane₂ F) 1 + valueSet (hyperbolicPlane₂ F) 1 ↔
      hyperbolicPlane₂ F z ≠ 0 ∧
        IsSquare ((hyperbolicPlane₂ F z) ^ 2 - 4 * hyperbolicPlane₂ F z) := by
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero (2 : F)
  set s := hyperbolicPlane₂ F z
  refine ⟨?_, fun ⟨hs0, ⟨r, hr⟩⟩ ↦ ?_⟩
  · rintro ⟨u, hu, v, hv, huv⟩; change u + v = z at huv
    have hs0 : s ≠ 0 := fun hs ↦ hz0 <|
      huv.symm.trans (add_valueSet_inter_zero_eq_singleton_zero
        (isNondegeneratePolar_hyperbolicPlane₂ F) (Module.finrank_fin_fun F) one_ne_zero
        u hu v hv (by rw [huv]; exact hs))
    simp only [mem_valueSet, hyperbolicPlane₂_apply] at hu hv
    have hu0 : u 0 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hu, h0, zero_mul])
    have hv0 : v 0 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hv, h0, zero_mul])
    have hu1 : u 1 = (u 0)⁻¹ := (mul_left_cancel₀ hu0 ((mul_inv_cancel₀ hu0).trans hu.symm)).symm
    have hv1 : v 1 = (v 0)⁻¹ := (mul_left_cancel₀ hv0 ((mul_inv_cancel₀ hv0).trans hv.symm)).symm
    refine ⟨hs0, u 0 * (v 0)⁻¹ - v 0 * (u 0)⁻¹, ?_⟩
    have h1 := mul_inv_cancel₀ hu0; have h2 := mul_inv_cancel₀ hv0
    simp only [s, hyperbolicPlane₂_apply, (congrFun huv 0).symm, (congrFun huv 1).symm,
      Pi.add_apply, hu1, hv1]
    calc ((u 0 + v 0) * ((u 0)⁻¹ + (v 0)⁻¹)) ^ 2 - 4 * ((u 0 + v 0) * ((u 0)⁻¹ + (v 0)⁻¹))
        = (u 0 * (v 0)⁻¹ - v 0 * (u 0)⁻¹) * (u 0 * (v 0)⁻¹ - v 0 * (u 0)⁻¹) +
            (u 0 * (u 0)⁻¹ + v 0 * (v 0)⁻¹ + 2 * (u 0 * (v 0)⁻¹ + v 0 * (u 0)⁻¹) - 2) *
              ((u 0 * (u 0)⁻¹ - 1) + (v 0 * (v 0)⁻¹ - 1)) +
            4 * (u 0 * (u 0)⁻¹ * (v 0 * (v 0)⁻¹) - 1) := by ring
      _ = (u 0 * (v 0)⁻¹ - v 0 * (u 0)⁻¹) * (u 0 * (v 0)⁻¹ - v 0 * (u 0)⁻¹) := by
            rw [h1, h2]; ring
  · obtain ⟨σ, hσ, hmap⟩ := exists_orthogonalGroup_apply_eq
      (isNondegeneratePolar_hyperbolicPlane₂ F) (fun h0 ↦ one_ne_zero (congrFun h0 1)) hz0
      (show hyperbolicPlane₂ F ![s, 1] = hyperbolicPlane₂ F z by simp [s])
    have h2half : 2 * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    set x : F := (s + r) * (2 : F)⁻¹; set y : F := (s - r) * (2 : F)⁻¹
    have hxy_add : x + y = s := by dsimp only [x, y]; linear_combination s * h2half
    have hxy_mul : x * y = s := by
      dsimp only [x, y]; linear_combination (2 : F)⁻¹ ^ 2 * hr + s * (2 * (2 : F)⁻¹ + 1) * h2half
    have hx0 : x ≠ 0 := fun h0 ↦ hs0 (by rw [← hxy_mul, h0, zero_mul])
    have hy0 : y ≠ 0 := fun h0 ↦ hs0 (by rw [← hxy_mul, h0, mul_zero])
    have hsum_s1 : (![x, x⁻¹] : Fin 2 → F) + ![y, y⁻¹] = ![s, 1] := by
      ext i; fin_cases i
      · exact hxy_add
      · change x⁻¹ + y⁻¹ = 1
        have h1 : x⁻¹ + y⁻¹ = (x + y) * (x * y)⁻¹ := by field_simp [hx0, hy0]; ring
        rw [h1, hxy_add, hxy_mul, mul_inv_cancel₀ hs0]
    have hmem : ∀ t : F, t ≠ 0 →
        (σ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) ![t, t⁻¹] ∈ valueSet (hyperbolicPlane₂ F) 1 := by
      intro t ht; simp only [mem_valueSet, TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hσ,
        hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; exact mul_inv_cancel₀ ht
    refine Set.mem_add.mpr ⟨_, hmem x hx0, _, hmem y hy0, ?_⟩
    rw [← map_add (σ : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)), hsum_s1]; exact hmap

private lemma ediam_hyperbolicPlane₂_eq_four_of_witness {F : Type*} [Field F]
    [Invertible (2 : F)] (hcard : 5 ≤ Nat.card F) {b : F} (hb1 : b ≠ 1)
    (hb_nsq : ¬ IsSquare (b ^ 2 - 4 * b))
    (hall : ∀ x : F, x ≠ 0 → x ≠ 1 → x ≠ b →
      ¬ IsSquare (((b - x) * (x - 1)) ^ 2 - 4 * x * (b - x) * (x - 1))) :
    (repGraph (hyperbolicPlane₂ F) 1).ediam = 4 := by
  have hle4 := ((hyperbolicPlane₂_connected_iff_and_ediam_le_four one_ne_zero).2 (Or.inr hcard)).2
  let v : Fin 2 → F := ![b, 1]; have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
  have hwalk_gt3 : ∀ {x y : Fin 2 → F} (P : (repGraph (hyperbolicPlane₂ F) 1).Walk x y),
      x = 0 → y = v → ¬ P.length ≤ 3 := by
    intro x y P; cases P with
    | nil => intro hx hy _; exact hv0 (hy.symm.trans hx)
    | @cons _ u₁ _ hadj1 Q1 =>
      intro hx hy hlen; subst hx
      have hu1 : u₁ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
        simpa [mem_valueSet, zero_sub, QuadraticMap.map_neg] using (repGraph_adj.mp hadj1).2
      cases Q1 with
      | nil =>
        subst hy; have h1 : hyperbolicPlane₂ F v = 1 := hu1
        exact hb1 (by simpa [v] using h1)
      | @cons _ u₂ _ hadj2 Q2 =>
        have hu21 : u₂ - u₁ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
          have h := (repGraph_adj.mp hadj2).2; rwa [← neg_sub, QuadraticMap.map_neg] at h
        cases Q2 with
        | nil =>
          subst hy
          have hsq := ((hyperbolicPlane₂_mem_add_valueSet_one_iff_isSquare hv0).mp
            (Set.mem_add.mpr ⟨u₁, hu1, v - u₁, hu21, add_sub_cancel u₁ v⟩)).2
          exact hb_nsq (by simpa [v] using hsq)
        | @cons _ w _ hadj3 Q3 =>
          cases Q3 with
          | nil =>
            subst hy
            have hu_mem : v - u₂ ∈ valueSet (hyperbolicPlane₂ F) 1 := by
              have h := (repGraph_adj.mp hadj3).2; rwa [← neg_sub, QuadraticMap.map_neg] at h
            set u := v - u₂
            have heq_vu : u₁ + (u₂ - u₁) = v - u := by simp only [u]; abel
            have hvu_mem : v - u ∈
                valueSet (hyperbolicPlane₂ F) 1 + valueSet (hyperbolicPlane₂ F) 1 :=
              Set.mem_add.mpr ⟨u₁, hu1, u₂ - u₁, hu21, heq_vu⟩
            simp only [mem_valueSet, hyperbolicPlane₂_apply] at hu_mem
            have hx0 : u 0 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hu_mem, h0, zero_mul])
            have hu1_eq : u 1 = (u 0)⁻¹ :=
              (mul_left_cancel₀ hx0 ((mul_inv_cancel₀ hx0).trans hu_mem.symm)).symm
            have hqvu : hyperbolicPlane₂ F (v - u) = (b - u 0) * (1 - (u 0)⁻¹) := by
              simp only [hyperbolicPlane₂_apply, Pi.sub_apply, v, Matrix.cons_val_zero,
                Matrix.cons_val_one, hu1_eq]
            have hzero_of : hyperbolicPlane₂ F (v - u) = 0 → v - u = 0 := fun hq0 ↦
              heq_vu.symm.trans (add_valueSet_inter_zero_eq_singleton_zero
                (isNondegeneratePolar_hyperbolicPlane₂ F) (Module.finrank_fin_fun F) one_ne_zero
                u₁ hu1 (u₂ - u₁) hu21 (heq_vu.symm ▸ hq0))
            have hx1 : u 0 ≠ 1 := fun h1 ↦ hb1 (sub_eq_zero.mp (by
              simpa [v, h1] using congrFun (hzero_of (by rw [hqvu, h1]; ring)) 0))
            have hxb : u 0 ≠ b := fun hxb ↦ hb1 (by
              have hu1_1 : u 1 = 1 := (sub_eq_zero.mp (by
                simpa [v] using congrFun (hzero_of (by rw [hqvu, hxb]; ring)) 1)).symm
              simpa [hxb, hu1_1] using hu_mem)
            have hvu_ne : v - u ≠ 0 :=
              fun h0 ↦ hxb (sub_eq_zero.mp (by simpa [v] using congrFun h0 0)).symm
            obtain ⟨r, hr⟩ :=
              ((hyperbolicPlane₂_mem_add_valueSet_one_iff_isSquare hvu_ne).mp hvu_mem).2
            rw [hqvu] at hr; apply hall (u 0) hx0 hx1 hxb; refine ⟨u 0 * r, ?_⟩
            have h1 : u 0 * (1 - (u 0)⁻¹) = u 0 - 1 := by ring_nf; rw [mul_inv_cancel₀ hx0]; ring
            have h2 : ((b - u 0) * (u 0 - 1)) ^ 2 - 4 * u 0 * (b - u 0) * (u 0 - 1) =
                (u 0) ^ 2 * (((b - u 0) * (1 - (u 0)⁻¹)) ^ 2 -
                  4 * ((b - u 0) * (1 - (u 0)⁻¹))) := by rw [← h1]; ring
            rw [h2, hr]; ring
          | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  have hgt3 : ¬ (repGraph (hyperbolicPlane₂ F) 1).edist 0 v ≤ 3 := fun hle ↦ by
    obtain ⟨P, hP⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp
      (ne_top_of_le_ne_top (by decide) hle)).exists_walk_length_eq_edist
    exact hwalk_gt3 P rfl rfl (Nat.cast_le.mp (hP ▸ hle))
  exact le_antisymm hle4 (ediam_ge_of_edist_zero_gt (v := v) (n := 3) hgt3)

private lemma ediam_repGraph_hyperbolicPlane₂_eq_one {F : Type*} [Field F] [Finite F]
    {a : F} (ha : a ≠ 0) :
    (repGraph (hyperbolicPlane₂ F) a).ediam = (repGraph (hyperbolicPlane₂ F) 1).ediam :=
  (ediam_and_connected_eq_one_of_isRound (isRound_hyperbolicPlane₂ F)
    ((unitRepSet_eq_compl_zero_of_finrank_ge_two (isNondegeneratePolar_hyperbolicPlane₂ F)
      (by simp)).symm ▸ ha)).1

private lemma ediam_repGraph_hyperbolicPlane₂_of_zmod_prime {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hcard : Nat.card F = p)
    {b : ZMod p} (hb1 : b ≠ 1) (hb_nsq : ∀ r : ZMod p, b ^ 2 - 4 * b ≠ r * r)
    (hall : ∀ x : ZMod p, x ≠ 0 → x ≠ 1 → x ≠ b →
      ∀ r : ZMod p, ((b - x) * (x - 1)) ^ 2 - 4 * x * (b - x) * (x - 1) ≠ r * r)
    {a : F} (ha : a ≠ 0) : (repGraph (hyperbolicPlane₂ F) a).ediam = 4 := by
  classical
  rw [ediam_repGraph_hyperbolicPlane₂_eq_one ha]; cases nonempty_fintype F
  have hchar : CharP F p :=
    charP_of_card_eq_prime_pow 1 ‹Fact p.Prime›.out (by simpa using hcard)
  let c : ZMod p →+* F := ZMod.castHom (dvd_rfl : p ∣ p) F
  have hc_surj : Function.Surjective c :=
    ((Fintype.bijective_iff_injective_and_card c).mpr
      ⟨c.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩).2
  have h2z : (2 : ZMod p) ≠ 0 := fun h2 ↦ Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by exact_mod_cast h2))
  have : Invertible (2 : F) :=
    invertibleOfNonzero fun h2 ↦ h2z (c.injective (by rw [map_ofNat, map_zero]; exact h2))
  refine ediam_hyperbolicPlane₂_eq_four_of_witness (by omega)
    (fun h1 ↦ hb1 (c.injective (by simpa using h1))) ?_ ?_
  · rintro ⟨r, hr⟩; obtain ⟨r₀, rfl⟩ := hc_surj r; refine hb_nsq r₀ (c.injective ?_)
    simp only [map_sub, map_mul, map_pow, map_ofNat]; exact hr
  · intro x hx0 hx1 hxb ⟨r, hr⟩; obtain ⟨x₀, rfl⟩ := hc_surj x; obtain ⟨r₀, rfl⟩ := hc_surj r
    refine hall x₀ (fun h ↦ hx0 (by simp [h])) (fun h ↦ hx1 (by simp [h]))
      (fun h ↦ hxb (by simp [h])) r₀ (c.injective ?_)
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]; exact hr

/-- **Conjecture 3.2 (small field `|F| = 5`)**: for `|F| = 5` and `a ≠ 0`, `ediam(G_{ℍ, a}) = 4`. -/
theorem ediam_repGraph_hyperbolicPlane₂_card_five {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 5) {a : F} (ha : a ≠ 0) : (repGraph (hyperbolicPlane₂ F) a).ediam = 4 :=
  @ediam_repGraph_hyperbolicPlane₂_of_zmod_prime F _ _ 5 ⟨by decide⟩ (by decide) hcard
    (3 : ZMod 5) (by decide) (by decide) (by decide) a ha

/-- **Conjecture 3.2 (small field `|F| = 7`)**: for `|F| = 7` and `a ≠ 0`, `ediam(G_{ℍ, a}) = 4`. -/
theorem ediam_repGraph_hyperbolicPlane₂_card_seven {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 7) {a : F} (ha : a ≠ 0) : (repGraph (hyperbolicPlane₂ F) a).ediam = 4 :=
  @ediam_repGraph_hyperbolicPlane₂_of_zmod_prime F _ _ 7 ⟨by decide⟩ (by decide) hcard
    (6 : ZMod 7) (by decide) (by decide) (by decide) a ha

private lemma hyperbolicPlane₂_pow_mem_valueSet_one {F : Type*} [Field F] {b : F}
    (hb7 : b ^ 7 = 1) {i j : ℕ} (hij : i + j = 7) :
    (![b ^ i, b ^ j] : Fin 2 → F) ∈ valueSet (hyperbolicPlane₂ F) 1 := by
  simp only [mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_add, hij, hb7]

/-- **Conjecture 3.2 (`|F| = 8` correction)**: for every field `F` of cardinality `8` and every
`a ≠ 0`, `ediam(G_{ℍ, a}) = 3` (refuting the `f ≤ 9` branch of Conjecture 3.2 in
`arXiv:2503.01721v1`). -/
theorem ediam_repGraph_hyperbolicPlane₂_card_eight {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 8) {a : F} (ha : a ≠ 0) :
    (repGraph (hyperbolicPlane₂ F) a).ediam = 3 := by
  classical
  rw [ediam_repGraph_hyperbolicPlane₂_eq_one ha]
  refine le_antisymm ?_ (three_le_ediam_hyperbolicPlane₂ one_ne_zero)
  cases nonempty_fintype F
  have hchar2 : CharP F 2 := charP_of_card_eq_prime_pow 3 Nat.prime_two (by rw [hcard]; norm_num)
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [ediam_repGraph_eq_iSup_nonzero]; refine iSup_le fun v ↦ ?_
  by_cases hv_iso : hyperbolicPlane₂ F v = 0
  · exact ((hyperbolicPlane₂_connected_iff_and_ediam_le_four one_ne_zero).2
      (Or.inr (by omega))).1 v hv_iso
  · have hv0 : v ≠ 0 := fun h0 ↦ hv_iso (by rw [h0, map_zero])
    set b := hyperbolicPlane₂ F v
    have hvb_ne : (![b, 1] : Fin 2 → F) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
    rw [edist_repGraph_eq_of_map_sub_eq (isNondegeneratePolar_hyperbolicPlane₂ F) 1
      ((sub_zero v).symm ▸ hv0) ((sub_zero (![b, 1] : Fin 2 → F)).symm ▸ hvb_ne) (by simp [b])]
    by_cases hb1 : b = 1
    · exact (edist_repGraph_zero_le_two_iff.mpr (Or.inr (Or.inl (by simp [hb1])))).trans
        (by norm_num)
    · have hb7 : b ^ 7 = 1 := by
        have h1 := pow_card_eq_one (x := Units.mk0 b hv_iso)
        rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard] at h1
        exact congrArg Units.val h1
      have hfac : (b - 1) * ((b ^ 3 + b + 1) * (b ^ 3 + b ^ 2 + 1)) = 0 := by
        linear_combination hb7 + (b ^ 4 - b ^ 3) * h2
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hb1)) with
        hpoly1 | hpoly2
      · have hsum : (![b, 1] : Fin 2 → F) + ![b ^ 4, b ^ 3] =
            ![b ^ 3, b ^ 4] + ![b ^ 5, b ^ 2] := by
          ext i; fin_cases i
          · change b + b ^ 4 = b ^ 3 + b ^ 5; linear_combination (-b ^ 2 + b) * hpoly1
          · change (1 : F) + b ^ 3 = b ^ 4 + b ^ 2; linear_combination (-b + 1) * hpoly1
        exact edist_repGraph_zero_le_three_of_add_mem_add_valueSet
          (hyperbolicPlane₂_pow_mem_valueSet_one hb7 (by decide))
          (hsum ▸ Set.mem_add.mpr ⟨_, hyperbolicPlane₂_pow_mem_valueSet_one hb7 (by decide),
            _, hyperbolicPlane₂_pow_mem_valueSet_one hb7 (by decide), rfl⟩)
      · have hsum : (![b, 1] : Fin 2 → F) = ![b ^ 2, b ^ 5] + ![b ^ 6, b ^ 1] := by
          ext i; fin_cases i
          · change b = b ^ 2 + b ^ 6
            linear_combination -(b ^ 3 + b ^ 2 + b) * hpoly2 + (b ^ 5 + b ^ 4 + b ^ 3 + b) * h2
          · change (1 : F) = b ^ 5 + b ^ 1
            linear_combination -(b ^ 2 + b + 1) * hpoly2 + (b ^ 4 + b ^ 3 + b ^ 2 + 1) * h2
        exact (edist_repGraph_zero_le_two_of_mem_add_valueSet
          (hsum ▸ Set.mem_add.mpr ⟨_, hyperbolicPlane₂_pow_mem_valueSet_one hb7 (by decide),
            _, hyperbolicPlane₂_pow_mem_valueSet_one hb7 (by decide), rfl⟩)).trans (by norm_num)

private def zmod3Mul (p q : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private lemma zmod3_quad_helpers :
    (∀ r s u v : ZMod 3, r ≠ 0 → s ≠ 0 → ¬ (r = u * u - v * v ∧ s = u * v + v * u)) ∧
    (∀ p : ZMod 3 × ZMod 3, p ≠ (0, 0) → p ≠ (1, 0) → p ≠ (1, 1) →
      let d := zmod3Mul ((1, 1) - p) (p - (1, 0))
      let q := zmod3Mul d d - zmod3Mul (zmod3Mul (zmod3Mul (1, 0) p) ((1, 1) - p)) (p - (1, 0))
      q.1 ≠ 0 ∧ q.2 ≠ 0) ∧
    (∀ t : ZMod 3, t ^ 2 + 1 ≠ 0) :=
  ⟨by decide, by decide, by decide⟩

/-- **Conjecture 3.2 (small field `|F| = 9`)**: for every field `F` of cardinality `9` and every
`a ≠ 0`, `ediam(G_{ℍ, a}) = 4`. -/
theorem ediam_repGraph_hyperbolicPlane₂_card_nine {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 9) {a : F} (ha : a ≠ 0) :
    (repGraph (hyperbolicPlane₂ F) a).ediam = 4 := by
  classical
  rw [ediam_repGraph_hyperbolicPlane₂_eq_one ha]; cases nonempty_fintype F
  have hcardF : Fintype.card F = 9 := Nat.card_eq_fintype_card.symm.trans hcard
  have hchar3 : CharP F 3 :=
    charP_of_card_eq_prime_pow 2 (by decide : Nat.Prime 3) (by rw [hcard]; norm_num)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have : Invertible (2 : F) :=
    invertibleOfNonzero fun h2 ↦ one_ne_zero (by linear_combination (2 : F) * h2 - h3)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have htop_g : Subgroup.zpowers g = ⊤ := Subgroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hg x⟩
  have hord : orderOf g = 8 := by
    rw [← Fintype.card_zpowers, show Fintype.card ↥(Subgroup.zpowers g) = Fintype.card Fˣ by
      simp [htop_g], Fintype.card_units, hcardF]
  have hy8 : (g : F) ^ 8 = 1 := congrArg Units.val (hord ▸ pow_orderOf_eq_one g)
  have hy4 : (g : F) ^ 4 ≠ 1 := fun h4 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h4); rw [hord] at hdvd; omega
  let i : F := (g : F) ^ 2
  have hi_sq : i ^ 2 = -1 := by
    have h4 := (mul_eq_zero.mp (by linear_combination hy8 :
      ((g : F) ^ 4 - 1) * ((g : F) ^ 4 + 1) = 0)).resolve_left (sub_ne_zero.mpr hy4)
    dsimp only [i]; linear_combination h4
  let c : ZMod 3 →+* F := ZMod.castHom (dvd_rfl : 3 ∣ 3) F
  let φ : ZMod 3 × ZMod 3 → F := fun p ↦ c p.1 + c p.2 * i
  have hφ_four : (4 : F) = φ (1, 0) := by
    simp only [φ, map_one, map_zero, zero_mul, add_zero]; linear_combination h3
  have hφ_sub : ∀ p q : ZMod 3 × ZMod 3, φ p - φ q = φ (p - q) := fun p q ↦ by
    dsimp only [φ]; rw [Prod.fst_sub, Prod.snd_sub, map_sub, map_sub]; ring
  have hφ_mul : ∀ p q : ZMod 3 × ZMod 3, φ p * φ q = φ (zmod3Mul p q) := fun p q ↦ by
    dsimp only [φ, zmod3Mul]; rw [map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
    linear_combination (c p.2 * c q.2) * hi_sq
  have hφ_inj : Function.Injective φ := fun p q h ↦ by
    have h0 : φ (p - q) = 0 := by rw [← hφ_sub]; exact sub_eq_zero.mpr h
    by_cases hs : (p - q).2 = 0
    · exact sub_eq_zero.mp (Prod.ext (c.injective (by simpa [φ, hs] using h0)) hs)
    · exfalso; set r := (p - q).1; set s := (p - q).2
      have hsF : c s ≠ 0 := fun h' ↦ hs (c.injective (h'.trans (map_zero c).symm))
      have htF : c (-r * s⁻¹) = i := by
        rw [map_mul, map_neg, map_inv₀]; apply mul_left_cancel₀ hsF
        calc c s * (-c r * (c s)⁻¹) = -c r * (c s * (c s)⁻¹) := by ring
          _ = c s * i := by rw [mul_inv_cancel₀ hsF, mul_one]; linear_combination -h0
      exact zmod3_quad_helpers.2.2 (-r * s⁻¹) (c.injective
        (by rw [map_add, map_pow, map_one, map_zero, htF]; linear_combination hi_sq))
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_prod, hcardF]; rfl⟩).2
  have hnsq_of_ne : ∀ p : ZMod 3 × ZMod 3, p.1 ≠ 0 → p.2 ≠ 0 → ¬ IsSquare (φ p) := by
    rintro p hr hs ⟨z, hz⟩; obtain ⟨⟨u, v⟩, rfl⟩ := hφ_surj z; rw [hφ_mul] at hz
    have heq := hφ_inj hz
    exact zmod3_quad_helpers.1 p.1 p.2 u v hr hs ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  refine ediam_hyperbolicPlane₂_eq_four_of_witness (b := φ (1, 1)) (by omega)
    (fun h1 ↦ absurd (congrArg Prod.snd (hφ_inj (a₂ := (1, 0)) (h1.trans (by simp [φ]))))
      (by decide))
    (by rw [show φ (1, 1) ^ 2 - 4 * φ (1, 1) = φ (2, 1) by
          rw [_root_.sq, hφ_mul, hφ_four, hφ_mul, hφ_sub]; rfl]
        exact hnsq_of_ne (2, 1) (by decide) (by decide))
    (fun x hx0 hx1 hxb ↦ by
      obtain ⟨p, rfl⟩ := hφ_surj x
      obtain ⟨hq1, hq2⟩ := zmod3_quad_helpers.2.1 p
        (fun h ↦ hx0 (h ▸ by simp [φ])) (fun h ↦ hx1 (h ▸ by simp [φ])) (fun h ↦ hxb (by rw [h]))
      rw [show (1 : F) = φ (1, 0) by simp [φ], hφ_four, hφ_sub, hφ_sub, hφ_mul, _root_.sq,
        hφ_mul, hφ_mul, hφ_mul, hφ_mul, hφ_sub]
      exact hnsq_of_ne _ hq1 hq2)
end ConjectureAndSmallHyperbolicPlanes
end Papers.arxiv_2503_01721
end
