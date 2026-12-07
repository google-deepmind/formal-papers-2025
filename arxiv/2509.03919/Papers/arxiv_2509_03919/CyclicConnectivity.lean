module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919v2, https://arxiv.org/abs/2509.03919v2, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2509_03919.WhenEmpty

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Connectivity and Diameter of the Difference Graph on Finite Cyclic Groups

Subsection 4.1 of S. Bera and P. J. Cameron, *"On the difference of the intersection power graph
and the power graph of a finite group"* (`arXiv:2509.03919v2`), formalized on canonical `Mathlib`
and `PaperLib` carriers under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2509_03919.divisorGraph1`, `Papers.arxiv_2509_03919.divisorGraph`,
  `Papers.arxiv_2509_03919.cyclicBaseGraph1Iso`, `Papers.arxiv_2509_03919.cyclicBaseGraphIso`
- `Papers.arxiv_2509_03919.isEmpty_divisorGraphVertex_iff`,
  `Papers.arxiv_2509_03919.isEmpty_baseGraphVertex_of_isCyclic_iff`,
  `Papers.arxiv_2509_03919.isEmpty_diffGraphVertex_of_isCyclic_iff`,
  `Papers.arxiv_2509_03919.isolatedVertices_of_isCyclic_of_nonempty`
- `Papers.arxiv_2509_03919.connected_and_diam_le_three_baseGraph_of_isCyclic`,
  `Papers.arxiv_2509_03919.divisorGraph_cube_mul_prime_adj_iff`,
  `Papers.arxiv_2509_03919.connected_and_diam_eq_three_divisorGraph_cube_mul_prime`,
  `Papers.arxiv_2509_03919.connected_and_diam_le_three_diffGraph_of_isCyclic`,
  `Papers.arxiv_2509_03919.connected_and_diam_eq_three_diffGraph_zmod_cube_mul_prime`

## Source correspondence (`Diff-R2_DM_-Unmarked.tex`)
- Line 433: `divisorGraph1`, `divisorGraphVertex`, `divisorGraph`, `cyclicBaseGraph1Iso`,
  `cyclicBaseGraphIso`, `diffGraphToBaseGraphHom`, `edist_diffGraph_eq_of_ne_base`,
  `edist_diffGraph_eq_two_of_eq_base`.
- Lines 436–493 (Lemma 4.3): `isEmpty_divisorGraphVertex_iff`,
  `mem_divisorGraphVertex_iff_of_not_isPrimePowOrSemiprime`,
  `isEmpty_baseGraphVertex_of_isCyclic_iff`, `isolatedVertices_of_isCyclic_of_nonempty`,
  `connected_and_diam_le_three_divisorGraph`, `connected_and_diam_le_three_baseGraph_of_isCyclic`.
- Lines 494–500 (Remark 4.4):
  `mem_divisorGraphVertex_cube_mul_prime_iff`, `divisorGraph_cube_mul_prime_adj_iff`,
  `connected_and_diam_eq_three_divisorGraph_cube_mul_prime`,
  `connected_and_diam_eq_three_baseGraph_zmod_cube_mul_prime`.
- Lines 502–513 (Theorem 4.5): `isEmpty_diffGraphVertex_of_isCyclic_iff`,
  `connected_and_diam_le_three_diffGraph_of_isCyclic`,
  `connected_diffGraph_of_isCyclic_of_two_le_card_iff`,
  `connected_and_diam_eq_three_diffGraph_zmod_cube_mul_prime`.

## Formalization Notes
None in Subsection 4.1.
-/
public section
namespace Papers.arxiv_2509_03919

/-! ### 1. Arithmetic Divisor Base Graphs and Cyclic-Group Isomorphisms -/

/-- The undeleted divisor base graph $\mathcal{B}_1(n)$ on the divisors of `n`: two divisors `x`
and `y` are adjacent iff neither divides the other and `1 < Nat.gcd x y`. -/
def divisorGraph1 (n : ℕ) : SimpleGraph {d : ℕ // d ∈ n.divisors} where
  Adj x y := ¬ x.1 ∣ y.1 ∧ ¬ y.1 ∣ x.1 ∧ 1 < Nat.gcd x.1 y.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, by rw [Nat.gcd_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 dvd_rfl⟩
/-- Definitional expansion of `divisorGraph1`. -/
theorem divisorGraph1_def (n : ℕ) : divisorGraph1 n =
    { Adj := fun x y ↦ ¬ x.1 ∣ y.1 ∧ ¬ y.1 ∣ x.1 ∧ 1 < Nat.gcd x.1 y.1
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, by rw [Nat.gcd_comm]; exact h.2.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 dvd_rfl⟩ } := by rfl
@[simp, grind =] theorem divisorGraph1_adj {n : ℕ} {x y : {d : ℕ // d ∈ n.divisors}} :
    (divisorGraph1 n).Adj x y ↔ ¬ x.1 ∣ y.1 ∧ ¬ y.1 ∣ x.1 ∧ 1 < Nat.gcd x.1 y.1 := by rfl
/-- The set of non-isolated vertices of `divisorGraph1 n`. -/
def divisorGraphVertex (n : ℕ) : Set {d : ℕ // d ∈ n.divisors} :=
  {x | ¬ (divisorGraph1 n).IsIsolated x}
/-- Definitional expansion of `divisorGraphVertex`. -/
theorem divisorGraphVertex_def (n : ℕ) :
    divisorGraphVertex n = {x | ¬ (divisorGraph1 n).IsIsolated x} := by rfl
@[simp, grind =] theorem mem_divisorGraphVertex_iff {n : ℕ} {x : {d : ℕ // d ∈ n.divisors}} :
    x ∈ divisorGraphVertex n ↔ ¬ (divisorGraph1 n).IsIsolated x := by rfl
/-- Existential characterization of membership in `divisorGraphVertex n`. -/
theorem mem_divisorGraphVertex_iff_exists_adj {n : ℕ} {x : {d : ℕ // d ∈ n.divisors}} :
    x ∈ divisorGraphVertex n ↔ ∃ y : {d : ℕ // d ∈ n.divisors}, (divisorGraph1 n).Adj x y := by
  rw [mem_divisorGraphVertex_iff, SimpleGraph.IsIsolated]; push Not; rfl
/-- The divisor base graph $\mathcal{B}(n)$ induced on `divisorGraphVertex n`. -/
def divisorGraph (n : ℕ) : SimpleGraph (divisorGraphVertex n) :=
  (divisorGraph1 n).induce (divisorGraphVertex n)
/-- Definitional expansion of `divisorGraph`. -/
theorem divisorGraph_def (n : ℕ) :
    divisorGraph n = (divisorGraph1 n).induce (divisorGraphVertex n) := by rfl
@[simp, grind =] theorem divisorGraph_adj {n : ℕ} {u v : divisorGraphVertex n} :
    (divisorGraph n).Adj u v ↔ (divisorGraph1 n).Adj u.1 v.1 := by rfl

section CyclicIso
variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- Every positive divisor `d` of `Nat.card G` is realized as an element order in cyclic `G`. -/
theorem exists_orderOf_eq_of_dvd_natCard {d : ℕ} (hd0 : d ≠ 0) (hd : d ∣ Nat.card G) :
    ∃ x : G, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hdiv : Nat.card G / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd Nat.card_pos hd⟩
  exact ⟨g ^ (Nat.card G / d), by rw [orderOf_pow' g hdiv, hg,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd Nat.card_pos.ne']⟩
/-- In a finite cyclic group `G`, `Nat.card (H ⊓ K) = Nat.gcd (Nat.card H) (Nat.card K)`. -/
theorem natCard_inf_eq_gcd_of_isCyclic (H K : Subgroup G) :
    Nat.card (H ⊓ K : Subgroup G) = Nat.gcd (Nat.card H) (Nat.card K) := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd (IsCyclic.subgroup_le_iff_card_dvd.mp inf_le_left)
    (IsCyclic.subgroup_le_iff_card_dvd.mp inf_le_right)) ?_
  obtain ⟨x, hx⟩ := exists_orderOf_eq_of_dvd_natCard (G := G)
    (Nat.gcd_ne_zero_left Nat.card_pos.ne')
    ((Nat.gcd_dvd_left (Nat.card H) (Nat.card K)).trans H.card_subgroup_dvd_card)
  have hcx : Nat.card (Subgroup.zpowers x) = Nat.gcd (Nat.card H) (Nat.card K) :=
    (Nat.card_zpowers x).trans hx
  exact hcx ▸ IsCyclic.subgroup_le_iff_card_dvd.mp
    (le_inf (IsCyclic.subgroup_le_iff_card_dvd.mpr (hcx ▸ Nat.gcd_dvd_left _ _))
      (IsCyclic.subgroup_le_iff_card_dvd.mpr (hcx ▸ Nat.gcd_dvd_right _ _)))
/-- Order-divisibility characterization of adjacency in `undeletedDiffGraph G` for cyclic `G`. -/
theorem undeletedDiffGraph_adj_iff_orderOf_of_isCyclic {x y : G} :
    (undeletedDiffGraph G).Adj x y ↔
      ¬ orderOf x ∣ orderOf y ∧ ¬ orderOf y ∣ orderOf x ∧ 1 < Nat.gcd (orderOf x) (orderOf y) := by
  rw [undeletedDiffGraph_adj_iff_zpowers, IsCyclic.subgroup_le_iff_card_dvd,
    IsCyclic.subgroup_le_iff_card_dvd, ne_eq, Subgroup.eq_bot_iff_card,
    natCard_inf_eq_gcd_of_isCyclic, Nat.card_zpowers, Nat.card_zpowers]
  have hpos : 0 < Nat.gcd (orderOf x) (orderOf y) := Nat.gcd_pos_of_pos_left _ (orderOf_pos x)
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, by omega⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨by omega, h2, h3⟩⟩
variable (G) in
private lemma cyclicSubgroups_card_bijective :
    Function.Bijective (fun S : cyclicSubgroups G ↦
      (⟨Nat.card S.1, Nat.mem_divisors.mpr ⟨S.1.card_subgroup_dvd_card, Nat.card_pos.ne'⟩⟩ :
        {d : ℕ // d ∈ (Nat.card G).divisors})) := by
  refine ⟨fun S T h ↦ Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr (congrArg Subtype.val h)),
    fun ⟨d, hd⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_orderOf_eq_of_dvd_natCard (G := G) (Nat.pos_of_mem_divisors hd).ne'
    (Nat.mem_divisors.mp hd).1
  exact ⟨⟨Subgroup.zpowers x, mem_cyclicSubgroups_iff.mpr (Subgroup.isCyclic_zpowers x)⟩,
    Subtype.ext ((Nat.card_zpowers x).trans hx)⟩
variable (G) in
/-- Canonical graph isomorphism `baseGraph1 G ≃g divisorGraph1 (Nat.card G)` for cyclic `G`. -/
noncomputable def cyclicBaseGraph1Iso : baseGraph1 G ≃g divisorGraph1 (Nat.card G) where
  toEquiv := Equiv.ofBijective _ (cyclicSubgroups_card_bijective G)
  map_rel_iff' {S T} := by
    simp only [Equiv.ofBijective_apply, divisorGraph1_adj, baseGraph1_adj,
      IsCyclic.subgroup_le_iff_card_dvd, ne_eq, Subgroup.eq_bot_iff_card,
      natCard_inf_eq_gcd_of_isCyclic]
    have hpos : 0 < Nat.gcd (Nat.card S.1) (Nat.card T.1) := Nat.gcd_pos_of_pos_left _ Nat.card_pos
    exact ⟨fun ⟨h2, h3, h1⟩ ↦ ⟨by omega, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, by omega⟩⟩
variable (G) in @[simp] theorem coe_cyclicBaseGraph1Iso_apply (S : cyclicSubgroups G) :
    (cyclicBaseGraph1Iso G S : ℕ) = Nat.card S.1 := by rfl
private lemma isIsolated_map_iff {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (x : V) : Γ₂.IsIsolated (e x) ↔ Γ₁.IsIsolated x :=
  ⟨fun h y hy ↦ h (e y) (e.map_rel_iff.mpr hy),
    fun h y hy ↦ h (e.symm y) (e.map_rel_iff.mp (by simpa using hy))⟩
variable (G) in
/-- Canonical graph isomorphism `baseGraph G ≃g divisorGraph (Nat.card G)` for cyclic `G`. -/
noncomputable def cyclicBaseGraphIso : baseGraph G ≃g divisorGraph (Nat.card G) where
  toFun S := ⟨cyclicBaseGraph1Iso G S.1, by
    rw [mem_divisorGraphVertex_iff, isIsolated_map_iff]; exact mem_baseGraphVertex_iff.mp S.2⟩
  invFun x := ⟨(cyclicBaseGraph1Iso G).symm x.1, by
    rw [mem_baseGraphVertex_iff, isIsolated_map_iff (cyclicBaseGraph1Iso G).symm]
    exact mem_divisorGraphVertex_iff.mp x.2⟩
  left_inv S := Subtype.ext ((cyclicBaseGraph1Iso G).symm_apply_apply S.1)
  right_inv x := Subtype.ext ((cyclicBaseGraph1Iso G).apply_symm_apply x.1)
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, divisorGraph_adj, baseGraph_adj]
    exact (cyclicBaseGraph1Iso G).map_rel_iff
variable (G) in @[simp] theorem coe_cyclicBaseGraphIso_apply (S : baseGraphVertex G) :
    ((cyclicBaseGraphIso G S : divisorGraphVertex (Nat.card G)) : ℕ) = Nat.card S.1.1 := by rfl
end CyclicIso

/-! ### 2. Isolated Vertices and Emptiness Criteria on Divisors and Cyclic Groups -/

private lemma exists_pq_lt_of_not_isPrimePowOrSemiprime {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ n.IsPrimePowOrSemiprime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ n ∧ p * q < n := by
  rcases (Nat.not_isPrimePowOrSemiprime_iff hn).mp hnot with
    ⟨p, q, r, hp, hq, hr, hpq, -, -, hd⟩ | ⟨p, q, hp, hq, hpq, hd⟩
  · have := Nat.le_of_dvd hn hd; have := hp.two_le; have := hq.two_le; have := hr.two_le
    exact ⟨p, q, hp, hq, hpq, (dvd_mul_right (p * q) r).trans hd, by nlinarith⟩
  · have := Nat.le_of_dvd hn hd; have := hp.two_le; have := hq.two_le
    exact ⟨p, q, hp, hq, hpq, dvd_trans ⟨p, by ring⟩ hd, by nlinarith⟩
/-- For `1 ≤ n`, `Nat.IsPrimePowOrSemiprime n` iff `n.primeFactors.card ≤ 1` or `n = p * q` for
distinct primes `p, q`. -/
theorem isPrimePowOrSemiprime_iff_card_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    n.IsPrimePowOrSemiprime ↔
      n.primeFactors.card ≤ 1 ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hle ↦ ?_) (Or.inr ∘ Or.inr)⟩
  · rcases h with rfl | hpp | hpq
    · exact Or.inl (by simp)
    · obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      refine Or.inl ((Finset.card_le_card (t := {p}) fun q hq ↦ ?_).trans (by simp))
      exact Finset.mem_singleton.mpr ((hp.dvd_iff_eq (Nat.prime_of_mem_primeFactors hq).ne_one).mp
        ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))).symm
    · exact Or.inr hpq
  · by_contra hnot
    obtain ⟨p, q, hp, hq, hpq, hpqn, -⟩ := exists_pq_lt_of_not_isPrimePowOrSemiprime hn hnot
    exact absurd (Finset.one_lt_card.mpr
      ⟨p, Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p q).trans hpqn, by omega⟩,
        q, Nat.mem_primeFactors.mpr ⟨hq, (dvd_mul_left q p).trans hpqn, by omega⟩, hpq⟩) (by omega)
private lemma notMem_divisorGraphVertex_of_eq_one_or_eq_or_prime {n : ℕ}
    {x : {d : ℕ // d ∈ n.divisors}} (hx : x.1 = 1 ∨ x.1 = n ∨ x.1.Prime) :
    x ∉ divisorGraphVertex n := by
  rw [mem_divisorGraphVertex_iff_exists_adj]; rintro ⟨y, hnd1, hnd2, hgcd⟩
  rcases hx with hx1 | hxn | hxp
  exacts [hnd1 (hx1.symm ▸ one_dvd _), hnd2 (by rw [hxn]; exact (Nat.mem_divisors.mp y.2).1),
    hnd1 (by
      rw [(hxp.dvd_iff_eq (by omega)).mp (Nat.gcd_dvd_left x.1 y.1)]; exact Nat.gcd_dvd_right _ _)]
private lemma adj_pq_of_dvd_of_not_dvd {n : ℕ} {x : {d : ℕ // d ∈ n.divisors}}
    (hx1 : x.1 ≠ 1) (hxp : ¬ x.1.Prime) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpx : p ∣ x.1) (hqx : ¬ q ∣ x.1) (hpqn : p * q ∣ n) :
    (divisorGraph1 n).Adj x ⟨p * q, Nat.mem_divisors.mpr ⟨hpqn, (Nat.mem_divisors.mp x.2).2⟩⟩ := by
  refine divisorGraph1_adj.mpr ⟨fun hd ↦ ?_, fun hd ↦ hqx ((dvd_mul_left q p).trans hd),
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors x.2))
      (Nat.dvd_gcd hpx (dvd_mul_right p q)))⟩
  exact ((Nat.dvd_prime hp).mp
    (((hq.coprime_iff_not_dvd.mpr hqx).symm).dvd_of_dvd_mul_right hd)).elim hx1 fun h ↦ hxp (h ▸ hp)
private lemma adj_prime_pow_of_not_dvd {n : ℕ} {x : {d : ℕ // d ∈ n.divisors}}
    {p q α : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpx : p ∣ x.1) (hqx : q ∣ x.1) (hpan : p ^ α ∣ n) (hpax : ¬ p ^ α ∣ x.1) :
    (divisorGraph1 n).Adj x ⟨p ^ α, Nat.mem_divisors.mpr ⟨hpan, (Nat.mem_divisors.mp x.2).2⟩⟩ := by
  have hα0 : α ≠ 0 := fun h0 ↦ hpax (by simp [h0])
  exact divisorGraph1_adj.mpr
    ⟨fun hd ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hqx.trans hd))), hpax,
      hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors x.2))
        (Nat.dvd_gcd hpx (dvd_pow_self p hα0)))⟩
private lemma exists_prime_ordProj_not_dvd {d n : ℕ} (hd0 : d ≠ 0) (hn0 : n ≠ 0)
    (hdn : d ∣ n) (hne : d ≠ n) : ∃ p ∈ n.primeFactors, ¬ p ^ (n.factorization p) ∣ d := by
  by_contra! hall
  refine hne (Nat.eq_of_factorization_eq hd0 hn0 fun p ↦
    le_antisymm ((Nat.factorization_le_iff_dvd hd0 hn0).mpr hdn p) ?_)
  by_cases hp : p.Prime ∧ p ∣ n
  · exact (hp.1.pow_dvd_iff_le_factorization hd0).mp
      (hall p (Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hn0⟩))
  · exact (not_and_or.mp hp).elim (fun h ↦ by simp [Nat.factorization_eq_zero_of_not_prime n h])
      (fun h ↦ by simp [Nat.factorization_eq_zero_of_not_dvd h])
private lemma exists_mem_ne_of_one_lt_card {s : Finset ℕ} (hlt : 1 < s.card) (p : ℕ) :
    ∃ q ∈ s, q ≠ p := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  exact if hap : a = p then ⟨b, hb, fun hbp ↦ hab (hap.trans hbp.symm)⟩ else ⟨a, ha, hap⟩
private lemma not_prime_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a * b).Prime := fun hpr ↦ by
  rcases (Nat.dvd_prime hpr).mp (dvd_mul_right a b) with h1 | heq <;> nlinarith
private lemma not_dvd_of_notMem {n q : ℕ} (hq : q.Prime) (x : {d : ℕ // d ∈ n.divisors})
    (h : q ∉ x.1.primeFactors) : ¬ q ∣ x.1 :=
  fun hd ↦ h (Nat.mem_primeFactors.mpr ⟨hq, hd, (Nat.pos_of_mem_divisors x.2).ne'⟩)
private lemma mem_pf_of_dvd {n p : ℕ} (hp : p.Prime) (x : {d : ℕ // d ∈ n.divisors})
    (hpx : p ∣ x.1) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, hpx.trans (Nat.mem_divisors.mp x.2).1, (Nat.mem_divisors.mp x.2).2⟩
/-- When `n ≠ 0` and `¬ n.IsPrimePowOrSemiprime`, a divisor `x` of `n` lies in
`divisorGraphVertex n` iff `x ≠ 1`, `x ≠ n`, and `¬ x.Prime`. -/
theorem mem_divisorGraphVertex_iff_of_not_isPrimePowOrSemiprime {n : ℕ} (hn0 : n ≠ 0)
    (hn : ¬ n.IsPrimePowOrSemiprime) {x : {d : ℕ // d ∈ n.divisors}} :
    x ∈ divisorGraphVertex n ↔ x.1 ≠ 1 ∧ x.1 ≠ n ∧ ¬ x.1.Prime := by
  refine ⟨fun hx ↦ ⟨fun h ↦ notMem_divisorGraphVertex_of_eq_one_or_eq_or_prime (Or.inl h) hx,
    fun h ↦ notMem_divisorGraphVertex_of_eq_one_or_eq_or_prime (Or.inr (Or.inl h)) hx,
    fun h ↦ notMem_divisorGraphVertex_of_eq_one_or_eq_or_prime (Or.inr (Or.inr h)) hx⟩, ?_⟩
  rintro ⟨hx1, hxn, hxp⟩; rw [mem_divisorGraphVertex_iff_exists_adj]
  by_cases hsub : n.primeFactors ⊆ x.1.primeFactors
  · have hlt : 1 < n.primeFactors.card := by
      by_contra! hle
      exact hn ((isPrimePowOrSemiprime_iff_card_primeFactors (by omega)).mpr (Or.inl hle))
    obtain ⟨p, hpmem, hpax⟩ := exists_prime_ordProj_not_dvd (Nat.pos_of_mem_divisors x.2).ne' hn0
      (Nat.mem_divisors.mp x.2).1 hxn
    obtain ⟨q, hqmem, hqp⟩ := exists_mem_ne_of_one_lt_card hlt p
    exact ⟨_, adj_prime_pow_of_not_dvd (Nat.prime_of_mem_primeFactors hpmem)
      (Nat.prime_of_mem_primeFactors hqmem) hqp.symm (Nat.dvd_of_mem_primeFactors (hsub hpmem))
      (Nat.dvd_of_mem_primeFactors (hsub hqmem)) (Nat.ordProj_dvd n p) hpax⟩
  · obtain ⟨q, hqmem, hqnot⟩ := Finset.not_subset.mp hsub
    obtain ⟨hq, hqn, -⟩ := Nat.mem_primeFactors.mp hqmem
    have hqx := not_dvd_of_notMem hq x hqnot
    have hp := Nat.minFac_prime hx1; have hpx := Nat.minFac_dvd x.1
    have hcop := hp.coprime_iff_not_dvd.mpr fun hd ↦
      hqx (by rw [(hq.dvd_iff_eq hp.ne_one).mp hd]; exact hpx)
    exact ⟨_, adj_pq_of_dvd_of_not_dvd hx1 hxp hp hq hpx hqx
      (hcop.mul_dvd_of_dvd_of_dvd (hpx.trans (Nat.mem_divisors.mp x.2).1) hqn)⟩
/-- For `1 ≤ n`, `divisorGraphVertex n` is empty iff `n.IsPrimePowOrSemiprime`. -/
theorem isEmpty_divisorGraphVertex_iff_isPrimePowOrSemiprime {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (divisorGraphVertex n) ↔ n.IsPrimePowOrSemiprime := by
  refine ⟨fun hemp ↦ ?_, ?_⟩
  · by_contra hnot
    obtain ⟨p, q, hp, hq, -, hpqn, hlt⟩ := exists_pq_lt_of_not_isPrimePowOrSemiprime hn hnot
    have hp2 := hp.two_le; have hq2 := hq.two_le
    exact hemp.false ⟨⟨p * q, Nat.mem_divisors.mpr ⟨hpqn, by omega⟩⟩,
      (mem_divisorGraphVertex_iff_of_not_isPrimePowOrSemiprime (by omega) hnot).mpr
        ⟨by nlinarith, hlt.ne, not_prime_mul hp2 hq2⟩⟩
  · rintro (rfl | hpp | ⟨p, q, hp, hq, -, rfl⟩)
    · exact ⟨fun ⟨x, hx⟩ ↦ notMem_divisorGraphVertex_of_eq_one_or_eq_or_prime
        (Or.inl (Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp x.2).1)) hx⟩
    · obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff n).mp hpp; refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨y, hnd1, hnd2, -⟩ := mem_divisorGraphVertex_iff_exists_adj.mp hx
      obtain ⟨i, -, hxi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp x.2).1
      obtain ⟨j, -, hyj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp y.2).1
      exact (le_total i j).elim (fun h ↦ hnd1 (hxi ▸ hyj ▸ Nat.pow_dvd_pow p h))
        (fun h ↦ hnd2 (hyj ▸ hxi ▸ Nat.pow_dvd_pow p h))
    · refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp x.2).1
      rcases (Nat.dvd_prime hp).mp hd₁ with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl <;>
        exact notMem_divisorGraphVertex_of_eq_one_or_eq_or_prime (by rw [← hmul]; simp [hp, hq]) hx
/-- For `1 ≤ n`, `divisorGraphVertex n` is empty iff `n.primeFactors.card ≤ 1` or `n = p * q` for
distinct primes `p, q`. -/
theorem isEmpty_divisorGraphVertex_iff {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (divisorGraphVertex n) ↔
      n.primeFactors.card ≤ 1 ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q :=
  (isEmpty_divisorGraphVertex_iff_isPrimePowOrSemiprime hn).trans
    (isPrimePowOrSemiprime_iff_card_primeFactors hn)
/-- A cyclic group `G` has cardinality `m ≠ 0` iff `G ≃* Multiplicative (ZMod m)`. -/
theorem natCard_eq_iff_nonempty_mulEquiv_zmod {G : Type*} [Group G] [IsCyclic G] {m : ℕ}
    (hm : m ≠ 0) : Nat.card G = m ↔ Nonempty (G ≃* Multiplicative (ZMod m)) :=
  ⟨fun h ↦ h ▸ ⟨(zmodCyclicMulEquiv ‹IsCyclic G›).symm⟩, fun ⟨e⟩ ↦
    let _ : NeZero m := ⟨hm⟩
    (Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m))⟩

section CyclicEmptiness
variable (G : Type*) [Group G] [Finite G] [IsCyclic G]
/-- For finite cyclic `G`, `IsEmpty (baseGraphVertex G) ↔ (Nat.card G).IsPrimePowOrSemiprime`. -/
theorem isEmpty_baseGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime :
    IsEmpty (baseGraphVertex G) ↔ (Nat.card G).IsPrimePowOrSemiprime :=
  (cyclicBaseGraphIso G).toEquiv.isEmpty_congr.trans
    (isEmpty_divisorGraphVertex_iff_isPrimePowOrSemiprime Nat.card_pos)
/-- Emptiness criterion for `baseGraph G` on a finite cyclic group `G`. -/
theorem isEmpty_baseGraphVertex_of_isCyclic_iff :
    IsEmpty (baseGraphVertex G) ↔
      (groupPrimeDivisors G).card ≤ 1 ∨
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q))) := by
  rw [(cyclicBaseGraphIso G).toEquiv.isEmpty_congr,
    isEmpty_divisorGraphVertex_iff Nat.card_pos, ← groupPrimeDivisors_def]
  exact or_congr_right (exists_congr fun p ↦ exists_congr fun q ↦
    and_congr_right fun hp ↦ and_congr_right fun hq ↦ and_congr_right fun _ ↦
      natCard_eq_iff_nonempty_mulEquiv_zmod (mul_ne_zero hp.ne_zero hq.ne_zero))
/-- For finite cyclic `G`, `IsEmpty (diffGraphVertex G) ↔ (Nat.card G).IsPrimePowOrSemiprime`. -/
theorem isEmpty_diffGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime :
    IsEmpty (diffGraphVertex G) ↔ (Nat.card G).IsPrimePowOrSemiprime :=
  isEmpty_diffGraphVertex_iff_isEmpty_baseGraphVertex.trans
    (isEmpty_baseGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime G)
/-- Emptiness criterion for `diffGraph G` on a finite cyclic group `G`. -/
theorem isEmpty_diffGraphVertex_of_isCyclic_iff :
    IsEmpty (diffGraphVertex G) ↔
      (groupPrimeDivisors G).card ≤ 1 ∨
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q))) :=
  isEmpty_diffGraphVertex_iff_isEmpty_baseGraphVertex.trans
    (isEmpty_baseGraphVertex_of_isCyclic_iff G)
variable {G}
/-- Membership in `diffGraphVertex G` for finite cyclic `G` with nonempty difference graph. -/
theorem mem_diffGraphVertex_of_isCyclic_iff (hne : Nonempty (diffGraphVertex G)) {g : G} :
    g ∈ diffGraphVertex G ↔ g ≠ 1 ∧ g ∉ cyclicGenSet G ∧ ¬ (orderOf g).Prime := by
  have hnot : ¬ (Nat.card G).IsPrimePowOrSemiprime := fun h ↦
    ((isEmpty_diffGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime G).mpr h).false hne.some
  let S : cyclicSubgroups G :=
    ⟨.zpowers g, mem_cyclicSubgroups_iff.mpr (Subgroup.isCyclic_zpowers g)⟩
  have hmem : S ∈ baseGraphVertex G ↔ cyclicBaseGraph1Iso G S ∈ divisorGraphVertex (Nat.card G) :=
    by rw [mem_baseGraphVertex_iff, mem_divisorGraphVertex_iff, isIsolated_map_iff]
  rw [mem_diffGraphVertex_iff_zpowers_mem_baseGraphVertex, hmem,
    mem_divisorGraphVertex_iff_of_not_isPrimePowOrSemiprime Nat.card_pos.ne' hnot,
    coe_cyclicBaseGraph1Iso_apply, Nat.card_zpowers, ne_eq, orderOf_eq_one_iff,
    mem_cyclicGenSet_iff, ← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ne_eq]
/-- Isolated vertices of `undeletedDiffGraph G` for cyclic `G` with nonempty `diffGraph G`. -/
theorem isolatedVertices_of_isCyclic_of_nonempty (hne : Nonempty (diffGraphVertex G)) :
    isolatedVertices G = cyclicGenSet G ∪ {g : G | (orderOf g).Prime} ∪ {1} := by
  ext g; rw [mem_isolatedVertices_iff, ← not_not (a := (undeletedDiffGraph G).IsIsolated g),
    ← mem_diffGraphVertex_iff, mem_diffGraphVertex_of_isCyclic_iff hne]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]; tauto
end CyclicEmptiness

/-! ### 3. Connectedness and Diameter Bound $\le 3$ for $\mathcal{B}(n)$ and $\mathcal{B}(G)$ -/

private lemma edist_le_three_of_adj1_walk2 {n : ℕ} {u v : divisorGraphVertex n}
    {m : {d : ℕ // d ∈ n.divisors}} (h1 : (divisorGraph1 n).Adj u.1 m)
    (h2 : (divisorGraph1 n).Adj m v.1) : (divisorGraph n).edist u v ≤ 3 :=
  let w : divisorGraphVertex n := ⟨m, mem_divisorGraphVertex_iff_exists_adj.mpr ⟨v.1, h2⟩⟩
  (SimpleGraph.Walk.cons ((divisorGraph_adj (u := u) (v := w)).mpr h1)
    (.cons ((divisorGraph_adj (u := w) (v := v)).mpr h2) .nil)).edist_le.trans
      (show ((2 : ℕ) : ℕ∞) ≤ 3 by decide)
private lemma edist_le_three_of_adj1_walk3 {n : ℕ} {u v : divisorGraphVertex n}
    {m₁ m₂ : {d : ℕ // d ∈ n.divisors}} (h1 : (divisorGraph1 n).Adj u.1 m₁)
    (h2 : (divisorGraph1 n).Adj m₁ m₂) (h3 : (divisorGraph1 n).Adj m₂ v.1) :
    (divisorGraph n).edist u v ≤ 3 :=
  let w₁ : divisorGraphVertex n := ⟨m₁, mem_divisorGraphVertex_iff_exists_adj.mpr ⟨m₂, h2⟩⟩
  let w₂ : divisorGraphVertex n := ⟨m₂, mem_divisorGraphVertex_iff_exists_adj.mpr ⟨v.1, h3⟩⟩
  (SimpleGraph.Walk.cons ((divisorGraph_adj (u := u) (v := w₁)).mpr h1)
    (.cons ((divisorGraph_adj (u := w₁) (v := w₂)).mpr h2)
      (.cons ((divisorGraph_adj (u := w₂) (v := v)).mpr h3) .nil))).edist_le
private def pqDiv {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q) :
    {d : ℕ // d ∈ n.divisors} :=
  have ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
  have ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
  have hcop := hpp.coprime_iff_not_dvd.mpr fun hd ↦ hpq ((hqp.dvd_iff_eq hpp.ne_one).mp hd).symm
  ⟨p * q, Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd hpn hqn, hn0⟩⟩
private lemma adj_pqDiv {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hpq : p ≠ q) {x : {d : ℕ // d ∈ n.divisors}} (hx1 : x.1 ≠ 1) (hxp : ¬ x.1.Prime)
    (hpx : p ∣ x.1) (hqx : ¬ q ∣ x.1) : (divisorGraph1 n).Adj x (pqDiv hp hq hpq) :=
  adj_pq_of_dvd_of_not_dvd hx1 hxp (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) hpx hqx (Nat.mem_divisors.mp (pqDiv hp hq hpq).2).1
private lemma pqDiv_symm {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hpq : p ≠ q) : pqDiv hp hq hpq = pqDiv hq hp hpq.symm := Subtype.ext (mul_comm p q)
private def powDiv {n pk : ℕ} (hpk : pk ∈ n.primeFactors) : {d : ℕ // d ∈ n.divisors} :=
  ⟨pk ^ (n.factorization pk),
    Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n pk, (Nat.mem_primeFactors.mp hpk).2.2⟩⟩
private lemma vertex_props {n : ℕ} (hnot : ¬ n.IsPrimePowOrSemiprime) (u : divisorGraphVertex n) :
    u.1.1 ≠ 1 ∧ u.1.1 ≠ n ∧ ¬ u.1.1.Prime :=
  (mem_divisorGraphVertex_iff_of_not_isPrimePowOrSemiprime
    (Nat.mem_divisors.mp u.1.2).2 hnot).mp u.2
private lemma edist_le_three_of_dvd_of_primeFactors_eq {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ n.IsPrimePowOrSemiprime) {u v : divisorGraphVertex n}
    (hy_pf : v.1.1.primeFactors = n.primeFactors) (hxy : u.1.1 ∣ v.1.1) :
    (divisorGraph n).edist u v ≤ 3 := by
  obtain ⟨hu1, -, hup⟩ := vertex_props hnot u; obtain ⟨-, hvn, -⟩ := vertex_props hnot v
  have hlt : 1 < n.primeFactors.card := by
    by_contra! hle; exact hnot ((isPrimePowOrSemiprime_iff_card_primeFactors hn).mpr (Or.inl hle))
  obtain ⟨pk, hpk_mem, hnpow_y⟩ := exists_prime_ordProj_not_dvd
    (Nat.pos_of_mem_divisors v.1.2).ne' (by omega) (Nat.mem_divisors.mp v.1.2).1 hvn
  have hpk := Nat.prime_of_mem_primeFactors hpk_mem
  have hpky := Nat.dvd_of_mem_primeFactors (hy_pf.symm ▸ hpk_mem)
  have hα2 : 2 ≤ n.factorization pk := by
    have : n.factorization pk ≠ 0 := fun h ↦ hnpow_y (by simp [h])
    have : n.factorization pk ≠ 1 := fun h ↦ hnpow_y (by simpa [h] using hpky); omega
  obtain ⟨qj, hqj_mem, hqj_ne⟩ := exists_mem_ne_of_one_lt_card hlt pk
  have hqj := Nat.prime_of_mem_primeFactors hqj_mem
  have hwv : (divisorGraph1 n).Adj (powDiv hpk_mem) v.1 := (divisorGraph1 n).adj_symm
    (adj_prime_pow_of_not_dvd hpk hqj hqj_ne.symm hpky
      (Nat.dvd_of_mem_primeFactors (hy_pf.symm ▸ hqj_mem)) (Nat.ordProj_dvd n pk) hnpow_y)
  have hpq_pow {r : ℕ} (hr : r ∈ n.primeFactors) (hrk : pk ≠ r) :
      (divisorGraph1 n).Adj (pqDiv hpk_mem hr hrk) (powDiv hpk_mem) := by
    refine adj_prime_pow_of_not_dvd hpk (Nat.prime_of_mem_primeFactors hr) hrk
      (dvd_mul_right pk r) (dvd_mul_left r pk) (Nat.ordProj_dvd n pk) fun hd ↦ hrk ?_
    exact (((Nat.prime_of_mem_primeFactors hr).dvd_iff_eq hpk.ne_one).mp
      ((mul_dvd_mul_iff_left hpk.ne_zero).mp
        (by simpa [sq] using ((Nat.pow_dvd_pow pk hα2).trans hd : pk ^ 2 ∣ pk * r)))).symm
  by_cases hpkx : pk ∣ u.1.1
  · by_cases hex : ∃ pi ∈ u.1.1.primeFactors, pi ≠ pk
    · obtain ⟨pi, hpi_mem, hpi_ne⟩ := hex
      exact edist_le_three_of_adj1_walk2 (adj_prime_pow_of_not_dvd hpk
        (Nat.prime_of_mem_primeFactors hpi_mem) hpi_ne.symm hpkx
        (Nat.dvd_of_mem_primeFactors hpi_mem) (Nat.ordProj_dvd n pk)
        (fun hd ↦ hnpow_y (hd.trans hxy))) hwv
    · push Not at hex
      exact edist_le_three_of_adj1_walk3 (adj_pqDiv hpk_mem hqj_mem hqj_ne.symm hu1 hup hpkx
        (not_dvd_of_notMem hqj u.1 fun h ↦ hqj_ne (hex qj h))) (hpq_pow hqj_mem hqj_ne.symm) hwv
  · have hpix := Nat.minFac_dvd u.1.1; have hpik : u.1.1.minFac ≠ pk := fun h ↦ hpkx (h ▸ hpix)
    have hpi_mem := mem_pf_of_dvd (Nat.minFac_prime hu1) u.1 hpix
    exact edist_le_three_of_adj1_walk3 (pqDiv_symm hpi_mem hpk_mem hpik ▸
      adj_pqDiv hpi_mem hpk_mem hpik hu1 hup hpix hpkx) (hpq_pow hpi_mem hpik.symm) hwv
private lemma edist_le_three_of_subset_primeFactors {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ n.IsPrimePowOrSemiprime) {u v : divisorGraphVertex n}
    (hsub : u.1.1.primeFactors ⊆ v.1.1.primeFactors) : (divisorGraph n).edist u v ≤ 3 := by
  obtain ⟨hu1, -, hup⟩ := vertex_props hnot u; obtain ⟨hv1, -, hvp⟩ := vertex_props hnot v
  have hu0 : u.1.1 ≠ 0 := (Nat.pos_of_mem_divisors u.1.2).ne'
  have hp := Nat.minFac_prime hu1; have hpx := Nat.minFac_dvd u.1.1
  have hpy := Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpx, hu0⟩))
  by_cases hy_pf : v.1.1.primeFactors = n.primeFactors
  · by_cases hxy : u.1.1 ∣ v.1.1
    · exact edist_le_three_of_dvd_of_primeFactors_eq hn hnot hy_pf hxy
    · by_cases hyx : v.1.1 ∣ u.1.1
      · rw [SimpleGraph.edist_comm]; exact edist_le_three_of_dvd_of_primeFactors_eq hn hnot
          (le_antisymm (Nat.primeFactors_mono (Nat.mem_divisors.mp u.1.2).1 (by omega))
            (hy_pf ▸ Nat.primeFactors_mono hyx hu0)) hyx
      · exact (SimpleGraph.Walk.cons (divisorGraph_adj.mpr ⟨hxy, hyx, hp.one_lt.trans_le
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors u.1.2))
            (Nat.dvd_gcd hpx hpy))⟩) .nil).edist_le.trans (by simp)
  · obtain ⟨q, hq_mem, hq_not_y⟩ := Finset.not_subset.mp fun h ↦
      hy_pf (le_antisymm (Nat.primeFactors_mono (Nat.mem_divisors.mp v.1.2).1 (by omega)) h)
    have hq := Nat.prime_of_mem_primeFactors hq_mem
    have hqx := not_dvd_of_notMem hq u.1 fun h ↦ hq_not_y (hsub h)
    have hp_mem := mem_pf_of_dvd hp u.1 hpx; have hpq : u.1.1.minFac ≠ q := fun h ↦ hqx (h ▸ hpx)
    exact edist_le_three_of_adj1_walk2 (adj_pqDiv hp_mem hq_mem hpq hu1 hup hpx hqx)
      ((divisorGraph1 n).adj_symm
        (adj_pqDiv hp_mem hq_mem hpq hv1 hvp hpy (not_dvd_of_notMem hq v.1 hq_not_y)))
private lemma edist_le_three_divisorGraph {n : ℕ} (hn : 1 ≤ n) (hnot : ¬ n.IsPrimePowOrSemiprime)
    (u v : divisorGraphVertex n) : (divisorGraph n).edist u v ≤ 3 := by
  by_cases hsub1 : u.1.1.primeFactors ⊆ v.1.1.primeFactors
  · exact edist_le_three_of_subset_primeFactors hn hnot hsub1
  · by_cases hsub2 : v.1.1.primeFactors ⊆ u.1.1.primeFactors
    · rw [SimpleGraph.edist_comm]; exact edist_le_three_of_subset_primeFactors hn hnot hsub2
    · obtain ⟨hu1, -, hup⟩ := vertex_props hnot u; obtain ⟨hv1, -, hvp⟩ := vertex_props hnot v
      obtain ⟨p, hp_mem, hp_not_y⟩ := Finset.not_subset.mp hsub1
      obtain ⟨q, hq_mem, hq_not_x⟩ := Finset.not_subset.mp hsub2
      obtain ⟨hp, hpx, -⟩ := Nat.mem_primeFactors.mp hp_mem
      obtain ⟨hq, hqy, -⟩ := Nat.mem_primeFactors.mp hq_mem
      have hpy := not_dvd_of_notMem hp v.1 hp_not_y; have hqx := not_dvd_of_notMem hq u.1 hq_not_x
      have hpq : p ≠ q := fun h ↦ hqx (h ▸ hpx)
      have hpn := mem_pf_of_dvd hp u.1 hpx; have hqn := mem_pf_of_dvd hq v.1 hqy
      exact edist_le_three_of_adj1_walk2 (adj_pqDiv hpn hqn hpq hu1 hup hpx hqx)
        (pqDiv_symm hpn hqn hpq ▸ (divisorGraph1 n).adj_symm
          (adj_pqDiv hqn hpn hpq.symm hv1 hvp hqy hpy))
private lemma connected_and_diam_le_of_forall_edist_le {V : Type*} [Nonempty V]
    {Γ : SimpleGraph V} {k : ℕ} (h : ∀ u v : V, Γ.edist u v ≤ k) :
    Γ.Connected ∧ Γ.ediam ≤ k ∧ Γ.diam ≤ k := by
  have hediam : Γ.ediam ≤ k := SimpleGraph.ediam_le_of_edist_le h
  exact ⟨Γ.connected_of_ediam_ne_top (ne_top_of_lt (lt_of_le_of_lt hediam (ENat.natCast_lt_top k))),
    hediam, (ENat.toNat_le_toNat hediam (ENat.natCast_ne_top k)).trans (by simp)⟩
/-- When `1 ≤ n` and `¬ n.IsPrimePowOrSemiprime`, `divisorGraph n` is connected with `ediam ≤ 3`
and `diam ≤ 3`. -/
theorem connected_and_diam_le_three_divisorGraph {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ n.IsPrimePowOrSemiprime) :
    (divisorGraph n).Connected ∧ (divisorGraph n).ediam ≤ 3 ∧ (divisorGraph n).diam ≤ 3 :=
  @connected_and_diam_le_of_forall_edist_le _
    (not_isEmpty_iff.mp ((isEmpty_divisorGraphVertex_iff_isPrimePowOrSemiprime hn).not.mpr hnot))
    (divisorGraph n) 3 (edist_le_three_divisorGraph hn hnot)
private lemma iso_ediam_eq {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) : Γ₁.ediam = Γ₂.ediam :=
  le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ (e.edist_eq u v).symm.trans_le
    SimpleGraph.edist_le_ediam) (SimpleGraph.ediam_le_of_edist_le fun a b ↦
      (e.symm.edist_eq a b).symm.trans_le SimpleGraph.edist_le_ediam)
private lemma iso_diam_eq {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) : Γ₁.diam = Γ₂.diam := by simp only [SimpleGraph.diam, iso_ediam_eq e]
/-- Connectedness and diameter bound `≤ 3` for `baseGraph G` on cyclic `G` when nonempty. -/
theorem connected_and_diam_le_three_baseGraph_of_nonempty {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hne : Nonempty (baseGraphVertex G)) :
    (baseGraph G).Connected ∧ (baseGraph G).ediam ≤ 3 ∧ (baseGraph G).diam ≤ 3 := by
  obtain ⟨hc, hed, hd⟩ := connected_and_diam_le_three_divisorGraph Nat.card_pos fun h ↦
    ((isEmpty_baseGraphVertex_of_isCyclic_iff_isPrimePowOrSemiprime G).mpr h).false hne.some
  let e := cyclicBaseGraphIso G
  exact ⟨e.connected_iff.mpr hc, (iso_ediam_eq e).trans_le hed, (iso_diam_eq e).trans_le hd⟩
/-- Connectedness and diameter bound `≤ 3` for `baseGraph G` on cyclic `G` outside empty cases. -/
theorem connected_and_diam_le_three_baseGraph_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G]
    (hG : ¬ ((groupPrimeDivisors G).card ≤ 1 ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q))))) :
    (baseGraph G).Connected ∧ (baseGraph G).ediam ≤ 3 ∧ (baseGraph G).diam ≤ 3 :=
  connected_and_diam_le_three_baseGraph_of_nonempty
    (not_isEmpty_iff.mp ((isEmpty_baseGraphVertex_of_isCyclic_iff G).not.mpr hG))

/-! ### 4. Sharpness of the Diameter-3 Bound on Divisor and Cyclic Base Graphs -/

private lemma not_isPrimePowOrSemiprime_cube_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : ¬ (p ^ 3 * q).IsPrimePowOrSemiprime :=
  (Nat.not_isPrimePowOrSemiprime_iff (mul_pos (pow_pos hp.pos 3) hq.pos)).mpr
    (Or.inr ⟨p, q, hp, hq, hpq, ⟨p, by ring⟩⟩)
private lemma not_dvd_pow_of_prime_ne {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ q ∣ p ^ k := fun hd ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd))
/-- For distinct primes `p` and `q`, `divisorGraphVertex (p ^ 3 * q)` consists of `p ^ 2`, `p * q`,
`p ^ 3`, and `p ^ 2 * q`. -/
theorem mem_divisorGraphVertex_cube_mul_prime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x : {d : ℕ // d ∈ (p ^ 3 * q).divisors}} :
    x ∈ divisorGraphVertex (p ^ 3 * q) ↔
      x.1 = p ^ 2 ∨ x.1 = p * q ∨ x.1 = p ^ 3 ∨ x.1 = p ^ 2 * q := by
  rw [mem_divisorGraphVertex_iff_of_not_isPrimePowOrSemiprime
    (mul_ne_zero (pow_ne_zero 3 hp.ne_zero) hq.ne_zero)
    (not_isPrimePowOrSemiprime_cube_mul_prime hp hq hpq)]
  have hp2 := hp.two_le; have hq2 := hq.two_le; have hp3_eq : p ^ 3 = p * p ^ 2 := by ring
  have hlt1 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
  refine ⟨fun ⟨hx1, hxn, hxp⟩ ↦ ?_, ?_⟩
  · obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp x.2).1
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
    rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl <;> interval_cases i <;>
      (rw [← hmul] at hx1 hxn hxp ⊢;
        try simp only [pow_zero, pow_one, one_mul, mul_one] at hx1 hxn hxp ⊢) <;>
      first | exact absurd rfl hx1 | exact absurd rfl hxn | exact absurd hp hxp |
        exact absurd hq hxp | simp
  · rintro (hx | hx | hx | hx) <;> rw [hx]
    exacts [⟨by nlinarith, by nlinarith, by simpa [sq] using not_prime_mul hp2 hp2⟩,
      ⟨by nlinarith, by nlinarith, not_prime_mul hp2 hq2⟩,
      ⟨by nlinarith, by nlinarith, hp3_eq ▸ not_prime_mul hp2 (by nlinarith)⟩,
      ⟨by nlinarith, by nlinarith, not_prime_mul (by nlinarith) hq2⟩]
/-- For distinct primes `p` and `q`, two vertices of `divisorGraph (p ^ 3 * q)` are adjacent iff
they form one of the three edges of the path `p ^ 2 ~ p * q ~ p ^ 3 ~ p ^ 2 * q`. -/
theorem divisorGraph_cube_mul_prime_adj_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {u v : divisorGraphVertex (p ^ 3 * q)} :
    (divisorGraph (p ^ 3 * q)).Adj u v ↔
      (u.1.1 = p ^ 2 ∧ v.1.1 = p * q) ∨ (u.1.1 = p * q ∧ v.1.1 = p ^ 2) ∨
      (u.1.1 = p * q ∧ v.1.1 = p ^ 3) ∨ (u.1.1 = p ^ 3 ∧ v.1.1 = p * q) ∨
      (u.1.1 = p ^ 3 ∧ v.1.1 = p ^ 2 * q) ∨ (u.1.1 = p ^ 2 * q ∧ v.1.1 = p ^ 3) := by
  have hd1 : p ^ 2 ∣ p ^ 3 := ⟨p, by ring⟩; have hd3 : p * q ∣ p ^ 2 * q := ⟨p, by ring⟩
  have hd2 : p ^ 2 ∣ p ^ 2 * q := dvd_mul_right (p ^ 2) q
  have hnd_q {a k : ℕ} : ¬ a * q ∣ p ^ k := fun hd ↦
    not_dvd_pow_of_prime_ne hp hq hpq ((dvd_mul_left q a).trans hd)
  have hnd_p {k : ℕ} : ¬ p ^ (k + 1) ∣ p ^ k * q := fun hd ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp
    ((mul_dvd_mul_iff_left (pow_ne_zero k hp.ne_zero)).mp (by simpa [pow_succ] using hd))).symm
  have hnd_p2 : ¬ p ^ 2 ∣ p * q := by simpa using @hnd_p 1
  have hgcd {a b : ℕ} (ha : p ∣ a) (hb : p ∣ b) (ha0 : 0 < a) : 1 < Nat.gcd a b :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha0) (Nat.dvd_gcd ha hb))
  have fwd {a b : ℕ} (h : (a = p ^ 2 ∧ b = p * q) ∨ (a = p * q ∧ b = p ^ 3) ∨
      (a = p ^ 3 ∧ b = p ^ 2 * q)) : ¬ a ∣ b ∧ ¬ b ∣ a ∧ 1 < Nat.gcd a b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hnd_p2, hnd_q, hgcd ⟨p, sq p⟩ (dvd_mul_right p q) (pow_pos hp.pos 2)⟩,
      ⟨hnd_q, fun h ↦ hnd_p2 (hd1.trans h),
        hgcd (dvd_mul_right p q) ⟨p ^ 2, by ring⟩ (mul_pos hp.pos hq.pos)⟩,
      ⟨hnd_p, hnd_q, hgcd ⟨p ^ 2, by ring⟩ ⟨p * q, by ring⟩ (pow_pos hp.pos 3)⟩]
  have sym {a b : ℕ} (h : ¬ a ∣ b ∧ ¬ b ∣ a ∧ 1 < a.gcd b) : ¬ b ∣ a ∧ ¬ a ∣ b ∧ 1 < b.gcd a :=
    ⟨h.2.1, h.1, Nat.gcd_comm a b ▸ h.2.2⟩
  rw [divisorGraph_adj, divisorGraph1_adj]; refine ⟨fun ⟨h1, h2, _⟩ ↦ ?_, ?_⟩
  · rcases (mem_divisorGraphVertex_cube_mul_prime_iff hp hq hpq).mp u.2 with hu | hu | hu | hu <;>
      rcases (mem_divisorGraphVertex_cube_mul_prime_iff hp hq hpq).mp v.2 with hv | hv | hv | hv <;>
      (rw [hu, hv] at h1 h2 ⊢;
        first | exact (h1 dvd_rfl).elim | exact (h1 hd1).elim | exact (h1 hd2).elim |
          exact (h1 hd3).elim | exact (h2 hd1).elim | exact (h2 hd2).elim |
          exact (h2 hd3).elim | simp)
  · rintro (h | h | h | h | h | h)
    exacts [fwd (Or.inl h), sym (fwd (Or.inl h.symm)), fwd (Or.inr (Or.inl h)),
      sym (fwd (Or.inr (Or.inl h.symm))), fwd (Or.inr (Or.inr h)),
      sym (fwd (Or.inr (Or.inr h.symm)))]
/-- For distinct primes `p` and `q`, `divisorGraph (p ^ 3 * q)` is connected with exact extended
diameter and diameter `3`. -/
theorem connected_and_diam_eq_three_divisorGraph_cube_mul_prime {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (divisorGraph (p ^ 3 * q)).Connected ∧
      (divisorGraph (p ^ 3 * q)).ediam = 3 ∧ (divisorGraph (p ^ 3 * q)).diam = 3 := by
  have hn0 : p ^ 3 * q ≠ 0 := mul_ne_zero (pow_ne_zero 3 hp.ne_zero) hq.ne_zero
  obtain ⟨hconn, hediam_le, -⟩ := connected_and_diam_le_three_divisorGraph (Nat.pos_of_ne_zero hn0)
    (not_isPrimePowOrSemiprime_cube_mul_prime hp hq hpq)
  have hp2 := hp.two_le; have hq2 := hq.two_le
  let u : divisorGraphVertex (p ^ 3 * q) := ⟨⟨p ^ 2, Nat.mem_divisors.mpr ⟨⟨p * q, by ring⟩, hn0⟩⟩,
    (mem_divisorGraphVertex_cube_mul_prime_iff hp hq hpq).mpr (Or.inl rfl)⟩
  let w : divisorGraphVertex (p ^ 3 * q) := ⟨⟨p ^ 2 * q, Nat.mem_divisors.mpr ⟨⟨p, by ring⟩, hn0⟩⟩,
    (mem_divisorGraphVertex_cube_mul_prime_iff hp hq hpq).mpr (by simp)⟩
  have huw_ne : u ≠ w := fun h ↦ by have : p ^ 2 = p ^ 2 * q := congrArg (·.1.1) h; nlinarith
  have hcommon : (divisorGraph (p ^ 3 * q)).commonNeighbors u w = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨huz, hwz⟩ ↦ by
      rw [SimpleGraph.mem_neighborSet, divisorGraph_adj, divisorGraph1_adj] at huz hwz
      rcases (mem_divisorGraphVertex_cube_mul_prime_iff hp hq hpq).mp z.2 with hz | hz | hz | hz
      exacts [huz.1 (by change p ^ 2 ∣ z.1.1; rw [hz]),
        hwz.2.1 (by change z.1.1 ∣ p ^ 2 * q; rw [hz]; exact ⟨p, by ring⟩),
        huz.1 (by change p ^ 2 ∣ z.1.1; rw [hz]; exact ⟨p, by ring⟩),
        hwz.1 (by change p ^ 2 * q ∣ z.1.1; rw [hz])]
  have hed : (divisorGraph (p ^ 3 * q)).ediam = 3 := le_antisymm hediam_le
    ((Order.add_one_le_of_lt (SimpleGraph.two_lt_edist_iff.mpr ⟨huw_ne,
      fun h ↦ (divisorGraph1_adj.mp (divisorGraph_adj.mp h)).1 (dvd_mul_right _ q), hcommon⟩)).trans
      SimpleGraph.edist_le_ediam)
  exact ⟨hconn, hed, by rw [SimpleGraph.diam, hed]; rfl⟩
/-- For distinct primes `p` and `q`, `baseGraph (Multiplicative (ZMod (p ^ 3 * q)))` is connected
with exact extended diameter and diameter `3`. -/
theorem connected_and_diam_eq_three_baseGraph_zmod_cube_mul_prime {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (baseGraph (Multiplicative (ZMod (p ^ 3 * q)))).Connected ∧
      (baseGraph (Multiplicative (ZMod (p ^ 3 * q)))).ediam = 3 ∧
      (baseGraph (Multiplicative (ZMod (p ^ 3 * q)))).diam = 3 := by
  let G := Multiplicative (ZMod (p ^ 3 * q))
  have _ : NeZero (p ^ 3 * q) := ⟨mul_ne_zero (pow_ne_zero 3 hp.ne_zero) hq.ne_zero⟩
  have _ : IsCyclic G := isAddCyclic_additive_iff.mp inferInstance
  have hcard : p ^ 3 * q = Nat.card G :=
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ 3 * q))).symm
  let e := cyclicBaseGraphIso G
  obtain ⟨hc, hed, hd⟩ := hcard ▸ connected_and_diam_eq_three_divisorGraph_cube_mul_prime hp hq hpq
  exact ⟨e.connected_iff.mpr hc, (iso_ediam_eq e).trans hed, (iso_diam_eq e).trans hd⟩

/-! ### 5. Quotient Metric Lifting and Diameter Bound on Cyclic Difference Graphs -/

/-- Canonical surjective graph homomorphism from `diffGraph G` to `baseGraph G`. -/
def diffGraphToBaseGraphHom (G : Type*) [Group G] : diffGraph G →g baseGraph G where
  toFun := diffGraphToBaseGraph
  map_rel' := diffGraph_adj_iff_baseGraph_adj.mp
@[simp] theorem diffGraphToBaseGraphHom_apply {G : Type*} [Group G] (u : diffGraphVertex G) :
    diffGraphToBaseGraphHom G u = diffGraphToBaseGraph u := by rfl
private lemma lift_walk_of_length_ne_zero {G : Type*} [Group G] {a b : baseGraphVertex G}
    (p : (baseGraph G).Walk a b) (hp : p.length ≠ 0) {u v : diffGraphVertex G}
    (hu : diffGraphToBaseGraph u = a) (hv : diffGraphToBaseGraph v = b) :
    ∃ q : (diffGraph G).Walk u v, q.length = p.length := by
  induction p generalizing u with
  | nil => exact (hp rfl).elim
  | @cons a c b hab p' ih =>
    cases p' with
    | nil => exact ⟨SimpleGraph.Walk.cons
        (diffGraph_adj_iff_baseGraph_adj.mpr (hu.symm ▸ hv.symm ▸ hab)) .nil, rfl⟩
    | cons _ _ =>
      obtain ⟨w, hw⟩ := surjective_diffGraphToBaseGraph (G := G) c
      obtain ⟨q', hq'⟩ := ih (by simp) hw hv
      exact ⟨SimpleGraph.Walk.cons
        (diffGraph_adj_iff_baseGraph_adj.mpr (hu.symm ▸ hw.symm ▸ hab)) q', congrArg (· + 1) hq'⟩
/-- Vertices in `diffGraph G` with distinct base images preserve `edist` under quotienting. -/
theorem edist_diffGraph_eq_of_ne_base {G : Type*} [Group G] {u v : diffGraphVertex G}
    (hne : diffGraphToBaseGraph u ≠ diffGraphToBaseGraph v) :
    (diffGraph G).edist u v =
      (baseGraph G).edist (diffGraphToBaseGraph u) (diffGraphToBaseGraph v) := by
  refine le_antisymm (le_iInf fun p ↦ ?_) ((diffGraphToBaseGraphHom G).edist_le u v)
  obtain ⟨q, hq⟩ := lift_walk_of_length_ne_zero p
    (fun h0 ↦ hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)) rfl rfl
  simpa [hq] using q.edist_le
/-- Distinct vertices in `diffGraph G` with equal base image have extended distance `2`. -/
theorem edist_diffGraph_eq_two_of_eq_base {G : Type*} [Group G] {u v : diffGraphVertex G}
    (huv : u ≠ v) (heq : diffGraphToBaseGraph u = diffGraphToBaseGraph v) :
    (diffGraph G).edist u v = 2 := by
  refine SimpleGraph.edist_eq_two_iff.mpr ⟨huv, ?_, ?_⟩
  · rw [diffGraph_adj_iff_baseGraph_adj, heq]; exact (baseGraph G).loopless.irrefl _
  · have hni := not_isIsolated_diffGraph u
    rw [SimpleGraph.IsIsolated] at hni; push Not at hni; obtain ⟨w, huw⟩ := hni
    exact ⟨w, huw, diffGraph_adj_iff_baseGraph_adj.mpr
      (heq ▸ diffGraph_adj_iff_baseGraph_adj.mp huw)⟩
private lemma edist_diffGraph_le_max {G : Type*} [Group G] (u v : diffGraphVertex G) :
    (diffGraph G).edist u v ≤
      max 2 ((baseGraph G).edist (diffGraphToBaseGraph u) (diffGraphToBaseGraph v)) := by
  by_cases huv : u = v
  · simp [huv]
  · by_cases heq : diffGraphToBaseGraph u = diffGraphToBaseGraph v
    · simp [edist_diffGraph_eq_two_of_eq_base huv heq]
    · simp [edist_diffGraph_eq_of_ne_base heq]
/-- For any group `G`, `diffGraph G` is connected iff `baseGraph G` is connected. -/
theorem connected_diffGraph_iff_connected_baseGraph (G : Type*) [Group G] :
    (diffGraph G).Connected ↔ (baseGraph G).Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff]
  have hne : Nonempty (diffGraphVertex G) ↔ Nonempty (baseGraphVertex G) := by
    rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_diffGraphVertex_iff_isEmpty_baseGraphVertex]
  refine and_congr ⟨fun h a b ↦ ?_, fun h u v ↦ ?_⟩ hne
  · obtain ⟨u, rfl⟩ := surjective_diffGraphToBaseGraph (G := G) a
    obtain ⟨v, rfl⟩ := surjective_diffGraphToBaseGraph (G := G) b
    exact (h u v).map (diffGraphToBaseGraphHom G)
  · rw [← SimpleGraph.edist_ne_top_iff_reachable]
    exact ne_top_of_le_ne_top (by simp [SimpleGraph.edist_ne_top_iff_reachable.mpr (h _ _)])
      (edist_diffGraph_le_max u v)
/-- Connectedness and diameter bound `≤ 3` for nonempty `diffGraph G` on cyclic `G`. -/
theorem connected_and_diam_le_three_diffGraph_of_nonempty {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hne : Nonempty (diffGraphVertex G)) :
    (diffGraph G).Connected ∧ (diffGraph G).ediam ≤ 3 ∧ (diffGraph G).diam ≤ 3 := by
  obtain ⟨-, hed, -⟩ :=
    connected_and_diam_le_three_baseGraph_of_nonempty ⟨diffGraphToBaseGraph hne.some⟩
  exact @connected_and_diam_le_of_forall_edist_le _ hne (diffGraph G) 3 fun u v ↦
    (edist_diffGraph_le_max u v).trans (max_le (by decide) (SimpleGraph.edist_le_ediam.trans hed))
/-- Connectedness and diameter bound `≤ 3` for `diffGraph G` on cyclic `G` outside empty cases. -/
theorem connected_and_diam_le_three_diffGraph_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G]
    (hG : ¬ ((groupPrimeDivisors G).card ≤ 1 ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q))))) :
    (diffGraph G).Connected ∧ (diffGraph G).ediam ≤ 3 ∧ (diffGraph G).diam ≤ 3 :=
  connected_and_diam_le_three_diffGraph_of_nonempty
    (not_isEmpty_iff.mp ((isEmpty_diffGraphVertex_of_isCyclic_iff G).not.mpr hG))
/-- For finite cyclic `G` with `2 ≤ (groupPrimeDivisors G).card`, `diffGraph G` is connected iff
`G` is not isomorphic to `Multiplicative (ZMod (p * q))` for distinct primes `p, q`. -/
theorem connected_diffGraph_of_isCyclic_of_two_le_card_iff {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hcard : 2 ≤ (groupPrimeDivisors G).card) :
    (diffGraph G).Connected ↔
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q))) :=
  ⟨fun hc hs ↦ ((isEmpty_diffGraphVertex_of_isCyclic_iff G).mpr (Or.inr hs)).false hc.nonempty.some,
    fun hn ↦ (connected_and_diam_le_three_diffGraph_of_isCyclic
      (fun h ↦ h.elim (fun hle ↦ by omega) hn)).1⟩
/-- Sharpness of the cyclic diameter bound on `diffGraph`: for distinct primes `p` and `q`,
`diffGraph (Multiplicative (ZMod (p ^ 3 * q)))` is connected with `ediam = 3` and `diam = 3`. -/
theorem connected_and_diam_eq_three_diffGraph_zmod_cube_mul_prime {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (diffGraph (Multiplicative (ZMod (p ^ 3 * q)))).Connected ∧
      (diffGraph (Multiplicative (ZMod (p ^ 3 * q)))).ediam = 3 ∧
      (diffGraph (Multiplicative (ZMod (p ^ 3 * q)))).diam = 3 := by
  let G := Multiplicative (ZMod (p ^ 3 * q))
  have _ : NeZero (p ^ 3 * q) := ⟨mul_ne_zero (pow_ne_zero 3 hp.ne_zero) hq.ne_zero⟩
  have _ : IsCyclic G := isAddCyclic_additive_iff.mp inferInstance
  obtain ⟨hcb, hedb, -⟩ := connected_and_diam_eq_three_baseGraph_zmod_cube_mul_prime hp hq hpq
  have hconn := (connected_diffGraph_iff_connected_baseGraph G).mpr hcb
  have _ := hcb.nonempty
  obtain ⟨a, b, hab⟩ := SimpleGraph.exists_edist_eq_ediam_of_ne_top (G := baseGraph G)
    (by rw [hedb]; decide)
  obtain ⟨u, rfl⟩ := surjective_diffGraphToBaseGraph (G := G) a
  obtain ⟨v, rfl⟩ := surjective_diffGraphToBaseGraph (G := G) b
  have hed : (diffGraph G).ediam = 3 := le_antisymm
    (connected_and_diam_le_three_diffGraph_of_nonempty hconn.nonempty).2.1
    ((hab.trans hedb).symm.le.trans
      (((diffGraphToBaseGraphHom G).edist_le u v).trans SimpleGraph.edist_le_ediam))
  exact ⟨hconn, hed, by rw [SimpleGraph.diam, hed]; rfl⟩
end Papers.arxiv_2509_03919
