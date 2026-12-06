module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, Peter J. Cameron, "On the
   difference of the intersection power graph and the power graph of a finite group",
   arXiv:2509.03919, https://arxiv.org/abs/2509.03919, DOI:
   https://doi.org/10.1016/j.disc.2026.115387. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2509_03919.BasicProperties
public import Papers.arxiv_2509_03919.CyclicConnectivity

import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2509_03919.PGroups

/-!
# Connectivity, Diameter Bounds, and Isolated Vertices of Difference Graphs

Section 4 main theorems and Subsections 4.2–4.3 of S. Bera and P. J. Cameron, *"On the difference
of the intersection power graph and the power graph of a finite group"* (`arXiv:2509.03919`),
formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean
axioms:

1. **Product family** (`IsOddCyclicProdGeneralizedQuaternion`): $\mathbb{Z}_m \times Q_{2^n}$ with
   $\gcd(m, 2) = 1$ and $n \ge 3$, factor-level characterization, and non-cyclicity.
2. **Subsection 4.2** (`¬ IsCyclic G`, `¬ IsOddCyclicProdGeneralizedQuaternion G`,
   `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`): central-prime product sets
   `centralProdSlice`, `centralProdSetU`, `centralProdSetV`, `centralProdUnion`, clique structure,
   walk bound $\le 2$ inside $\mathcal{V}$, triangle existence, distance $\le 2$ to $\mathcal{V}$,
   and connectedness with diameter $\le 6$.
3. **Subsection 4.3** (`IsOddCyclicProdGeneralizedQuaternion G`): explicit clique
   `oddCyclicQuatSetA`, connectedness and diameter $\le 3$ for all odd $m \ge 1$ and $n \ge 3$, and
   triangle existence (`has_triangle_of_not_isCyclic`) for all finite non-cyclic groups with
   $\lvert\pi(Z(G))\rvert \ge 2$.
4. **Main Section 4 classifications**: connectedness criterion and diameter bound $\le 6$ when
   $\lvert\pi(Z(G))\rvert \ge 2$, counterexample on `Multiplicative (ZMod 12)` to the cyclic branch
   of `\label{t:isol}`, and the sharp 3-way classification of `isolatedVertices G`.

## Main declarations

- `Papers.arxiv_2509_03919.IsOddCyclicProdGeneralizedQuaternion`,
  `Papers.arxiv_2509_03919.isOddCyclicProdGeneralizedQuaternion_iff_exists_prod`
- `Papers.arxiv_2509_03919.primeSubgroupRep`, `Papers.arxiv_2509_03919.centralProdSlice`,
  `Papers.arxiv_2509_03919.centralProdSetU`, `Papers.arxiv_2509_03919.centralProdSetV`,
  `Papers.arxiv_2509_03919.centralProdUnion`
- `Papers.arxiv_2509_03919.isClique_diffGraph_centralProdSetU`,
  `Papers.arxiv_2509_03919.isClique_diffGraph_centralProdSetV`,
  `Papers.arxiv_2509_03919.edist_le_two_of_mem_centralProdUnion`,
  `Papers.arxiv_2509_03919.exists_triangle_diffGraph_of_not_isCyclic_of_not_prod`,
  `Papers.arxiv_2509_03919.exists_mem_centralProdUnion_edist_le_two`,
  `Papers.arxiv_2509_03919.connected_and_diam_le_six_of_not_isCyclic_of_not_prod`
- `Papers.arxiv_2509_03919.oddCyclicQuatSetA`,
  `Papers.arxiv_2509_03919.connected_and_diam_le_three_of_isOddCyclicProdGeneralizedQuaternion`,
  `Papers.arxiv_2509_03919.has_triangle_of_not_isCyclic`
- `Papers.arxiv_2509_03919.connected_diffGraph_iff_of_two_le_center_primes`,
  `Papers.arxiv_2509_03919.connected_and_diam_le_six_diffGraph_of_two_le_center_primes`,
  `Papers.arxiv_2509_03919.mem_isolatedVertices_zmod12_six`,
  `Papers.arxiv_2509_03919.isolatedVertices_classification_of_two_le_center_primes`

## Source correspondence (`Diff-R2_DM_-Unmarked.tex`)

- Lines 403–408 and 780–782: `connected_diffGraph_iff_of_two_le_center_primes`,
  `ediam_and_diam_le_six_of_connected_of_two_le_center_primes`,
  `connected_and_diam_le_six_diffGraph_of_two_le_center_primes`.
- Lines 412–422 and 785–788: `mem_isolatedVertices_zmod12_six`,
  `isolatedVertices_of_not_isCyclic_of_two_le_center_primes`,
  `isolatedVertices_classification_of_two_le_center_primes`.
- Lines 599–641: `IsOddCyclicProdGeneralizedQuaternion`,
  `primeSubgroupRep`, `centralProdSlice`, `centralProdSetU`, `centralProdSetV`, `centralProdUnion`,
  `isClique_diffGraph_centralProdSetU`, `isClique_diffGraph_centralProdSetV`,
  `edist_le_two_of_mem_centralProdUnion`.
- Lines 645–743:
  `exists_triangle_diffGraph_of_not_isCyclic_of_not_prod`,
  `exists_mem_centralProdUnion_edist_le_two`,
  `connected_and_diam_le_six_of_not_isCyclic_of_not_prod`.
- Lines 747–777: `oddCyclicQuatSetA`,
  `connected_and_diam_le_three_zmod_prod_quaternionGroup`,
  `connected_and_diam_le_three_of_isOddCyclicProdGeneralizedQuaternion`,
  `has_triangle_of_not_isCyclic`.

## Formalization Notes

1. **`\label{t:isol}` (lines 412–422)**: In the cyclic non-semiprime branch ($G \cong \mathbb{Z}_m$,
   $m \neq pq$), the formula $\mathcal{G}(\mathbb{Z}_m) \cup \{e\}$ omits elements of prime order:
   on `Multiplicative (ZMod 12)` (`\lvert\pi(Z(G))\rvert = 2`), `Multiplicative.ofAdd 6` has order
   $2$ and is isolated in $\mathbb{D}(G)$, yet lies outside `cyclicGenSet G ∪ {1}`
   (`mem_isolatedVertices_zmod12_six`). Including `{g : G | (orderOf g).Prime}` gives the sharp
   classification (`isolatedVertices_classification_of_two_le_center_primes`).
-/

public section

namespace Papers.arxiv_2509_03919

/-! ### 1. Direct Products of Odd-Order Cyclic Groups and Generalized Quaternion Groups -/

/-- A group `G` belongs to the product family $\mathbb{Z}_m \times Q_{2^n}$ ($\gcd(m, 2) = 1$,
$n \ge 3$) if `G` is isomorphic to `Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2))` for
some `m` coprime to `2` and `n ≥ 3`. -/
def IsOddCyclicProdGeneralizedQuaternion (G : Type*) [Group G] : Prop :=
  ∃ m n : ℕ, Nat.Coprime m 2 ∧ 3 ≤ n ∧
    Nonempty (G ≃* Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2)))
/-- Definitional expansion of `IsOddCyclicProdGeneralizedQuaternion`. -/
theorem isOddCyclicProdGeneralizedQuaternion_def (G : Type*) [Group G] :
    IsOddCyclicProdGeneralizedQuaternion G ↔
      ∃ m n : ℕ, Nat.Coprime m 2 ∧ 3 ≤ n ∧
        Nonempty (G ≃* Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2))) := by rfl
/-- Group isomorphisms preserve `IsOddCyclicProdGeneralizedQuaternion`. -/
theorem isOddCyclicProdGeneralizedQuaternion_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsOddCyclicProdGeneralizedQuaternion G ↔ IsOddCyclicProdGeneralizedQuaternion H := by
  simp only [isOddCyclicProdGeneralizedQuaternion_def]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
/-- Factor-level characterization: `IsOddCyclicProdGeneralizedQuaternion G` holds iff `G` is
isomorphic to `C × Q` for a finite odd-order cyclic group `C` and a generalized quaternion `Q`. -/
theorem isOddCyclicProdGeneralizedQuaternion_iff_exists_prod {G : Type*} [Group G] :
    IsOddCyclicProdGeneralizedQuaternion G ↔
      ∃ (C Q : Type) (_ : Group C) (_ : Finite C) (_ : Group Q),
        IsCyclic C ∧ Odd (Nat.card C) ∧ Group.IsGeneralizedQuaternion Q ∧
          Nonempty (G ≃* C × Q) := by
  refine ⟨fun ⟨m, n, hcop, hn, ⟨e⟩⟩ ↦ ?_, fun ⟨C, Q, _, _, _, hcyc, hodd, hquat, ⟨e⟩⟩ ↦ ?_⟩
  · have hm_odd : Odd m := Nat.coprime_two_right.mp hcop
    have : NeZero m := ⟨fun h0 ↦ Nat.not_odd_zero (h0 ▸ hm_odd)⟩
    have hcardC : Nat.card (Multiplicative (ZMod m)) = m :=
      (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)
    exact ⟨Multiplicative (ZMod m), QuaternionGroup (2 ^ (n - 2)), inferInstance, inferInstance,
      inferInstance, isAddCyclic_additive_iff.mp inferInstance, by rwa [hcardC],
      Group.isGeneralizedQuaternion_quaternionGroup_two_pow (by omega), ⟨e⟩⟩
  · obtain ⟨eC⟩ := (natCard_eq_iff_nonempty_mulEquiv_zmod
      (fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd))).mp rfl
    obtain ⟨k, hk, ⟨eQ⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hquat
    exact ⟨Nat.card C, k + 2, Nat.coprime_two_right.mpr hodd, by omega,
      ⟨e.trans (MulEquiv.prodCongr eC eQ)⟩⟩
/-- No group satisfying `IsOddCyclicProdGeneralizedQuaternion` is cyclic. -/
theorem not_isCyclic_of_isOddCyclicProdGeneralizedQuaternion {G : Type*} [Group G]
    (h : IsOddCyclicProdGeneralizedQuaternion G) : ¬ IsCyclic G := by
  obtain ⟨m, n, -, hn, ⟨e⟩⟩ := h
  intro hcyc
  have : IsCyclic (Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2))) :=
    isCyclic_of_surjective e e.surjective
  have hcycQ : IsCyclic (QuaternionGroup (2 ^ (n - 2))) := isCyclic_of_surjective
    (MonoidHom.snd (Multiplicative (ZMod m)) (QuaternionGroup (2 ^ (n - 2)))) fun q ↦ ⟨(1, q), rfl⟩
  exact (Group.isGeneralizedQuaternion_quaternionGroup_two_pow (k := n - 2)
    (by omega)).not_isCyclic hcycQ

/-! ### 2. Non-Cyclic Groups Outside $\mathbb{Z}_m \times Q_{2^n}$ (Subsection 4.2) -/

section NonCyclicNonProd

/-- Canonical generator choice for `S ∈ Group.primeOrderSubgroups q G`, pinned to `z₁` on `⟨z₁⟩`
and `z₂` on `⟨z₂⟩` so that `z₁ * z₂` belongs to both central slices. -/
noncomputable def primeSubgroupRep {G : Type*} [Group G] (z₁ z₂ : G) {q : ℕ}
    (S : Group.primeOrderSubgroups q G) : G := by
  classical
  exact if S.1 = Subgroup.zpowers z₁ then z₁
    else if S.1 = Subgroup.zpowers z₂ then z₂
    else if h : ∃ a : G, Subgroup.zpowers a = S.1 then h.choose else 1
/-- For prime `q`, `primeSubgroupRep z₁ z₂ S` generates `S.1`. -/
theorem zpowers_primeSubgroupRep_eq {G : Type*} [Group G] (z₁ z₂ : G) {q : ℕ} (hq : q.Prime)
    (S : Group.primeOrderSubgroups q G) : Subgroup.zpowers (primeSubgroupRep z₁ z₂ S) = S.1 := by
  classical
  dsimp only [primeSubgroupRep]; split_ifs with h1 h2 hex
  exacts [h1.symm, h2.symm, hex.choose_spec,
    let _ : Fact q.Prime := ⟨hq⟩
    (hex (S.1.isCyclic_iff_exists_zpowers_eq.mp (isCyclic_of_prime_card S.2))).elim]
/-- For prime `q`, `primeSubgroupRep z₁ z₂ S` has order `q`. -/
theorem orderOf_primeSubgroupRep_eq {G : Type*} [Group G] (z₁ z₂ : G) {q : ℕ} (hq : q.Prime)
    (S : Group.primeOrderSubgroups q G) : orderOf (primeSubgroupRep z₁ z₂ S) = q := by
  rw [← Nat.card_zpowers, zpowers_primeSubgroupRep_eq z₁ z₂ hq S, S.2]
/-- On `⟨z₁⟩`, `primeSubgroupRep z₁ z₂` evaluates to `z₁`. -/
theorem primeSubgroupRep_zpowers_left {G : Type*} [Group G] (z₁ z₂ : G) {q : ℕ}
    (S : Group.primeOrderSubgroups q G) (hS : S.1 = Subgroup.zpowers z₁) :
    primeSubgroupRep z₁ z₂ S = z₁ := by
  classical simp only [primeSubgroupRep, hS, ↓reduceIte]
/-- On `⟨z₂⟩` when `orderOf z₁ ≠ orderOf z₂`, `primeSubgroupRep z₁ z₂` evaluates to `z₂`. -/
theorem primeSubgroupRep_zpowers_right {G : Type*} [Group G] (z₁ z₂ : G)
    (hne : orderOf z₁ ≠ orderOf z₂) {q : ℕ} (S : Group.primeOrderSubgroups q G)
    (hS : S.1 = Subgroup.zpowers z₂) : primeSubgroupRep z₁ z₂ S = z₂ := by
  classical
  have hnot1 : Subgroup.zpowers z₂ ≠ Subgroup.zpowers z₁ := fun h1 ↦ hne <| by
    rw [← Nat.card_zpowers z₁, ← Nat.card_zpowers z₂, h1]
  simp only [primeSubgroupRep, hS, hnot1, ↓reduceIte]
/-- The central-prime product slice $U_q = \{z \cdot a_{qs}\}$ attached to `z : G` and prime `q`. -/
def centralProdSlice {G : Type*} [Group G] (z₁ z₂ z : G) (q : ℕ) : Set G :=
  {x : G | ∃ S : Group.primeOrderSubgroups q G, x = z * primeSubgroupRep z₁ z₂ S}
/-- Definitional expansion of `centralProdSlice`. -/
theorem centralProdSlice_def {G : Type*} [Group G] (z₁ z₂ z : G) (q : ℕ) :
    centralProdSlice z₁ z₂ z q =
      {x : G | ∃ S : Group.primeOrderSubgroups q G, x = z * primeSubgroupRep z₁ z₂ S} := by rfl
@[simp, grind =] theorem mem_centralProdSlice_iff {G : Type*} [Group G] {z₁ z₂ z : G} {q : ℕ}
    {x : G} : x ∈ centralProdSlice z₁ z₂ z q ↔
      ∃ S : Group.primeOrderSubgroups q G, x = z * primeSubgroupRep z₁ z₂ S := by rfl
/-- The union $\mathcal{U}_x = \bigcup_{q \in \pi(G) \setminus \{\mathrm{o}(z_1)\}} U_q$. -/
def centralProdSetU {G : Type*} [Group G] (z₁ z₂ : G) : Set G :=
  ⋃ q ∈ (groupPrimeDivisors G).erase (orderOf z₁), centralProdSlice z₁ z₂ z₁ q
/-- Definitional expansion of `centralProdSetU`. -/
theorem centralProdSetU_def {G : Type*} [Group G] (z₁ z₂ : G) :
    centralProdSetU z₁ z₂ =
      ⋃ q ∈ (groupPrimeDivisors G).erase (orderOf z₁), centralProdSlice z₁ z₂ z₁ q := by rfl
@[simp, grind =] theorem mem_centralProdSetU_iff {G : Type*} [Group G] {z₁ z₂ x : G} :
    x ∈ centralProdSetU z₁ z₂ ↔
      ∃ q ∈ (groupPrimeDivisors G).erase (orderOf z₁), x ∈ centralProdSlice z₁ z₂ z₁ q := by
  rw [centralProdSetU_def, Set.mem_iUnion₂]; simp only [exists_prop]
/-- The union $\mathcal{V}_y = \bigcup_{q \in \pi(G) \setminus \{\mathrm{o}(z_2)\}} V_q$. -/
def centralProdSetV {G : Type*} [Group G] (z₁ z₂ : G) : Set G :=
  ⋃ q ∈ (groupPrimeDivisors G).erase (orderOf z₂), centralProdSlice z₁ z₂ z₂ q
/-- Definitional expansion of `centralProdSetV`. -/
theorem centralProdSetV_def {G : Type*} [Group G] (z₁ z₂ : G) :
    centralProdSetV z₁ z₂ =
      ⋃ q ∈ (groupPrimeDivisors G).erase (orderOf z₂), centralProdSlice z₁ z₂ z₂ q := by rfl
@[simp, grind =] theorem mem_centralProdSetV_iff {G : Type*} [Group G] {z₁ z₂ x : G} :
    x ∈ centralProdSetV z₁ z₂ ↔
      ∃ q ∈ (groupPrimeDivisors G).erase (orderOf z₂), x ∈ centralProdSlice z₁ z₂ z₂ q := by
  rw [centralProdSetV_def, Set.mem_iUnion₂]; simp only [exists_prop]
/-- The combined set $\mathcal{V} = \mathcal{U}_x \cup \mathcal{V}_y$. -/
def centralProdUnion {G : Type*} [Group G] (z₁ z₂ : G) : Set G :=
  centralProdSetU z₁ z₂ ∪ centralProdSetV z₁ z₂
/-- Definitional expansion of `centralProdUnion`. -/
theorem centralProdUnion_def {G : Type*} [Group G] (z₁ z₂ : G) :
    centralProdUnion z₁ z₂ = centralProdSetU z₁ z₂ ∪ centralProdSetV z₁ z₂ := by rfl
@[simp, grind =] theorem mem_centralProdUnion_iff {G : Type*} [Group G] {z₁ z₂ x : G} :
    x ∈ centralProdUnion z₁ z₂ ↔ x ∈ centralProdSetU z₁ z₂ ∨ x ∈ centralProdSetV z₁ z₂ := by rfl

private lemma eq_of_le_zpowers_of_card_eq {G : Type*} [Group G] {g : G} (hg : orderOf g ≠ 0)
    {H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ Subgroup.zpowers g) (h₂ : H₂ ≤ Subgroup.zpowers g)
    (hc : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (Nat.card_zpowers g ▸ hg)
  let K₁ := H₁.comap (Subgroup.zpowers g).subtype
  let K₂ := H₂.comap (Subgroup.zpowers g).subtype
  have hmap {H : Subgroup G} (hH : H ≤ Subgroup.zpowers g) :
      (H.comap (Subgroup.zpowers g).subtype).map (Subgroup.zpowers g).subtype = H :=
    Subgroup.map_comap_eq_self (by rwa [Subgroup.range_subtype])
  have hcK : Nat.card K₁ = Nat.card K₂ := by
    have c1 := Nat.card_congr
      (Subgroup.equivMapOfInjective K₁ _ (Subgroup.zpowers g).subtype_injective).toEquiv
    have c2 := Nat.card_congr
      (Subgroup.equivMapOfInjective K₂ _ (Subgroup.zpowers g).subtype_injective).toEquiv
    rw [c1, c2, hmap h₁, hmap h₂, hc]
  exact (hmap h₁).symm.trans ((congrArg (Subgroup.map (Subgroup.zpowers g).subtype)
    (IsCyclic.subgroup_eq_iff_card_eq.mpr hcK)).trans (hmap h₂))
private lemma inf_zpowers_ne_bot_of_mem {G : Type*} [Group G] {c x y : G}
    (hc : c ≠ 1) (hx : c ∈ Subgroup.zpowers x) (hy : c ∈ Subgroup.zpowers y) :
    Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ := fun hbot ↦
  hc (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_inf.mpr ⟨hx, hy⟩))
private lemma mem_zpowers_mul_of_commute_coprime {G : Type*} [Group G] {x y : G}
    (hcomm : Commute x y) (hcop : Nat.Coprime (orderOf x) (orderOf y)) :
    orderOf (x * y) = orderOf x * orderOf y ∧
      x ∈ Subgroup.zpowers (x * y) ∧ y ∈ Subgroup.zpowers (x * y) := by
  let b := orderOf y; let a := orderOf x
  have hgcd := Nat.gcd_eq_gcd_ab b a; rw [hcop.symm.gcd_eq_one] at hgcd; push_cast at hgcd
  have hpow : (x * y) ^ b = x ^ b := by rw [hcomm.mul_pow, pow_orderOf_eq_one, mul_one]
  have hx : x ∈ Subgroup.zpowers (x * y) := Subgroup.mem_zpowers_iff.mpr ⟨b * Nat.gcdA b a, by
    calc (x * y) ^ ((b : ℤ) * Nat.gcdA b a) = ((x * y) ^ (b : ℤ)) ^ Nat.gcdA b a := zpow_mul _ _ _
      _ = x ^ ((1 : ℤ) - (a : ℤ) * Nat.gcdB b a) := by
            rw [zpow_natCast, hpow, ← zpow_natCast, ← zpow_mul]; congr 1; omega
      _ = x := by rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
                    inv_one, mul_one]⟩
  exact ⟨hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx,
    by simpa using mul_mem (inv_mem hx) (Subgroup.mem_zpowers (x * y))⟩
private lemma central_mul_prime_props {G : Type*} [Group G] {z a : G}
    (hz : z ∈ Subgroup.center G) (hp : (orderOf z).Prime) {q : ℕ} (hq : q.Prime)
    (hpq : orderOf z ≠ q) (ha : orderOf a = q) :
    orderOf (z * a) = orderOf z * q ∧
      z ∈ Subgroup.zpowers (z * a) ∧ a ∈ Subgroup.zpowers (z * a) := by
  simpa [ha] using mem_zpowers_mul_of_commute_coprime (Subgroup.mem_center_iff.mp hz a).symm
    (ha ▸ (Nat.coprime_primes hp hq).mpr hpq)
private lemma isClique_undeletedDiffGraph_sliceUnion {G : Type*} [Group G] (z₁ z₂ z : G)
    (hz : z ∈ Subgroup.center G) (hp : (orderOf z).Prime) :
    (undeletedDiffGraph G).IsClique
      (⋃ q ∈ (groupPrimeDivisors G).erase (orderOf z), centralProdSlice z₁ z₂ z q) := by
  intro u₁ hu₁ u₂ hu₂ hne
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_erase, mem_groupPrimeDivisors_iff,
    mem_centralProdSlice_iff] at hu₁ hu₂
  obtain ⟨q₁, ⟨hq₁_ne, hq₁, -, -⟩, S₁, rfl⟩ := hu₁
  obtain ⟨q₂, ⟨hq₂_ne, hq₂, -, -⟩, S₂, rfl⟩ := hu₂
  obtain ⟨ho₁, hz₁_m, ha₁_m⟩ := central_mul_prime_props hz hp hq₁ hq₁_ne.symm
    (orderOf_primeSubgroupRep_eq z₁ z₂ hq₁ S₁)
  obtain ⟨ho₂, hz₂_m, ha₂_m⟩ := central_mul_prime_props hz hp hq₂ hq₂_ne.symm
    (orderOf_primeSubgroupRep_eq z₁ z₂ hq₂ S₂)
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hp; exact hp.ne_one rfl
  have hnot {r₁ r₂ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
      (T₁ : Group.primeOrderSubgroups r₁ G) (T₂ : Group.primeOrderSubgroups r₂ G)
      (hord₁ : orderOf (z * primeSubgroupRep z₁ z₂ T₁) = orderOf z * r₁)
      (hord₂ : orderOf (z * primeSubgroupRep z₁ z₂ T₂) = orderOf z * r₂)
      (hb₁ : primeSubgroupRep z₁ z₂ T₁ ∈ Subgroup.zpowers (z * primeSubgroupRep z₁ z₂ T₁))
      (hb₂ : primeSubgroupRep z₁ z₂ T₂ ∈ Subgroup.zpowers (z * primeSubgroupRep z₁ z₂ T₂))
      (hmem : z * primeSubgroupRep z₁ z₂ T₁ ∈ Subgroup.zpowers (z * primeSubgroupRep z₁ z₂ T₂)) :
      z * primeSubgroupRep z₁ z₂ T₁ = z * primeSubgroupRep z₁ z₂ T₂ := by
    have hr_eq : r₁ = r₂ := ((hr₂.dvd_iff_eq hr₁.ne_one).mp ((mul_dvd_mul_iff_left hp.ne_zero).mp
      (hord₁ ▸ hord₂ ▸ orderOf_dvd_of_mem_zpowers hmem))).symm
    subst hr_eq
    have hT_eq : T₁.1 = T₂.1 := eq_of_le_zpowers_of_card_eq
      (hord₂ ▸ mul_ne_zero hp.ne_zero hr₁.ne_zero)
      (zpowers_primeSubgroupRep_eq z₁ z₂ hr₁ T₁ ▸
        Subgroup.zpowers_le.mpr (Subgroup.zpowers_le.mpr hmem hb₁))
      (zpowers_primeSubgroupRep_eq z₁ z₂ hr₁ T₂ ▸ Subgroup.zpowers_le.mpr hb₂)
      (T₁.2.trans T₂.2.symm)
    rw [Subtype.ext hT_eq]
  exact undeletedDiffGraph_adj.mpr ⟨inf_zpowers_ne_bot_of_mem hz_ne1 hz₁_m hz₂_m,
    fun h12 ↦ hne (hnot hq₁ hq₂ S₁ S₂ ho₁ ho₂ ha₁_m ha₂_m h12),
    fun h21 ↦ hne.symm (hnot hq₂ hq₁ S₂ S₁ ho₂ ho₁ ha₂_m ha₁_m h21)⟩
/-- For central prime-order `z₁`, `centralProdSetU z₁ z₂` is a clique in `undeletedDiffGraph G`. -/
theorem isClique_undeletedDiffGraph_centralProdSetU {G : Type*} [Group G] {z₁ : G} (z₂ : G)
    (hz₁ : z₁ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime) :
    (undeletedDiffGraph G).IsClique (centralProdSetU z₁ z₂) :=
  isClique_undeletedDiffGraph_sliceUnion z₁ z₂ z₁ hz₁ hp₁
/-- For central prime-order `z₂`, `centralProdSetV z₁ z₂` is a clique in `undeletedDiffGraph G`. -/
theorem isClique_undeletedDiffGraph_centralProdSetV {G : Type*} [Group G] (z₁ : G) {z₂ : G}
    (hz₂ : z₂ ∈ Subgroup.center G) (hp₂ : (orderOf z₂).Prime) :
    (undeletedDiffGraph G).IsClique (centralProdSetV z₁ z₂) :=
  isClique_undeletedDiffGraph_sliceUnion z₁ z₂ z₂ hz₂ hp₂
private lemma mul_mem_centralProdSetU_and_V {G : Type*} [Group G] [Finite G] {z₁ z₂ : G}
    (hz₁ : z₁ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime) (hp₂ : (orderOf z₂).Prime)
    (hne : orderOf z₁ ≠ orderOf z₂) :
    z₁ * z₂ ∈ centralProdSetU z₁ z₂ ∧ z₁ * z₂ ∈ centralProdSetV z₁ z₂ := by
  have hp₁_mem := mem_groupPrimeDivisors_iff.mpr ⟨hp₁, orderOf_dvd_natCard z₁, Nat.card_pos.ne'⟩
  have hp₂_mem := mem_groupPrimeDivisors_iff.mpr ⟨hp₂, orderOf_dvd_natCard z₂, Nat.card_pos.ne'⟩
  let S₁ : Group.primeOrderSubgroups (orderOf z₁) G :=
    ⟨Subgroup.zpowers z₁, by rw [Group.mem_primeOrderSubgroups_iff, Nat.card_zpowers]⟩
  let S₂ : Group.primeOrderSubgroups (orderOf z₂) G :=
    ⟨Subgroup.zpowers z₂, by rw [Group.mem_primeOrderSubgroups_iff, Nat.card_zpowers]⟩
  refine ⟨mem_centralProdSetU_iff.mpr ⟨orderOf z₂, Finset.mem_erase.mpr ⟨hne.symm, hp₂_mem⟩, S₂,
      by rw [primeSubgroupRep_zpowers_right z₁ z₂ hne S₂ rfl]⟩,
    mem_centralProdSetV_iff.mpr ⟨orderOf z₁, Finset.mem_erase.mpr ⟨hne, hp₁_mem⟩, S₁, ?_⟩⟩
  rw [primeSubgroupRep_zpowers_left z₁ z₂ S₁ rfl, Subgroup.mem_center_iff.mp hz₁ z₂]
private lemma exists_primeOrderSubgroup_le_zpowers {G : Type*} [Group G] [Finite G] {g : G}
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ orderOf g) :
    ∃ S : Group.primeOrderSubgroups q G, S.1 ≤ Subgroup.zpowers g := by
  have hpos := orderOf_pos g
  have hdiv_ne := Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd hpos hdvd⟩
  exact ⟨⟨Subgroup.zpowers (g ^ (orderOf g / q)), by
      rw [Group.mem_primeOrderSubgroups_iff, Nat.card_zpowers, orderOf_pow' g hdiv_ne,
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd hpos.ne']⟩,
    Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g _)⟩
private lemma mem_diffGraphVertex_mul_central {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G)
    (hz₂ : z₂ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime) (hp₂ : (orderOf z₂).Prime)
    (hne : orderOf z₁ ≠ orderOf z₂) : z₁ * z₂ ∈ diffGraphVertex G := by
  classical
  obtain ⟨hmemU, hmemV⟩ := mul_mem_centralProdSetU_and_V hz₁ hp₁ hp₂ hne
  by_cases hexU : ∃ w ∈ centralProdSetU z₁ z₂, w ≠ z₁ * z₂
  · obtain ⟨w, hw, hw_ne⟩ := hexU
    exact mem_diffGraphVertex_iff_exists_adj.mpr
      ⟨w, isClique_undeletedDiffGraph_centralProdSetU z₂ hz₁ hp₁ hmemU hw hw_ne.symm⟩
  · by_cases hexV : ∃ w ∈ centralProdSetV z₁ z₂, w ≠ z₁ * z₂
    · obtain ⟨w, hw, hw_ne⟩ := hexV
      exact mem_diffGraphVertex_iff_exists_adj.mpr
        ⟨w, isClique_undeletedDiffGraph_centralProdSetV z₁ hz₂ hp₂ hmemV hw hw_ne.symm⟩
    · push Not at hexU hexV; rw [mem_diffGraphVertex_iff]; intro hiso
      obtain ⟨ho12, hz₁_in, hz₂_in⟩ := central_mul_prime_props hz₁ hp₁ hp₂ hne rfl
      have hz₁_ne1 : z₁ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hp₁; exact hp₁.ne_one rfl
      have hz₂_ne1 : z₂ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hp₂; exact hp₂.ne_one rfl
      have hdom : Group.IsPowerDominating G (z₁ * z₂) := by
        rw [Group.isPowerDominating_iff]; intro y
        rcases eq_or_ne y 1 with rfl | hy1
        · exact Or.inr (one_mem _)
        · obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hy1)
          obtain ⟨S, hSy⟩ := exists_primeOrderSubgroup_le_zpowers hq hqy
          have hqG := mem_groupPrimeDivisors_iff.mpr
            ⟨hq, hqy.trans (orderOf_dvd_natCard y), Nat.card_pos.ne'⟩
          have hinf_ne : Subgroup.zpowers (z₁ * z₂) ⊓ Subgroup.zpowers y ≠ ⊥ := by
            by_cases hqp₁ : q = orderOf z₁
            · subst hqp₁
              have hV : z₂ * primeSubgroupRep z₁ z₂ S ∈ centralProdSetV z₁ z₂ :=
                mem_centralProdSetV_iff.mpr ⟨orderOf z₁, Finset.mem_erase.mpr ⟨hne, hqG⟩, S, rfl⟩
              have hrep := mul_left_cancel
                ((hexV _ hV).trans (Subgroup.mem_center_iff.mp hz₁ z₂).symm)
              have hz₁S : z₁ ∈ S.1 := by
                rw [← zpowers_primeSubgroupRep_eq z₁ z₂ hq S, hrep]; exact Subgroup.mem_zpowers z₁
              exact inf_zpowers_ne_bot_of_mem hz₁_ne1 hz₁_in (hSy hz₁S)
            · have hU : z₁ * primeSubgroupRep z₁ z₂ S ∈ centralProdSetU z₁ z₂ :=
                mem_centralProdSetU_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp₁, hqG⟩, S, rfl⟩
              have hrep := mul_left_cancel (hexU _ hU)
              have hz₂S : z₂ ∈ S.1 := by
                rw [← zpowers_primeSubgroupRep_eq z₁ z₂ hq S, hrep]; exact Subgroup.mem_zpowers z₂
              exact inf_zpowers_ne_bot_of_mem hz₂_ne1 hz₂_in (hSy hz₂S)
          by_contra hnor; push Not at hnor
          exact hiso y (undeletedDiffGraph_adj.mpr ⟨hinf_ne, hnor.1, hnor.2⟩)
      have := hp₁.two_le; have := hp₂.two_le
      rcases (Group.isPowerDominating_iff_classification (z₁ * z₂)).mp hdom with
        h1 | htop | ⟨hcyc, -⟩ | ⟨-, hord2⟩
      exacts [by rw [h1, orderOf_one] at ho12; nlinarith,
        hncyc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨z₁ * z₂, htop⟩), hncyc hcyc,
        by rw [ho12] at hord2; nlinarith]
private lemma isClique_diffGraph_of_undeleted {G : Type*} [Group G] {W : Set G} {w₀ : G}
    (hcl : (undeletedDiffGraph G).IsClique W) (hw₀W : w₀ ∈ W) (hw₀V : w₀ ∈ diffGraphVertex G) :
    W ⊆ diffGraphVertex G ∧ (diffGraph G).IsClique {u : diffGraphVertex G | u.1 ∈ W} :=
  ⟨fun x hx ↦ (eq_or_ne x w₀).elim (fun h ↦ h ▸ hw₀V) fun h ↦
      mem_diffGraphVertex_iff_exists_adj.mpr ⟨w₀, hcl hx hw₀W h⟩,
    fun _ hu _ hv huv ↦ diffGraph_adj.mpr (hcl hu hv (Subtype.coe_ne_coe.mpr huv))⟩
/-- In a finite non-cyclic group `G` with central elements `z₁, z₂` of distinct prime orders,
`centralProdSetU z₁ z₂` lies in `diffGraphVertex G` and forms a clique in `diffGraph G`. -/
theorem isClique_diffGraph_centralProdSetU {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G)
    (hz₂ : z₂ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime) (hp₂ : (orderOf z₂).Prime)
    (hne : orderOf z₁ ≠ orderOf z₂) :
    centralProdSetU z₁ z₂ ⊆ diffGraphVertex G ∧
      (diffGraph G).IsClique {u : diffGraphVertex G | u.1 ∈ centralProdSetU z₁ z₂} :=
  isClique_diffGraph_of_undeleted (isClique_undeletedDiffGraph_centralProdSetU z₂ hz₁ hp₁)
    (mul_mem_centralProdSetU_and_V hz₁ hp₁ hp₂ hne).1
    (mem_diffGraphVertex_mul_central hncyc hz₁ hz₂ hp₁ hp₂ hne)
/-- In a finite non-cyclic group `G` with central elements `z₁, z₂` of distinct prime orders,
`centralProdSetV z₁ z₂` lies in `diffGraphVertex G` and forms a clique in `diffGraph G`. -/
theorem isClique_diffGraph_centralProdSetV {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G)
    (hz₂ : z₂ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime) (hp₂ : (orderOf z₂).Prime)
    (hne : orderOf z₁ ≠ orderOf z₂) :
    centralProdSetV z₁ z₂ ⊆ diffGraphVertex G ∧
      (diffGraph G).IsClique {u : diffGraphVertex G | u.1 ∈ centralProdSetV z₁ z₂} :=
  isClique_diffGraph_of_undeleted (isClique_undeletedDiffGraph_centralProdSetV z₁ hz₂ hp₂)
    (mul_mem_centralProdSetU_and_V hz₁ hp₁ hp₂ hne).2
    (mem_diffGraphVertex_mul_central hncyc hz₁ hz₂ hp₁ hp₂ hne)
/-- Every pair of vertices in `centralProdUnion z₁ z₂` has extended distance `≤ 2` in
`diffGraph G`. -/
theorem edist_le_two_of_mem_centralProdUnion {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G)
    (hz₂ : z₂ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime) (hp₂ : (orderOf z₂).Prime)
    (hne : orderOf z₁ ≠ orderOf z₂) {u v : diffGraphVertex G}
    (hu : u.1 ∈ centralProdUnion z₁ z₂) (hv : v.1 ∈ centralProdUnion z₁ z₂) :
    (diffGraph G).edist u v ≤ 2 := by
  by_cases huv : u = v
  · simp [huv]
  · obtain ⟨hsubU, hclU⟩ := isClique_diffGraph_centralProdSetU hncyc hz₁ hz₂ hp₁ hp₂ hne
    obtain ⟨-, hclV⟩ := isClique_diffGraph_centralProdSetV hncyc hz₁ hz₂ hp₁ hp₂ hne
    obtain ⟨h12U, h12V⟩ := mul_mem_centralProdSetU_and_V hz₁ hp₁ hp₂ hne
    let m : diffGraphVertex G := ⟨z₁ * z₂, hsubU h12U⟩
    have hadj_le {a b : diffGraphVertex G} (h : (diffGraph G).Adj a b) :
        (diffGraph G).edist a b ≤ 2 := (SimpleGraph.Walk.cons h .nil).edist_le.trans (by simp)
    have hmix {a b : diffGraphVertex G} (hab : a ≠ b) (haU : a.1 ∈ centralProdSetU z₁ z₂)
        (hbV : b.1 ∈ centralProdSetV z₁ z₂) : (diffGraph G).edist a b ≤ 2 := by
      by_cases ham : a = m
      · exact ham ▸ hadj_le (hclV h12V hbV (ham ▸ hab))
      · by_cases hmb : m = b
        · exact hmb ▸ hadj_le (hclU haU h12U ham)
        · exact (SimpleGraph.Walk.cons (hclU haU h12U ham)
            (.cons (hclV h12V hbV hmb) .nil)).edist_le
    rcases hu with huU | huV <;> rcases hv with hvU | hvV
    exacts [hadj_le (hclU huU hvU huv), hmix huv huU hvV,
      SimpleGraph.edist_comm.trans_le (hmix (Ne.symm huv) hvU huV), hadj_le (hclV huV hvV huv)]

private lemma exists_two_central_prime_orders {G : Type*} [Group G] [Finite G]
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    ∃ z₁ z₂ : G, z₁ ∈ Subgroup.center G ∧ z₂ ∈ Subgroup.center G ∧
      (orderOf z₁).Prime ∧ (orderOf z₂).Prime ∧ orderOf z₁ ≠ orderOf z₂ := by
  obtain ⟨p₁, hp₁_mem, p₂, hp₂_mem, hp₁₂⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hcenter)
  obtain ⟨hp₁, hp₁_dvd, -⟩ := mem_groupPrimeDivisors_iff.mp hp₁_mem
  obtain ⟨hp₂, hp₂_dvd, -⟩ := mem_groupPrimeDivisors_iff.mp hp₂_mem
  have : Fact p₁.Prime := ⟨hp₁⟩; have : Fact p₂.Prime := ⟨hp₂⟩
  obtain ⟨z₁, hz₁⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p₁ hp₁_dvd
  obtain ⟨z₂, hz₂⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p₂ hp₂_dvd
  rw [← Subgroup.orderOf_coe] at hz₁ hz₂
  exact ⟨z₁.1, z₂.1, z₁.2, z₂.2, hz₁ ▸ hp₁, hz₂ ▸ hp₂, by omega⟩
private lemma subsingleton_primeOrderSubgroups_of_card_eq_one {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hk : Nat.card (Group.primeOrderSubgroups q G) = 1) :
    Subsingleton (Group.primeOrderSubgroups q G) ∧
      ∀ H : Subgroup G, Subsingleton (Group.primeOrderSubgroups q H) := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Group.primeOrderSubgroups q G) := Fintype.ofFinite _
  have hsubG : Subsingleton (Group.primeOrderSubgroups q G) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hk])
  refine ⟨hsubG, fun H ↦ ⟨fun ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ ↦ Subtype.ext ?_⟩⟩
  have hmc (K : Subgroup H) : Nat.card (K.map H.subtype) = Nat.card K :=
    (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv).symm
  exact Subgroup.map_injective H.subtype_injective (congrArg Subtype.val
    (hsubG.elim ⟨K₁.map H.subtype, (hmc K₁).trans hK₁⟩ ⟨K₂.map H.subtype, (hmc K₂).trans hK₂⟩))
private lemma natCard_primeOrderSubgroups_eq_one_or_three_le_of_mem {G : Type*} [Group G]
    [Finite G] {q : ℕ} (hq_mem : q ∈ groupPrimeDivisors G) :
    Nat.card (Group.primeOrderSubgroups q G) = 1 ∨
      3 ≤ Nat.card (Group.primeOrderSubgroups q G) := by
  obtain ⟨hq, hqdvd, -⟩ := mem_groupPrimeDivisors_iff.mp hq_mem
  have hdvd : q ∣ 1 + (q - 1) * Nat.card (Group.primeOrderSubgroups q G) :=
    (Group.natCard_powSolSet_prime_eq (G := G) hq) ▸ Group.dvd_natCard_powSolSet hqdvd
  set k := Nat.card (Group.primeOrderSubgroups q G)
  have hk_pos : 1 ≤ k := by
    by_contra hk0; rw [show k = 0 by omega, mul_zero, add_zero] at hdvd; exact hq.not_dvd_one hdvd
  have hsum : (1 + (q - 1) * k) + (k - 1) = q * k := by
    have := hq.pos
    calc (1 + (q - 1) * k) + (k - 1) = (q - 1) * k + 1 * k := by omega
      _ = q * k := by rw [← add_mul, Nat.sub_add_cancel hq.pos]
  obtain ⟨m, hm⟩ := (Nat.dvd_add_right hdvd).mp (hsum ▸ dvd_mul_right q k)
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [mul_zero] at hm; exact Or.inl (by omega)
  · have := hq.two_le; have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hm0)
    exact Or.inr (by omega)
private lemma isCyclic_pi_of_pairwise_coprime {ι : Type*} [Finite ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, Finite (H i)] (hcyc : ∀ i, IsCyclic (H i))
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j))) :
    IsCyclic (∀ i, H i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex (i : ι) : ∃ x : H i, orderOf x = Nat.card (H i) := by
    have := hcyc i; exact IsCyclic.exists_ofOrder_eq_natCard
  let g : ∀ i, H i := fun i ↦ (hex i).choose
  have hcopZ : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun IsCoprime fun i ↦ (Nat.card (H i) : ℤ)) := fun _ _ _ _ hij ↦
    (hcop hij).isCoprime
  have hprod_dvd : (∏ i : ι, Nat.card (H i)) ∣ orderOf g := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hcopZ fun i _ ↦ Int.natCast_dvd_natCast.mpr
      ((hex i).choose_spec ▸ orderOf_map_dvd (Pi.evalMonoidHom H i) g)
  have hft : ∀ i, Fintype (H i) := fun i ↦ Fintype.ofFinite (H i)
  have hcard_pi : Nat.card (∀ i, H i) = ∏ i : ι, Nat.card (H i) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Nat.card_eq_fintype_card (α := H i)).symm
  have hord_eq := Nat.dvd_antisymm (orderOf_dvd_natCard g) (hcard_pi ▸ hprod_dvd)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_eq])⟩
private lemma exists_three_le_primeOrderSubgroups_or_two_sylow {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) (hnprod : ¬ IsOddCyclicProdGeneralizedQuaternion G) :
    (∃ q ∈ groupPrimeDivisors G, 3 ≤ Nat.card (Group.primeOrderSubgroups q G)) ∨
      ((∀ q ∈ groupPrimeDivisors G, Nat.card (Group.primeOrderSubgroups q G) = 1) ∧
        ∃ q ∈ groupPrimeDivisors G, ∃ _ : Fact q.Prime, ∃ P₁ P₂ : Sylow q G, P₁ ≠ P₂) := by
  classical
  by_cases hex3 : ∃ q ∈ groupPrimeDivisors G, 3 ≤ Nat.card (Group.primeOrderSubgroups q G)
  · exact Or.inl hex3
  · push Not at hex3
    have hk1 : ∀ q ∈ groupPrimeDivisors G, Nat.card (Group.primeOrderSubgroups q G) = 1 :=
      fun q hq ↦ (natCard_primeOrderSubgroups_eq_one_or_three_le_of_mem hq).resolve_right
        fun h3 ↦ not_lt_of_ge h3 (hex3 q hq)
    refine Or.inr ⟨hk1, ?_⟩
    by_contra huniq; push Not at huniq
    have hsub_syl : ∀ (p : ℕ) [Fact p.Prime], Subsingleton (Sylow p G) := fun p hp ↦ ⟨fun P₁ P₂ ↦ by
      by_cases hp_mem : p ∈ groupPrimeDivisors G
      · exact huniq p hp_mem hp P₁ P₂
      · have hndvd : ¬ p ∣ Nat.card G := fun hd ↦
          hp_mem (mem_groupPrimeDivisors_iff.mpr ⟨hp.out, hd, Nat.card_pos.ne'⟩)
        have hbot (P : Sylow p G) : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_card_eq _
          (by rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero])
        exact Sylow.ext ((hbot P₁).trans (hbot P₂).symm)⟩
    let e_dir := Sylow.directProductOfNormal (G := G)
      fun {p} _ P ↦ @Sylow.normal_of_subsingleton G _ p (hsub_syl p) P
    let idx := (Nat.card G).primeFactors
    have hfact (p : idx) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let P₀ (p : idx) : Sylow p.1 G := by have := hfact p; exact Classical.arbitrary _
    let e_pi : (∀ p : idx, (P₀ p : Subgroup G)) ≃* (∀ p : idx, ∀ P : Sylow p.1 G, P) :=
      { toFun := fun f p P ↦ @Subsingleton.elim _ (@hsub_syl p.1 (hfact p)) (P₀ p) P ▸ f p
        invFun := fun g p ↦ g p (P₀ p)
        left_inv := fun _ ↦ funext fun _ ↦ by simp
        right_inv := fun _ ↦ funext fun p ↦ funext fun P ↦ by
          cases @Subsingleton.elim _ (@hsub_syl p.1 (hfact p)) (P₀ p) P; rfl
        map_mul' := fun _ _ ↦ funext fun p ↦ funext fun P ↦ by
          cases @Subsingleton.elim _ (@hsub_syl p.1 (hfact p)) (P₀ p) P; rfl }
    let eG : G ≃* ∀ p : idx, (P₀ p : Subgroup G) := e_dir.symm.trans e_pi.symm
    have hsub_pos (p : idx) : Subsingleton (Group.primeOrderSubgroups p.1 (P₀ p)) :=
      (subsingleton_primeOrderSubgroups_of_card_eq_one
        (hk1 p.1 (by rw [groupPrimeDivisors_def]; exact p.2))).2 _
    have hcard_P₀ (p : idx) : Nat.card (P₀ p) = p.1 ^ (Nat.card G).factorization p.1 := by
      have := hfact p; exact (P₀ p).card_eq_multiplicity
    have hcop_P₀ : Pairwise fun p q : idx ↦ Nat.Coprime (Nat.card (P₀ p)) (Nat.card (P₀ q)) := by
      intro p q hpq; rw [hcard_P₀ p, hcard_P₀ q]
      exact (((Nat.coprime_primes (hfact p).out (hfact q).out).mpr
        (Subtype.coe_ne_coe.mpr hpq)).pow_left _).pow_right _
    by_cases hall_cyc : ∀ p : idx, IsCyclic (P₀ p)
    · have : IsCyclic (∀ p : idx, (P₀ p : Subgroup G)) :=
        isCyclic_pi_of_pairwise_coprime hall_cyc hcop_P₀
      exact hncyc (isCyclic_of_surjective eG.symm eG.symm.surjective)
    · push Not at hall_cyc; obtain ⟨p₀, hnp₀⟩ := hall_cyc
      have hp₀_eq2 : p₀.1 = 2 := by_contra fun hne2 ↦ hnp₀
        (Group.isCyclic_of_isPGroup_of_subsingleton_primeOrderSubgroups
          (hfact p₀).out hne2 (P₀ p₀).isPGroup (hsub_pos p₀))
      have hquat : Group.IsGeneralizedQuaternion (P₀ p₀) :=
        (Group.isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups
          (hfact p₀).out (P₀ p₀).isPGroup (hsub_pos p₀)).resolve_left hnp₀
      let S_odd := {p : idx // p ≠ p₀}
      have hcyc_odd (q : S_odd) : IsCyclic (P₀ q.1) :=
        Group.isCyclic_of_isPGroup_of_subsingleton_primeOrderSubgroups (hfact q.1).out
          (fun h2 ↦ q.2 (Subtype.ext (h2.trans hp₀_eq2.symm))) (P₀ q.1).isPGroup (hsub_pos q.1)
      have hC_cyc : IsCyclic (∀ q : S_odd, (P₀ q.1 : Subgroup G)) :=
        isCyclic_pi_of_pairwise_coprime hcyc_odd fun _ _ hne ↦ hcop_P₀ (Subtype.coe_ne_coe.mpr hne)
      have hC_cop : Nat.Coprime (Nat.card (∀ q : S_odd, (P₀ q.1 : Subgroup G))) 2 := by
        have hft : ∀ q : S_odd, Fintype (P₀ q.1) := fun _ ↦ Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        refine Nat.Coprime.prod_left fun q _ ↦ ?_
        rw [← Nat.card_eq_fintype_card, hcard_P₀ q.1]
        exact ((Nat.coprime_primes (hfact q.1).out Nat.prime_two).mpr
          fun h2 ↦ q.2 (Subtype.ext (h2.trans hp₀_eq2.symm))).pow_left _
      let e_split : (∀ p : idx, (P₀ p : Subgroup G)) ≃*
          (∀ q : S_odd, (P₀ q.1 : Subgroup G)) × (P₀ p₀ : Subgroup G) :=
        { toFun := fun f ↦ (fun q ↦ f q.1, f p₀)
          invFun := fun xy p ↦ if h : p = p₀ then h ▸ xy.2 else xy.1 ⟨p, h⟩
          left_inv := fun _ ↦ funext fun p ↦ by
            by_cases hp : p = p₀
            · subst hp; simp
            · simp [hp]
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun q ↦ by cases q; simp_all) (by simp)
          map_mul' := fun _ _ ↦ rfl }
      set m := Nat.card (∀ q : S_odd, (P₀ q.1 : Subgroup G))
      have hm0 : m ≠ 0 := fun h0 ↦ Nat.not_odd_zero (h0 ▸ Nat.coprime_two_right.mp hC_cop)
      obtain ⟨eC⟩ := (@natCard_eq_iff_nonempty_mulEquiv_zmod _ _ hC_cyc m hm0).mp rfl
      obtain ⟨k, hk, ⟨eQ⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hquat
      exact hnprod ⟨m, k + 2, hC_cop, by omega,
        ⟨(eG.trans e_split).trans (MulEquiv.prodCongr eC eQ)⟩⟩
private lemma quaternion_xa_not_zpowers {k : ℕ} {i j : Fin (2 ^ k)} (hij : i ≠ j) :
    (QuaternionGroup.xa ((i.1 : ℕ) : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) ∉
      Subgroup.zpowers (.xa ((j.1 : ℕ) : ZMod (2 * 2 ^ k))) := by
  intro hmem
  have hlt_ncomm {a b : Fin (2 ^ k)} (hab : a.1 < b.1) :
      (QuaternionGroup.xa ((a.1 : ℕ) : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) *
        .xa ((b.1 : ℕ) : ZMod (2 * 2 ^ k)) ≠
        .xa ((b.1 : ℕ) : ZMod (2 * 2 ^ k)) * .xa ((a.1 : ℕ) : ZMod (2 * 2 ^ k)) := fun h ↦ by
    set d := b.1 - a.1
    have hba : b.1 = a.1 + d := (Nat.add_sub_of_le hab.le).symm
    rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa, hba] at h
    have hi := QuaternionGroup.a.inj h; push_cast at hi
    have h2d : (((2 * d : ℕ) : ZMod (2 * 2 ^ k))) = 0 := by push_cast; linear_combination hi
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * d) ((ZMod.natCast_eq_zero_iff _ _).mp h2d)
    omega
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hcomm : (QuaternionGroup.xa ((i.1 : ℕ) : ZMod (2 * 2 ^ k)) : QuaternionGroup (2 ^ k)) *
      .xa ((j.1 : ℕ) : ZMod (2 * 2 ^ k)) =
      .xa ((j.1 : ℕ) : ZMod (2 * 2 ^ k)) * .xa ((i.1 : ℕ) : ZMod (2 * 2 ^ k)) :=
    hm ▸ ((Commute.refl _).zpow_left m).eq
  exact (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
    (fun h ↦ hlt_ncomm h hcomm) (fun h ↦ hlt_ncomm h hcomm.symm)
private lemma quaternion_order_four_triple {k : ℕ} (hk : 1 ≤ k) :
    let Q := QuaternionGroup (2 ^ k)
    let x₀ : Q := .a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
    (undeletedDiffGraph Q).Adj (.xa 0) x₀ ∧ (undeletedDiffGraph Q).Adj (.xa 1) x₀ ∧
      (undeletedDiffGraph Q).Adj (.xa 0) (.xa 1) ∧ x₀ ^ 2 = .a (2 ^ k : ℕ) := by
  let Q := QuaternionGroup (2 ^ k)
  let x₀ : Q := .a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
  have hQ := Group.isGeneralizedQuaternion_quaternionGroup_two_pow hk
  have hHind := TauCeti.index_quaternionRotations (2 ^ k)
  have hpow2 : (2 : ℕ) * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hx₀_sq : x₀ ^ 2 = .a (2 ^ k : ℕ) := by
    rw [sq, QuaternionGroup.a_mul_a]; congr 1; rw [← Nat.cast_add, ← two_mul, hpow2]
  have han_ord : orderOf (QuaternionGroup.a (2 ^ k : ℕ) : Q) = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (Nat.two_pow_pos k).ne').mpr rfl
  have han_ne1 : (QuaternionGroup.a (2 ^ k : ℕ) : Q) ≠ 1 :=
    fun h1 ↦ by rw [h1, orderOf_one] at han_ord; omega
  have hx₀_ne1 : x₀ ≠ 1 := fun h1 ↦ han_ne1 (by rw [← hx₀_sq, h1, one_pow])
  have hx₀_ord2 : orderOf x₀ ≠ 2 := fun h2 ↦ by
    have h1 := pow_orderOf_eq_one x₀; rw [h2] at h1; exact han_ne1 (hx₀_sq.symm.trans h1)
  have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let i₀ : Fin (2 ^ k) := ⟨0, by omega⟩; let i₁ : Fin (2 ^ k) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  refine ⟨undeletedDiffGraph_adj_of_isGeneralizedQuaternion hQ hHind
      (TauCeti.xa_notMem_quaternionRotations 0) (TauCeti.a_mem_quaternionRotations _) hx₀_ne1
      hx₀_ord2,
    undeletedDiffGraph_adj_of_isGeneralizedQuaternion hQ hHind
      (TauCeti.xa_notMem_quaternionRotations 1) (TauCeti.a_mem_quaternionRotations _) hx₀_ne1
      hx₀_ord2,
    undeletedDiffGraph_adj.mpr ⟨inf_zpowers_ne_bot_of_mem han_ne1
        (by rw [← QuaternionGroup.xa_sq (n := 2 ^ k) 0]; exact Subgroup.npow_mem_zpowers _ 2)
        (by rw [← QuaternionGroup.xa_sq (n := 2 ^ k) 1]; exact Subgroup.npow_mem_zpowers _ 2),
      by simpa [i₀, i₁] using quaternion_xa_not_zpowers hi01,
      by simpa [i₀, i₁] using quaternion_xa_not_zpowers hi01.symm⟩, hx₀_sq⟩
private lemma exists_triangle_of_isGeneralizedQuaternion {G : Type*} [Group G]
    (hG : Group.IsGeneralizedQuaternion G) :
    ∃ u v w : diffGraphVertex G, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      (diffGraph G).Adj u v ∧ (diffGraph G).Adj v w ∧ (diffGraph G).Adj u w := by
  obtain ⟨k, hk, ⟨e⟩⟩ := Group.isGeneralizedQuaternion_iff_exists_pos.mp hG
  obtain ⟨h10, h20, h12, -⟩ := quaternion_order_four_triple hk
  let x₀ : QuaternionGroup (2 ^ k) := .a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
  let φ := diffGraphIso e.symm
  let u₀ := φ ⟨x₀, mem_diffGraphVertex_iff_exists_adj.mpr
    ⟨.xa 0, (undeletedDiffGraph _).adj_symm h10⟩⟩
  let u₁ := φ ⟨.xa 0, mem_diffGraphVertex_iff_exists_adj.mpr ⟨x₀, h10⟩⟩
  let u₂ := φ ⟨.xa 1, mem_diffGraphVertex_iff_exists_adj.mpr ⟨x₀, h20⟩⟩
  have a01 : (diffGraph G).Adj u₀ u₁ :=
    φ.map_rel_iff.mpr (diffGraph_adj.mpr ((undeletedDiffGraph _).adj_symm h10))
  have a12 : (diffGraph G).Adj u₁ u₂ := φ.map_rel_iff.mpr (diffGraph_adj.mpr h12)
  have a02 : (diffGraph G).Adj u₀ u₂ :=
    φ.map_rel_iff.mpr (diffGraph_adj.mpr ((undeletedDiffGraph _).adj_symm h20))
  exact ⟨u₀, u₁, u₂, (diffGraph G).ne_of_adj a01, (diffGraph G).ne_of_adj a12,
    (diffGraph G).ne_of_adj a02, a01, a12, a02⟩
private lemma not_prime_pow {q c : ℕ} (hq : q.Prime) (hc : 2 ≤ c) : ¬ (q ^ c).Prime := fun hp ↦ by
  have heq : q = q ^ c := ((Nat.dvd_prime hp).mp (dvd_pow_self q (by omega))).resolve_left hq.ne_one
  exact (pow_one q ▸ Nat.pow_lt_pow_right hq.one_lt (by omega : 1 < c)).ne heq
private lemma adj_central_mul_of_notMem {G : Type*} [Group G] [Finite G] {g z a : G}
    (hg1 : g ≠ 1) (hgp : ¬ (orderOf g).Prime) (hz : z ∈ Subgroup.center G)
    (hp : (orderOf z).Prime) {q : ℕ} (hq : q.Prime) (hpq : orderOf z ≠ q) (ha : orderOf a = q)
    (hshare : z ∈ Subgroup.zpowers g ∨ a ∈ Subgroup.zpowers g)
    (hnot : z * a ∉ Subgroup.zpowers g) : (undeletedDiffGraph G).Adj g (z * a) := by
  obtain ⟨hoz, hz_za, ha_za⟩ := central_mul_prime_props hz hp hq hpq ha
  have hinf : Subgroup.zpowers g ⊓ Subgroup.zpowers (z * a) ≠ ⊥ := by
    rcases hshare with hzg | hag
    · exact inf_zpowers_ne_bot_of_mem
        (fun h1 ↦ by rw [h1, orderOf_one] at hp; exact hp.ne_one rfl) hzg hz_za
    · exact inf_zpowers_ne_bot_of_mem
        (fun h1 ↦ by rw [h1, orderOf_one] at ha; exact hq.ne_one ha.symm) hag ha_za
  refine undeletedDiffGraph_adj.mpr ⟨hinf, fun hmem ↦ ?_, hnot⟩
  obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (hoz ▸ orderOf_dvd_of_mem_zpowers hmem)
  rcases (Nat.dvd_prime hp).mp hd₁ with hd₁ | hd₁ <;>
    rcases (Nat.dvd_prime hq).mp hd₂ with hd₂ | hd₂
  · rw [hd₁, hd₂, mul_one] at hmul; exact hg1 (orderOf_eq_one_iff.mp hmul.symm)
  · rw [hd₁, hd₂, one_mul] at hmul; exact hgp (hmul ▸ hq)
  · rw [hd₁, hd₂, mul_one] at hmul; exact hgp (hmul ▸ hp)
  · have hsub_eq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hoz, ← hmul, hd₁, hd₂])
    exact hnot (hsub_eq.symm ▸ Subgroup.mem_zpowers (z * a))
/-- For any finite group `G` outside cyclic groups and the odd-cyclic by generalized-quaternion
product family with `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`, `diffGraph G` contains a
triangle (`3`-cycle). -/
theorem exists_triangle_diffGraph_of_not_isCyclic_of_not_prod {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) (hnprod : ¬ IsOddCyclicProdGeneralizedQuaternion G)
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    (∃ u v w : diffGraphVertex G, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      (diffGraph G).Adj u v ∧ (diffGraph G).Adj v w ∧ (diffGraph G).Adj u w) ∧
      ¬ (diffGraph G).CliqueFree 3 := by
  classical
  have htri : ∃ u v w : diffGraphVertex G, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      (diffGraph G).Adj u v ∧ (diffGraph G).Adj v w ∧ (diffGraph G).Adj u w := by
    obtain ⟨z₁, z₂, hz₁, hz₂, hp₁, hp₂, hp₁₂⟩ := exists_two_central_prime_orders hcenter
    rcases exists_three_le_primeOrderSubgroups_or_two_sylow hncyc hnprod with
      ⟨q, hqG, h3⟩ | ⟨hk1, q, hqG, hfq, P₁, P₂, hP_ne⟩
    · have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
      have : Fintype (Group.primeOrderSubgroups q G) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at h3
      obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Group.primeOrderSubgroups q G))) h3
      obtain ⟨S₁, S₂, S₃, h12, h13, h23, _⟩ := Finset.card_eq_three.mp hTcard
      have hq := (mem_groupPrimeDivisors_iff.mp hqG).1
      have hmk {z : G} {W : Set G} (hWsub : W ⊆ diffGraphVertex G)
          (hWcl : (diffGraph G).IsClique {u : diffGraphVertex G | u.1 ∈ W})
          (hsl : centralProdSlice z₁ z₂ z q ⊆ W) :
          ∃ u v w : diffGraphVertex G, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
            (diffGraph G).Adj u v ∧ (diffGraph G).Adj v w ∧ (diffGraph G).Adj u w := by
        let u₁ : diffGraphVertex G := ⟨_, hWsub (hsl ⟨S₁, rfl⟩)⟩
        let u₂ : diffGraphVertex G := ⟨_, hWsub (hsl ⟨S₂, rfl⟩)⟩
        let u₃ : diffGraphVertex G := ⟨_, hWsub (hsl ⟨S₃, rfl⟩)⟩
        have hne_u {A B : Group.primeOrderSubgroups q G} (hAB : A ≠ B) :
            z * primeSubgroupRep z₁ z₂ A ≠ z * primeSubgroupRep z₁ z₂ B := fun heq ↦ hAB
          (Subtype.ext (by rw [← zpowers_primeSubgroupRep_eq z₁ z₂ hq A,
            ← zpowers_primeSubgroupRep_eq z₁ z₂ hq B, mul_left_cancel heq]))
        have hu12 : u₁ ≠ u₂ := fun h ↦ hne_u h12 (congrArg Subtype.val h)
        have hu23 : u₂ ≠ u₃ := fun h ↦ hne_u h23 (congrArg Subtype.val h)
        have hu13 : u₁ ≠ u₃ := fun h ↦ hne_u h13 (congrArg Subtype.val h)
        exact ⟨u₁, u₂, u₃, hu12, hu23, hu13, hWcl (hsl ⟨S₁, rfl⟩) (hsl ⟨S₂, rfl⟩) hu12,
          hWcl (hsl ⟨S₂, rfl⟩) (hsl ⟨S₃, rfl⟩) hu23, hWcl (hsl ⟨S₁, rfl⟩) (hsl ⟨S₃, rfl⟩) hu13⟩
      by_cases hqp₁ : q = orderOf z₁
      · obtain ⟨hsubV, hclV⟩ := isClique_diffGraph_centralProdSetV hncyc hz₁ hz₂ hp₁ hp₂ hp₁₂
        exact hmk hsubV hclV fun _ hx ↦
          mem_centralProdSetV_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp₁ ▸ hp₁₂, hqG⟩, hx⟩
      · obtain ⟨hsubU, hclU⟩ := isClique_diffGraph_centralProdSetU hncyc hz₁ hz₂ hp₁ hp₂ hp₁₂
        exact hmk hsubU hclU fun _ hx ↦
          mem_centralProdSetU_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp₁, hqG⟩, hx⟩
    · have hlift {H : Subgroup G} (hquatH : Group.IsGeneralizedQuaternion H) :
          ∃ u v w : diffGraphVertex G, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
            (diffGraph G).Adj u v ∧ (diffGraph G).Adj v w ∧ (diffGraph G).Adj u w := by
        obtain ⟨u, v, w, huv, hvw, huw, a1, a2, a3⟩ :=
          exists_triangle_of_isGeneralizedQuaternion hquatH
        let emb := subgroupDiffGraphEmbedding H
        exact ⟨emb u, emb v, emb w, emb.injective.ne huv, emb.injective.ne hvw,
          emb.injective.ne huw, emb.map_rel_iff.mpr a1, emb.map_rel_iff.mpr a2,
          emb.map_rel_iff.mpr a3⟩
      by_cases hq₁ : Group.IsGeneralizedQuaternion P₁
      · exact hlift hq₁
      · by_cases hq₂ : Group.IsGeneralizedQuaternion P₂
        · exact hlift hq₂
        · have hq := hfq.out
          obtain ⟨hsubG, hsubH⟩ := subsingleton_primeOrderSubgroups_of_card_eq_one (hk1 q hqG)
          obtain ⟨u₁, hu₁⟩ := P₁.1.isCyclic_iff_exists_zpowers_eq.mp
            ((Group.isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups
              hq P₁.isPGroup (hsubH P₁.1)).resolve_right hq₁)
          obtain ⟨u₂, hu₂⟩ := P₂.1.isCyclic_iff_exists_zpowers_eq.mp
            ((Group.isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups
              hq P₂.isPGroup (hsubH P₂.1)).resolve_right hq₂)
          let c := (Nat.card G).factorization q
          have hord₁ : orderOf u₁ = q ^ c := by
            rw [← Nat.card_zpowers, hu₁, P₁.card_eq_multiplicity]
          have hord₂ : orderOf u₂ = q ^ c := by
            rw [← Nat.card_zpowers, hu₂, P₂.card_eq_multiplicity]
          have hc_pos : 0 < c := hq.factorization_pos_of_dvd Nat.card_pos.ne'
            (mem_groupPrimeDivisors_iff.mp hqG).2.1
          have hc2 : 2 ≤ c := by
            by_contra hc1; have hc_eq : (Nat.card G).factorization q = 1 := by omega
            have hcP (P : Sylow q G) : P.1 ∈ Group.primeOrderSubgroups q G := by
              rw [Group.mem_primeOrderSubgroups_iff, P.card_eq_multiplicity, hc_eq, pow_one]
            exact hP_ne (Sylow.ext (congrArg Subtype.val
              (hsubG.elim ⟨P₁.1, hcP P₁⟩ ⟨P₂.1, hcP P₂⟩)))
          obtain ⟨S₁, hS₁⟩ := exists_primeOrderSubgroup_le_zpowers hq
            (hord₁ ▸ dvd_pow_self q (by omega))
          obtain ⟨S₂, hS₂⟩ := exists_primeOrderSubgroup_le_zpowers hq
            (hord₂ ▸ dvd_pow_self q (by omega))
          let a_q := primeSubgroupRep z₁ z₂ S₁
          have ha_ord : orderOf a_q = q := orderOf_primeSubgroupRep_eq z₁ z₂ hq S₁
          have ha_ne1 : a_q ≠ 1 := fun h1 ↦ by
            rw [h1, orderOf_one] at ha_ord; exact hq.ne_one ha_ord.symm
          have ha_u₁ := hS₁ (zpowers_primeSubgroupRep_eq z₁ z₂ hq S₁ ▸ Subgroup.mem_zpowers a_q)
          have ha_u₂ := hS₂ (hsubG.elim S₁ S₂ ▸
            zpowers_primeSubgroupRep_eq z₁ z₂ hq S₁ ▸ Subgroup.mem_zpowers a_q)
          have hadj12 : (undeletedDiffGraph G).Adj u₁ u₂ := undeletedDiffGraph_adj.mpr
            ⟨inf_zpowers_ne_bot_of_mem ha_ne1 ha_u₁ ha_u₂,
              fun h12 ↦ hP_ne (Sylow.ext (hu₁ ▸ hu₂ ▸ Subgroup.eq_of_le_of_card_ge
                (Subgroup.zpowers_le.mpr h12)
                (by rw [Nat.card_zpowers, Nat.card_zpowers, hord₁, hord₂]))),
              fun h21 ↦ hP_ne (Sylow.ext (hu₁ ▸ hu₂ ▸ (Subgroup.eq_of_le_of_card_ge
                (Subgroup.zpowers_le.mpr h21)
                (by rw [Nat.card_zpowers, Nat.card_zpowers, hord₁, hord₂])).symm))⟩
          obtain ⟨z, hz, hpz, hzq⟩ : ∃ z : G, z ∈ Subgroup.center G ∧ (orderOf z).Prime ∧
              orderOf z ≠ q := if h : orderOf z₁ = q then ⟨z₂, hz₂, hp₂, h ▸ hp₁₂.symm⟩
                else ⟨z₁, hz₁, hp₁, h⟩
          have hu_np {u : G} (hou : orderOf u = q ^ c) : u ≠ 1 ∧ ¬ (orderOf u).Prime :=
            ⟨fun h1 ↦ (one_lt_pow₀ hq.one_lt (by omega : c ≠ 0)).ne
                (by rw [← hou, h1, orderOf_one]),
              hou ▸ not_prime_pow hq hc2⟩
          have hnot_za {u : G} (hou : orderOf u = q ^ c) :
              z * a_q ∉ Subgroup.zpowers u := fun hm ↦ by
            have hoz := (central_mul_prime_props hz hpz hq hzq ha_ord).1
            have hd := (dvd_mul_right (orderOf z) q).trans
              (hoz ▸ hou ▸ orderOf_dvd_of_mem_zpowers hm)
            exact hzq ((hq.dvd_iff_eq hpz.ne_one).mp (hpz.dvd_of_dvd_pow hd)).symm
          have hadj13 := adj_central_mul_of_notMem (hu_np hord₁).1 (hu_np hord₁).2 hz hpz hq hzq
            ha_ord (Or.inr ha_u₁) (hnot_za hord₁)
          have hadj23 := adj_central_mul_of_notMem (hu_np hord₂).1 (hu_np hord₂).2 hz hpz hq hzq
            ha_ord (Or.inr ha_u₂) (hnot_za hord₂)
          let v₁ : diffGraphVertex G := ⟨u₁, mem_diffGraphVertex_iff_exists_adj.mpr ⟨u₂, hadj12⟩⟩
          let v₂ : diffGraphVertex G := ⟨u₂, mem_diffGraphVertex_iff_exists_adj.mpr ⟨_, hadj23⟩⟩
          let v₃ : diffGraphVertex G := ⟨z * a_q, mem_diffGraphVertex_iff_exists_adj.mpr
            ⟨u₁, (undeletedDiffGraph G).adj_symm hadj13⟩⟩
          exact ⟨v₁, v₂, v₃, (diffGraph G).ne_of_adj (diffGraph_adj.mpr hadj12),
            (diffGraph G).ne_of_adj (diffGraph_adj.mpr hadj23),
            (diffGraph G).ne_of_adj (diffGraph_adj.mpr hadj13),
            diffGraph_adj.mpr hadj12, diffGraph_adj.mpr hadj23, diffGraph_adj.mpr hadj13⟩
  obtain ⟨u, v, w, huv, hvw, huw, a1, a2, a3⟩ := htri
  exact ⟨⟨u, v, w, huv, hvw, huw, a1, a2, a3⟩, fun hcf ↦
    hcf {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a1, a3, a2⟩)⟩
private lemma exists_adj_or_walk_centralProdUnion {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) (hnprod : ¬ IsOddCyclicProdGeneralizedQuaternion G) {z₁ z₂ : G}
    (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime)
    (hp₂ : (orderOf z₂).Prime) (hp₁₂ : orderOf z₁ ≠ orderOf z₂) {g : G} (hg1 : g ≠ 1)
    (hgp : ¬ (orderOf g).Prime) :
    ∃ h ∈ centralProdUnion z₁ z₂, (undeletedDiffGraph G).Adj g h ∨
      ∃ w : G, (undeletedDiffGraph G).Adj g w ∧ (undeletedDiffGraph G).Adj w h := by
  classical
  have hg0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hU {q : ℕ} (hqG : q ∈ groupPrimeDivisors G) (hqp₁ : q ≠ orderOf z₁)
      (S : Group.primeOrderSubgroups q G)
      (hsh : z₁ ∈ Subgroup.zpowers g ∨ primeSubgroupRep z₁ z₂ S ∈ Subgroup.zpowers g)
      (hn : z₁ * primeSubgroupRep z₁ z₂ S ∉ Subgroup.zpowers g) :
      ∃ h ∈ centralProdUnion z₁ z₂, (undeletedDiffGraph G).Adj g h ∨
        ∃ w : G, (undeletedDiffGraph G).Adj g w ∧ (undeletedDiffGraph G).Adj w h := by
    have hq := (mem_groupPrimeDivisors_iff.mp hqG).1
    exact ⟨_, Or.inl (mem_centralProdSetU_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp₁, hqG⟩, S, rfl⟩),
      Or.inl (adj_central_mul_of_notMem hg1 hgp hz₁ hp₁ hq hqp₁.symm
        (orderOf_primeSubgroupRep_eq z₁ z₂ hq S) hsh hn)⟩
  have hV {q : ℕ} (hqG : q ∈ groupPrimeDivisors G) (hqp₂ : q ≠ orderOf z₂)
      (S : Group.primeOrderSubgroups q G)
      (hsh : z₂ ∈ Subgroup.zpowers g ∨ primeSubgroupRep z₁ z₂ S ∈ Subgroup.zpowers g)
      (hn : z₂ * primeSubgroupRep z₁ z₂ S ∉ Subgroup.zpowers g) :
      ∃ h ∈ centralProdUnion z₁ z₂, (undeletedDiffGraph G).Adj g h ∨
        ∃ w : G, (undeletedDiffGraph G).Adj g w ∧ (undeletedDiffGraph G).Adj w h := by
    have hq := (mem_groupPrimeDivisors_iff.mp hqG).1
    exact ⟨_, Or.inr (mem_centralProdSetV_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp₂, hqG⟩, S, rfl⟩),
      Or.inl (adj_central_mul_of_notMem hg1 hgp hz₂ hp₂ hq hqp₂.symm
        (orderOf_primeSubgroupRep_eq z₁ z₂ hq S) hsh hn)⟩
  by_cases hdvd1 : orderOf z₁ ∣ orderOf g
  · by_cases hz₁_g : z₁ ∈ Subgroup.zpowers g
    · by_cases hall : ∀ q ∈ groupPrimeDivisors G, q ∣ orderOf g
      · by_cases hz₂_g : z₂ ∈ Subgroup.zpowers g
        · rcases exists_three_le_primeOrderSubgroups_or_two_sylow hncyc hnprod with
            ⟨q, hqG, h3⟩ | ⟨hk1, q, hqG, hfq, P₁, P₂, hP_ne⟩
          · have hq := (mem_groupPrimeDivisors_iff.mp hqG).1
            have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
            have : Fintype (Group.primeOrderSubgroups q G) := Fintype.ofFinite _
            have hexS : ∃ S : Group.primeOrderSubgroups q G, ¬ S.1 ≤ Subgroup.zpowers g := by
              by_contra hle; push Not at hle
              have hsub : Subsingleton (Group.primeOrderSubgroups q G) := ⟨fun A B ↦ Subtype.ext
                (eq_of_le_zpowers_of_card_eq hg0 (hle A) (hle B) (A.2.trans B.2.symm))⟩
              have h1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
              rw [← Nat.card_eq_fintype_card] at h1; omega
            obtain ⟨S, hnotS⟩ := hexS
            have ha_not : primeSubgroupRep z₁ z₂ S ∉ Subgroup.zpowers g := fun ha ↦ hnotS
              (zpowers_primeSubgroupRep_eq z₁ z₂ hq S ▸ Subgroup.zpowers_le.mpr ha)
            by_cases hqp₁ : q = orderOf z₁
            · exact hV hqG (hqp₁ ▸ hp₁₂) S (Or.inl hz₂_g) fun hm ↦ ha_not
                (inv_mul_cancel_left z₂ (primeSubgroupRep z₁ z₂ S) ▸ mul_mem (inv_mem hz₂_g) hm)
            · exact hU hqG hqp₁ S (Or.inl hz₁_g) fun hm ↦ ha_not
                (inv_mul_cancel_left z₁ (primeSubgroupRep z₁ z₂ S) ▸ mul_mem (inv_mem hz₁_g) hm)
          · have hq := hfq.out
            obtain ⟨hsubG, -⟩ := subsingleton_primeOrderSubgroups_of_card_eq_one (hk1 q hqG)
            have hexP : ∃ P : Sylow q G, ¬ P.1 ≤ Subgroup.zpowers g := by
              by_contra hallP; push Not at hallP
              exact hP_ne (Sylow.ext (eq_of_le_zpowers_of_card_eq hg0 (hallP P₁) (hallP P₂)
                (P₁.card_eq_multiplicity.trans P₂.card_eq_multiplicity.symm)))
            obtain ⟨P, hnotP⟩ := hexP
            obtain ⟨w, hwP, hw_not_g⟩ : ∃ w ∈ P.1, w ∉ Subgroup.zpowers g := by
              by_contra hsub; push Not at hsub; exact hnotP hsub
            have hw1 : w ≠ 1 := fun h1 ↦ hw_not_g (h1 ▸ one_mem _)
            obtain ⟨k, hwk⟩ := P.isPGroup ⟨w, hwP⟩
            obtain ⟨b, -, hwb⟩ := (Nat.dvd_prime_pow hq).mp
              (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hwk))
            have hb_pos : 1 ≤ b := by
              by_contra hb0; rw [show b = 0 by omega, pow_zero] at hwb
              exact hw1 (orderOf_eq_one_iff.mp hwb)
            obtain ⟨S_g, hSg⟩ := exists_primeOrderSubgroup_le_zpowers hq (hall q hqG)
            obtain ⟨S_w, hSw⟩ := exists_primeOrderSubgroup_le_zpowers hq
              (hwb ▸ dvd_pow_self q (by omega))
            have hS_eq := hsubG.elim S_w S_g
            have hb2 : 2 ≤ b := by
              by_contra hb1; have hb_eq : b = 1 := by omega
              have hzw_eq : Subgroup.zpowers w = S_w.1 := (Subgroup.eq_of_le_of_card_ge hSw
                (by rw [Nat.card_zpowers, hwb, hb_eq, pow_one, S_w.2])).symm
              exact hw_not_g (hSg (hS_eq ▸ hzw_eq ▸ Subgroup.mem_zpowers w))
            have hwp : ¬ (orderOf w).Prime := hwb ▸ not_prime_pow hq hb2
            let a := primeSubgroupRep z₁ z₂ S_g
            have ha_ord : orderOf a = q := orderOf_primeSubgroupRep_eq z₁ z₂ hq S_g
            have ha_ne1 : a ≠ 1 := fun h1 ↦ by
              rw [h1, orderOf_one] at ha_ord; exact hq.ne_one ha_ord.symm
            have ha_g := hSg (zpowers_primeSubgroupRep_eq z₁ z₂ hq S_g ▸ Subgroup.mem_zpowers a)
            have ha_w := hSw (hS_eq.symm ▸
              zpowers_primeSubgroupRep_eq z₁ z₂ hq S_g ▸ Subgroup.mem_zpowers a)
            have hstep {z : G} (hz : z ∈ Subgroup.center G) (hpz : (orderOf z).Prime)
                (hzq : orderOf z ≠ q) (hzg : z ∈ Subgroup.zpowers g) :
                (undeletedDiffGraph G).Adj g w ∧ (undeletedDiffGraph G).Adj w (z * a) := by
              have hg_not_w : g ∉ Subgroup.zpowers w := fun hgw ↦ hzq ((hq.dvd_iff_eq hpz.ne_one).mp
                (hpz.dvd_of_dvd_pow ((orderOf_dvd_of_mem_zpowers hzg).trans
                  (hwb ▸ orderOf_dvd_of_mem_zpowers hgw)))).symm
              have hza_not_w : z * a ∉ Subgroup.zpowers w := fun hzaw ↦ hzq
                ((hq.dvd_iff_eq hpz.ne_one).mp (hpz.dvd_of_dvd_pow ((dvd_mul_right _ q).trans
                  ((central_mul_prime_props hz hpz hq hzq ha_ord).1 ▸ hwb ▸
                    orderOf_dvd_of_mem_zpowers hzaw)))).symm
              exact ⟨undeletedDiffGraph_adj.mpr
                  ⟨inf_zpowers_ne_bot_of_mem ha_ne1 ha_g ha_w, hg_not_w, hw_not_g⟩,
                adj_central_mul_of_notMem hw1 hwp hz hpz hq hzq ha_ord (Or.inr ha_w) hza_not_w⟩
            by_cases hqp₁ : q = orderOf z₁
            · exact ⟨z₂ * a, Or.inr (mem_centralProdSetV_iff.mpr
                ⟨q, Finset.mem_erase.mpr ⟨hqp₁ ▸ hp₁₂, hqG⟩, S_g, rfl⟩),
                Or.inr ⟨w, hstep hz₂ hp₂ (hqp₁ ▸ hp₁₂.symm) hz₂_g⟩⟩
            · exact ⟨z₁ * a, Or.inl (mem_centralProdSetU_iff.mpr
                ⟨q, Finset.mem_erase.mpr ⟨hqp₁, hqG⟩, S_g, rfl⟩),
                Or.inr ⟨w, hstep hz₁ hp₁ (Ne.symm hqp₁) hz₁_g⟩⟩
        · exact ⟨z₁ * z₂, Or.inl (mul_mem_centralProdSetU_and_V hz₁ hp₁ hp₂ hp₁₂).1,
            Or.inl (adj_central_mul_of_notMem hg1 hgp hz₁ hp₁ hp₂ hp₁₂ rfl (Or.inl hz₁_g)
              fun hm ↦ hz₂_g (inv_mul_cancel_left z₁ z₂ ▸ mul_mem (inv_mem hz₁_g) hm))⟩
      · push Not at hall; obtain ⟨q, hqG, hq_ndvd⟩ := hall
        obtain ⟨hq, hqdvd, -⟩ := mem_groupPrimeDivisors_iff.mp hqG
        have hqp₁ : q ≠ orderOf z₁ := fun h ↦ hq_ndvd (h ▸ hdvd1)
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqdvd
        let S : Group.primeOrderSubgroups q G :=
          ⟨Subgroup.zpowers x, by rw [Group.mem_primeOrderSubgroups_iff, Nat.card_zpowers, hx]⟩
        exact hU hqG hqp₁ S (Or.inl hz₁_g) fun hm ↦ hq_ndvd ((dvd_mul_left q (orderOf z₁)).trans
          ((central_mul_prime_props hz₁ hp₁ hq hqp₁.symm
            (orderOf_primeSubgroupRep_eq z₁ z₂ hq S)).1 ▸ orderOf_dvd_of_mem_zpowers hm))
    · by_cases hexq : ∃ q, q.Prime ∧ q ∣ orderOf g ∧ q ≠ orderOf z₁
      · obtain ⟨q, hq, hqg, hqp₁⟩ := hexq
        obtain ⟨S, hSg⟩ := exists_primeOrderSubgroup_le_zpowers hq hqg
        have hqG := mem_groupPrimeDivisors_iff.mpr
          ⟨hq, hqg.trans (orderOf_dvd_natCard g), Nat.card_pos.ne'⟩
        have ha_g := hSg (zpowers_primeSubgroupRep_eq z₁ z₂ hq S ▸ Subgroup.mem_zpowers _)
        exact hU hqG hqp₁ S (Or.inr ha_g) fun hm ↦
          hz₁_g (mul_inv_cancel_right z₁ _ ▸ mul_mem hm (inv_mem ha_g))
      · push Not at hexq
        have hndvd2 : ¬ orderOf z₂ ∣ orderOf g := fun hd2 ↦ hp₁₂ (hexq _ hp₂ hd2).symm
        obtain ⟨S, hSg⟩ := exists_primeOrderSubgroup_le_zpowers hp₁ hdvd1
        have hp₁G := mem_groupPrimeDivisors_iff.mpr ⟨hp₁, orderOf_dvd_natCard z₁, Nat.card_pos.ne'⟩
        have ha_g := hSg (zpowers_primeSubgroupRep_eq z₁ z₂ hp₁ S ▸ Subgroup.mem_zpowers _)
        exact hV hp₁G hp₁₂ S (Or.inr ha_g) fun hm ↦ hndvd2 ((dvd_mul_right _ (orderOf z₁)).trans
          ((central_mul_prime_props hz₂ hp₂ hp₁ hp₁₂.symm
            (orderOf_primeSubgroupRep_eq z₁ z₂ hp₁ S)).1 ▸ orderOf_dvd_of_mem_zpowers hm))
  · obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hg1)
    have hqp₁ : q ≠ orderOf z₁ := fun h ↦ hdvd1 (h ▸ hqg)
    obtain ⟨S, hSg⟩ := exists_primeOrderSubgroup_le_zpowers hq hqg
    have hqG := mem_groupPrimeDivisors_iff.mpr
      ⟨hq, hqg.trans (orderOf_dvd_natCard g), Nat.card_pos.ne'⟩
    have ha_g := hSg (zpowers_primeSubgroupRep_eq z₁ z₂ hq S ▸ Subgroup.mem_zpowers _)
    exact hU hqG hqp₁ S (Or.inr ha_g) fun hm ↦ hdvd1 ((dvd_mul_right (orderOf z₁) q).trans
      ((central_mul_prime_props hz₁ hp₁ hq hqp₁.symm
        (orderOf_primeSubgroupRep_eq z₁ z₂ hq S)).1 ▸ orderOf_dvd_of_mem_zpowers hm))
/-- Every vertex `g` of `diffGraph G` outside `centralProdUnion z₁ z₂` lies within extended
distance `2` of a vertex in `centralProdUnion z₁ z₂`. -/
theorem exists_mem_centralProdUnion_edist_le_two {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) (hnprod : ¬ IsOddCyclicProdGeneralizedQuaternion G) {z₁ z₂ : G}
    (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G) (hp₁ : (orderOf z₁).Prime)
    (hp₂ : (orderOf z₂).Prime) (hp₁₂ : orderOf z₁ ≠ orderOf z₂) {g : diffGraphVertex G}
    (hg : g.1 ∉ centralProdUnion z₁ z₂) :
    ∃ h : diffGraphVertex G, h.1 ∈ centralProdUnion z₁ z₂ ∧ g ≠ h ∧
      (diffGraph G).edist g h ≤ 2 := by
  have hg1 : g.1 ≠ 1 := fun h1 ↦ one_notMem_diffGraphVertex (h1 ▸ g.2)
  have hgp : ¬ (orderOf g.1).Prime :=
    fun hp ↦ mem_diffGraphVertex_iff.mp g.2 (isIsolated_undeletedDiffGraph_of_prime_orderOf hp)
  obtain ⟨h₀, hh₀_mem, hadj | ⟨w₀, hadj1, hadj2⟩⟩ :=
    exists_adj_or_walk_centralProdUnion hncyc hnprod hz₁ hz₂ hp₁ hp₂ hp₁₂ hg1 hgp
  · let h : diffGraphVertex G :=
      ⟨h₀, mem_diffGraphVertex_iff_exists_adj.mpr ⟨g.1, (undeletedDiffGraph G).adj_symm hadj⟩⟩
    exact ⟨h, hh₀_mem, fun heq ↦ hg (heq ▸ hh₀_mem),
      (SimpleGraph.Walk.cons ((diffGraph_adj (u := g) (v := h)).mpr hadj) .nil).edist_le.trans
        (by simp)⟩
  · let w : diffGraphVertex G := ⟨w₀, mem_diffGraphVertex_iff_exists_adj.mpr ⟨h₀, hadj2⟩⟩
    let h : diffGraphVertex G :=
      ⟨h₀, mem_diffGraphVertex_iff_exists_adj.mpr ⟨w₀, (undeletedDiffGraph G).adj_symm hadj2⟩⟩
    exact ⟨h, hh₀_mem, fun heq ↦ hg (heq ▸ hh₀_mem),
      (SimpleGraph.Walk.cons ((diffGraph_adj (u := g) (v := w)).mpr hadj1)
        (.cons ((diffGraph_adj (u := w) (v := h)).mpr hadj2) .nil)).edist_le⟩
private lemma connected_and_diam_le_of_forall_edist_le {V : Type*} [Nonempty V]
    {Γ : SimpleGraph V} {k : ℕ} (h : ∀ u v : V, Γ.edist u v ≤ k) :
    Γ.Connected ∧ Γ.ediam ≤ k ∧ Γ.diam ≤ k := by
  have hed : Γ.ediam ≤ k := SimpleGraph.ediam_le_of_edist_le h
  exact ⟨Γ.connected_of_ediam_ne_top (ne_top_of_lt (lt_of_le_of_lt hed (ENat.natCast_lt_top k))),
    hed, (ENat.toNat_le_toNat hed (ENat.natCast_ne_top k)).trans (by simp)⟩
/-- For any finite group `G` outside cyclic groups and the odd-cyclic by generalized-quaternion
product family with `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`, `diffGraph G` is
connected with extended diameter and diameter at most `6`. -/
theorem connected_and_diam_le_six_of_not_isCyclic_of_not_prod {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) (hnprod : ¬ IsOddCyclicProdGeneralizedQuaternion G)
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    (diffGraph G).Connected ∧ (diffGraph G).ediam ≤ 6 ∧ (diffGraph G).diam ≤ 6 := by
  classical
  obtain ⟨z₁, z₂, hz₁, hz₂, hp₁, hp₂, hp₁₂⟩ := exists_two_central_prime_orders hcenter
  have : Nonempty (diffGraphVertex G) :=
    ⟨⟨z₁ * z₂, mem_diffGraphVertex_mul_central hncyc hz₁ hz₂ hp₁ hp₂ hp₁₂⟩⟩
  have htoV (u : diffGraphVertex G) : ∃ h : diffGraphVertex G,
      h.1 ∈ centralProdUnion z₁ z₂ ∧ (diffGraph G).edist u h ≤ 2 := by
    by_cases hu : u.1 ∈ centralProdUnion z₁ z₂
    · exact ⟨u, hu, by simp⟩
    · obtain ⟨h, hh, -, hed⟩ :=
        exists_mem_centralProdUnion_edist_le_two hncyc hnprod hz₁ hz₂ hp₁ hp₂ hp₁₂ hu
      exact ⟨h, hh, hed⟩
  refine connected_and_diam_le_of_forall_edist_le fun u v ↦ ?_
  obtain ⟨h₁, hh₁, hd₁⟩ := htoV u; obtain ⟨h₂, hh₂, hd₂⟩ := htoV v
  have hd12 := edist_le_two_of_mem_centralProdUnion hncyc hz₁ hz₂ hp₁ hp₂ hp₁₂ hh₁ hh₂
  calc (diffGraph G).edist u v
      ≤ (diffGraph G).edist u h₁ + ((diffGraph G).edist h₁ h₂ + (diffGraph G).edist h₂ v) :=
        (SimpleGraph.edist_triangle (v := h₁)).trans
          (add_le_add le_rfl (SimpleGraph.edist_triangle (v := h₂)))
    _ ≤ 2 + (2 + 2) := add_le_add hd₁ (add_le_add hd12 (SimpleGraph.edist_comm.trans_le hd₂))
    _ = (6 : ℕ) := by decide

end NonCyclicNonProd

/-! ### 3. Products $\mathbb{Z}_m \times Q_{2^n}$ with $\gcd(m, 2) = 1$ (Subsection 4.3) -/

section OddCyclicProdQuaternion

/-- The core clique $\mathcal{A}$ in `Multiplicative (ZMod m) × QuaternionGroup (2 ^ k)` consisting
of the elements `(x_p, z)` of order `2 * p` for odd primes `p ∣ m` together with the `2 ^ k + 1`
order-`4` subgroup representatives `(1, b_j)` of `QuaternionGroup (2 ^ k)`. -/
def oddCyclicQuatSetA (m k : ℕ) : Set (Multiplicative (ZMod m) × QuaternionGroup (2 ^ k)) :=
  {g | ∃ p ∈ m.primeFactors,
      g = (Multiplicative.ofAdd ((m / p : ℕ) : ZMod m), .a (2 ^ k : ℕ))} ∪
    {g | g = (1, .a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))) ∨
      ∃ j : Fin (2 ^ k), g = (1, .xa ((j.1 : ℕ) : ZMod (2 * 2 ^ k)))}
/-- Definitional expansion of `oddCyclicQuatSetA`. -/
theorem oddCyclicQuatSetA_def (m k : ℕ) :
    oddCyclicQuatSetA m k =
      {g | ∃ p ∈ m.primeFactors,
          g = (Multiplicative.ofAdd ((m / p : ℕ) : ZMod m), .a (2 ^ k : ℕ))} ∪
        {g | g = (1, .a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))) ∨
          ∃ j : Fin (2 ^ k), g = (1, .xa ((j.1 : ℕ) : ZMod (2 * 2 ^ k)))} := by rfl

private lemma mem_zpowers_prod_iff_of_odd_zmod {m k : ℕ} (hm_odd : Odd m)
    {x₁ x₂ : Multiplicative (ZMod m)} {y₁ y₂ : QuaternionGroup (2 ^ k)} :
    (x₁, y₁) ∈ Subgroup.zpowers (x₂, y₂) ↔
      x₁ ∈ Subgroup.zpowers x₂ ∧ y₁ ∈ Subgroup.zpowers y₂ := by
  have : NeZero m := ⟨fun h0 ↦ Nat.not_odd_zero (h0 ▸ hm_odd)⟩
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  refine ⟨fun h ↦ ⟨(MonoidHom.fst _ _).map_zpowers (x₂, y₂) ▸ ⟨(x₁, y₁), h, rfl⟩,
    (MonoidHom.snd _ _).map_zpowers (x₂, y₂) ▸ ⟨(x₁, y₁), h, rfl⟩⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  have hdx : orderOf x₂ ∣ m := by
    have hd := orderOf_dvd_natCard x₂
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
  have hdy : orderOf y₂ ∣ 2 ^ (k + 2) := by
    have hd := orderOf_dvd_natCard y₂; rwa [QuaternionGroup.nat_card_two_pow] at hd
  have hcop : Nat.Coprime (orderOf (x₂, (1 : QuaternionGroup (2 ^ k))))
      (orderOf ((1 : Multiplicative (ZMod m)), y₂)) := by
    simp only [Prod.orderOf, orderOf_one, Nat.lcm_one_right, Nat.lcm_one_left]
    exact Nat.Coprime.coprime_dvd_left hdx
      (Nat.Coprime.coprime_dvd_right hdy (hm_odd.coprime_two_right.pow_right _))
  have hcomm : Commute (x₂, (1 : QuaternionGroup (2 ^ k))) (1, y₂) := by ext <;> simp
  obtain ⟨-, hx_in, hy_in⟩ := mem_zpowers_mul_of_commute_coprime hcomm hcop
  simp only [Prod.mk_mul_mk, mul_one, one_mul] at hx_in hy_in
  obtain ⟨u, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨v, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hprod : (x₂ ^ u, y₂ ^ v) = (x₂, (1 : QuaternionGroup (2 ^ k))) ^ u * (1, y₂) ^ v := by
    ext <;> simp
  exact hprod ▸ mul_mem (zpow_mem hx_in u) (zpow_mem hy_in v)
private lemma zmod_div_prime_orderOf {m p : ℕ} (hp : p ∈ m.primeFactors) :
    orderOf (Multiplicative.ofAdd ((m / p : ℕ) : ZMod m)) = p := by
  obtain ⟨hpp, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  have : NeZero m := ⟨hm0⟩
  have : Fact p.Prime := ⟨hpp⟩
  refine orderOf_eq_prime ?_ fun h1 ↦ ?_
  · rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpm,
      ZMod.natCast_self, ofAdd_zero]
  · have hdvd := (ZMod.natCast_eq_zero_iff (m / p) m).mp (Multiplicative.ofAdd.injective h1)
    exact not_le_of_gt (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hpp.one_lt)
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm) hpp.pos) hdvd)
private lemma exists_adj_oddCyclicQuatSetA {m k : ℕ} (hcop : Nat.Coprime m 2) (hk : 1 ≤ k) :
    let M := Multiplicative (ZMod m) × QuaternionGroup (2 ^ k)
    (undeletedDiffGraph M).IsClique (oddCyclicQuatSetA m k) ∧
      oddCyclicQuatSetA m k ⊆ diffGraphVertex M ∧
      ∀ g : M, g ≠ 1 → ¬ (orderOf g).Prime →
        ∃ a ∈ oddCyclicQuatSetA m k, (undeletedDiffGraph M).Adj g a := by
  let C := Multiplicative (ZMod m); let Q := QuaternionGroup (2 ^ k); let M := C × Q
  have hm_odd : Odd m := Nat.coprime_two_right.mp hcop
  have hm0 : m ≠ 0 := fun h0 ↦ Nat.not_odd_zero (h0 ▸ hm_odd)
  have : NeZero m := ⟨hm0⟩; have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hQ := Group.isGeneralizedQuaternion_quaternionGroup_two_pow hk
  let zQ : Q := .a (2 ^ k : ℕ)
  have hzQ_ord : orderOf zQ = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (Nat.two_pow_pos k).ne').mpr rfl
  have hzQ_ne1 : zQ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hzQ_ord; omega
  have hzQ_mem {y : Q} (hy1 : y ≠ 1) : zQ ∈ Subgroup.zpowers y := by
    obtain ⟨r, hr⟩ := hQ.isPGroup_two y
    obtain ⟨b, -, hyb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hr)
    have hb_pos : 1 ≤ b := by
      by_contra hb0; rw [show b = 0 by omega, pow_zero] at hyb
      exact hy1 (orderOf_eq_one_iff.mp hyb)
    have hw_ord : orderOf (y ^ (2 ^ (b - 1))) = 2 := by
      rw [orderOf_pow' y (Nat.two_pow_pos (b - 1)).ne', hyb,
        Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega : b - 1 ≤ b)),
        Nat.pow_div (by omega) (by decide), show b - (b - 1) = 1 by omega, pow_one]
    have hw_eq : y ^ (2 ^ (b - 1)) = zQ :=
      (QuaternionGroup.orderOf_eq_two_iff (Nat.two_pow_pos k).ne').mp hw_ord
    exact hw_eq ▸ Subgroup.npow_mem_zpowers y _
  let w₀ : Q := .a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
  obtain ⟨h10, -, -, hw₀_sq⟩ := quaternion_order_four_triple hk
  change w₀ ^ 2 = zQ at hw₀_sq
  have hw₀_ord : orderOf w₀ = 4 := by
    have h4 : w₀ ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hw₀_sq]
      have h2 := pow_orderOf_eq_one zQ; rw [hzQ_ord] at h2; exact h2
    have hd4 : orderOf w₀ ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hle := Nat.le_of_dvd (by decide) hd4; have hpos := orderOf_pos w₀
    have hne1 : orderOf w₀ ≠ 1 := mt orderOf_eq_one_iff.mp
      fun h1 ↦ hzQ_ne1 (by rw [← hw₀_sq, h1, one_pow])
    have hne2 : orderOf w₀ ≠ 2 := fun h2 ↦ by
      have h1 := pow_orderOf_eq_one w₀; rw [h2] at h1; exact hzQ_ne1 (hw₀_sq.symm.trans h1)
    interval_cases ho : orderOf w₀ <;> simp_all
  let isQRep (q : Q) : Prop :=
    q = w₀ ∨ ∃ j : Fin (2 ^ k), q = .xa ((j.1 : ℕ) : ZMod (2 * 2 ^ k))
  have hQRep_ord {q : Q} (hq : isQRep q) : orderOf q = 4 := by
    rcases hq with rfl | ⟨j, rfl⟩; exacts [hw₀_ord, QuaternionGroup.orderOf_xa _]
  have hQRep_nzpow {q₁ q₂ : Q} (h₁ : isQRep q₁) (h₂ : isQRep q₂) (hne : q₁ ≠ q₂) :
      q₁ ∉ Subgroup.zpowers q₂ := by
    intro hm
    rcases h₁ with rfl | ⟨j₁, rfl⟩ <;> rcases h₂ with rfl | ⟨j₂, rfl⟩
    · exact hne rfl
    · have hsub := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hw₀_ord, QuaternionGroup.orderOf_xa])
      have hmem_xa : (QuaternionGroup.xa ((j₂.1 : ℕ) : ZMod (2 * 2 ^ k)) : Q) ∈
          Subgroup.zpowers w₀ := hsub.symm ▸ Subgroup.mem_zpowers _
      exact TauCeti.xa_notMem_quaternionRotations _
        (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _) hmem_xa)
    · exact TauCeti.xa_notMem_quaternionRotations _
        (Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _) hm)
    · exact quaternion_xa_not_zpowers (fun hj ↦ hne (by rw [hj])) hm
  have hcl : (undeletedDiffGraph M).IsClique (oddCyclicQuatSetA m k) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have hy_ne1 {u : M} (hu : u ∈ oddCyclicQuatSetA m k) : u.2 ≠ 1 := by
      rcases hu with ⟨p, -, rfl⟩ | hq
      · exact hzQ_ne1
      · have hq' : isQRep u.2 := by
          rcases hq with rfl | ⟨j, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨j, rfl⟩]
        have ho := hQRep_ord hq'; exact fun h1 ↦ by rw [h1, orderOf_one] at ho; omega
    have hinf : Subgroup.zpowers u₁ ⊓ Subgroup.zpowers u₂ ≠ ⊥ :=
      inf_zpowers_ne_bot_of_mem (fun h1 ↦ hzQ_ne1 (congrArg Prod.snd h1))
        ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mpr ⟨one_mem _, hzQ_mem (hy_ne1 hu₁)⟩)
        ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mpr ⟨one_mem _, hzQ_mem (hy_ne1 hu₂)⟩)
    have hnot {a b : M} (ha : a ∈ oddCyclicQuatSetA m k) (hb : b ∈ oddCyclicQuatSetA m k)
        (hab : a ≠ b) (hmem : a ∈ Subgroup.zpowers b) : False := by
      have hsplit {u : M} (hu : u ∈ oddCyclicQuatSetA m k) :
          (∃ p ∈ m.primeFactors, u = (Multiplicative.ofAdd ((m / p : ℕ) : ZMod m), zQ)) ∨
            ∃ q : Q, isQRep q ∧ u = (1, q) := by
        rcases hu with h | (rfl | ⟨j, rfl⟩)
        exacts [Or.inl h, Or.inr ⟨w₀, Or.inl rfl, rfl⟩, Or.inr ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩]
      rcases hsplit ha with ⟨p₁, hp₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩ <;>
        rcases hsplit hb with ⟨p₂, hp₂, rfl⟩ | ⟨q₂, hq₂, rfl⟩
      · have hx12 := ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).1
        have hd := (zmod_div_prime_orderOf hp₁) ▸ (zmod_div_prime_orderOf hp₂) ▸
          orderOf_dvd_of_mem_zpowers hx12
        exact hab (by rw [((Nat.prime_of_mem_primeFactors hp₂).dvd_iff_eq
          (Nat.prime_of_mem_primeFactors hp₁).ne_one).mp hd])
      · have hx12 := ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).1
        have h1 : orderOf (Multiplicative.ofAdd ((m / p₁ : ℕ) : ZMod m)) = 1 :=
          Nat.eq_one_of_dvd_one (orderOf_one (G := C) ▸ orderOf_dvd_of_mem_zpowers hx12)
        exact (Nat.prime_of_mem_primeFactors hp₁).ne_one
          ((zmod_div_prime_orderOf hp₁).symm.trans h1)
      · have hd := orderOf_dvd_of_mem_zpowers
          ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).2
        rw [hQRep_ord hq₁, hzQ_ord] at hd; omega
      · exact hQRep_nzpow hq₁ hq₂ (fun h ↦ hab (by rw [h]))
          ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).2
    exact undeletedDiffGraph_adj.mpr ⟨hinf, hnot hu₁ hu₂ hne, hnot hu₂ hu₁ hne.symm⟩
  have h2k : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hb0_mem : ((1 : C), w₀) ∈ oddCyclicQuatSetA m k := Or.inr (Or.inl rfl)
  have hb1_mem : ((1 : C), (.xa 0 : Q)) ∈ oddCyclicQuatSetA m k :=
    Or.inr (Or.inr ⟨⟨0, by omega⟩, by simp⟩)
  have hsub_vert := (isClique_diffGraph_of_undeleted hcl hb0_mem
    (mem_diffGraphVertex_iff_exists_adj.mpr
      ⟨(1, .xa 0), hcl hb0_mem hb1_mem fun h ↦ by injection h with _ hq; nomatch hq⟩)).1
  refine ⟨hcl, hsub_vert, fun ⟨x, y⟩ hg1 hgp ↦ ?_⟩
  by_cases hy1 : y = 1
  · subst hy1
    have hx1 : x ≠ 1 := fun hx ↦ hg1 (Prod.ext hx rfl)
    have hord_g : orderOf (x, (1 : Q)) = orderOf x := by simp [Prod.orderOf]
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx1)
    have hpm : p ∈ m.primeFactors := by
      have hd := hpx.trans (orderOf_dvd_natCard x)
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, hm0⟩
    let xp : C := Multiplicative.ofAdd ((m / p : ℕ) : ZMod m)
    have hxp_ord : orderOf xp = p := zmod_div_prime_orderOf hpm
    have hxp_ne1 : xp ≠ 1 := fun h1 ↦ hp.ne_one
      (by rw [h1, orderOf_one] at hxp_ord; exact hxp_ord.symm)
    have hxp_x : xp ∈ Subgroup.zpowers x := by
      have : IsCyclic C := isAddCyclic_additive_iff.mp inferInstance
      exact (IsCyclic.subgroup_le_iff_card_dvd.mpr
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hxp_ord]; exact hpx)) (Subgroup.mem_zpowers xp)
    refine ⟨(xp, zQ), Or.inl ⟨p, hpm, rfl⟩, undeletedDiffGraph_adj.mpr
      ⟨inf_zpowers_ne_bot_of_mem (fun h1 ↦ hxp_ne1 (congrArg Prod.fst h1))
          ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mpr ⟨hxp_x, one_mem _⟩)
          ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mpr ⟨Subgroup.mem_zpowers xp, one_mem _⟩),
        fun hmem ↦ ?_, fun hmem ↦ hzQ_ne1 ?_⟩⟩
    · have hd := hxp_ord ▸ orderOf_dvd_of_mem_zpowers
        ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).1
      exact hgp (hord_g ▸ ((hp.dvd_iff_eq (mt orderOf_eq_one_iff.mp hx1)).mp hd) ▸ hp)
    · exact Subgroup.mem_bot.mp ((Subgroup.zpowers_one_eq_bot (G := Q)) ▸
        ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).2)
  · have hex_w : ∃ w : Q, (1, w) ∈ oddCyclicQuatSetA m k ∧ orderOf w = 4 ∧
        w ∉ Subgroup.zpowers y := by
      by_cases hw0y : w₀ ∈ Subgroup.zpowers y
      · refine ⟨.xa 0, hb1_mem, QuaternionGroup.orderOf_xa 0, fun hw1y ↦ ?_⟩
        have hsub := eq_of_le_zpowers_of_card_eq (orderOf_pos y).ne'
          (Subgroup.zpowers_le.mpr hw1y) (Subgroup.zpowers_le.mpr hw0y)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, QuaternionGroup.orderOf_xa, hw₀_ord])
        exact (undeletedDiffGraph_adj.mp h10).2.1 (hsub ▸ Subgroup.mem_zpowers _)
      · exact ⟨w₀, hb0_mem, hw₀_ord, hw0y⟩
    obtain ⟨w, hwA, hw_ord, hwnot⟩ := hex_w
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hw_ord; omega
    refine ⟨(1, w), hwA, undeletedDiffGraph_adj.mpr
      ⟨inf_zpowers_ne_bot_of_mem (fun h1 ↦ hzQ_ne1 (congrArg Prod.snd h1))
          ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mpr ⟨one_mem _, hzQ_mem hy1⟩)
          ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mpr ⟨one_mem _, hzQ_mem hw_ne1⟩),
        fun hmem ↦ ?_,
        fun hmem ↦ hwnot ((mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem).2⟩⟩
    obtain ⟨hx1, hyw⟩ := (mem_zpowers_prod_iff_of_odd_zmod hm_odd).mp hmem
    have hx_eq1 : x = 1 := Subgroup.mem_bot.mp ((Subgroup.zpowers_one_eq_bot (G := C)) ▸ hx1)
    subst hx_eq1
    have hord_g : orderOf ((1 : C), y) = orderOf y := by simp [Prod.orderOf]
    have hd4 : orderOf y ∣ 4 := by have hd := orderOf_dvd_of_mem_zpowers hyw; rwa [hw_ord] at hd
    have hle := Nat.le_of_dvd (by decide) hd4; have hpos := orderOf_pos y
    have hne1 := mt orderOf_eq_one_iff.mp hy1
    have hne2 : orderOf y ≠ 2 := fun h2 ↦ hgp (by rw [hord_g, h2]; exact Nat.prime_two)
    have hy_ord4 : orderOf y = 4 := by interval_cases ho : orderOf y <;> simp_all
    have hsub := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hyw)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hy_ord4, hw_ord])
    exact hwnot (hsub.symm ▸ Subgroup.mem_zpowers w)
/-- For any `m` coprime to `2` and `3 ≤ n`, the difference graph of
`Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2))` is connected with diameter `≤ 3`. -/
theorem connected_and_diam_le_three_zmod_prod_quaternionGroup {m n : ℕ}
    (hcop : Nat.Coprime m 2) (hn : 3 ≤ n) :
    (diffGraph (Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2)))).Connected ∧
      (diffGraph (Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2)))).ediam ≤ 3 ∧
      (diffGraph (Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2)))).diam ≤ 3 := by
  classical
  let M := Multiplicative (ZMod m) × QuaternionGroup (2 ^ (n - 2))
  obtain ⟨hcl, hsub, hex_adj⟩ := exists_adj_oddCyclicQuatSetA hcop (by omega : 1 ≤ n - 2)
  have hb0_mem : ((1 : Multiplicative (ZMod m)),
      QuaternionGroup.a ((2 ^ (n - 2 - 1) : ℕ) : ZMod (2 * 2 ^ (n - 2)))) ∈
      oddCyclicQuatSetA m (n - 2) := Or.inr (Or.inl rfl)
  have : Nonempty (diffGraphVertex M) := ⟨⟨_, hsub hb0_mem⟩⟩
  have htoA (u : diffGraphVertex M) : ∃ a : diffGraphVertex M,
      a.1 ∈ oddCyclicQuatSetA m (n - 2) ∧ (diffGraph M).edist u a ≤ 1 := by
    by_cases hu : u.1 ∈ oddCyclicQuatSetA m (n - 2)
    · exact ⟨u, hu, by simp⟩
    · have hu1 : u.1 ≠ 1 := fun h1 ↦ one_notMem_diffGraphVertex (h1 ▸ u.2)
      have hup : ¬ (orderOf u.1).Prime :=
        fun hp ↦ mem_diffGraphVertex_iff.mp u.2 (isIsolated_undeletedDiffGraph_of_prime_orderOf hp)
      obtain ⟨a₀, ha₀, hadj⟩ := hex_adj u.1 hu1 hup
      let a : diffGraphVertex M := ⟨a₀, hsub ha₀⟩
      exact ⟨a, ha₀,
        (SimpleGraph.Walk.cons ((diffGraph_adj (u := u) (v := a)).mpr hadj) .nil).edist_le.trans
          (by simp)⟩
  refine connected_and_diam_le_of_forall_edist_le fun u v ↦ ?_
  obtain ⟨a₁, ha₁, hd₁⟩ := htoA u; obtain ⟨a₂, ha₂, hd₂⟩ := htoA v
  have hd12 : (diffGraph M).edist a₁ a₂ ≤ 1 := by
    by_cases heq : a₁ = a₂
    · simp [heq]
    · exact (SimpleGraph.Walk.cons ((diffGraph_adj (u := a₁) (v := a₂)).mpr
        (hcl ha₁ ha₂ (Subtype.coe_ne_coe.mpr heq))) .nil).edist_le.trans (by simp)
  calc (diffGraph M).edist u v
      ≤ (diffGraph M).edist u a₁ + ((diffGraph M).edist a₁ a₂ + (diffGraph M).edist a₂ v) :=
        (SimpleGraph.edist_triangle (v := a₁)).trans
          (add_le_add le_rfl (SimpleGraph.edist_triangle (v := a₂)))
    _ ≤ 1 + (1 + 1) := add_le_add hd₁ (add_le_add hd12 (SimpleGraph.edist_comm.trans_le hd₂))
    _ = (3 : ℕ) := by decide
/-- Every group `G` satisfying `IsOddCyclicProdGeneralizedQuaternion G` has connected difference
graph of extended diameter and diameter at most `3`. -/
theorem connected_and_diam_le_three_of_isOddCyclicProdGeneralizedQuaternion {G : Type*} [Group G]
    (h : IsOddCyclicProdGeneralizedQuaternion G) :
    (diffGraph G).Connected ∧ (diffGraph G).ediam ≤ 3 ∧ (diffGraph G).diam ≤ 3 := by
  obtain ⟨m, n, hcop, hn, ⟨e⟩⟩ := h
  obtain ⟨hc, hed, -⟩ := connected_and_diam_le_three_zmod_prod_quaternionGroup hcop hn
  let φ := diffGraphIso e
  have hedG : (diffGraph G).ediam ≤ 3 := (SimpleGraph.ediam_le_of_edist_le fun u v ↦
    (φ.edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam).trans hed
  exact ⟨φ.connected_iff.mpr hc, hedG,
    (ENat.toNat_le_toNat hedG (ENat.natCast_ne_top 3)).trans (by simp)⟩
/-- Every finite non-cyclic group `G` with `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`
contains a triangle in `diffGraph G` (`¬ (diffGraph G).CliqueFree 3`). -/
theorem has_triangle_of_not_isCyclic {G : Type*} [Group G] [Finite G] (hncyc : ¬ IsCyclic G)
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    ¬ (diffGraph G).CliqueFree 3 := by
  classical
  by_cases hprod : IsOddCyclicProdGeneralizedQuaternion G
  · obtain ⟨m, n, -, hn, ⟨e⟩⟩ := hprod
    let Q := QuaternionGroup (2 ^ (n - 2))
    let inrH : Subgroup (Multiplicative (ZMod m) × Q) := (MonoidHom.inr _ _).range
    let eQ : Q ≃* inrH :=
      { toFun := fun q ↦ ⟨(1, q), ⟨q, rfl⟩⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨_, q, rfl⟩; rfl
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (one_mul 1).symm rfl) }
    have hquatH : Group.IsGeneralizedQuaternion inrH := eQ.isGeneralizedQuaternion_iff.mp
      (Group.isGeneralizedQuaternion_quaternionGroup_two_pow (by omega))
    obtain ⟨u, v, w, -, -, -, a1, a2, a3⟩ := exists_triangle_of_isGeneralizedQuaternion hquatH
    let emb := (subgroupDiffGraphEmbedding inrH).trans (diffGraphIso e.symm).toEmbedding
    exact fun hcf ↦ hcf {emb u, emb v, emb w} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨emb.map_rel_iff.mpr a1, emb.map_rel_iff.mpr a3, emb.map_rel_iff.mpr a2⟩)
  · exact (exists_triangle_diffGraph_of_not_isCyclic_of_not_prod hncyc hprod hcenter).2

end OddCyclicProdQuaternion

/-! ### 4. Main Connectivity and Isolated-Vertex Classifications -/

section MainTheorems

private lemma two_le_card_groupPrimeDivisors_of_center {G : Type*} [Group G] [Finite G]
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    2 ≤ (groupPrimeDivisors G).card := by
  rw [groupPrimeDivisors_def] at hcenter ⊢
  exact hcenter.trans (Finset.card_le_card (Nat.primeFactors_mono
    (Subgroup.card_subgroup_dvd_card (Subgroup.center G)) Nat.card_pos.ne'))
/-- For any finite group `G` with `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card` that is not
isomorphic to `Multiplicative (ZMod (p * q))` for distinct primes `p, q`, `diffGraph G` is
connected with extended diameter and diameter at most `6`. -/
theorem connected_and_diam_le_six_diffGraph_of_two_le_center_primes {G : Type*} [Group G]
    [Finite G] (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card)
    (hnot_pq : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      Nonempty (G ≃* Multiplicative (ZMod (p * q)))) :
    (diffGraph G).Connected ∧ (diffGraph G).ediam ≤ 6 ∧ (diffGraph G).diam ≤ 6 := by
  classical
  by_cases hcyc : IsCyclic G
  · have h2 := two_le_card_groupPrimeDivisors_of_center hcenter
    obtain ⟨hc, hed, hd⟩ := connected_and_diam_le_three_diffGraph_of_isCyclic
      (fun h ↦ h.elim (fun hle ↦ by omega) hnot_pq)
    exact ⟨hc, hed.trans (by decide), hd.trans (by omega)⟩
  · by_cases hprod : IsOddCyclicProdGeneralizedQuaternion G
    · obtain ⟨hc, hed, hd⟩ :=
        connected_and_diam_le_three_of_isOddCyclicProdGeneralizedQuaternion hprod
      exact ⟨hc, hed.trans (by decide), hd.trans (by omega)⟩
    · exact connected_and_diam_le_six_of_not_isCyclic_of_not_prod hcyc hprod hcenter
/-- For any finite group `G` with `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`,
`diffGraph G` is connected if and only if `G` is not isomorphic to `Multiplicative (ZMod (p * q))`
for distinct primes `p` and `q`. -/
theorem connected_diffGraph_iff_of_two_le_center_primes {G : Type*} [Group G] [Finite G]
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    (diffGraph G).Connected ↔
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q))) := by
  refine ⟨fun hc ⟨p, q, hp, hq, hpq, ⟨e⟩⟩ ↦ ?_,
    fun hnot ↦ (connected_and_diam_le_six_diffGraph_of_two_le_center_primes hcenter hnot).1⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have : IsCyclic (Multiplicative (ZMod (p * q))) := isAddCyclic_additive_iff.mp inferInstance
  have : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
  exact ((isEmpty_diffGraphVertex_of_isCyclic_iff G).mpr
    (Or.inr ⟨p, q, hp, hq, hpq, ⟨e⟩⟩)).false hc.nonempty.some
/-- Whenever `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card` and `(diffGraph G).Connected`,
`diffGraph G` has extended diameter and diameter at most `6`. -/
theorem ediam_and_diam_le_six_of_connected_of_two_le_center_primes {G : Type*} [Group G]
    [Finite G] (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card)
    (hconn : (diffGraph G).Connected) :
    (diffGraph G).ediam ≤ 6 ∧ (diffGraph G).diam ≤ 6 :=
  (connected_and_diam_le_six_diffGraph_of_two_le_center_primes hcenter
    ((connected_diffGraph_iff_of_two_le_center_primes hcenter).mp hconn)).2
/-- Counterexample on `Multiplicative (ZMod 12)` (`|π(Z(G))| = 2`): `Multiplicative.ofAdd 6` has
prime order `2` and belongs to `isolatedVertices G`, yet does not belong to
`cyclicGenSet G ∪ {1}`. -/
theorem mem_isolatedVertices_zmod12_six :
    let G := Multiplicative (ZMod 12)
    let x : G := Multiplicative.ofAdd 6
    IsCyclic G ∧ 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card ∧
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nonempty (G ≃* Multiplicative (ZMod (p * q)))) ∧
      orderOf x = 2 ∧ x ∈ isolatedVertices G ∧ x ∉ cyclicGenSet G ∪ {1} := by
  let G := Multiplicative (ZMod 12)
  let x : G := Multiplicative.ofAdd 6
  have hcyc : IsCyclic G := isAddCyclic_additive_iff.mp inferInstance
  have hcardG : Nat.card G = 12 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 12)
  have hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card := by
    rw [groupPrimeDivisors_def, Subgroup.center_eq_top, Subgroup.card_top, hcardG]
    exact Finset.one_lt_card.mpr ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩,
      3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩, by decide⟩
  have hnot_pq : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      Nonempty (G ≃* Multiplicative (ZMod (p * q))) := by
    rintro ⟨p, q, hp, hq, -, ⟨e⟩⟩
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have heq : 12 = p * q := hcardG.symm.trans ((Nat.card_congr e.toEquiv).trans
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)))
    rcases Nat.prime_two.dvd_mul.mp (heq ▸ (by decide : 2 ∣ 12)) with h2p | h2q
    · have hp2 : p = 2 := (hp.dvd_iff_eq (by decide)).mp h2p
      subst hp2; have hq6 : q = 6 := by omega
      subst hq6; exact absurd hq (by decide)
    · have hq2 : q = 2 := (hq.dvd_iff_eq (by decide)).mp h2q
      subst hq2; have hp6 : p = 6 := by omega
      subst hp6; exact absurd hp (by decide)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx_ord : orderOf x = 2 := by rw [orderOf_eq_prime_iff]; decide
  refine ⟨hcyc, hcenter, hnot_pq, hx_ord,
    mem_isolatedVertices_iff.mpr (isIsolated_undeletedDiffGraph_of_prime_orderOf
      (hx_ord ▸ Nat.prime_two)), ?_⟩
  rintro (hx_gen | hx1)
  · have htop : Nat.card (Subgroup.zpowers x) = 12 := by
      rw [mem_cyclicGenSet_iff.mp hx_gen, Subgroup.card_top, hcardG]
    rw [Nat.card_zpowers, hx_ord] at htop; omega
  · have hx_eq : x = 1 := Set.mem_singleton_iff.mp hx1
    rw [hx_eq, orderOf_one] at hx_ord; omega
/-- For any finite non-cyclic group `G` with `2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`,
`isolatedVertices G = {g : G | (orderOf g).Prime} ∪ {1}`. -/
theorem isolatedVertices_of_not_isCyclic_of_two_le_center_primes {G : Type*} [Group G] [Finite G]
    (hncyc : ¬ IsCyclic G) (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    isolatedVertices G = {g : G | (orderOf g).Prime} ∪ {1} := by
  classical
  ext g
  simp only [mem_isolatedVertices_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · by_contra hnor; push Not at hnor; obtain ⟨hnp, hg1⟩ := hnor
    by_cases hprod : IsOddCyclicProdGeneralizedQuaternion G
    · obtain ⟨m, n, hcop, hn, ⟨e⟩⟩ := hprod
      have heg1 : e g ≠ 1 := fun h1 ↦ hg1 (e.injective (h1.trans e.map_one.symm))
      have hegp : ¬ (orderOf (e g)).Prime := by rwa [MulEquiv.orderOf_eq]
      obtain ⟨a, -, hadj⟩ := (exists_adj_oddCyclicQuatSetA hcop (by omega : 1 ≤ n - 2)).2.2
        (e g) heg1 hegp
      exact hiso (e.symm a) ((undeletedDiffGraphIso e).map_rel_iff.mp (by simpa using hadj))
    · obtain ⟨z₁, z₂, hz₁, hz₂, hp₁, hp₂, hp₁₂⟩ := exists_two_central_prime_orders hcenter
      obtain ⟨h₀, -, hadj | ⟨w₀, hadj, -⟩⟩ :=
        exists_adj_or_walk_centralProdUnion hncyc hprod hz₁ hz₂ hp₁ hp₂ hp₁₂ hg1 hnp
      exacts [hiso h₀ hadj, hiso w₀ hadj]
  · rintro (hp | rfl)
    exacts [isIsolated_undeletedDiffGraph_of_prime_orderOf hp, isIsolated_undeletedDiffGraph_one]
/-- Sharp three-branch classification of `isolatedVertices G` for any finite group `G` with
`2 ≤ (groupPrimeDivisors (Subgroup.center G)).card`. -/
theorem isolatedVertices_classification_of_two_le_center_primes {G : Type*} [Group G] [Finite G]
    (hcenter : 2 ≤ (groupPrimeDivisors (Subgroup.center G)).card) :
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        Nonempty (G ≃* Multiplicative (ZMod (p * q)))) →
      isolatedVertices G = Set.univ) ∧
    (IsCyclic G →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        Nonempty (G ≃* Multiplicative (ZMod (p * q)))) →
      isolatedVertices G = cyclicGenSet G ∪ {g : G | (orderOf g).Prime} ∪ {1}) ∧
    (¬ IsCyclic G →
      isolatedVertices G = {g : G | (orderOf g).Prime} ∪ {1}) := by
  refine ⟨fun ⟨p, q, hp, hq, hpq, ⟨e⟩⟩ ↦ ?_, fun _ hnot_pq ↦ ?_,
    fun hncyc ↦ isolatedVertices_of_not_isCyclic_of_two_le_center_primes hncyc hcenter⟩
  · have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have : IsCyclic (Multiplicative (ZMod (p * q))) := isAddCyclic_additive_iff.mp inferInstance
    have : IsCyclic G := isCyclic_of_surjective e.symm e.symm.surjective
    have hemp : IsEmpty (diffGraphVertex G) :=
      (isEmpty_diffGraphVertex_of_isCyclic_iff G).mpr (Or.inr ⟨p, q, hp, hq, hpq, ⟨e⟩⟩)
    have hbot := isEmpty_diffGraphVertex_iff.mp hemp
    rw [SimpleGraph.eq_bot_iff_isIsolated] at hbot
    exact Set.eq_univ_of_forall fun g ↦ mem_isolatedVertices_iff.mpr (hbot g)
  · exact isolatedVertices_of_isCyclic_of_nonempty
      ((connected_diffGraph_iff_of_two_le_center_primes hcenter).mpr hnot_pq).nonempty

end MainTheorems

end Papers.arxiv_2509_03919
