module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Computational Complexity of
   Finding Subgroups of a Given Order", arXiv:2503.11238 (v2), https://arxiv.org/abs/2503.11238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Papers.arxiv_2503_11238.Pruning

/-!
# Subgroup Construction and Main Correctness of `FindSubgroup`

This module formalizes Section 3.4 (Existence and Construction of the Desired Subgroup, including
the computable greedy gcd exponent construction and the invariant-factor direct-sum power
construction on any finite abelian group via `CommGroup.invariantFactors` and
`CommGroup.nonempty_mulEquiv_invariantFactors`) and Section 2 / Section 3.5 (the explicit Cayley
table representation, Algorithm 1 `FindSubgroup` under arbitrary element-selection rules, and
Theorem 3.3 Main Correctness Result) of K. Lakshmanan, *Computational Complexity of Finding
Subgroups of a Given Order* (`arXiv:2503.11238v2`).

## Main declarations

- `Papers.arxiv_2503_11238.exists_subgroup_le_mPrimarySubgroup_card_eq`,
  `Papers.arxiv_2503_11238.dvd_card_closure_of_pruningInvariant`,
  `Papers.arxiv_2503_11238.exists_subgroup_le_closure_of_pruningInvariant`:
  Section 3.4 existence of $H \le G_m \le \langle S \rangle$ of order $m$ when $m \mid |G|$.
- `Papers.arxiv_2503_11238.computeExponents`,
  `Papers.arxiv_2503_11238.computeExponents_spec`,
  `Papers.arxiv_2503_11238.cyclicPowerSubgroup`,
  `Papers.arxiv_2503_11238.card_cyclicPowerSubgroup`,
  `Papers.arxiv_2503_11238.exists_divisors_card_cyclicPowerSubgroup_eq`,
  `Papers.arxiv_2503_11238.exists_invariantFactorBasis_and_divisors_card_eq`,
  `Papers.arxiv_2503_11238.exists_cyclicBasis_and_divisors_card_eq`,
  `Papers.arxiv_2503_11238.counterexample_sec3_4_quotient_product`:
  Section 3.4 computable greedy-gcd exponent computation and invariant-factor direct-sum power
  construction $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ of order
  $\prod_{j=1}^r (k_j / m_j) = m$ with $1 < k_1 \mid k_2 \mid \dots \mid k_r$, together with the
  counterexample to the printed quotient-product condition $\prod_{j=1}^r (k_j / m_j) = |A| / m$.
- `Papers.arxiv_2503_11238.cayleyTable`, `Papers.arxiv_2503_11238.card_cayleyTable_domain`:
  the explicit $n \times n$ Cayley multiplication table `G × G → G` and $|G \times G| = |G|^2$.
- `Papers.arxiv_2503_11238.constructSubgroupLe`,
  `Papers.arxiv_2503_11238.findSubgroupWithAux`,
  `Papers.arxiv_2503_11238.findSubgroupWith`,
  `Papers.arxiv_2503_11238.findSubgroupRetainedWith`,
  `Papers.arxiv_2503_11238.findSubgroup`,
  `Papers.arxiv_2503_11238.findSubgroupWith_card_eq`,
  `Papers.arxiv_2503_11238.findSubgroup_card_eq`:
  Algorithm 1 (`FindSubgroup`) and Theorem 3.3 proving termination and
  $\mathrm{Nat.card}(\mathrm{findSubgroupWith}\;\mathrm{pick}\;\mathrm{hpick}\;m) = m$ for every
  finite abelian group $G$, every divisor $m \mid |G|$, and every valid element-selection rule.
- `Papers.arxiv_2503_11238.counterexample_lemma_3_2_findSubgroup_earlyExit`:
  literal Algorithm 1 execution trace on $\mathbb{Z}_2 \times \mathbb{Z}_6$ ($m = 4$) showing that
  even with early return enabled, Algorithm 1 can terminate with retained set $S$ satisfying
  $\langle S \rangle = G \neq G_4$.

## Source correspondence

- `recnew.tex` (`arXiv:2503.11238v2`):
  - Section 1 & Section 2, lines 46--47 & 117--152 (Cayley table and Algorithm 1 `FindSubgroup`):
    `cayleyTable`, `card_cayleyTable_domain`, `constructSubgroupLe`, `findSubgroupWithAux`,
    `findSubgroupWith`, `findSubgroupRetainedWith`, `findSubgroup`.
  - Section 3.3, lines 200--214 (Lemma 3.2 early-exit trace):
    `counterexample_lemma_3_2_findSubgroup_earlyExit`.
  - Section 3.4, lines 218--238 (Existence and invariant-factor direct-sum power construction):
    `exists_subgroup_le_mPrimarySubgroup_card_eq`,
    `dvd_card_closure_of_pruningInvariant`,
    `exists_subgroup_le_closure_of_pruningInvariant`,
    `computeExponents`, `computeExponents_spec`,
    `cyclicPowerSubgroup`, `card_cyclicPowerSubgroup`,
    `exists_divisors_card_cyclicPowerSubgroup_eq`,
    `exists_invariantFactorBasis_and_divisors_card_eq`,
    `exists_cyclicBasis_and_divisors_card_eq`,
    `counterexample_sec3_4_quotient_product`.
  - Section 3.5, lines 242--248 (Theorem 3.3, Main Correctness Result):
    `findSubgroupWithAux_card_eq`, `findSubgroupWith_card_eq`, `findSubgroup_card_eq`,
    `nonvacuity_findSubgroup_zmod2_prod_zmod6`.

## Formalization notes

In Section 3.4, lines 226--238, for $G_m \cong \bigoplus_{j=1}^r \mathbb{Z}_{k_j}$ with cyclic
generators $a_j$ of order $k_j$ and divisors $m_j \mid k_j$, Proposition 1.1 gives
$|a_j^{m_j}| = k_j / m_j$, so $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has order
$\prod_{j=1}^r (k_j / m_j)$. Hence $|H| = m$ requires $\prod_{j=1}^r (k_j / m_j) = m$
(equivalently $\prod_{j=1}^r m_j = |G_m| / m$), rather than
$\prod_{j=1}^r (k_j / m_j) = |G_m| / m$ (`counterexample_sec3_4_quotient_product`).
-/

public section

namespace Papers.arxiv_2503_11238

/-! ### 1. Section 3.4: Existence and Invariant-Factor Construction of the Desired Subgroup -/

section SubgroupExistenceInGm

variable {G : Type*} [CommGroup G] [Finite G]

/-- When $m \mid |G|$, $G_m$ contains a subgroup $H \le G_m$ of order $m$. -/
theorem exists_subgroup_le_mPrimarySubgroup_card_eq {m : ℕ} (hm_dvd : m ∣ Nat.card G) :
    ∃ H : Subgroup G, H ≤ mPrimarySubgroup G m ∧ Nat.card H = m := by
  have hm_Gm : m ∣ Nat.card (mPrimarySubgroup G m) := dvd_card_mPrimarySubgroup hm_dvd
  obtain ⟨H₀, hH₀⟩ := exists_subgroup_card_eq_of_dvd hm_Gm
  refine ⟨H₀.map (mPrimarySubgroup G m).subtype, Subgroup.map_subtype_le H₀, ?_⟩
  exact (Nat.card_congr (H₀.equivMapOfInjective (mPrimarySubgroup G m).subtype
    Subtype.val_injective).symm.toEquiv).trans hH₀

/-- At termination of the pruning loop ($U \subseteq \{1\}$), $m$ divides the order of the
generated subgroup $\langle S \rangle$. -/
theorem dvd_card_closure_of_pruningInvariant {m : ℕ} {U S : Finset G}
    (hm_dvd : m ∣ Nat.card G) (hinv : PruningInvariant m U S) (hU : ∀ x ∈ U, x = 1) :
    m ∣ Nat.card (Subgroup.closure (S : Set G)) :=
  (dvd_card_mPrimarySubgroup hm_dvd).trans
    (Subgroup.card_dvd_of_le (mPrimarySubgroup_le_closure_of_pruningInvariant hinv hU))

/-- At termination of the pruning loop ($U \subseteq \{1\}$), the generated subgroup
$\langle S \rangle$ contains a subgroup $H \le \langle S \rangle$ of order $m$. -/
theorem exists_subgroup_le_closure_of_pruningInvariant {m : ℕ} {U S : Finset G}
    (hm_dvd : m ∣ Nat.card G) (hinv : PruningInvariant m U S) (hU : ∀ x ∈ U, x = 1) :
    ∃ H : Subgroup G, H ≤ Subgroup.closure (S : Set G) ∧ Nat.card H = m := by
  obtain ⟨H, hHGm, hHcard⟩ := exists_subgroup_le_mPrimarySubgroup_card_eq hm_dvd
  exact ⟨H, hHGm.trans (mPrimarySubgroup_le_closure_of_pruningInvariant hinv hU), hHcard⟩

end SubgroupExistenceInGm

section CyclicDirectSumPowerConstruction

/-- Computable greedy gcd algorithm producing divisors $m_j \mid k_j$ for a cyclic direct-sum
decomposition $\bigoplus_{j=1}^r \mathbb{Z}_{k_j}$ and target subgroup order $m$: at each factor
$k_0$, sets $d_0 = \gcd(m, k_0)$, $m_0 = k_0 / d_0$, and recurses with $m' = m / d_0$ (Section 3.4
and Section 4, line 260). -/
def computeExponents : ∀ {r : ℕ}, (Fin r → ℕ) → ℕ → (Fin r → ℕ)
  | 0, _, _ => Fin.elim0
  | _ + 1, k, m =>
    let d₀ := Nat.gcd m (k 0)
    Fin.cons (k 0 / d₀) (computeExponents (fun j ↦ k j.succ) (m / d₀))

/-- Evaluation of `computeExponents` on `r = 0`. -/
@[simp]
theorem computeExponents_zero (k : Fin 0 → ℕ) (m : ℕ) :
    computeExponents k m = Fin.elim0 := (rfl)

/-- Evaluation of `computeExponents` on `r + 1` at index `0`. -/
@[simp]
theorem computeExponents_succ_zero {r : ℕ} (k : Fin (r + 1) → ℕ) (m : ℕ) :
    computeExponents k m 0 = k 0 / Nat.gcd m (k 0) := (rfl)

/-- Evaluation of `computeExponents` on `r + 1` at index `j.succ`. -/
@[simp]
theorem computeExponents_succ_succ {r : ℕ} (k : Fin (r + 1) → ℕ) (m : ℕ) (j : Fin r) :
    computeExponents k m j.succ = computeExponents (fun i ↦ k i.succ) (m / Nat.gcd m (k 0)) j :=
  (rfl)

/-- Correctness of the computable greedy gcd exponent construction `computeExponents`: whenever
every factor order $k_j > 0$ and $m \mid \prod_{j=1}^r k_j$, the tuple
`m_div = computeExponents k m` satisfies $0 < m_j$, $m_j \mid k_j$,
$\prod_{j=1}^r (k_j / m_j) = m$, and $\prod_{j=1}^r m_j = (\prod_{j=1}^r k_j) / m$. -/
theorem computeExponents_spec :
    ∀ {r : ℕ} (k : Fin r → ℕ), (∀ j, 0 < k j) →
      ∀ {m : ℕ}, m ∣ ∏ j : Fin r, k j →
        let m_div := computeExponents k m
        (∀ j, 0 < m_div j) ∧
          (∀ j, m_div j ∣ k j) ∧
          (∏ j : Fin r, (k j / m_div j)) = m ∧
          (∏ j : Fin r, m_div j) = (∏ j : Fin r, k j) / m
  | 0, k, _, m, hm => by
    rw [Fin.prod_univ_zero] at hm
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hm
    subst hm1
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, by simp, by simp⟩
  | r + 1, k, hk, m, hm => by
    rw [Fin.prod_univ_succ] at hm
    let d₀ : ℕ := Nat.gcd m (k 0)
    have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_right m (hk 0)
    have hd₀_dvd_m : d₀ ∣ m := Nat.gcd_dvd_left m (k 0)
    have hd₀_dvd_k0 : d₀ ∣ k 0 := Nat.gcd_dvd_right m (k 0)
    let m₀ : ℕ := k 0 / d₀
    have hm₀_pos : 0 < m₀ := Nat.div_pos (Nat.le_of_dvd (hk 0) hd₀_dvd_k0) hd₀_pos
    have hm₀_dvd : m₀ ∣ k 0 := Nat.div_dvd_of_dvd hd₀_dvd_k0
    have hk0_div_m0 : k 0 / m₀ = d₀ := Nat.div_div_self hd₀_dvd_k0 (hk 0).ne'
    let m' : ℕ := m / d₀
    have hm_eq : m = d₀ * m' := (Nat.mul_div_cancel' hd₀_dvd_m).symm
    have hcop : Nat.Coprime m' (k 0 / d₀) := Nat.coprime_div_gcd_div_gcd hd₀_pos
    have hm'_dvd : m' ∣ ∏ j : Fin r, k j.succ := by
      have h1 : d₀ * m' ∣ (d₀ * m₀) * ∏ j : Fin r, k j.succ := by
        rwa [← hm_eq, Nat.mul_div_cancel' hd₀_dvd_k0]
      rw [mul_assoc] at h1
      have h2 : m' ∣ m₀ * ∏ j : Fin r, k j.succ :=
        (mul_dvd_mul_iff_left hd₀_pos.ne').mp h1
      exact hcop.dvd_of_dvd_mul_left h2
    obtain ⟨hm_rest_pos, hm_rest_dvd, hprod_div, hprod_m⟩ :=
      computeExponents_spec (fun j ↦ k j.succ) (fun j ↦ hk j.succ) hm'_dvd
    have hm'_pos : 0 < m' :=
      Nat.pos_of_dvd_of_pos hm'_dvd (Finset.prod_pos fun j : Fin r ↦ fun _ ↦ hk j.succ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact Fin.cases hm₀_pos hm_rest_pos j
    · intro j
      exact Fin.cases hm₀_dvd hm_rest_dvd j
    · rw [Fin.prod_univ_succ, computeExponents_succ_zero, hk0_div_m0]
      simp only [computeExponents_succ_succ]
      rw [hprod_div, ← hm_eq]
    · rw [Fin.prod_univ_succ, computeExponents_succ_zero]
      simp only [computeExponents_succ_succ]
      change m₀ * (∏ j : Fin r, computeExponents (fun i ↦ k i.succ) m' j) =
        (∏ j : Fin (r + 1), k j) / m
      rw [hprod_m, Fin.prod_univ_succ]
      have hk0_eq : k 0 = d₀ * m₀ := (Nat.mul_div_cancel' hd₀_dvd_k0).symm
      rcases hm'_dvd with ⟨c, hc⟩
      rw [hk0_eq, hm_eq, hc, Nat.mul_div_cancel_left _ hm'_pos]
      have hnum : d₀ * m₀ * (m' * c) = (d₀ * m') * (m₀ * c) := by ring
      rw [hnum, Nat.mul_div_cancel_left _ (Nat.mul_pos hd₀_pos hm'_pos)]

/-- Given a decomposition $e : (\prod_{j=1}^r \mathbb{Z}_{k_j}) \simeq^* A$ of a finite abelian
group $A$ into cyclic factors of orders $k_j > 0$ and an exponent tuple $m_j$, the subgroup
$H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle \le A$ generated by the $m_j$-th powers of the
cyclic basis elements $a_j = e(e_j)$ (Section 3.4, equation (236)). -/
noncomputable def cyclicPowerSubgroup {A : Type*} [CommGroup A] {r : ℕ} {k : Fin r → ℕ}
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A) (m_div : Fin r → ℕ) : Subgroup A :=
  Subgroup.closure (Set.range fun j : Fin r ↦
    e (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (k j)))) ^ m_div j)

/-- Definitional unfolding of `cyclicPowerSubgroup`. -/
theorem cyclicPowerSubgroup_def {A : Type*} [CommGroup A] {r : ℕ} {k : Fin r → ℕ}
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A) (m_div : Fin r → ℕ) :
    cyclicPowerSubgroup e m_div =
      Subgroup.closure (Set.range fun j : Fin r ↦
        e (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod (k j)))) ^ m_div j) :=
  (rfl)

/-- **Section 3.4 (Cyclic Direct-Sum Power Subgroup Order)**: if
$A \cong \bigoplus_{j=1}^r \mathbb{Z}_{k_j}$ via $e$ with $k_j > 0$ and $m_j \mid k_j$ for every
$j$, then the subgroup $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has order
$\prod_{j=1}^r (k_j / m_j)$. -/
theorem card_cyclicPowerSubgroup {A : Type*} [CommGroup A] {r : ℕ} {k : Fin r → ℕ}
    [∀ j, NeZero (k j)]
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A)
    (m_div : Fin r → ℕ) (hm_dvd : ∀ j, m_div j ∣ k j) :
    Nat.card (cyclicPowerSubgroup e m_div) = ∏ j : Fin r, (k j / m_div j) := by
  let C : ∀ j : Fin r, Subgroup (Multiplicative (ZMod (k j))) :=
    fun j ↦ Subgroup.zpowers ((Multiplicative.ofAdd (1 : ZMod (k j))) ^ m_div j)
  have hC_card : ∀ j : Fin r, Nat.card (C j) = k j / m_div j := by
    intro j
    dsimp only [C]
    have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod (k j))) = k j := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    rw [Nat.card_zpowers,
      orderOf_pow_of_dvd_orderOf _ hord1 (NeZero.pos (k j)) (hm_dvd j)]
  let P : Subgroup (∀ j : Fin r, Multiplicative (ZMod (k j))) := Subgroup.pi Set.univ C
  let singlePow (j : Fin r) : ∀ i : Fin r, Multiplicative (ZMod (k i)) :=
    Pi.mulSingle (M := fun i : Fin r ↦ Multiplicative (ZMod (k i))) j
      ((Multiplicative.ofAdd (1 : ZMod (k j))) ^ m_div j)
  have hclosure : Subgroup.closure (Set.range singlePow) = P := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩ i _
      dsimp only [singlePow]
      by_cases hij : i = j
      · subst hij
        simp [C, Subgroup.mem_zpowers]
      · simp [Pi.mulSingle_eq_of_ne hij]
    · intro x hx
      have hprod : (∏ j : Fin r, Pi.mulSingle j (x j)) = x := by
        ext i
        rw [Finset.prod_apply, Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          exact Pi.mulSingle_eq_of_ne (Ne.symm hji) _
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [← hprod]
      refine Subgroup.prod_mem _ fun j _ ↦ ?_
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hx j (Set.mem_univ j))
      have hsingle : Pi.mulSingle j (x j) = (singlePow j) ^ z := by
        ext i
        dsimp only [singlePow]
        by_cases hij : i = j
        · subst hij
          simp [← hz]
        · simp [Pi.mulSingle_eq_of_ne hij]
      have hmem_cl : singlePow j ∈ Subgroup.closure (Set.range singlePow) :=
        Subgroup.subset_closure (Set.mem_range_self j)
      rw [hsingle]
      exact Subgroup.zpow_mem _ hmem_cl z
  have hmap : cyclicPowerSubgroup e m_div = P.map e.toMonoidHom := by
    rw [cyclicPowerSubgroup, ← hclosure, MonoidHom.map_closure]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, singlePow]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨Pi.mulSingle j ((Multiplicative.ofAdd (1 : ZMod (k j))) ^ m_div j), ⟨j, rfl⟩, ?_⟩
      simp [Pi.mulSingle_pow]
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j, ?_⟩
      simp [Pi.mulSingle_pow]
  have eP : (∀ j : Fin r, C j) ≃ P :=
    { toFun := fun f ↦ ⟨fun j ↦ (f j).1, fun j _ ↦ (f j).2⟩
      invFun := fun x j ↦ ⟨x.1 j, x.2 j (Set.mem_univ j)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    Nat.card (cyclicPowerSubgroup e m_div)
      = Nat.card (P.map e.toMonoidHom) := by rw [hmap]
    _ = Nat.card P :=
        Nat.card_congr (P.equivMapOfInjective e.toMonoidHom e.injective).symm.toEquiv
    _ = Nat.card (∀ j : Fin r, C j) := Nat.card_congr eP.symm
    _ = ∏ j : Fin r, Nat.card (C j) := Nat.card_pi
    _ = ∏ j : Fin r, (k j / m_div j) := by
        congr 1 with j
        exact hC_card j

/-- The cardinality of a group isomorphic to $\prod_{j=1}^r \mathbb{Z}_{k_j}$ is
$\prod_{j=1}^r k_j$. -/
theorem natCard_eq_prod_of_mulEquiv_pi_zmod {A : Type*} [CommGroup A]
    {r : ℕ} {k : Fin r → ℕ}
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A) :
    Nat.card A = ∏ j : Fin r, k j := by
  calc
    Nat.card A
      = Nat.card (∀ j : Fin r, Multiplicative (ZMod (k j))) :=
        Nat.card_congr e.symm.toEquiv
    _ = ∏ j : Fin r, Nat.card (Multiplicative (ZMod (k j))) := Nat.card_pi
    _ = ∏ j : Fin r, k j := by
        congr 1 with j
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Applying `cyclicPowerSubgroup` to the computable greedy-gcd exponents `computeExponents k m`
produces a subgroup of exact order $m$ whenever $m \mid |A|$. -/
theorem card_cyclicPowerSubgroup_computeExponents {A : Type*} [CommGroup A]
    {r : ℕ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A)
    {m : ℕ} (hm_dvd : m ∣ Nat.card A) :
    Nat.card (cyclicPowerSubgroup e (computeExponents k m)) = m := by
  rw [natCard_eq_prod_of_mulEquiv_pi_zmod e] at hm_dvd
  obtain ⟨-, hm_dvd_k, hprod_div, -⟩ :=
    computeExponents_spec k (fun j ↦ NeZero.pos (k j)) hm_dvd
  rw [card_cyclicPowerSubgroup e (computeExponents k m) hm_dvd_k, hprod_div]

/-- **Section 3.4 (Existence of Exponents $m_j \mid k_j$ Constructing $H$ of Order $m$)**: if
$A \cong \bigoplus_{j=1}^r \mathbb{Z}_{k_j}$ via $e$ with $k_j > 0$ and $m \mid |A|$, then there
exist positive divisors $m_j \mid k_j$ satisfying
$\prod_{j=1}^r (k_j / m_j) = m$ (equivalently $\prod_{j=1}^r m_j = |A| / m$) such that
$H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has order $m$. -/
theorem exists_divisors_card_cyclicPowerSubgroup_eq {A : Type*} [CommGroup A]
    {r : ℕ} {k : Fin r → ℕ} [∀ j, NeZero (k j)]
    (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A)
    {m : ℕ} (hm_dvd : m ∣ Nat.card A) :
    ∃ m_div : Fin r → ℕ,
      (∀ j, 0 < m_div j) ∧
      (∀ j, m_div j ∣ k j) ∧
      (∏ j : Fin r, (k j / m_div j)) = m ∧
      (∏ j : Fin r, m_div j) = Nat.card A / m ∧
      Nat.card (cyclicPowerSubgroup e m_div) = m := by
  rw [natCard_eq_prod_of_mulEquiv_pi_zmod e] at hm_dvd ⊢
  obtain ⟨hm_pos, hm_dvd_k, hprod_div, hprod_m⟩ :=
    computeExponents_spec k (fun j ↦ NeZero.pos (k j)) hm_dvd
  refine ⟨computeExponents k m, hm_pos, hm_dvd_k, hprod_div, hprod_m, ?_⟩
  rw [card_cyclicPowerSubgroup e (computeExponents k m) hm_dvd_k, hprod_div]

/-- **Section 3.4 (Invariant-Factor Direct-Sum Power Construction on Any Finite Abelian Group)**:
for every finite abelian group $A$ and every divisor $m \mid |A|$, $A$ admits its canonical
invariant-factor decomposition $e : (\prod_{j=1}^r \mathbb{Z}_{k_j}) \simeq^* A$ with
$1 < k_1 \mid k_2 \mid \dots \mid k_r$ (`AddCommGroup.IsInvariantFactorChain`) and computable
greedy-gcd divisors `m_div = computeExponents k m` satisfying $\prod_{j=1}^r (k_j / m_j) = m$ and
$\prod_{j=1}^r m_j = |A| / m$ such that $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has
exact order $m$. -/
theorem exists_invariantFactorBasis_and_divisors_card_eq (A : Type*) [CommGroup A] [Finite A]
    {m : ℕ} (hm_dvd : m ∣ Nat.card A) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (_ : ∀ j, NeZero (k j))
      (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A),
      AddCommGroup.IsInvariantFactorChain (List.ofFn k) ∧
      (∀ j, 1 < k j) ∧
      (∀ i j : Fin r, i ≤ j → k i ∣ k j) ∧
      let m_div := computeExponents k m
      (∀ j, 0 < m_div j) ∧
      (∀ j, m_div j ∣ k j) ∧
      (∏ j : Fin r, (k j / m_div j)) = m ∧
      (∏ j : Fin r, m_div j) = Nat.card A / m ∧
      Nat.card (cyclicPowerSubgroup e m_div) = m := by
  let d := CommGroup.invariantFactors A
  let r := d.length
  let k : Fin r → ℕ := fun j ↦ d[j]
  have hchain : AddCommGroup.IsInvariantFactorChain d :=
    CommGroup.isInvariantFactorChain_invariantFactors A
  have hk_gt : ∀ j : Fin r, 1 < k j := fun j ↦ hchain.one_lt (List.getElem_mem j.2)
  have hk_dvd : ∀ i j : Fin r, i ≤ j → k i ∣ k j := fun _ _ hij ↦ hchain.dvd_of_le hij
  let hne : ∀ j : Fin r, NeZero (k j) := fun j ↦ ⟨by have := hk_gt j; omega⟩
  obtain ⟨e₀⟩ := CommGroup.nonempty_mulEquiv_invariantFactors A
  let e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A := e₀.symm
  have hcardA : Nat.card A = ∏ j : Fin r, k j := natCard_eq_prod_of_mulEquiv_pi_zmod e
  have hm_prod : m ∣ ∏ j : Fin r, k j := hcardA ▸ hm_dvd
  obtain ⟨hm_pos, hm_dvd_k, hprod_div, hprod_m⟩ :=
    computeExponents_spec k (fun j ↦ NeZero.pos (k j)) hm_prod
  have hcard_H : Nat.card (cyclicPowerSubgroup e (computeExponents k m)) = m :=
    card_cyclicPowerSubgroup_computeExponents e hm_dvd
  have hchain_ofFn : AddCommGroup.IsInvariantFactorChain (List.ofFn k) := by
    have hof : List.ofFn k = d := List.ofFn_getElem
    rwa [hof]
  exact ⟨r, k, hne, e, hchain_ofFn, hk_gt, hk_dvd, hm_pos, hm_dvd_k, hprod_div,
    hcardA.symm ▸ hprod_m, hcard_H⟩

/-- **Section 3.4 (Cyclic Direct-Sum Power Construction on Any Finite Abelian Group)**: for every
finite abelian group $A$ and every divisor $m \mid |A|$, $A$ admits a decomposition
$e : (\prod_{j=1}^r \mathbb{Z}_{k_j}) \simeq^* A$ with $k_j > 1$ and positive divisors
$m_j \mid k_j$ satisfying $\prod_{j=1}^r (k_j / m_j) = m$ and $\prod_{j=1}^r m_j = |A| / m$ such
that $H = \langle a_1^{m_1}, \dots, a_r^{m_r} \rangle$ has exact order $m$. -/
theorem exists_cyclicBasis_and_divisors_card_eq (A : Type*) [CommGroup A] [Finite A]
    {m : ℕ} (hm_dvd : m ∣ Nat.card A) :
    ∃ (r : ℕ) (k : Fin r → ℕ) (_ : ∀ j, NeZero (k j))
      (e : (∀ j : Fin r, Multiplicative (ZMod (k j))) ≃* A)
      (m_div : Fin r → ℕ),
      (∀ j, 1 < k j) ∧
      (∀ j, 0 < m_div j) ∧
      (∀ j, m_div j ∣ k j) ∧
      (∏ j : Fin r, (k j / m_div j)) = m ∧
      (∏ j : Fin r, m_div j) = Nat.card A / m ∧
      Nat.card (cyclicPowerSubgroup e m_div) = m := by
  obtain ⟨r, k, hne, e, -, hk_gt, -, hm_pos, hm_dvd_k, hprod_div, hprod_m, hcard⟩ :=
    exists_invariantFactorBasis_and_divisors_card_eq A hm_dvd
  exact ⟨r, k, hne, e, computeExponents k m, hk_gt, hm_pos, hm_dvd_k, hprod_div, hprod_m, hcard⟩

/-- **Counterexample to Equation (232) of Section 3.4**: on the cyclic group
$A = \mathrm{Multiplicative}(\mathrm{ZMod}\;8)$ ($r = 1, k_0 = 8$) with target divisor
$m = 2 \mid 8$, choosing $m_0 = 2 \mid 8$ so that $\prod_{j=1}^r (k_j / m_j) = |A| / m = 8 / 2 = 4$
(as printed in equation (232) of `arXiv:2503.11238v2`) gives
$|\langle a_0^{m_0} \rangle| = 4 \neq 2 = m$, whereas choosing $m_0 = 4 \mid 8$ so that
$\prod_{j=1}^r (k_j / m_j) = m = 2$ (equivalently $\prod_{j=1}^r m_j = |A| / m = 4$) gives
$|\langle a_0^{m_0} \rangle| = 2 = m$. -/
theorem counterexample_sec3_4_quotient_product :
    let A := Multiplicative (ZMod 8)
    let e : (∀ _ : Fin 1, Multiplicative (ZMod 8)) ≃* A :=
      MulEquiv.piUnique fun _ : Fin 1 ↦ Multiplicative (ZMod 8)
    let m : ℕ := 2
    Nat.card A = 8 ∧
      m ∣ Nat.card A ∧
      (∏ _ : Fin 1, (8 / 2)) = Nat.card A / m ∧
      Nat.card (cyclicPowerSubgroup e (fun _ ↦ 2)) = 4 ∧
      Nat.card (cyclicPowerSubgroup e (fun _ ↦ 2)) ≠ m ∧
      (∏ _ : Fin 1, (8 / 4)) = m ∧
      Nat.card (cyclicPowerSubgroup e (fun _ ↦ 4)) = m := by
  dsimp only
  let A := Multiplicative (ZMod 8)
  let e : (∀ _ : Fin 1, Multiplicative (ZMod 8)) ≃* A :=
    MulEquiv.piUnique fun _ : Fin 1 ↦ Multiplicative (ZMod 8)
  have hcardA : Nat.card A = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard2 : Nat.card (cyclicPowerSubgroup e (fun _ ↦ 2)) = 4 := by
    rw [card_cyclicPowerSubgroup (k := fun _ : Fin 1 ↦ 8) e (fun _ ↦ 2) (fun _ ↦ by decide)]
    decide
  have hcard4 : Nat.card (cyclicPowerSubgroup e (fun _ ↦ 4)) = 2 := by
    rw [card_cyclicPowerSubgroup (k := fun _ : Fin 1 ↦ 8) e (fun _ ↦ 4) (fun _ ↦ by decide)]
    decide
  exact ⟨hcardA, by rw [hcardA]; decide, by rw [hcardA]; decide, hcard2,
    by rw [hcard2]; decide, by decide, hcard4⟩

end CyclicDirectSumPowerConstruction

/-! ### 2. Cayley Table Representation -/

section CayleyTableDef

/-- The explicit $n \times n$ Cayley multiplication table of a magma/group $G$, viewed as an
oracle $G \times G \to G$ (Section 1, lines 46--47; Section 2, line 119). -/
def cayleyTable (G : Type*) [Mul G] : G × G → G :=
  fun p ↦ p.1 * p.2

/-- Definitional unfolding of `cayleyTable`. -/
theorem cayleyTable_def (G : Type*) [Mul G] :
    cayleyTable G = fun p : G × G ↦ p.1 * p.2 := (rfl)

/-- Evaluating `cayleyTable G` at $(a, b)$ returns $a \cdot b$. -/
@[simp]
theorem cayleyTable_apply {G : Type*} [Mul G] (a b : G) :
    cayleyTable G (a, b) = a * b := (rfl)

/-- For a type $G$ of cardinality $n = |G|$, the Cayley table domain $G \times G$ contains
$n^2$ entries (Section 4, lines 252 and 269). -/
theorem card_cayleyTable_domain (G : Type*) :
    Nat.card (G × G) = (Nat.card G) ^ 2 := by
  rw [Nat.card_prod, sq]

end CayleyTableDef

/-! ### 3. Section 2 & Section 3.5: Algorithm 1 (`FindSubgroup`) and Theorem 3.3 -/

section FindSubgroupCore

variable {G : Type*} [CommGroup G] [Finite G]

/-- Given a subgroup $H' \le G$ and a divisor $m \mid |H'|$, constructs a subgroup $H \le H'$
(viewed as a subgroup of $G$) of exact order $m$ via the invariant-factor decomposition and
computable greedy-gcd exponents `computeExponents` of Section 3.4 (Lines 13 and 20 of
Algorithm 1). -/
noncomputable def constructSubgroupLe (H' : Subgroup G) (m : ℕ) : Subgroup G := by
  classical
  exact if hm : m ∣ Nat.card H' then
    let e := (CommGroup.nonempty_mulEquiv_invariantFactors H').some.symm
    let k : Fin (CommGroup.invariantFactors H').length → ℕ :=
      fun j ↦ (CommGroup.invariantFactors H')[j]
    (cyclicPowerSubgroup e (computeExponents k m)).map H'.subtype
  else
    ⊥

/-- When $m \mid |H'|$, `constructSubgroupLe H' m` is contained in $H'$ and has order $m$. -/
theorem constructSubgroupLe_le_and_card_eq {H' : Subgroup G} {m : ℕ}
    (hm : m ∣ Nat.card H') :
    constructSubgroupLe H' m ≤ H' ∧ Nat.card (constructSubgroupLe H' m) = m := by
  classical
  rw [constructSubgroupLe]
  simp only [hm, ↓reduceDIte]
  let d := CommGroup.invariantFactors H'
  let k : Fin d.length → ℕ := fun j ↦ d[j]
  have hk_gt : ∀ j : Fin d.length, 1 < k j :=
    fun j ↦ (CommGroup.isInvariantFactorChain_invariantFactors H').one_lt (List.getElem_mem j.2)
  have _ : ∀ j : Fin d.length, NeZero (k j) := fun j ↦ ⟨by have := hk_gt j; omega⟩
  let e : (∀ j : Fin d.length, Multiplicative (ZMod (k j))) ≃* H' :=
    (CommGroup.nonempty_mulEquiv_invariantFactors H').some.symm
  let H₀ : Subgroup H' := cyclicPowerSubgroup e (computeExponents k m)
  refine ⟨Subgroup.map_subtype_le H₀, ?_⟩
  have hcard : Nat.card H₀ = m := card_cyclicPowerSubgroup_computeExponents e hm
  exact (Nat.card_congr
    (H₀.equivMapOfInjective H'.subtype Subtype.val_injective).symm.toEquiv).trans hcard

/-- Recursive core of Algorithm 1 (`FindSubgroup`) under an arbitrary non-identity selection rule
`(pick, hpick)`, maintaining the unprocessed element set $U$ and selected generator set $S$
(Lines 3--21 of Algorithm 1). -/
noncomputable def findSubgroupWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : Subgroup G := by
  classical
  exact if hU : ∃ a ∈ U, a ≠ 1 then
    let a := pick U hU
    let r := orderOf a
    if m ∣ r then
      Subgroup.zpowers (a ^ (r / m))
    else if 1 < Nat.gcd r m then
      let S' := insert a S
      let H' := Subgroup.closure (S' : Set G)
      if m ∣ Nat.card H' then
        constructSubgroupLe H' m
      else
        have hcard_lt : (removeCyclic U a).card < U.card :=
          card_removeCyclic_lt (hpick U hU).1
        findSubgroupWithAux pick hpick m (removeCyclic U a) S'
    else
      have hcard_lt : (removeCyclic U a).card < U.card :=
        card_removeCyclic_lt (hpick U hU).1
      findSubgroupWithAux pick hpick m (removeCyclic U a) S
  else
    constructSubgroupLe (Subgroup.closure (S : Set G)) m
termination_by U.card

/-- Final retained generator set $S$ produced at termination of literal Algorithm 1 (including
early exit at Lines 7 and 13) under selection rule `(pick, hpick)`. -/
noncomputable def findSubgroupRetainedWithAux
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) (U S : Finset G) : Finset G := by
  classical
  exact if hU : ∃ a ∈ U, a ≠ 1 then
    let a := pick U hU
    let r := orderOf a
    if m ∣ r then
      S
    else if 1 < Nat.gcd r m then
      let S' := insert a S
      let H' := Subgroup.closure (S' : Set G)
      if m ∣ Nat.card H' then
        S'
      else
        have hcard_lt : (removeCyclic U a).card < U.card :=
          card_removeCyclic_lt (hpick U hU).1
        findSubgroupRetainedWithAux pick hpick m (removeCyclic U a) S'
    else
      have hcard_lt : (removeCyclic U a).card < U.card :=
        card_removeCyclic_lt (hpick U hU).1
      findSubgroupRetainedWithAux pick hpick m (removeCyclic U a) S
  else
    S
termination_by U.card

/-- Recursive core of Algorithm 1 using the default selection rule `chooseNonOne`. -/
noncomputable def findSubgroupAux (m : ℕ) (U S : Finset G) : Subgroup G :=
  findSubgroupWithAux chooseNonOne chooseNonOne_spec m U S

end FindSubgroupCore

/-- **Algorithm 1 (`FindSubgroup`, Arbitrary Element Selection)**: given a finite abelian group $G$
of order $n$, a divisor $m \mid n$, and any valid selection rule `(pick, hpick)` for choosing
$a \in U \setminus \{1\}$, computes a subgroup $H \le G$ of order $m$. -/
noncomputable def findSubgroupWith {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : Subgroup G :=
  let _ := Fintype.ofFinite G
  findSubgroupWithAux pick hpick m Finset.univ ∅

/-- Final retained generator set $S$ at termination of literal Algorithm 1 under selection rule
`(pick, hpick)`. -/
noncomputable def findSubgroupRetainedWith {G : Type*} [CommGroup G] [Finite G]
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    (m : ℕ) : Finset G :=
  let _ := Fintype.ofFinite G
  findSubgroupRetainedWithAux pick hpick m Finset.univ ∅

/-- **Algorithm 1 (`FindSubgroup`)**: given a finite abelian group $G$ of order $n$ and a divisor
$m \mid n$, computes a subgroup $H \le G$ of order $m$ by iteratively pruning cyclic subgroups
whose orders are coprime to $m$. -/
noncomputable def findSubgroup (G : Type*) [CommGroup G] [Finite G] (m : ℕ) :
    Subgroup G :=
  findSubgroupWith (G := G) chooseNonOne chooseNonOne_spec m

section MainCorrectness

variable {G : Type*} [CommGroup G] [Finite G]

/-- Correctness of the recursive loop `findSubgroupWithAux` from any state $(U, S)$ satisfying
`PruningInvariant m U S` and under any valid selection rule `(pick, hpick)`. -/
theorem findSubgroupWithAux_card_eq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    {m : ℕ} (hm_dvd : m ∣ Nat.card G) (U S : Finset G)
    (hinv : PruningInvariant m U S) :
    Nat.card (findSubgroupWithAux pick hpick m U S) = m := by
  classical
  generalize hn : U.card = n
  induction n using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    by_cases hU : ∃ a ∈ U, a ≠ 1
    · let a := pick U hU
      have ha : a ∈ U := (hpick U hU).1
      have hlt : (removeCyclic U a).card < n := by
        rw [← hn]
        exact card_removeCyclic_lt ha
      rw [findSubgroupWithAux]
      simp only [hU, ↓reduceDIte]
      by_cases hmr : m ∣ orderOf (pick U hU)
      · simp only [hmr, ↓reduceIte]
        exact card_zpowers_pow_div_of_dvd_orderOf a (orderOf_pos a) hmr
      · simp only [hmr, ↓reduceIte]
        by_cases hgcd : 1 < (orderOf (pick U hU)).gcd m
        · simp only [hgcd, ↓reduceIte]
          by_cases hmH' :
              m ∣ Nat.card (Subgroup.closure ((insert (pick U hU) S : Finset G) : Set G))
          · simp only [hmH', ↓reduceIte]
            exact (constructSubgroupLe_le_and_card_eq hmH').2
          · simp only [hmH', ↓reduceIte]
            have hstep : PruningInvariant m (removeCyclic U a) (insert a S) := by
              have h := hinv.step a
              change 1 < (orderOf a).gcd m at hgcd
              rwa [updateGenerators_of_one_lt_gcd S hgcd] at h
            exact ih _ hlt (removeCyclic U a) (insert a S) hstep rfl
        · simp only [hgcd, ↓reduceIte]
          have hstep : PruningInvariant m (removeCyclic U a) S := by
            have h := hinv.step a
            change ¬ 1 < (orderOf a).gcd m at hgcd
            rwa [updateGenerators_of_not_one_lt_gcd S hgcd] at h
          exact ih _ hlt (removeCyclic U a) S hstep rfl
    · rw [findSubgroupWithAux]
      simp only [hU, ↓reduceDIte]
      have hU_one : ∀ x ∈ U, x = 1 := by
        intro x hx
        by_contra hx1
        exact hU ⟨x, hx, hx1⟩
      have hm_cl : m ∣ Nat.card (Subgroup.closure (S : Set G)) :=
        dvd_card_closure_of_pruningInvariant hm_dvd hinv hU_one
      exact (constructSubgroupLe_le_and_card_eq hm_cl).2

/-- Correctness of `findSubgroupAux` from any state satisfying `PruningInvariant m U S`. -/
theorem findSubgroupAux_card_eq {m : ℕ} (hm_dvd : m ∣ Nat.card G) (U S : Finset G)
    (hinv : PruningInvariant m U S) :
    Nat.card (findSubgroupAux m U S) = m :=
  findSubgroupWithAux_card_eq chooseNonOne chooseNonOne_spec hm_dvd U S hinv

/-- **Theorem 3.3 (Main Correctness Result, Arbitrary Element Selection)**: for every finite
abelian group $G$, every divisor $m \mid |G|$, and every valid non-identity selection rule
`(pick, hpick)`, Algorithm 1 terminates and returns a subgroup $H \le G$ of order $m$. -/
theorem findSubgroupWith_card_eq
    (pick : ∀ U : Finset G, (∃ a ∈ U, a ≠ 1) → G)
    (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1)
    {m : ℕ} (hm_dvd : m ∣ Nat.card G) :
    Nat.card (findSubgroupWith pick hpick m) = m := by
  let _ := Fintype.ofFinite G
  exact findSubgroupWithAux_card_eq pick hpick hm_dvd Finset.univ ∅ (pruningInvariant_init m)

/-- **Theorem 3.3 (Main Correctness Result)**: for every finite abelian group $G$ and every divisor
$m \mid |G|$, the algorithm `findSubgroup G m` terminates and returns a subgroup $H \le G$ of
order $m$. -/
theorem findSubgroup_card_eq {m : ℕ} (hm_dvd : m ∣ Nat.card G) :
    Nat.card (findSubgroup G m) = m :=
  findSubgroupWith_card_eq chooseNonOne chooseNonOne_spec hm_dvd

/-- **Counterexample to Lemma 3.2 on Literal Algorithm 1 with Early Exit**: on
$G = \mathrm{Multiplicative}(\mathrm{ZMod}\;2 \times \mathrm{ZMod}\;6)$ ($n = 12, m = 4 \mid 12$),
there exists a valid selection rule `(pick, hpick)` for Algorithm 1 (picking
$a = \mathrm{ofAdd}(0, 1)$ of order $6$ first, then $b = \mathrm{ofAdd}(1, 0)$ of order $2$) such
that Algorithm 1 correctly returns a subgroup of order $4$ at early exit (Line 13), yet its final
retained generator set $S = \mathrm{findSubgroupRetainedWith}\;\mathrm{pick}\;\mathrm{hpick}\;4$
satisfies $a \in S$, $\langle S \rangle = \top$ of order $12$, and $\langle S \rangle \neq G_4$. -/
theorem counterexample_lemma_3_2_findSubgroup_earlyExit :
    let G := Multiplicative (ZMod 2 × ZMod 6)
    let m : ℕ := 4
    let a : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 6))
    ∃ (pick : ∀ U : Finset G, (∃ x ∈ U, x ≠ 1) → G)
      (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1),
      Nat.card (findSubgroupWith pick hpick m) = m ∧
        let S := findSubgroupRetainedWith pick hpick m
        a ∈ S ∧
          Subgroup.closure (S : Set G) = ⊤ ∧
          Subgroup.closure (S : Set G) ≠ mPrimarySubgroup G m := by
  classical
  dsimp only
  let G := Multiplicative (ZMod 2 × ZMod 6)
  let a : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 6))
  let b : G := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 6))
  let pick : ∀ U : Finset G, (∃ x ∈ U, x ≠ 1) → G := fun U hU ↦
    if a ∈ U then a else if b ∈ U then b else hU.choose
  have hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1 := by
    intro U hU
    dsimp only [pick]
    split_ifs with ha hb
    · exact ⟨ha, by decide⟩
    · exact ⟨hb, by decide⟩
    · exact hU.choose_spec
  have hcardG : Nat.card G = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hord_a : orderOf a = 6 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpd ↦ ?_
    have h6 : p = 2 ∨ p = 3 := by
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hpd
      interval_cases p <;> simp_all +decide
    rcases h6 with rfl | rfl <;> decide
  have hord_b : orderOf b = 2 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpd ↦ ?_
    have hp2 : p = 2 := by
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hpd
      interval_cases p <;> simp_all +decide
    subst hp2
    decide
  have hU0 : ∃ x ∈ (Finset.univ : Finset G), x ≠ 1 := ⟨a, Finset.mem_univ a, by decide⟩
  have hpick0 : pick Finset.univ hU0 = a := by
    simp [pick]
  have hcl_a : Nat.card (Subgroup.closure ({a} : Set G)) = 6 := by
    rw [← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hord_a]
  have hb_not_zpow_a : b ∉ Subgroup.zpowers a := by
    intro hmem
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hfst := congrArg (fun x : G ↦ (Multiplicative.toAdd x).1) hz
    have hpow_fst : (Multiplicative.toAdd (a ^ z)).1 = 0 := by
      rw [toAdd_zpow, toAdd_ofAdd, Prod.smul_fst, smul_zero]
    rw [hpow_fst] at hfst
    revert hfst
    decide
  have hb_in_U1 : b ∈ removeCyclic (Finset.univ : Finset G) a :=
    mem_removeCyclic_iff.mpr ⟨Finset.mem_univ b, hb_not_zpow_a⟩
  have hU1 : ∃ x ∈ removeCyclic (Finset.univ : Finset G) a, x ≠ 1 := ⟨b, hb_in_U1, by decide⟩
  have hpick1 : pick (removeCyclic (Finset.univ : Finset G) a) hU1 = b := by
    simp [pick, hb_in_U1]
  have hcl_ba_top : Subgroup.closure ({b, a} : Set G) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨u, v⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 6, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    have hx_eq : Multiplicative.ofAdd (u, v) = b ^ u.val * a ^ v.val := by
      rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
      congr 1
      ext <;> simp
    rw [hx_eq]
    have hb_cl : b ∈ Subgroup.closure ({b, a} : Set G) :=
      Subgroup.subset_closure (by simp)
    have ha_cl : a ∈ Subgroup.closure ({b, a} : Set G) :=
      Subgroup.subset_closure (by simp)
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hb_cl u.val) (Subgroup.pow_mem _ ha_cl v.val)
  have hS_eq : findSubgroupRetainedWith pick hpick 4 = {b, a} := by
    have huniv : @Finset.univ G (Fintype.ofFinite G) = Finset.univ := by
      ext x
      simp
    rw [findSubgroupRetainedWith, huniv]
    rw [findSubgroupRetainedWithAux]
    simp only [hU0, ↓reduceDIte, hpick0, hord_a]
    have h4nd6 : ¬ (4 ∣ 6) := by decide
    have hgcd64 : 1 < Nat.gcd 6 4 := by decide
    simp only [h4nd6, ↓reduceIte, hgcd64]
    split_ifs with h1
    · exfalso
      simp only [Finset.coe_insert, Finset.coe_empty] at h1
      rw [show (insert a ∅ : Set G) = {a} by ext x; simp, hcl_a] at h1
      revert h1
      decide
    rw [findSubgroupRetainedWithAux]
    simp only [hU1, ↓reduceDIte, hpick1, hord_b]
    have h4nd2 : ¬ (4 ∣ 2) := by decide
    have hgcd24 : 1 < Nat.gcd 2 4 := by decide
    simp only [h4nd2, ↓reduceIte, hgcd24]
    split_ifs with h2
    · ext x
      simp
    · exfalso
      apply h2
      simp only [Finset.coe_insert, Finset.coe_empty]
      rw [show (insert b (insert a ∅) : Set G) = {b, a} by ext x; simp, hcl_ba_top,
        Subgroup.card_top, hcardG]
      decide
  have ha_not_G4 : a ∉ mPrimarySubgroup G 4 := by
    rw [mem_mPrimarySubgroup_iff, hord_a]
    intro hsub
    have h3 : 3 ∈ (6 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have h3' : 3 ∈ (4 : ℕ).primeFactors := hsub h3
    rw [Nat.mem_primeFactors] at h3'
    revert h3'
    decide
  have hcl_ba_fin : Subgroup.closure (({b, a} : Finset G) : Set G) = ⊤ := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using hcl_ba_top
  refine ⟨pick, hpick, findSubgroupWith_card_eq pick hpick (by rw [hcardG]; decide), ?_, ?_, ?_⟩
  · rw [hS_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
  · rw [hS_eq]
    exact hcl_ba_fin
  · rw [hS_eq, hcl_ba_fin]
    intro heq
    apply ha_not_G4
    rw [← heq]
    exact Subgroup.mem_top a

/-- **Intended-domain non-vacuity verification**: on the non-cyclic finite abelian group
$G = \mathrm{Multiplicative}(\mathrm{ZMod}\;2 \times \mathrm{ZMod}\;6)$ of order $n = 12$ and
target divisor $m = 4 \mid 12$ (which does not divide the order of any single element of $G$,
since $\exp(G) = 6$), `findSubgroupWith` returns a subgroup of exact order $4$ and exact order $6$
under every valid selection rule `(pick, hpick)` (and in particular for `findSubgroup`). -/
theorem nonvacuity_findSubgroup_zmod2_prod_zmod6 :
    let G := Multiplicative (ZMod 2 × ZMod 6)
    Nat.card G = 12 ∧
      (∀ x : G, ¬ (4 ∣ orderOf x)) ∧
      Nat.card (findSubgroup G 4) = 4 ∧
      Nat.card (findSubgroup G 6) = 6 ∧
      ∀ (pick : ∀ U : Finset G, (∃ x ∈ U, x ≠ 1) → G)
        (hpick : ∀ U hU, pick U hU ∈ U ∧ pick U hU ≠ 1),
        Nat.card (findSubgroupWith pick hpick 4) = 4 := by
  dsimp only
  let G := Multiplicative (ZMod 2 × ZMod 6)
  have hcard : Nat.card G = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hx6_all : ∀ x : G, x ^ 6 = 1 := by decide
  have hno4 : ∀ x : G, ¬ (4 ∣ orderOf x) := by
    intro x hx4
    have hdvd6 : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one (hx6_all x)
    have h46 : 4 ∣ 6 := hx4.trans hdvd6
    revert h46
    decide
  refine ⟨hcard, hno4, findSubgroup_card_eq (by rw [hcard]; decide),
    findSubgroup_card_eq (by rw [hcard]; decide), ?_⟩
  intro pick hpick
  exact findSubgroupWith_card_eq pick hpick (by rw [hcard]; decide)

end MainCorrectness

end Papers.arxiv_2503_11238

end
