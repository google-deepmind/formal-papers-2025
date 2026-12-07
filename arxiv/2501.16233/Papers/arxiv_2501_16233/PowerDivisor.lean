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

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2501_16233.Boxicity
public import Papers.arxiv_2501_16233.PowerGraph
public import Papers.arxiv_2501_16233.ProductGraphs

import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2501_16233.LowerBound

/-!
# Boxicity and Cubicity of Power Graphs and Divisor Graphs

Formalization of Section 1.5 and the power-graph and divisor-graph consequences of L. Sunil
Chandran and Jinia Ghosh, *"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)):

1. Equality of boxicity and cubicity between the reduced power graph $R(G)$ and the power graph
   $\mathrm{Pow}(G)$ for every group $G$, via lifting box and cube representations along the
   generator-class quotient and pulling back along `reducedPowerGraphEmbedding`;
2. Explicit graph isomorphisms $R(G) \simeq_g D(|G|)$ and $R(G) \simeq_g D(n)$ for every finite
   cyclic group $G$ of order $n$, together with the canonical specialization to
   `Multiplicative (ZMod n)` and composite isomorphisms to $\mathrm{TCC}(m_1, \dots, m_d)$ and
   $\mathrm{TC}(H_d)$;
3. Invariance of boxicity and cubicity across $\mathrm{Pow}(G)$, $R(G)$, $D(n)$, and
   $\mathrm{TCC}(m_1, \dots, m_d)$, plus the zero-dimension characterization for power graphs of
   finite groups;
4. Lower bounds on the boxicity and cubicity of divisor graphs $D(\prod_{i=1}^d p_i^{m_i})$ and
   power graphs $\mathrm{Pow}(G)$ of finite cyclic groups of order $\prod_{i=1}^d p_i^{m_i}$
   (covering $d = 2$, odd $d \ge 3$, even $d \ge 3$, squarefree orders, and the full-prefix sum
   bound $\sum_{i=1}^{d-1} m_i$);
5. Concrete benchmark witnesses on `divisorGraph 6`, `Multiplicative (ZMod 4)`,
   `Multiplicative (ZMod 6)`, `divisorGraph 360`, `Multiplicative (ZMod 360)`, and
   `Multiplicative (ZMod 1260)`.

## Main declarations

- **Reduced power graph representation equivalence**:
  `Papers.arxiv_2501_16233.IsBoxRep.powerGraph_of_reducedPowerGraph`,
  `Papers.arxiv_2501_16233.IsCubeRep.powerGraph_of_reducedPowerGraph`,
  `Papers.arxiv_2501_16233.hasBoxRep_reducedPowerGraph_iff`,
  `Papers.arxiv_2501_16233.hasCubeRep_reducedPowerGraph_iff`,
  `Papers.arxiv_2501_16233.boxicity_reducedPowerGraph`,
  `Papers.arxiv_2501_16233.cubicity_reducedPowerGraph`.
- **Isomorphisms between $R(G)$, $D(n)$, $\mathrm{TCC}(m)$, and $\mathrm{TC}(H_d)$**:
  `Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraph`,
  `Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraphOfCardEq`,
  `Papers.arxiv_2501_16233.reducedPowerGraphZModIsoDivisorGraph`,
  `Papers.arxiv_2501_16233.reducedPowerGraphIsoTcc`,
  `Papers.arxiv_2501_16233.reducedPowerGraphIsoTcHypercube`.
- **Invariance of boxicity and cubicity**:
  `Papers.arxiv_2501_16233.boxicity_powerGraph_congr`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_congr`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_eq_zero_iff`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_eq_zero_iff`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_divisorGraph`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_divisorGraph`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_divisorGraph_of_card_eq`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_divisorGraph_of_card_eq`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_zmod_eq_boxicity_divisorGraph`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_eq_cubicity_divisorGraph`,
  `Papers.arxiv_2501_16233.boxicity_divisorGraph_prod_prime_pow_eq`,
  `Papers.arxiv_2501_16233.cubicity_divisorGraph_prod_prime_pow_eq`,
  `Papers.arxiv_2501_16233.boxicity_divisorGraph_prod_primes_eq`,
  `Papers.arxiv_2501_16233.cubicity_divisorGraph_prod_primes_eq`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_tccGraph`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_tccGraph`,
  `Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_tcHypercube`,
  `Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_tcHypercube`.
- **Lower bounds for $D(n)$ and $\mathrm{Pow}(G)$**:
  `Papers.arxiv_2501_16233.ceil_div_two_le_boxicity_divisorGraph_prod_primes`,
  `Papers.arxiv_2501_16233.sub_one_le_boxicity_divisorGraph_prod_primes`,
  `Papers.arxiv_2501_16233.ceil_div_two_le_boxicity_powerGraph_prod_primes`,
  `Papers.arxiv_2501_16233.sub_one_le_boxicity_powerGraph_prod_primes`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_two_divisorGraph`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_odd_divisorGraph`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_even_divisorGraph`,
  `Papers.arxiv_2501_16233.sum_init_le_boxicity_divisorGraph`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_two_powerGraph`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_odd_powerGraph`,
  `Papers.arxiv_2501_16233.theorem_two_lower_bound_even_powerGraph`,
  `Papers.arxiv_2501_16233.sum_init_le_boxicity_powerGraph`.
- **Non-vacuity benchmark witnesses**:
  `Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_four`,
  `Papers.arxiv_2501_16233.one_le_boxicity_divisorGraph_six`,
  `Papers.arxiv_2501_16233.one_le_boxicity_powerGraph_zmod_six`,
  `Papers.arxiv_2501_16233.three_le_boxicity_divisorGraph_360`,
  `Papers.arxiv_2501_16233.three_le_boxicity_powerGraph_zmod_360`,
  `Papers.arxiv_2501_16233.three_le_boxicity_powerGraph_zmod_1260_even`,
  `Papers.arxiv_2501_16233.four_le_boxicity_powerGraph_zmod_1260`.

## Source correspondence

Anchored to `main.tex` (Abstract lines 179–180,
`\label{equivalence of divisor graph and tcc}` lines 317–328, `\label{divisor and power}` lines
335–373, and `\label{lower bound}` / `\label{eq1}` lines 442–461):
- `\label{boxicity of reduced power graph}` (lines 351–359):
  `IsBoxRep.powerGraph_of_reducedPowerGraph`, `IsCubeRep.powerGraph_of_reducedPowerGraph`,
  `hasBoxRep_reducedPowerGraph_iff`, `hasCubeRep_reducedPowerGraph_iff`,
  `boxicity_reducedPowerGraph`, `cubicity_reducedPowerGraph`.
- `\label{reduced power graph is a divisor graph}` (lines 365–372) and Abstract (lines 179–180):
  `reducedPowerGraphIsoDivisorGraph`, `reducedPowerGraphIsoDivisorGraphOfCardEq`,
  `reducedPowerGraphZModIsoDivisorGraph`, `boxicity_powerGraph_eq_boxicity_divisorGraph`,
  `cubicity_powerGraph_eq_cubicity_divisorGraph`,
  `boxicity_powerGraph_eq_boxicity_divisorGraph_of_card_eq`,
  `cubicity_powerGraph_eq_cubicity_divisorGraph_of_card_eq`.
- `\label{equivalence of divisor graph and tcc}` + `\label{reduced power graph is a divisor graph}`
  (lines 317–328, 365–372, 417): `reducedPowerGraphIsoTcc`, `reducedPowerGraphIsoTcHypercube`,
  `boxicity_divisorGraph_prod_prime_pow_eq`, `cubicity_divisorGraph_prod_prime_pow_eq`,
  `boxicity_powerGraph_eq_boxicity_tccGraph`, `cubicity_powerGraph_eq_cubicity_tccGraph`.
- `\label{lower bound}` / `\label{eq1}` transported to $D(n)$ and $\mathrm{Pow}(G)$ (lines
  179–180, 442–461): `theorem_two_lower_bound_two_divisorGraph`,
  `theorem_two_lower_bound_odd_divisorGraph`, `theorem_two_lower_bound_even_divisorGraph`,
  `sum_init_le_boxicity_divisorGraph`, `theorem_two_lower_bound_two_powerGraph`,
  `theorem_two_lower_bound_odd_powerGraph`, `theorem_two_lower_bound_even_powerGraph`,
  `sum_init_le_boxicity_powerGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Papers.arxiv_2501_16233

/-! ### Boxicity and Cubicity of Reduced Power Graphs -/

/-- Lifting a `k`-box representation `f` of `reducedPowerGraph G` along the generator-class
projection `genClassMk` produces a `k`-box representation `fun x ↦ f (genClassMk x)` of
`Group.powerGraph G`. -/
theorem Papers.arxiv_2501_16233.IsBoxRep.powerGraph_of_reducedPowerGraph
    {G : Type*} [Group G] {k : ℕ} {f : GenClass G → Set (Fin k → ℝ)}
    (hf : IsBoxRep (reducedPowerGraph G) k f) :
    IsBoxRep (Group.powerGraph G) k (fun x ↦ f (genClassMk x)) := by
  rw [isBoxRep_iff]
  refine ⟨fun x ↦ hf.isKBox (genClassMk x), fun {x y} hxy ↦ ?_⟩
  by_cases heq : genClassMk x = genClassMk y
  · refine iff_of_true (powerGraph_adj_of_genClassMk_eq hxy heq) ?_
    rw [← heq, Set.inter_self]
    exact (hf.isKBox (genClassMk x)).nonempty
  · rw [powerGraph_adj_iff_genClassMk hxy, or_iff_right heq]
    exact hf.adj_iff heq

/-- Lifting a `k`-cube representation `f` of `reducedPowerGraph G` along the generator-class
projection `genClassMk` produces a `k`-cube representation `fun x ↦ f (genClassMk x)` of
`Group.powerGraph G`. -/
theorem Papers.arxiv_2501_16233.IsCubeRep.powerGraph_of_reducedPowerGraph
    {G : Type*} [Group G] {k : ℕ} {f : GenClass G → Set (Fin k → ℝ)}
    (hf : IsCubeRep (reducedPowerGraph G) k f) :
    IsCubeRep (Group.powerGraph G) k (fun x ↦ f (genClassMk x)) := by
  rw [isCubeRep_iff]
  refine ⟨fun x ↦ hf.isKCube (genClassMk x), fun {x y} hxy ↦ ?_⟩
  by_cases heq : genClassMk x = genClassMk y
  · refine iff_of_true (powerGraph_adj_of_genClassMk_eq hxy heq) ?_
    rw [← heq, Set.inter_self]
    exact (hf.isKCube (genClassMk x)).nonempty
  · rw [powerGraph_adj_iff_genClassMk hxy, or_iff_right heq]
    exact hf.adj_iff heq

/-- `reducedPowerGraph G` admits a `k`-box representation if and only if `Group.powerGraph G`
admits a `k`-box representation. -/
@[grind =]
theorem Papers.arxiv_2501_16233.hasBoxRep_reducedPowerGraph_iff
    {G : Type*} [Group G] {k : ℕ} :
    HasBoxRep (reducedPowerGraph G) k ↔ HasBoxRep (Group.powerGraph G) k := by
  refine ⟨?_, fun h ↦ h.of_embedding (reducedPowerGraphEmbedding G)⟩
  rw [hasBoxRep_iff]
  rintro ⟨f, hf⟩
  exact hf.powerGraph_of_reducedPowerGraph.hasBoxRep

/-- `reducedPowerGraph G` admits a `k`-cube representation if and only if `Group.powerGraph G`
admits a `k`-cube representation. -/
@[grind =]
theorem Papers.arxiv_2501_16233.hasCubeRep_reducedPowerGraph_iff
    {G : Type*} [Group G] {k : ℕ} :
    HasCubeRep (reducedPowerGraph G) k ↔ HasCubeRep (Group.powerGraph G) k := by
  refine ⟨?_, fun h ↦ h.of_embedding (reducedPowerGraphEmbedding G)⟩
  rw [hasCubeRep_iff]
  rintro ⟨f, hf⟩
  exact hf.powerGraph_of_reducedPowerGraph.hasCubeRep

/-- For every group `G`, the reduced power graph `reducedPowerGraph G` and the power graph
`Group.powerGraph G` have the same boxicity. -/
theorem Papers.arxiv_2501_16233.boxicity_reducedPowerGraph (G : Type*) [Group G] :
    boxicity (reducedPowerGraph G) = boxicity (Group.powerGraph G) := by
  simp only [boxicity_def, hasBoxRep_reducedPowerGraph_iff]

/-- For every group `G`, the reduced power graph `reducedPowerGraph G` and the power graph
`Group.powerGraph G` have the same cubicity. -/
theorem Papers.arxiv_2501_16233.cubicity_reducedPowerGraph (G : Type*) [Group G] :
    cubicity (reducedPowerGraph G) = cubicity (Group.powerGraph G) := by
  simp only [cubicity_def, hasCubeRep_reducedPowerGraph_iff]

/-! ### Graph Isomorphisms Between $R(G)$, $D(n)$, $\mathrm{TCC}(m)$, and $\mathrm{TC}(H_d)$ -/

/-- For any finite cyclic group `G`, mapping each generator equivalence class to its shared element
order yields a graph isomorphism between `reducedPowerGraph G` and `divisorGraph (Nat.card G)`. -/
noncomputable def Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraph
    (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    reducedPowerGraph G ≃g divisorGraph (Nat.card G) where
  toEquiv := genClassOrderEquivDivisors G
  map_rel_iff' {c₁ c₂} := by
    simp only [divisorGraph_adj, ne_eq, Subtype.ext_iff, genClassOrderEquivDivisors_apply_coe,
      reducedPowerGraph_adj_iff_order_ne_and_dvd_of_isCyclic]

/-- Definitional expansion of `reducedPowerGraphIsoDivisorGraph`. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraph_def
    (G : Type*) [Group G] [Finite G] [IsCyclic G] (c : GenClass G) :
    reducedPowerGraphIsoDivisorGraph G c = genClassOrderEquivDivisors G c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraph_apply_coe
    (G : Type*) [Group G] [Finite G] [IsCyclic G] (c : GenClass G) :
    ((reducedPowerGraphIsoDivisorGraph G c :
      {d : ℕ // d ∈ (Nat.card G).divisors}) : ℕ) = genClassOrder c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraph_symm_apply
    (G : Type*) [Group G] [Finite G] [IsCyclic G]
    (d : {d : ℕ // d ∈ (Nat.card G).divisors}) :
    (reducedPowerGraphIsoDivisorGraph G).symm d =
      (genClassOrderEquivDivisors G).symm d :=
  rfl

/-- For any finite cyclic group `G` of order `Nat.card G = n`, mapping each generator equivalence
class to its element order yields a graph isomorphism `reducedPowerGraph G ≃g divisorGraph n`. -/
noncomputable def Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraphOfCardEq
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    reducedPowerGraph G ≃g divisorGraph n where
  toEquiv := genClassOrderEquivDivisorsOfCardEq hn
  map_rel_iff' {c₁ c₂} := by
    simp only [divisorGraph_adj, ne_eq, Subtype.ext_iff,
      genClassOrderEquivDivisorsOfCardEq_apply_coe,
      reducedPowerGraph_adj_iff_order_ne_and_dvd_of_isCyclic]

/-- Definitional expansion of `reducedPowerGraphIsoDivisorGraphOfCardEq`. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraphOfCardEq_def
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (c : GenClass G) :
    reducedPowerGraphIsoDivisorGraphOfCardEq hn c =
      genClassOrderEquivDivisorsOfCardEq hn c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraphOfCardEq_apply_coe
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (c : GenClass G) :
    ((reducedPowerGraphIsoDivisorGraphOfCardEq hn c :
      {d : ℕ // d ∈ n.divisors}) : ℕ) = genClassOrder c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoDivisorGraphOfCardEq_symm_apply
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n)
    (d : {d : ℕ // d ∈ n.divisors}) :
    (reducedPowerGraphIsoDivisorGraphOfCardEq hn).symm d =
      (genClassOrderEquivDivisorsOfCardEq hn).symm d :=
  rfl

/-- Canonical specialization of `reducedPowerGraphIsoDivisorGraphOfCardEq` to the standard cyclic
group `Multiplicative (ZMod n)` for `n ≠ 0`. -/
noncomputable def Papers.arxiv_2501_16233.reducedPowerGraphZModIsoDivisorGraph
    (n : ℕ) [NeZero n] :
    reducedPowerGraph (Multiplicative (ZMod n)) ≃g divisorGraph n :=
  reducedPowerGraphIsoDivisorGraphOfCardEq (natCard_multiplicative_zmod n)

/-- Definitional expansion of `reducedPowerGraphZModIsoDivisorGraph`. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraphZModIsoDivisorGraph_def
    (n : ℕ) [NeZero n] :
    reducedPowerGraphZModIsoDivisorGraph n =
      reducedPowerGraphIsoDivisorGraphOfCardEq (natCard_multiplicative_zmod n) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphZModIsoDivisorGraph_apply_coe
    (n : ℕ) [NeZero n] (c : GenClass (Multiplicative (ZMod n))) :
    ((reducedPowerGraphZModIsoDivisorGraph n c :
      {d : ℕ // d ∈ n.divisors}) : ℕ) = genClassOrder c :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphZModIsoDivisorGraph_symm_apply
    (n : ℕ) [NeZero n] (d : {d : ℕ // d ∈ n.divisors}) :
    (reducedPowerGraphZModIsoDivisorGraph n).symm d =
      (genClassOrderEquivDivisorsOfCardEq (natCard_multiplicative_zmod n)).symm d :=
  rfl

/-- Composite graph isomorphism identifying `reducedPowerGraph G` with `tccGraph m` for any finite
cyclic group `G` of order `Nat.card G = ∏ i, p i ^ m i` with pairwise distinct primes `p`. -/
noncomputable def Papers.arxiv_2501_16233.reducedPowerGraphIsoTcc
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    reducedPowerGraph G ≃g tccGraph m :=
  (reducedPowerGraphIsoDivisorGraphOfCardEq hcard).trans
    (divisorGraphProdPrimePowIsoTcc hp hinj)

/-- Definitional expansion of `reducedPowerGraphIsoTcc`. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoTcc_def
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    reducedPowerGraphIsoTcc hp hinj hcard =
      (reducedPowerGraphIsoDivisorGraphOfCardEq hcard).trans
        (divisorGraphProdPrimePowIsoTcc hp hinj) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoTcc_apply
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) (c : GenClass G) (i : Fin d) :
    (reducedPowerGraphIsoTcc hp hinj hcard c i : ℕ) =
      (genClassOrder c).factorization (p i) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoTcc_symm_apply
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) (x : ∀ i : Fin d, Fin (m i + 1)) :
    (reducedPowerGraphIsoTcc hp hinj hcard).symm x =
      (genClassOrderEquivDivisorsOfCardEq hcard).symm
        ((divisorGraphProdPrimePowIsoTcc hp hinj).symm x) :=
  rfl

/-- Element-order evaluation on `(reducedPowerGraphIsoTcc hp hinj hcard).symm x`. -/
theorem Papers.arxiv_2501_16233.genClassOrder_reducedPowerGraphIsoTcc_symm
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) (x : ∀ i : Fin d, Fin (m i + 1)) :
    genClassOrder ((reducedPowerGraphIsoTcc hp hinj hcard).symm x) =
      ∏ i, p i ^ (x i : ℕ) := by
  simp only [reducedPowerGraphIsoTcc_symm_apply,
    genClassOrder_symm_genClassOrderEquivDivisorsOfCardEq,
    divisorGraphProdPrimePowIsoTcc_symm_apply]

/-- Squarefree specialization: for any finite cyclic group `G` of squarefree order
`Nat.card G = ∏ i, p i` with pairwise distinct primes `p`, `reducedPowerGraph G` is isomorphic to
`tcHypercube d`. -/
noncomputable def Papers.arxiv_2501_16233.reducedPowerGraphIsoTcHypercube
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    reducedPowerGraph G ≃g tcHypercube d :=
  (reducedPowerGraphIsoDivisorGraphOfCardEq hcard).trans
    (divisorGraphProdPrimesIsoTcHypercube hp hinj)

/-- Definitional expansion of `reducedPowerGraphIsoTcHypercube`. -/
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoTcHypercube_def
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    reducedPowerGraphIsoTcHypercube hp hinj hcard =
      (reducedPowerGraphIsoDivisorGraphOfCardEq hcard).trans
        (divisorGraphProdPrimesIsoTcHypercube hp hinj) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoTcHypercube_apply
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) (c : GenClass G) (i : Fin d) :
    (reducedPowerGraphIsoTcHypercube hp hinj hcard c i : ℕ) =
      (genClassOrder c).factorization (p i) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.reducedPowerGraphIsoTcHypercube_symm_apply
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) (x : Fin d → Fin 2) :
    (reducedPowerGraphIsoTcHypercube hp hinj hcard).symm x =
      (genClassOrderEquivDivisorsOfCardEq hcard).symm
        ((divisorGraphProdPrimesIsoTcHypercube hp hinj).symm x) :=
  rfl

/-- Element-order evaluation on `(reducedPowerGraphIsoTcHypercube hp hinj hcard).symm x`. -/
theorem Papers.arxiv_2501_16233.genClassOrder_reducedPowerGraphIsoTcHypercube_symm
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) (x : Fin d → Fin 2) :
    genClassOrder ((reducedPowerGraphIsoTcHypercube hp hinj hcard).symm x) =
      ∏ i, p i ^ (x i : ℕ) := by
  simp only [reducedPowerGraphIsoTcHypercube_symm_apply,
    genClassOrder_symm_genClassOrderEquivDivisorsOfCardEq,
    divisorGraphProdPrimesIsoTcHypercube_symm_apply]

/-! ### Boxicity and Cubicity Invariance Across $\mathrm{Pow}(G)$, $D(n)$, and $\mathrm{TCC}(m)$ -/

/-- Isomorphic groups have power graphs of equal boxicity. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_congr
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    boxicity (Group.powerGraph G) = boxicity (Group.powerGraph H) :=
  boxicity_congr e.powerGraphIso

/-- Isomorphic groups have power graphs of equal cubicity. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_congr
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    cubicity (Group.powerGraph G) = cubicity (Group.powerGraph H) :=
  cubicity_congr e.powerGraphIso

/-- For any finite group `G`, `boxicity (Group.powerGraph G) = 0` if and only if `G` is cyclic and
either trivial or of prime-power order. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_eq_zero_iff
    {G : Type*} [Group G] [Finite G] :
    boxicity (Group.powerGraph G) = 0 ↔
      IsCyclic G ∧ (Subsingleton G ∨ IsPrimePow (Nat.card G)) :=
  boxicity_eq_zero_iff.trans Group.powerGraph_eq_top_iff

/-- For any finite group `G`, `cubicity (Group.powerGraph G) = 0` if and only if `G` is cyclic and
either trivial or of prime-power order. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_eq_zero_iff
    {G : Type*} [Group G] [Finite G] :
    cubicity (Group.powerGraph G) = 0 ↔
      IsCyclic G ∧ (Subsingleton G ∨ IsPrimePow (Nat.card G)) :=
  cubicity_eq_zero_iff.trans Group.powerGraph_eq_top_iff

/-- For any finite cyclic group `G`, the boxicity of `Group.powerGraph G` equals the boxicity of
`divisorGraph (Nat.card G)`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_divisorGraph
    (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    boxicity (Group.powerGraph G) = boxicity (divisorGraph (Nat.card G)) := by
  rw [← boxicity_reducedPowerGraph G]
  exact boxicity_congr (reducedPowerGraphIsoDivisorGraph G)

/-- For any finite cyclic group `G`, the cubicity of `Group.powerGraph G` equals the cubicity of
`divisorGraph (Nat.card G)`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_divisorGraph
    (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    cubicity (Group.powerGraph G) = cubicity (divisorGraph (Nat.card G)) := by
  rw [← cubicity_reducedPowerGraph G]
  exact cubicity_congr (reducedPowerGraphIsoDivisorGraph G)

/-- For any finite cyclic group `G` of order `Nat.card G = n`, the boxicity of
`Group.powerGraph G` equals the boxicity of `divisorGraph n`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_divisorGraph_of_card_eq
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    boxicity (Group.powerGraph G) = boxicity (divisorGraph n) := by
  rw [← boxicity_reducedPowerGraph G]
  exact boxicity_congr (reducedPowerGraphIsoDivisorGraphOfCardEq hn)

/-- For any finite cyclic group `G` of order `Nat.card G = n`, the cubicity of
`Group.powerGraph G` equals the cubicity of `divisorGraph n`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_divisorGraph_of_card_eq
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ} (hn : Nat.card G = n) :
    cubicity (Group.powerGraph G) = cubicity (divisorGraph n) := by
  rw [← cubicity_reducedPowerGraph G]
  exact cubicity_congr (reducedPowerGraphIsoDivisorGraphOfCardEq hn)

/-- For every nonzero `n : ℕ`, the boxicity of `Group.powerGraph (Multiplicative (ZMod n))` equals
the boxicity of `divisorGraph n`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_zmod_eq_boxicity_divisorGraph
    (n : ℕ) [NeZero n] :
    boxicity (Group.powerGraph (Multiplicative (ZMod n))) = boxicity (divisorGraph n) :=
  boxicity_powerGraph_eq_boxicity_divisorGraph_of_card_eq (natCard_multiplicative_zmod n)

/-- For every nonzero `n : ℕ`, the cubicity of `Group.powerGraph (Multiplicative (ZMod n))` equals
the cubicity of `divisorGraph n`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_eq_cubicity_divisorGraph
    (n : ℕ) [NeZero n] :
    cubicity (Group.powerGraph (Multiplicative (ZMod n))) = cubicity (divisorGraph n) :=
  cubicity_powerGraph_eq_cubicity_divisorGraph_of_card_eq (natCard_multiplicative_zmod n)

/-- For pairwise distinct primes `p : Fin d → ℕ`, the boxicity of `divisorGraph (∏ i, p i ^ m i)`
equals the boxicity of `tccGraph m`. -/
theorem Papers.arxiv_2501_16233.boxicity_divisorGraph_prod_prime_pow_eq
    {d : ℕ} {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    boxicity (divisorGraph (∏ i, p i ^ m i)) = boxicity (tccGraph m) :=
  boxicity_congr (divisorGraphProdPrimePowIsoTcc hp hinj)

/-- For pairwise distinct primes `p : Fin d → ℕ`, the cubicity of `divisorGraph (∏ i, p i ^ m i)`
equals the cubicity of `tccGraph m`. -/
theorem Papers.arxiv_2501_16233.cubicity_divisorGraph_prod_prime_pow_eq
    {d : ℕ} {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    cubicity (divisorGraph (∏ i, p i ^ m i)) = cubicity (tccGraph m) :=
  cubicity_congr (divisorGraphProdPrimePowIsoTcc hp hinj)

/-- For pairwise distinct primes `p : Fin d → ℕ`, the boxicity of the squarefree divisor graph
`divisorGraph (∏ i, p i)` equals the boxicity of `tcHypercube d`. -/
theorem Papers.arxiv_2501_16233.boxicity_divisorGraph_prod_primes_eq
    {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    boxicity (divisorGraph (∏ i, p i)) = boxicity (tcHypercube d) :=
  boxicity_congr (divisorGraphProdPrimesIsoTcHypercube hp hinj)

/-- For pairwise distinct primes `p : Fin d → ℕ`, the cubicity of the squarefree divisor graph
`divisorGraph (∏ i, p i)` equals the cubicity of `tcHypercube d`. -/
theorem Papers.arxiv_2501_16233.cubicity_divisorGraph_prod_primes_eq
    {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    cubicity (divisorGraph (∏ i, p i)) = cubicity (tcHypercube d) :=
  cubicity_congr (divisorGraphProdPrimesIsoTcHypercube hp hinj)

/-- For any finite cyclic group `G` of order `Nat.card G = ∏ i, p i ^ m i` with pairwise distinct
primes `p`, the boxicity of `Group.powerGraph G` equals the boxicity of `tccGraph m`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_tccGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    boxicity (Group.powerGraph G) = boxicity (tccGraph m) := by
  rw [← boxicity_reducedPowerGraph G]
  exact boxicity_congr (reducedPowerGraphIsoTcc hp hinj hcard)

/-- For any finite cyclic group `G` of order `Nat.card G = ∏ i, p i ^ m i` with pairwise distinct
primes `p`, the cubicity of `Group.powerGraph G` equals the cubicity of `tccGraph m`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_tccGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    cubicity (Group.powerGraph G) = cubicity (tccGraph m) := by
  rw [← cubicity_reducedPowerGraph G]
  exact cubicity_congr (reducedPowerGraphIsoTcc hp hinj hcard)

/-- For any finite cyclic group `G` of squarefree order `Nat.card G = ∏ i, p i` with pairwise
distinct primes `p`, the boxicity of `Group.powerGraph G` equals the boxicity of
`tcHypercube d`. -/
theorem Papers.arxiv_2501_16233.boxicity_powerGraph_eq_boxicity_tcHypercube
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    boxicity (Group.powerGraph G) = boxicity (tcHypercube d) := by
  rw [← boxicity_reducedPowerGraph G]
  exact boxicity_congr (reducedPowerGraphIsoTcHypercube hp hinj hcard)

/-- For any finite cyclic group `G` of squarefree order `Nat.card G = ∏ i, p i` with pairwise
distinct primes `p`, the cubicity of `Group.powerGraph G` equals the cubicity of
`tcHypercube d`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_eq_cubicity_tcHypercube
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    cubicity (Group.powerGraph G) = cubicity (tcHypercube d) := by
  rw [← cubicity_reducedPowerGraph G]
  exact cubicity_congr (reducedPowerGraphIsoTcHypercube hp hinj hcard)

/-! ### Lower Bounds for Divisor Graphs $D(n)$ and Power Graphs of Finite Cyclic Groups -/

/-- Crown-graph lower bound `(d + 1) / 2 ≤ boxicity (divisorGraph (∏ i, p i))` for squarefree
products of `d ≥ 2` pairwise distinct primes. -/
theorem Papers.arxiv_2501_16233.ceil_div_two_le_boxicity_divisorGraph_prod_primes
    {d : ℕ} (hd : 2 ≤ d) {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) :
    (d + 1) / 2 ≤ boxicity (divisorGraph (∏ i, p i)) ∧
      boxicity (divisorGraph (∏ i, p i)) ≤ cubicity (divisorGraph (∏ i, p i)) := by
  refine ⟨?_, boxicity_le_cubicity (divisorGraph (∏ i, p i))⟩
  rw [boxicity_divisorGraph_prod_primes_eq hp hinj]
  exact ceil_div_two_le_boxicity_tcHypercube hd

/-- Strengthened lower bound `d - 1 ≤ boxicity (divisorGraph (∏ i, p i))` for squarefree products
of `d` pairwise distinct primes. -/
theorem Papers.arxiv_2501_16233.sub_one_le_boxicity_divisorGraph_prod_primes
    {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    d - 1 ≤ boxicity (divisorGraph (∏ i, p i)) ∧
      boxicity (divisorGraph (∏ i, p i)) ≤ cubicity (divisorGraph (∏ i, p i)) := by
  refine ⟨?_, boxicity_le_cubicity (divisorGraph (∏ i, p i))⟩
  rw [boxicity_divisorGraph_prod_primes_eq hp hinj]
  exact sub_one_le_boxicity_tcHypercube d

/-- Crown-graph lower bound `(d + 1) / 2 ≤ boxicity (Group.powerGraph G)` for any finite cyclic
group `G` whose order is a product of `d ≥ 2` pairwise distinct primes. -/
theorem Papers.arxiv_2501_16233.ceil_div_two_le_boxicity_powerGraph_prod_primes
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 2 ≤ d) {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    (d + 1) / 2 ≤ boxicity (Group.powerGraph G) ∧
      boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) := by
  refine ⟨?_, boxicity_le_cubicity (Group.powerGraph G)⟩
  rw [boxicity_powerGraph_eq_boxicity_tcHypercube hp hinj hcard]
  exact ceil_div_two_le_boxicity_tcHypercube hd

/-- Strengthened lower bound `d - 1 ≤ boxicity (Group.powerGraph G)` for any finite cyclic group
`G` whose order is a product of `d` pairwise distinct primes. -/
theorem Papers.arxiv_2501_16233.sub_one_le_boxicity_powerGraph_prod_primes
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Nat.card G = ∏ i, p i) :
    d - 1 ≤ boxicity (Group.powerGraph G) ∧
      boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) := by
  refine ⟨?_, boxicity_le_cubicity (Group.powerGraph G)⟩
  rw [boxicity_powerGraph_eq_boxicity_tcHypercube hp hinj hcard]
  exact sub_one_le_boxicity_tcHypercube d

/-- Two-prime lower bound on `divisorGraph`: for distinct primes `p : Fin 2 → ℕ` and monotone
exponents `m : Fin 2 → ℕ`, `m 0 ≤ boxicity (divisorGraph (∏ i, p i ^ m i))` and
`boxicity (divisorGraph (∏ i, p i ^ m i)) ≤ cubicity (divisorGraph (∏ i, p i ^ m i))`. -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_two_divisorGraph
    {p m : Fin 2 → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : Monotone m) :
    m 0 ≤ boxicity (divisorGraph (∏ i, p i ^ m i)) ∧
      boxicity (divisorGraph (∏ i, p i ^ m i)) ≤
        cubicity (divisorGraph (∏ i, p i ^ m i)) := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact theorem_two_lower_bound_two hm

/-- Alternating-sum lower bound on `divisorGraph (∏ i, p i ^ m i)` for odd `d ≥ 3`, pairwise
distinct primes `p : Fin d → ℕ`, and monotone exponents `m : Fin d → ℕ`:
$$(m_1 + m_3 + \dots + m_{d-2}) + m_{d-1} \le \mathrm{box}(D(n)) \le \mathrm{cub}(D(n)).$$ -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_odd_divisorGraph
    {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m) :
    (∑ k : Fin ((d - 1) / 2), m ⟨2 * k.1, by omega⟩) + m ⟨d - 2, by omega⟩ ≤
      boxicity (divisorGraph (∏ i, p i ^ m i)) ∧
      boxicity (divisorGraph (∏ i, p i ^ m i)) ≤
        cubicity (divisorGraph (∏ i, p i ^ m i)) := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact theorem_two_lower_bound_odd hd hodd hm

/-- Alternating-sum lower bound on `divisorGraph (∏ i, p i ^ m i)` for even `d ≥ 3`, pairwise
distinct primes `p : Fin d → ℕ`, and monotone exponents `m : Fin d → ℕ`:
$$(m_2 + m_4 + \dots + m_{d-2}) + m_{d-1} \le \mathrm{box}(D(n)) \le \mathrm{cub}(D(n)).$$ -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_even_divisorGraph
    {d : ℕ} (hd : 3 ≤ d) (heven : Even d) {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m) :
    (∑ k : Fin ((d - 2) / 2), m ⟨2 * k.1 + 1, by omega⟩) + m ⟨d - 2, by omega⟩ ≤
      boxicity (divisorGraph (∏ i, p i ^ m i)) ∧
      boxicity (divisorGraph (∏ i, p i ^ m i)) ≤
        cubicity (divisorGraph (∏ i, p i ^ m i)) := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact theorem_two_lower_bound_even hd heven hm

/-- Strengthened full-prefix sum lower bound on `divisorGraph (∏ i, p i ^ m i)` for `2 ≤ d`,
pairwise distinct primes `p : Fin d → ℕ`, and monotone exponents `m : Fin d → ℕ`:
$$\sum_{i=1}^{d-1} m_i \le \mathrm{box}(D(n)) \le \mathrm{cub}(D(n)).$$ -/
theorem Papers.arxiv_2501_16233.sum_init_le_boxicity_divisorGraph
    {d : ℕ} (hd : 2 ≤ d) {p m : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m) :
    (∑ i : Fin (d - 1), m ⟨i.1, by omega⟩) ≤
      boxicity (divisorGraph (∏ i, p i ^ m i)) ∧
      boxicity (divisorGraph (∏ i, p i ^ m i)) ≤
        cubicity (divisorGraph (∏ i, p i ^ m i)) := by
  rw [boxicity_divisorGraph_prod_prime_pow_eq hp hinj,
    cubicity_divisorGraph_prod_prime_pow_eq hp hinj]
  exact sum_init_le_boxicity_tccGraph hd hm

/-- Two-prime lower bound on `Group.powerGraph G`: for any finite cyclic group `G` of order
`Nat.card G = ∏ i : Fin 2, p i ^ m i` with distinct primes `p` and monotone `m`,
`m 0 ≤ boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G)`. -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_two_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p m : Fin 2 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hm : Monotone m)
    (hcard : Nat.card G = ∏ i, p i ^ m i) :
    m 0 ≤ boxicity (Group.powerGraph G) ∧
      boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact theorem_two_lower_bound_two hm

/-- Alternating-sum lower bound on `Group.powerGraph G` for any finite cyclic group `G` of order
`Nat.card G = ∏ i : Fin d, p i ^ m i` with odd `d ≥ 3`, pairwise distinct primes `p`, and monotone
exponents `m`:
$$(m_1 + m_3 + \dots + m_{d-2}) + m_{d-1} \le \mathrm{box}(\mathrm{Pow}(G))
  \le \mathrm{cub}(\mathrm{Pow}(G)).$$ -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_odd_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : Monotone m) (hcard : Nat.card G = ∏ i, p i ^ m i) :
    (∑ k : Fin ((d - 1) / 2), m ⟨2 * k.1, by omega⟩) + m ⟨d - 2, by omega⟩ ≤
      boxicity (Group.powerGraph G) ∧
      boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact theorem_two_lower_bound_odd hd hodd hm

/-- Alternating-sum lower bound on `Group.powerGraph G` for any finite cyclic group `G` of order
`Nat.card G = ∏ i : Fin d, p i ^ m i` with even `d ≥ 3`, pairwise distinct primes `p`, and monotone
exponents `m`:
$$(m_2 + m_4 + \dots + m_{d-2}) + m_{d-1} \le \mathrm{box}(\mathrm{Pow}(G))
  \le \mathrm{cub}(\mathrm{Pow}(G)).$$ -/
theorem Papers.arxiv_2501_16233.theorem_two_lower_bound_even_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 3 ≤ d) (heven : Even d)
    {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : Monotone m) (hcard : Nat.card G = ∏ i, p i ^ m i) :
    (∑ k : Fin ((d - 2) / 2), m ⟨2 * k.1 + 1, by omega⟩) + m ⟨d - 2, by omega⟩ ≤
      boxicity (Group.powerGraph G) ∧
      boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact theorem_two_lower_bound_even hd heven hm

/-- Strengthened full-prefix sum lower bound on `Group.powerGraph G` for any finite cyclic group
`G` of order `Nat.card G = ∏ i : Fin d, p i ^ m i` with `2 ≤ d`, pairwise distinct primes `p`, and
monotone exponents `m`:
$$\sum_{i=1}^{d-1} m_i \le \mathrm{box}(\mathrm{Pow}(G)) \le \mathrm{cub}(\mathrm{Pow}(G)).$$ -/
theorem Papers.arxiv_2501_16233.sum_init_le_boxicity_powerGraph
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : 2 ≤ d)
    {p m : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hm : Monotone m) (hcard : Nat.card G = ∏ i, p i ^ m i) :
    (∑ i : Fin (d - 1), m ⟨i.1, by omega⟩) ≤ boxicity (Group.powerGraph G) ∧
      boxicity (Group.powerGraph G) ≤ cubicity (Group.powerGraph G) := by
  rw [boxicity_powerGraph_eq_boxicity_tccGraph hp hinj hcard,
    cubicity_powerGraph_eq_cubicity_tccGraph hp hinj hcard]
  exact sum_init_le_boxicity_tccGraph hd hm

/-! ### Non-Vacuity Benchmark Witnesses -/

/-- Prime-power contrast witness: the cyclic group `Multiplicative (ZMod 4)` of prime-power order
`4 = 2 ^ 2` has a complete power graph of cubicity (and boxicity) `0`. -/
theorem Papers.arxiv_2501_16233.cubicity_powerGraph_zmod_four :
    boxicity (Group.powerGraph (Multiplicative (ZMod 4))) = 0 ∧
      cubicity (Group.powerGraph (Multiplicative (ZMod 4))) = 0 := by
  have hpp : IsPrimePow (Nat.card (Multiplicative (ZMod 4))) := by
    rw [natCard_multiplicative_zmod 4]
    exact ⟨2, 2, Nat.prime_two.prime, by decide, by decide⟩
  exact ⟨boxicity_powerGraph_eq_zero_iff.mpr ⟨inferInstance, Or.inr hpp⟩,
    cubicity_powerGraph_eq_zero_iff.mpr ⟨inferInstance, Or.inr hpp⟩⟩

/-- Squarefree `d = 2` witness on `divisorGraph 6` (`6 = 2 * 3`):
`1 ≤ boxicity (divisorGraph 6) ≤ cubicity (divisorGraph 6)`. -/
theorem Papers.arxiv_2501_16233.one_le_boxicity_divisorGraph_six :
    1 ≤ boxicity (divisorGraph 6) ∧ boxicity (divisorGraph 6) ≤ cubicity (divisorGraph 6) := by
  have hp : ∀ i : Fin 2, ((![2, 3] : Fin 2 → ℕ) i).Prime := fun i ↦ by fin_cases i <;> norm_num
  have hinj : Function.Injective (![2, 3] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hprod : (∏ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) = 6 := by decide
  rw [← hprod]
  exact ceil_div_two_le_boxicity_divisorGraph_prod_primes (by decide : 2 ≤ 2) hp hinj

/-- Squarefree `d = 2` witness on `Group.powerGraph (Multiplicative (ZMod 6))`:
`1 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 6)))` and `boxicity ≤ cubicity`. -/
theorem Papers.arxiv_2501_16233.one_le_boxicity_powerGraph_zmod_six :
    1 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 6))) ∧
      boxicity (Group.powerGraph (Multiplicative (ZMod 6))) ≤
        cubicity (Group.powerGraph (Multiplicative (ZMod 6))) := by
  rw [boxicity_powerGraph_zmod_eq_boxicity_divisorGraph 6,
    cubicity_powerGraph_zmod_eq_cubicity_divisorGraph 6]
  exact one_le_boxicity_divisorGraph_six

private lemma prime_five_three_two : ∀ i : Fin 3, ((![5, 3, 2] : Fin 3 → ℕ) i).Prime := by
  intro i; fin_cases i <;> norm_num

private lemma injective_five_three_two : Function.Injective (![5, 3, 2] : Fin 3 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma monotone_one_two_three : Monotone (![1, 2, 3] : Fin 3 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma prod_five_three_two_eq_360 :
    (∏ i : Fin 3, (![5, 3, 2] : Fin 3 → ℕ) i ^ (![1, 2, 3] : Fin 3 → ℕ) i) = 360 := by
  rw [Fin.prod_univ_three]
  norm_num

/-- Odd-`d` (`d = 3`) prime-power witness on `divisorGraph 360` (`360 = 5 ^ 1 * 3 ^ 2 * 2 ^ 3`,
`m = ![1, 2, 3]`): `1 + 2 = 3 ≤ boxicity (divisorGraph 360) ≤ cubicity (divisorGraph 360)`. -/
theorem Papers.arxiv_2501_16233.three_le_boxicity_divisorGraph_360 :
    3 ≤ boxicity (divisorGraph 360) ∧
      boxicity (divisorGraph 360) ≤ cubicity (divisorGraph 360) := by
  rw [← prod_five_three_two_eq_360]
  have h := theorem_two_lower_bound_odd_divisorGraph (by decide : 3 ≤ 3) ⟨1, rfl⟩
    prime_five_three_two injective_five_three_two monotone_one_two_three
  have hval : (∑ k : Fin ((3 - 1) / 2), (![1, 2, 3] : Fin 3 → ℕ) ⟨2 * k.1, by omega⟩) +
      (![1, 2, 3] : Fin 3 → ℕ) ⟨3 - 2, by omega⟩ = 3 := by decide
  rwa [hval] at h

/-- Odd-`d` (`d = 3`) prime-power witness on `Group.powerGraph (Multiplicative (ZMod 360))`
(`360 = 5 ^ 1 * 3 ^ 2 * 2 ^ 3`, `m = ![1, 2, 3]`):
`3 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 360)))` and `boxicity ≤ cubicity`. -/
theorem Papers.arxiv_2501_16233.three_le_boxicity_powerGraph_zmod_360 :
    3 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 360))) ∧
      boxicity (Group.powerGraph (Multiplicative (ZMod 360))) ≤
        cubicity (Group.powerGraph (Multiplicative (ZMod 360))) := by
  have hcard : Nat.card (Multiplicative (ZMod 360)) =
      ∏ i : Fin 3, (![5, 3, 2] : Fin 3 → ℕ) i ^ (![1, 2, 3] : Fin 3 → ℕ) i := by
    rw [natCard_multiplicative_zmod 360, prod_five_three_two_eq_360]
  have h := theorem_two_lower_bound_odd_powerGraph (by decide : 3 ≤ 3) ⟨1, rfl⟩
    prime_five_three_two injective_five_three_two monotone_one_two_three hcard
  have hval : (∑ k : Fin ((3 - 1) / 2), (![1, 2, 3] : Fin 3 → ℕ) ⟨2 * k.1, by omega⟩) +
      (![1, 2, 3] : Fin 3 → ℕ) ⟨3 - 2, by omega⟩ = 3 := by decide
  rwa [hval] at h

private lemma prime_five_seven_two_three :
    ∀ i : Fin 4, ((![5, 7, 2, 3] : Fin 4 → ℕ) i).Prime := by
  intro i; fin_cases i <;> norm_num

private lemma injective_five_seven_two_three :
    Function.Injective (![5, 7, 2, 3] : Fin 4 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma monotone_one_one_two_two : Monotone (![1, 1, 2, 2] : Fin 4 → ℕ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma card_zmod_1260_eq_prod :
    Nat.card (Multiplicative (ZMod 1260)) =
      ∏ i : Fin 4, (![5, 7, 2, 3] : Fin 4 → ℕ) i ^ (![1, 1, 2, 2] : Fin 4 → ℕ) i := by
  rw [natCard_multiplicative_zmod 1260, Fin.prod_univ_four]
  norm_num

/-- Even-`d` (`d = 4`) alternating-sum witness on `Group.powerGraph (Multiplicative (ZMod 1260))`
(`1260 = 5 ^ 1 * 7 ^ 1 * 2 ^ 2 * 3 ^ 2`, `m = ![1, 1, 2, 2]`):
`m_2 + m_3 = 1 + 2 = 3 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 1260)))`. -/
theorem Papers.arxiv_2501_16233.three_le_boxicity_powerGraph_zmod_1260_even :
    3 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 1260))) ∧
      boxicity (Group.powerGraph (Multiplicative (ZMod 1260))) ≤
        cubicity (Group.powerGraph (Multiplicative (ZMod 1260))) := by
  have h := theorem_two_lower_bound_even_powerGraph (by decide : 3 ≤ 4) ⟨2, rfl⟩
    prime_five_seven_two_three injective_five_seven_two_three monotone_one_one_two_two
    card_zmod_1260_eq_prod
  have hval : (∑ k : Fin ((4 - 2) / 2), (![1, 1, 2, 2] : Fin 4 → ℕ) ⟨2 * k.1 + 1, by omega⟩) +
      (![1, 1, 2, 2] : Fin 4 → ℕ) ⟨4 - 2, by omega⟩ = 3 := by decide
  rwa [hval] at h

/-- Strengthened full-prefix sum witness on `Group.powerGraph (Multiplicative (ZMod 1260))`
(`1260 = 5 ^ 1 * 7 ^ 1 * 2 ^ 2 * 3 ^ 2`, `m = ![1, 1, 2, 2]`):
`m_1 + m_2 + m_3 = 1 + 1 + 2 = 4 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 1260)))`. -/
theorem Papers.arxiv_2501_16233.four_le_boxicity_powerGraph_zmod_1260 :
    4 ≤ boxicity (Group.powerGraph (Multiplicative (ZMod 1260))) ∧
      boxicity (Group.powerGraph (Multiplicative (ZMod 1260))) ≤
        cubicity (Group.powerGraph (Multiplicative (ZMod 1260))) := by
  have h := sum_init_le_boxicity_powerGraph (by decide : 2 ≤ 4)
    prime_five_seven_two_three injective_five_seven_two_three monotone_one_one_two_two
    card_zmod_1260_eq_prod
  have hval : (∑ i : Fin (4 - 1), (![1, 1, 2, 2] : Fin 4 → ℕ) ⟨i.1, by omega⟩) = 4 := by decide
  rwa [hval] at h

end
