module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05821.GroupTheoryDefs
public import Papers.arxiv_2502_05821.HigmanReduction
public import Papers.arxiv_2502_05821.QuadraticCharTwo
public import Papers.arxiv_2502_05821.RandomAltMaps

/-!
# Main Existence Theorems for Extremal Ab-Maximal and $d$-Maximal $p$-Groups

This module combines Higman's group construction and linear-algebraic reduction
(`HigmanReduction`) with the probabilistic non-degeneracy theorems (`RandomAltMaps` and
`QuadraticCharTwo`) to prove the two main existence theorems of Eberhard and Sabatini's
*"Probabilistic construction of some extremal $p$-groups"* (`arXiv:2502.05821v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1.1 (`\label{thExTop}`, ll. 179–188)**:
  - `exists_extremalAbMaximal_of_large_prime` ($p \ge 13$ and $n \ge 12$),
  - `exists_extremalAbMaximal_of_large_dim` ($p \ge 2$ and $n \ge 160$),
  - `exists_extremalAbMaximal` (unified existence of extremal ab-maximal $p$-groups $G \in
    \mathcal{H}_p(n, n - 3)$ with $[G : G'] = p^n$, $|G'| = p^{n - 3}$, and exponent $p$ when
    $p \ne 2$).
- **Theorem 1.2 (`\label{thExDMax}`, ll. 201–205)**:
  - `exists_dMaximal_of_odd` (odd prime $p$ and $n \ge 2$),
  - `exists_dMaximal_two` ($p = 2$ and $n \ge 2$),
  - `exists_dMaximal` (unified existence of $d$-maximal $p$-groups with $[G : G'] = p^n$ and
    $|G'| = p^{n - 2}$ for every prime $p$ and $n \ge 2$),
  - `exists_extremalDMaximal` (extremal $d$-maximal $p$-groups in $\mathcal{H}_p(n, n - 2)$ for
    every prime $p$ and $n \ge 3$).
- **Joint intended-domain non-vacuity checks**:
  - `nonvacuous_extremalAbMaximal_thirteen_twelve` ($(p, n) = (13, 12)$),
  - `nonvacuous_extremalDMaximal_two_three` ($(p, n) = (2, 3)$),
  - `nonvacuous_extremalDMaximal_three_three` ($(p, n) = (3, 3)$).
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

section Helpers

private lemma eq_sum_single_zmod {p n : ℕ} (v : Fin n → ZMod p) :
    v = ∑ i : Fin n, v i • Pi.single i 1 := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Lift an alternating $\mathbb{F}_2$-bilinear map $B : \mathbb{F}_2^n \times \mathbb{F}_2^n \to
\mathbb{F}_2^m$ to an upper-triangular quadratic parameter `QuadParamTwo n m` whose associated
bilinear form equals $B$. -/
private def quadParamOfAltTwo {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)) :
    QuadParamTwo n m :=
  fun k p ↦ if p.1.1 < p.1.2 then B.1 (Pi.single p.1.1 1) (Pi.single p.1.2 1) k else 0

private lemma quadParamOfAltTwo_toBilin {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)) :
    (quadParamOfAltTwo B).toBilin = B.1 := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; ext k
  have hx := eq_sum_single_zmod x
  have hy := eq_sum_single_zmod y
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hdiag : ∀ i : Fin n, B.1 (Pi.single i 1) (Pi.single i 1) k = 0 := fun i ↦ by
    rw [B.2 (Pi.single i 1)]; simp
  have hsymm : ∀ i j : Fin n,
      B.1 (Pi.single j 1) (Pi.single i 1) k = B.1 (Pi.single i 1) (Pi.single j 1) k := by
    intro i j
    have h0 := B.2 (Pi.single i (1 : ZMod 2) + Pi.single j 1)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at h0
    have h0k := congrFun h0 k
    simp only [Pi.add_apply, Pi.zero_apply, hdiag, zero_add, add_zero] at h0k
    have h2 : B.1 (Pi.single i 1) (Pi.single j 1) k +
        B.1 (Pi.single i 1) (Pi.single j 1) k = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    exact add_right_cancel (h0k.trans h2.symm)
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, y j * (x i * B.1 (Pi.single i 1) (Pi.single j 1) k)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          B.1 (Pi.single i 1) (Pi.single j 1) k * (x i * y j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          B.1 (Pi.single j 1) (Pi.single i 1) k * (x i * y j)) := by
    intro i
    have hpart : (Finset.univ : Finset (Fin n)) =
        {i} ∪ (Finset.univ.filter (fun j : Fin n ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hdisj1 : Disjoint ({i} : Finset (Fin n))
        (Finset.univ.filter (fun j : Fin n ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      rw [Finset.disjoint_singleton_left]; simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin n ↦ i < j))
        (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hdiag,
      mul_zero, mul_zero, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  let strictPairs := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      B.1 (Pi.single i 1) (Pi.single j 1) k * (x i * y j)) =
      ∑ p ∈ strictPairs, B.1 (Pi.single p.1 1) (Pi.single p.2 1) k * (x p.1 * y p.2) := by
    refine Eq.trans (Finset.sum_sigma' Finset.univ
      (fun i : Fin n ↦ Finset.univ.filter (fun j : Fin n ↦ i < j))
      (fun i j ↦ B.1 (Pi.single i 1) (Pi.single j 1) k * (x i * y j))) ?_
    refine Finset.sum_bij (fun s _ ↦ (s.1, s.2))
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩)
      (fun s₁ _ s₂ _ h ↦ Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      B.1 (Pi.single j 1) (Pi.single i 1) k * (x i * y j)) =
      ∑ p ∈ strictPairs, B.1 (Pi.single p.1 1) (Pi.single p.2 1) k * (x p.2 * y p.1) := by
    refine Eq.trans (Finset.sum_sigma' Finset.univ
      (fun i : Fin n ↦ Finset.univ.filter (fun j : Fin n ↦ j < i))
      (fun i j ↦ B.1 (Pi.single j 1) (Pi.single i 1) k * (x i * y j))) ?_
    refine Finset.sum_bij (fun s _ ↦ (s.2, s.1))
      (fun s hs ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩)
      (fun s₁ _ s₂ _ h ↦ Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1))
      (fun p hp ↦ ⟨⟨p.2, p.1⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
      (fun _ _ ↦ by ring)
  have h3 : (quadParamOfAltTwo B).toBilin x y k =
      ∑ p ∈ strictPairs,
        B.1 (Pi.single p.1 1) (Pi.single p.2 1) k * (x p.1 * y p.2 + x p.2 * y p.1) := by
    simp only [QuadParamTwo.toBilin_apply, ← Finset.sum_filter]
    refine Finset.sum_bij (fun q _ ↦ q.1)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ _ q₂ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, le_of_lt (Finset.mem_filter.mp hp).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun q hq ↦ by
        have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp hq).2
        simp [quadParamOfAltTwo, hlt])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Choice of Higman power map $F : \mathbb{F}_p^n \to \mathbb{F}_p^m$ associated to an
alternating bilinear map $B$: zero if $p \ne 2$, and the quadratic form of `quadParamOfAltTwo`
if $p = 2$. -/
private def defaultPowerMapOfAlt {p n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :
    (Fin n → ZMod p) → (Fin m → ZMod p) :=
  match p with
  | 2 => (quadParamOfAltTwo B).toQuad
  | _ => 0

private lemma defaultPowerMapOfAlt_eq_zero_of_ne_two {p n m : ℕ} (hp2 : p ≠ 2)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :
    defaultPowerMapOfAlt B = 0 := by
  rcases p with _ | _ | _ | k <;> simp_all [defaultPowerMapOfAlt]

private lemma isHigmanPowerMap_defaultPowerMapOfAlt {p n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :
    IsHigmanPowerMap p B.1 (defaultPowerMapOfAlt B) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [isHigmanPowerMap_two_iff, ← quadParamOfAltTwo_toBilin B]
    exact (quadParamOfAltTwo B).isQuadraticAssocWith
  · rw [isHigmanPowerMap_iff]
    split_ifs
    exact ⟨0, (defaultPowerMapOfAlt_eq_zero_of_ne_two hp2 B).symm⟩

/-- Coordinate projection $\mathbb{F}_p^n \twoheadrightarrow \mathbb{F}_p^{n - 2}$ onto the first
$n - 2$ coordinates. -/
private def coordProjLinear (p n : ℕ) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p) where
  toFun v k := v ⟨k.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coordProjLinear_surjective (p n : ℕ) :
    Function.Surjective (coordProjLinear p n) := by
  intro w
  refine ⟨fun i ↦ if hi : i.1 < n - 2 then w ⟨i.1, hi⟩ else 0, ?_⟩
  ext k
  have hk : k.1 < n - 2 := k.2
  simp [coordProjLinear, hk]

private lemma submodule_map_eq_quadImageSpan {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (H : Submodule R V) :
    H.map f = quadImageSpan R f H := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact mem_quadImageSpan hx
  · exact Submodule.span_le.mpr fun _ ⟨x, hx, h⟩ ↦ h ▸ ⟨x, hx, rfl⟩

end Helpers

/-! ### 1. Theorem 1.1: Extremal Ab-Maximal $p$-Groups -/

section Theorem11

private theorem exists_extremalAbMaximal_of_regime {p n : ℕ} (hp : p.Prime)
    (hpn : (13 ≤ p ∧ 12 ≤ n) ∨ (2 ≤ p ∧ 160 ≤ n)) :
    ∃ (G : Type) (_ : Group G),
      IsExtremalAbMaximal p G ∧ HigmanClass p n (n - 3) G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 3) ∧
        (p ≠ 2 → ∀ g : G, g ^ p = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn12 : 12 ≤ n := by omega
  obtain ⟨B, hB⟩ := exists_no_badAltSubspace (p := p) hpn
  let F := defaultPowerMapOfAlt B
  have hF : IsHigmanPowerMap p B.1 F := isHigmanPowerMap_defaultPowerMapOfAlt B
  obtain ⟨hBtop, hAb⟩ :=
    (prop_reduction_abMaximal p B F (Or.inl (by omega : 0 < n)) hF).mpr hB
  let G := HigmanGroup p B F
  have hcomm : commutator G = HigmanGroup.centerW p :=
    (HigmanGroup.commutator_eq_centerW_iff p).mpr hBtop
  have hidx : (commutator G).index = p ^ n := by
    rw [hcomm, HigmanGroup.index_centerW p]
  have hcard : Nat.card ↥(commutator G) = p ^ (n - 3) := by
    rw [hcomm, HigmanGroup.natCard_centerW p]
  have hnoncomm : ¬ IsMulCommutative G := by
    intro _
    have hbot := commutator_eq_bot (G := G)
    have hc := congrArg (fun K : Subgroup G ↦ Nat.card ↥K) hbot
    rw [hcard, Subgroup.card_bot] at hc
    have hgt : 1 < p ^ (n - 3) := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  have hspan : altImageSpan (ZMod p) B.1 ⊤ ⊔ quadImageSpan (ZMod p) F ⊤ = ⊤ := by
    rw [hBtop, top_sup_eq]
  refine ⟨G, inferInstance, ⟨HigmanGroup.isPGroup p, hnoncomm, hAb, ?_⟩,
    higmanClass_higmanGroup p hF hspan, hidx, hcard, fun hp2 g ↦ ?_⟩
  · rw [hidx, hcard, ← pow_add, show n - 3 + 3 = n by omega]
  · rw [HigmanGroup.pow_prime_mk p hF]
    ext k
    · rfl
    · exact congrFun (congrFun (defaultPowerMapOfAlt_eq_zero_of_ne_two hp2 B) g.fst) k

/-- **Theorem 1.1 (`\label{thExTop}`, large-prime regime)**: for every prime $p \ge 13$ and
$n \ge 12$, there exists an extremal ab-maximal $p$-group $G \in \mathcal{H}_p(n, n - 3)$ of
exponent $p$ with $[G : G'] = p^n$ and $|G'| = p^{n - 3}$. -/
theorem exists_extremalAbMaximal_of_large_prime {p n : ℕ} (hp : p.Prime)
    (hp13 : 13 ≤ p) (hn12 : 12 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      IsExtremalAbMaximal p G ∧ HigmanClass p n (n - 3) G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 3) ∧
        (∀ g : G, g ^ p = 1) := by
  obtain ⟨G, instG, hExt, hHig, hidx, hcard, hexp⟩ :=
    exists_extremalAbMaximal_of_regime hp (Or.inl ⟨hp13, hn12⟩)
  exact ⟨G, instG, hExt, hHig, hidx, hcard, hexp (by omega)⟩

/-- **Theorem 1.1 (`\label{thExTop}`, large-dimension regime)**: for every prime $p$ and
$n \ge 160$, there exists an extremal ab-maximal $p$-group $G \in \mathcal{H}_p(n, n - 3)$ (of
exponent $p$ if $p \ne 2$) with $[G : G'] = p^n$ and $|G'| = p^{n - 3}$. -/
theorem exists_extremalAbMaximal_of_large_dim {p n : ℕ} (hp : p.Prime) (hn160 : 160 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      IsExtremalAbMaximal p G ∧ HigmanClass p n (n - 3) G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 3) ∧
        (p ≠ 2 → ∀ g : G, g ^ p = 1) :=
  exists_extremalAbMaximal_of_regime hp (Or.inr ⟨hp.two_le, hn160⟩)

/-- **Theorem 1.1 (`\label{thExTop}`, unified statement)**: whenever $(p \ge 13 \wedge n \ge 12)$
or $(p \ge 2 \wedge n \ge 160)$ with $p$ prime, there exists an extremal ab-maximal $p$-group
$G \in \mathcal{H}_p(n, n - 3)$ (of exponent $p$ if $p \ne 2$) with $[G : G'] = p^n$ and
$|G'| = p^{n - 3}$. -/
theorem exists_extremalAbMaximal {p n : ℕ} (hp : p.Prime)
    (hpn : (13 ≤ p ∧ 12 ≤ n) ∨ (2 ≤ p ∧ 160 ≤ n)) :
    ∃ (G : Type) (_ : Group G),
      IsExtremalAbMaximal p G ∧ HigmanClass p n (n - 3) G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 3) ∧
        (p ≠ 2 → ∀ g : G, g ^ p = 1) :=
  exists_extremalAbMaximal_of_regime hp hpn

end Theorem11

/-! ### 2. Theorem 1.2: $d$-Maximal and Extremal $d$-Maximal $p$-Groups -/

section Theorem12

/-- **Theorem 1.2 (`\label{thExDMax}`, odd primes)**: for every odd prime $p$ and $n \ge 2$,
there exists a $d$-maximal $p$-group $G$ with $[G : G'] = p^n$ and $|G'| = p^{n - 2}$. -/
theorem exists_dMaximal_of_odd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      IsPGroup p G ∧ IsDMaximal G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := coordProjLinear p n
  have hFsurj : Function.Surjective F := coordProjLinear_surjective p n
  obtain ⟨B, hB⟩ := exists_no_badAltWithLinear hp2 hn hFsurj
  have hFmap : IsHigmanPowerMap p B.1 F := IsHigmanPowerMap.of_linearMap hp2 B.1 F
  obtain ⟨hBtop, hD⟩ :=
    (prop_reduction_dMaximal p B F (Or.inl (by omega : 0 < n)) hFmap).mpr
      fun U hU ↦ by
        have hnbad := hB U
        rw [isBadAltWithLinear_def, submodule_map_eq_quadImageSpan] at hnbad
        push Not at hnbad
        exact hnbad hU
  let G := HigmanGroup p B F
  have hcomm : commutator G = HigmanGroup.centerW p :=
    (HigmanGroup.commutator_eq_centerW_iff p).mpr hBtop
  exact ⟨G, inferInstance, HigmanGroup.isPGroup p, hD,
    by rw [hcomm, HigmanGroup.index_centerW p], by rw [hcomm, HigmanGroup.natCard_centerW p]⟩

/-- **Theorem 1.2 (`\label{thExDMax}`, $p = 2$)**: for every $n \ge 2$, there exists a
$d$-maximal $2$-group $G$ with $[G : G'] = 2^n$ and $|G'| = 2^{n - 2}$. -/
theorem exists_dMaximal_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      IsPGroup 2 G ∧ IsDMaximal G ∧
        (commutator G).index = 2 ^ n ∧ Nat.card ↥(commutator G) = 2 ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · let G := Multiplicative (Fin 2 → ZMod 2)
    have hcomm : commutator G = ⊥ := commutator_eq_bot (G := G)
    have hcard : Nat.card G = 2 ^ 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    refine ⟨G, inferInstance, isPGroup_multiplicative_fin_two_zmod Nat.prime_two,
      isDMaximal_multiplicative_fin_two_zmod Nat.prime_two, ?_, ?_⟩
    · rw [hcomm, Subgroup.index_bot, hcard]
    · rw [hcomm, Subgroup.card_bot, Nat.sub_self, pow_zero]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨q, hq⟩ := exists_no_badQuadSubspace (by omega : 2 ≤ n)
    let B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin (n - 2) → ZMod 2) :=
      ⟨q.toBilin, q.isAlt_toBilin⟩
    have hFmap : IsHigmanPowerMap 2 B.1 q.toQuad :=
      isHigmanPowerMap_two_iff.mpr q.isQuadraticAssocWith
    obtain ⟨hBtop, hD⟩ :=
      (prop_reduction_dMaximal 2 B q.toQuad
        (Or.inl (by omega : 0 < n)) hFmap).mpr fun H hHlt ↦ by
          have hnbad := hq H hHlt
          rw [isBadQuadSubspace_def] at hnbad
          push Not at hnbad
          rw [sup_eq_right.mpr (altImageSpan_le_quadImageSpan q.isQuadraticAssocWith H)]
          exact hnbad hHlt
    let G := HigmanGroup 2 B q.toQuad
    have hcomm : commutator G = HigmanGroup.centerW 2 :=
      (HigmanGroup.commutator_eq_centerW_iff 2).mpr hBtop
    exact ⟨G, inferInstance, HigmanGroup.isPGroup 2, hD,
      by rw [hcomm, HigmanGroup.index_centerW 2], by rw [hcomm, HigmanGroup.natCard_centerW 2]⟩

/-- **Theorem 1.2 (`\label{thExDMax}`, unified statement)**: for every prime $p$ and $n \ge 2$,
there exists a $d$-maximal $p$-group $G$ such that $[G : G'] = p^n$ and $|G'| = p^{n - 2}$. -/
theorem exists_dMaximal {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      IsPGroup p G ∧ IsDMaximal G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 2) := by
  by_cases hp2 : p = 2
  · subst hp2; exact exists_dMaximal_two hn
  · exact exists_dMaximal_of_odd hp hp2 hn

/-- **Extremal $d$-maximal $p$-groups for all primes and $n \ge 3$**: for every prime $p$ and
$n \ge 3$, there exists an extremal $d$-maximal $p$-group $G$ with $[G : G'] = p^n$ and
$|G'| = p^{n - 2}$. -/
theorem exists_extremalDMaximal {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      IsExtremalDMaximal p G ∧
        (commutator G).index = p ^ n ∧ Nat.card ↥(commutator G) = p ^ (n - 2) := by
  obtain ⟨G, instG, hP, hD, hidx, hcard⟩ := exists_dMaximal hp (by omega : 2 ≤ n)
  have hnoncomm : ¬ IsMulCommutative G := by
    intro _
    have hbot := commutator_eq_bot (G := G)
    have hc := congrArg (fun K : Subgroup G ↦ Nat.card ↥K) hbot
    rw [hcard, Subgroup.card_bot] at hc
    have hgt : 1 < p ^ (n - 2) := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  refine ⟨G, instG, ⟨hP, hnoncomm, hD, ?_⟩, hidx, hcard⟩
  rw [hidx, hcard, ← pow_add, show n - 2 + 2 = n by omega]

end Theorem12

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Intended-domain witness for Theorem 1.1 at $(p, n) = (13, 12)$: existence of an extremal
ab-maximal $13$-group in $\mathcal{H}_{13}(12, 9)$ of exponent $13$ with $[G : G'] = 13^{12}$ and
$|G'| = 13^9$. -/
theorem nonvacuous_extremalAbMaximal_thirteen_twelve :
    ∃ (G : Type) (_ : Group G),
      IsExtremalAbMaximal 13 G ∧ HigmanClass 13 12 9 G ∧
        (commutator G).index = 13 ^ 12 ∧ Nat.card ↥(commutator G) = 13 ^ 9 ∧
        (∀ g : G, g ^ 13 = 1) :=
  exists_extremalAbMaximal_of_large_prime (by decide : Nat.Prime 13) (le_refl 13) (le_refl 12)

/-- Intended-domain witness for Theorem 1.2 at $(p, n) = (2, 3)$: existence of an extremal
$d$-maximal $2$-group with $[G : G'] = 8$ and $|G'| = 2$. -/
theorem nonvacuous_extremalDMaximal_two_three :
    ∃ (G : Type) (_ : Group G),
      IsExtremalDMaximal 2 G ∧
        (commutator G).index = 2 ^ 3 ∧ Nat.card ↥(commutator G) = 2 ^ 1 :=
  exists_extremalDMaximal Nat.prime_two (le_refl 3)

/-- Intended-domain witness for Theorem 1.2 at $(p, n) = (3, 3)$: existence of an extremal
$d$-maximal $3$-group with $[G : G'] = 27$ and $|G'| = 3$. -/
theorem nonvacuous_extremalDMaximal_three_three :
    ∃ (G : Type) (_ : Group G),
      IsExtremalDMaximal 3 G ∧
        (commutator G).index = 3 ^ 3 ∧ Nat.card ↥(commutator G) = 3 ^ 1 :=
  exists_extremalDMaximal (by decide : Nat.Prime 3) (le_refl 3)

end NonVacuity

end Papers.arxiv_2502_05821
