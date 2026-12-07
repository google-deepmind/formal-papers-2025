module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17571.HammingTrinomialEquiv

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Coset.Card

/-!
# Hamming Equivalence of General Skew Polycyclic Codes

This module formalizes Hamming $(n, \sigma)$-equivalence of general skew polycyclic codes, its
group-theoretic orbit structure on fixed coordinate supports, unique coset representatives, and
sharp general-$m$ exponent bounds from the Hamming-metric portion of Section 4.3 of Hassan Ou-azzou,
Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite
Fields* (`arXiv:2507.17571v2`).

## Main declarations

- `polycyclicCumLcm`, `polycyclicRepBound`, `prod_polycyclicRepBound_mul_lcm`,
  `cyclicPi_coset_bijective`: $m$-fold cyclic product coset parametrization.
- `IsHammingPolycyclicEquiv`, `isEquivalence_isHammingPolycyclicEquiv`,
  `isRightSkewPolycyclicCode_map_of_isHammingPolycyclicEquiv`,
  `ne_zero_iff_of_isHammingPolycyclicEquiv`, `hammingWeight_eq_of_isHammingPolycyclicEquiv`:
  Hamming $(n, \sigma)$-equivalence, code transport, and support invariance.
- `hammingPolycyclicSubgroup`, `hammingPolycyclicClassCount`, `isHammingPolycyclicEquiv_tfae`,
  `card_quotient_hammingPolycyclicSubgroup`: cyclic subgroup characterizations and orbit counts.
- `polycyclicOnesVec`, `isHammingPolycyclicEquiv_ones_iff`, `polycyclicRepVec`,
  `existsUnique_hammingPolycyclicEquiv_rep`, `cor4_21_paper_formula_fails`: equivalence to
  $\vec{1}_S$ and unique coset representatives.

## Source correspondence

- Definition 4.17 (`Version_2.tex:1828-1840`): `IsHammingPolycyclicEquiv`,
  `isHammingPolycyclicEquiv_iff_forall_coord`, `isEquivalence_isHammingPolycyclicEquiv`,
  `isRightSkewPolycyclicCode_map_of_isHammingPolycyclicEquiv`.
- Remark 4.18 (`Version_2.tex:1842-1847`): `isHammingPolycyclicEquiv_constacyclicVec_iff`,
  `isHammingPolycyclicEquiv_trinomialVec_iff`, `isHammingPolycyclicEquiv_id_iff`.
- Lemma 4.19 (`Version_2.tex:1849-1859`): `ne_zero_iff_of_isHammingPolycyclicEquiv`,
  `hammingWeight_eq_of_isHammingPolycyclicEquiv`, `eq_trinomialVec_of_isHammingPolycyclicEquiv`.
- Theorem 4.20 (`\label{Th_general}`, `Version_2.tex:1863-1975`): `supportUnits`,
  `polycyclicNormHom`, `hammingPolycyclicSubgroup`, `hammingPolycyclicClassCount`,
  `isHammingPolycyclicEquiv_tfae`, `card_quotient_hammingPolycyclicSubgroup`.
- Corollary 4.21 (`\label{Equiv_General2}`, `Version_2.tex:1978-1987`): `polycyclicOnesVec`,
  `isHammingPolycyclicEquiv_ones_iff`, `polycyclicRepVec`,
  `existsUnique_hammingPolycyclicEquiv_rep`, `cor4_21_paper_formula_fails`.

## Formalization Notes

- Corollary 4.21(2) (`\label{Equiv_General2}`, `Version_2.tex:1981-1987`): for support size
  $m \ge 3$, the stated bounds $k_j \in \{0, \ldots, \gcd(n - i_j, q - 1)\}$ (and even with
  $d_j = \gcd([n - i_j]_r, q - 1)$) undercount equivalence classes (`cor4_21_paper_formula_fails`);
  the sharp bounds $D_j = \gcd(L_j [n - i_j]_r, q - 1)$ are proved in
  `existsUnique_hammingPolycyclicEquiv_rep`.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### General $m$-fold cyclic product coset bijection -/

section CyclicPiCoset

/-- Cumulative least common multiple $L_k = \mathrm{lcm}_{0 \le u < k} (M / \gcd(A_u, M))$ used to
parametrize coset representatives of $(F^\times)^m \⧸ \langle (\xi^{A_0}, \ldots,
\xi^{A_{m-1}}) \rangle$. -/
def polycyclicCumLcm (M m : ℕ) (A : Fin m → ℕ) (k : ℕ) : ℕ :=
  (Finset.range k).lcm fun u ↦ if hu : u < m then M / Nat.gcd (A ⟨u, hu⟩) M else 1

theorem polycyclicCumLcm_def (M m : ℕ) (A : Fin m → ℕ) (k : ℕ) :
    polycyclicCumLcm M m A k =
      (Finset.range k).lcm fun u ↦ if hu : u < m then M / Nat.gcd (A ⟨u, hu⟩) M else 1 :=
  rfl

/-- Sharp exponent upper bound $D_j = \gcd(L_j A_j, M)$ on coordinate $j : \mathrm{Fin}\ m$. -/
def polycyclicRepBound (M m : ℕ) (A : Fin m → ℕ) (j : Fin m) : ℕ :=
  Nat.gcd (polycyclicCumLcm M m A (j : ℕ) * A j) M

theorem polycyclicRepBound_def (M m : ℕ) (A : Fin m → ℕ) (j : Fin m) :
    polycyclicRepBound M m A j = Nat.gcd (polycyclicCumLcm M m A (j : ℕ) * A j) M :=
  rfl

@[simp]
theorem polycyclicCumLcm_zero (M m : ℕ) (A : Fin m → ℕ) :
    polycyclicCumLcm M m A 0 = 1 := by
  simp [polycyclicCumLcm]

theorem polycyclicCumLcm_succ {M m : ℕ} (A : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    polycyclicCumLcm M m A (k + 1) =
      Nat.lcm (polycyclicCumLcm M m A k) (M / Nat.gcd (A ⟨k, hk⟩) M) := by
  dsimp [polycyclicCumLcm]
  rw [Finset.range_add_one, Finset.lcm_insert, Nat.lcm_comm]
  simp [hk]
  rfl

theorem polycyclicCumLcm_eq_univ_lcm (M m : ℕ) (A : Fin m → ℕ) :
    polycyclicCumLcm M m A m = Finset.univ.lcm (fun j : Fin m ↦ M / Nat.gcd (A j) M) := by
  dsimp [polycyclicCumLcm]
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun u hu ↦ ?_) (Finset.lcm_dvd fun j _ ↦ ?_)
  · rw [Finset.mem_range] at hu
    simp only [hu, ↓reduceDIte]
    exact Finset.dvd_lcm (Finset.mem_univ (⟨u, hu⟩ : Fin m))
  · have hmem : (j : ℕ) ∈ Finset.range m := Finset.mem_range.mpr j.2
    have hdvd := Finset.dvd_lcm (f := fun u ↦
      if hu : u < m then M / Nat.gcd (A ⟨u, hu⟩) M else 1) hmem
    simp only [j.2, ↓reduceDIte] at hdvd
    exact hdvd

theorem polycyclicCumLcm_dvd (M m : ℕ) (A : Fin m → ℕ) (k : ℕ) :
    polycyclicCumLcm M m A k ∣ M := by
  refine Finset.lcm_dvd fun u _ ↦ ?_
  split_ifs with hu
  · exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  · exact one_dvd M

theorem polycyclicCumLcm_pos {M : ℕ} (hM : 0 < M) (m : ℕ) (A : Fin m → ℕ) (k : ℕ) :
    0 < polycyclicCumLcm M m A k :=
  Nat.pos_of_dvd_of_pos (polycyclicCumLcm_dvd M m A k) hM

theorem polycyclicRepBound_dvd (M m : ℕ) (A : Fin m → ℕ) (j : Fin m) :
    polycyclicRepBound M m A j ∣ M :=
  Nat.gcd_dvd_right _ _

theorem polycyclicRepBound_pos {M : ℕ} (hM : 0 < M) (m : ℕ) (A : Fin m → ℕ) (j : Fin m) :
    0 < polycyclicRepBound M m A j :=
  Nat.pos_of_dvd_of_pos (polycyclicRepBound_dvd M m A j) hM

theorem polycyclicRepBound_mul_lcm {M m : ℕ} (hM : 0 < M) (A : Fin m → ℕ) (j : Fin m) :
    polycyclicRepBound M m A j *
        Nat.lcm (polycyclicCumLcm M m A (j : ℕ)) (M / Nat.gcd (A j) M) =
      M * polycyclicCumLcm M m A (j : ℕ) := by
  set d := Nat.gcd (A j) M
  set e := M / d
  set L := polycyclicCumLcm M m A (j : ℕ)
  have hd_dvd : d ∣ M := Nat.gcd_dvd_right (A j) M
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (A j) hM
  have hde : d * e = M := Nat.mul_div_cancel' hd_dvd
  have hAj : d * (A j / d) = A j := Nat.mul_div_cancel' (Nat.gcd_dvd_left (A j) M)
  have hcop : Nat.Coprime (A j / d) e := coprime_div_gcd_div_gcd hd_pos
  have hD_eq : polycyclicRepBound M m A j = d * Nat.gcd L e := by
    dsimp [polycyclicRepBound]
    change Nat.gcd (L * A j) M = d * Nat.gcd L e
    conv_lhs =>
      rw [← hde, ← hAj, ← mul_assoc, mul_comm L d, mul_assoc d L (A j / d), Nat.gcd_mul_left]
    congr 1
    exact hcop.gcd_mul_right_cancel L
  calc
    polycyclicRepBound M m A j * Nat.lcm L e = d * (Nat.gcd L e * Nat.lcm L e) := by
      rw [hD_eq, mul_assoc]
    _ = d * (L * e) := by rw [Nat.gcd_mul_lcm]
    _ = (d * e) * L := by ring
    _ = M * L := by rw [hde]

private theorem prod_range_polycyclicRepBound_mul_cumLcm {M m : ℕ} (hM : 0 < M)
    (A : Fin m → ℕ) :
    ∀ k : ℕ, k ≤ m →
      ((Finset.range k).prod fun u ↦
          if hu : u < m then polycyclicRepBound M m A ⟨u, hu⟩ else 1) *
        polycyclicCumLcm M m A k = M ^ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := hk
    have hstep := polycyclicRepBound_mul_lcm hM A ⟨k, hk_lt⟩
    have hdif : (if hu : k < m then polycyclicRepBound M m A ⟨k, hu⟩ else 1) =
        polycyclicRepBound M m A ⟨k, hk_lt⟩ := by simp [hk_lt]
    rw [Finset.prod_range_succ, hdif, polycyclicCumLcm_succ A hk_lt, mul_assoc]
    dsimp only at hstep
    rw [hstep, mul_left_comm, ih (Nat.le_of_lt hk_lt), mul_comm M, pow_succ]

/-- Product formula for the representative bounds $D_j$:
$\prod_{j = 0}^{m - 1} D_j \cdot \mathrm{lcm}_{j < m} \frac{M}{\gcd(A_j, M)} = M^m$. -/
theorem prod_polycyclicRepBound_mul_lcm {M m : ℕ} (hM : 0 < M) (A : Fin m → ℕ) :
    (∏ j : Fin m, polycyclicRepBound M m A j) *
        Finset.univ.lcm (fun j : Fin m ↦ M / Nat.gcd (A j) M) =
      M ^ m := by
  have hprod := prod_range_polycyclicRepBound_mul_cumLcm hM A m le_rfl
  have hrange :
      (Finset.range m).prod (fun u ↦
        if hu : u < m then polycyclicRepBound M m A ⟨u, hu⟩ else 1) =
        ∏ j : Fin m, polycyclicRepBound M m A j := by
    rw [← Finset.prod_coe_sort (Finset.range m)]
    refine Fintype.prod_equiv
      { toFun := fun u ↦ ⟨u.1, Finset.mem_range.mp u.2⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
        left_inv := fun u ↦ rfl
        right_inv := fun j ↦ rfl } _ _ fun u ↦ ?_
    simp [Finset.mem_range.mp u.2]
  rwa [hrange, polycyclicCumLcm_eq_univ_lcm] at hprod

/-- General $m$-fold coset representative bijection for cyclic subgroups of $(F^\times)^m$ generated
by $(\xi^{A_0}, \ldots, \xi^{A_{m-1}})$ when $\mathrm{orderOf}(\xi) = M > 0$: setting
$L_j = \mathrm{lcm}_{u < j} (M / \gcd(A_u, M))$ and $D_j = \gcd(L_j A_j, M)$, the map
$k \mapsto \mathrm{QuotientGroup.mk}(\xi^{k_0}, \ldots, \xi^{k_{m-1}})$ from
$\prod_{j = 0}^{m - 1} \mathrm{Fin}\ D_j$ to
$(\mathrm{Fin}\ m \to F^\times) \⧸ \langle (\xi^{A_0}, \ldots, \xi^{A_{m-1}}) \rangle$
is a bijection for every $m \ge 0$. -/
theorem cyclicPi_coset_bijective {F : Type*} [Field F] [Fintype Fˣ] {M : ℕ}
    (hcard : Fintype.card Fˣ = M) (hM : 0 < M) {ξ : Fˣ} (horder : orderOf ξ = M)
    (m : ℕ) (A : Fin m → ℕ) :
    let D := fun j : Fin m ↦ polycyclicRepBound M m A j
    let H := Subgroup.zpowers (fun j : Fin m ↦ ξ ^ A j)
    Function.Bijective
      (fun k : ((j : Fin m) → Fin (D j)) ↦
        (QuotientGroup.mk (fun j : Fin m ↦ ξ ^ (k j : ℕ)) : (Fin m → Fˣ) ⧸ H)) := by
  intro D H
  classical
  let _ : Fintype ((Fin m → Fˣ) ⧸ H) := Fintype.ofFinite _
  have hordH :
      Nat.card H = Finset.univ.lcm (fun j : Fin m ↦ M / Nat.gcd (A j) M) := by
    rw [Nat.card_zpowers, orderOf_pi_finset]
    congr 1; ext j
    rw [orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder]
  have hordH_pos : 0 < Nat.card H := Nat.card_pos
  have hcard_dom : Fintype.card ((j : Fin m) → Fin (D j)) =
      Fintype.card ((Fin m → Fˣ) ⧸ H) := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_pi, Nat.card_eq_fintype_card, hcard, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hlag
    apply Nat.eq_of_mul_eq_mul_right hordH_pos
    rw [← hlag, hordH]
    exact prod_polycyclicRepBound_mul_lcm hM A
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard_dom⟩
  intro k₁ k₂ heq
  rw [QuotientGroup.eq] at heq
  rcases Subgroup.mem_zpowers_iff.mp heq with ⟨t, ht⟩
  have hcoord : ∀ j : Fin m, (ξ ^ A j) ^ t = (ξ ^ (k₁ j : ℕ))⁻¹ * ξ ^ (k₂ j : ℕ) :=
    fun j ↦ congrFun ht j
  have hmod : ∀ j : Fin m, (A j : ℤ) * t + (k₁ j : ℤ) ≡ (k₂ j : ℤ) [ZMOD (M : ℤ)] := by
    intro j
    have hz : ξ ^ ((A j : ℤ) * t + (k₁ j : ℤ)) = ξ ^ (k₂ j : ℤ) := by
      rw [zpow_add, zpow_mul, zpow_natCast, hcoord j, zpow_natCast, zpow_natCast,
        mul_right_comm, inv_mul_cancel, one_mul]
    rw [← horder, ← zpow_eq_zpow_iff_modEq]
    exact hz
  have hind : ∀ r : ℕ, r ≤ m →
      ((polycyclicCumLcm M m A r : ℤ) ∣ t ∧
        ∀ u : Fin m, (u : ℕ) < r → (k₁ u : ℕ) = (k₂ u : ℕ)) := by
    intro r hr
    induction r with
    | zero => exact ⟨by simp, fun u hu ↦ absurd hu (Nat.not_lt_zero _)⟩
    | succ r ih =>
      have ⟨ht_dvd, hu_eq⟩ := ih (Nat.le_of_lt hr)
      have hj_lt : r < m := hr
      set j : Fin m := ⟨r, hj_lt⟩
      have ⟨s, hs⟩ := ht_dvd
      obtain ⟨w, hw⟩ := (hmod j).symm.dvd
      have hDj_dvd : (D j : ℤ) ∣ (k₂ j : ℤ) - (k₁ j : ℤ) := by
        have h1 : (D j : ℤ) ∣ (polycyclicCumLcm M m A r * A j : ℕ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have h2 : (D j : ℤ) ∣ (M : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have hsub : (k₂ j : ℤ) - (k₁ j : ℤ) =
            ((polycyclicCumLcm M m A r * A j : ℕ) : ℤ) * s - (M : ℤ) * w := by
          calc
            (k₂ j : ℤ) - (k₁ j : ℤ) = (A j : ℤ) * t - (M : ℤ) * w := by linarith
            _ = (A j : ℤ) * ((polycyclicCumLcm M m A r : ℤ) * s) - (M : ℤ) * w := by rw [hs]
            _ = ((polycyclicCumLcm M m A r * A j : ℕ) : ℤ) * s - (M : ℤ) * w := by
              push_cast; ring
        rw [hsub]
        exact dvd_sub (dvd_mul_of_dvd_left h1 s) (dvd_mul_of_dvd_left h2 w)
      have hk_eq : (k₁ j : ℕ) = (k₂ j : ℕ) := by
        rcases hDj_dvd with ⟨c, hc⟩
        have hc0 : c = 0 := by nlinarith [(k₁ j).isLt, (k₂ j).isLt]
        subst hc0
        rw [mul_zero] at hc
        omega
      have he_dvd : ((M / Nat.gcd (A j) M : ℕ) : ℤ) ∣ t := by
        have hzpow : (ξ ^ A j) ^ t = 1 := by
          rw [hcoord j, hk_eq, inv_mul_cancel]
        have hord_dvd := orderOf_dvd_iff_zpow_eq_one.mpr hzpow
        rwa [orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder] at hord_dvd
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rw [polycyclicCumLcm_succ A hj_lt]
        have hlcm : Nat.lcm (polycyclicCumLcm M m A r) (M / Nat.gcd (A j) M) ∣ t.natAbs :=
          Nat.lcm_dvd (Int.natCast_dvd.mp ht_dvd) (Int.natCast_dvd.mp he_dvd)
        exact Int.natCast_dvd.mpr hlcm
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq_u
        · exact hu_eq u hlt
        · have huj : u = j := Fin.ext heq_u
          rw [huj]; exact hk_eq
  ext j
  exact (hind m le_rfl).2 j j.isLt

end CyclicPiCoset

/-! ### Hamming $(n, \sigma)$-equivalence of general skew polycyclic codes -/

section HammingPolycyclicEquivalence

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Two vectors $\vec{a}, \vec{b} \in F^n$ ($n \ge 1$) are *Hamming $(n, \sigma)$-equivalent* if
there exists $\alpha \in F^\times$ such that $f(x) \mapsto f(\alpha x)$ induces an $F$-morphism
isometry between the Petit quotients modulo $x^n - \vec{b}(x)$ and $x^n - \vec{a}(x)$ with respect
to `hammingDistance`. -/
def IsHammingPolycyclicEquiv [DecidableEq F] {n : ℕ} [NeZero n] (a b : Fin n → F) : Prop :=
  ∃ α : Fˣ, IsScalePetitIso σ hammingDistance a b α

/-- Characterization of `IsHammingPolycyclicEquiv` via coordinatewise skew norm powers. -/
theorem isHammingPolycyclicEquiv_iff_forall_coord [DecidableEq F] {n : ℕ} [NeZero n]
    (a b : Fin n → F) :
    IsHammingPolycyclicEquiv σ a b ↔
      ∃ α : Fˣ,
        ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = b i :=
  exists_congr fun α ↦ isScalePetitIso_hamming_iff σ a b α

/-- `IsHammingPolycyclicEquiv σ` is an equivalence relation on $F^n$. -/
theorem isEquivalence_isHammingPolycyclicEquiv [DecidableEq F] {n : ℕ} [NeZero n] :
    Equivalence (IsHammingPolycyclicEquiv σ (n := n)) where
  refl a := ⟨1, isScalePetitIso_refl σ hammingDistance a⟩
  symm := fun ⟨α, hα⟩ ↦ ⟨α⁻¹, isScalePetitIso_symm σ hα⟩
  trans := fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α * β, isScalePetitIso_trans σ hα hβ⟩

/-- Every Hamming $(n, \sigma)$-equivalence between $\vec{a}$ and $\vec{b}$ transports any right
skew $(\sigma, \vec{b})$-polycyclic code onto a Hamming-equivalent right skew
$(\sigma, \vec{a})$-polycyclic code of equal dimension. -/
theorem isRightSkewPolycyclicCode_map_of_isHammingPolycyclicEquiv [DecidableEq F]
    {n : ℕ} [NeZero n] {a b : Fin n → F} (hab : IsHammingPolycyclicEquiv σ a b)
    {C : Submodule F (Fin n → F)} (hC : IsRightSkewPolycyclicCode σ b C) :
    ∃ α : Fˣ,
      IsRightSkewPolycyclicCode σ a (C.map (schurNormPowerEquiv σ n α).toLinearMap) ∧
      IsHammingEquivalentCode (C.map (schurNormPowerEquiv σ n α).toLinearMap) C ∧
      Module.finrank F (C.map (schurNormPowerEquiv σ n α).toLinearMap) = Module.finrank F C := by
  obtain ⟨α, hcoord⟩ := (isHammingPolycyclicEquiv_iff_forall_coord σ a b).mp hab
  have hscale := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ (Units.ne_zero α) a b).mpr hcoord
  exact ⟨α, isRightSkewPolycyclicCode_map_schurNormPowerEquiv σ α hscale hC⟩

/-- Specialization of Hamming $(n, \sigma)$-equivalence to skew constacyclic vectors
$\vec{a} = (\lambda, 0, \ldots, 0)$ and $\vec{b} = (\mu, 0, \ldots, 0)$. -/
theorem isHammingPolycyclicEquiv_constacyclicVec_iff [DecidableEq F] {n : ℕ} [NeZero n]
    (lam mu : F) :
    IsHammingPolycyclicEquiv σ (constacyclicVec n lam) (constacyclicVec n mu) ↔
      ∃ α : Fˣ, lam * normPower σ 0 (α : F) n = mu := by
  rw [isHammingPolycyclicEquiv_iff_forall_coord]
  refine exists_congr fun α ↦ ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · simpa [constacyclicVec_apply] using h ⟨0, NeZero.pos n⟩
  · simp only [constacyclicVec_apply]
    split_ifs with hi
    · rw [hi]; simpa using h
    · exact zero_mul _

/-- Specialization of Hamming $(n, \sigma)$-equivalence to skew $(\ell, \sigma)$-trinomial vectors
recovers `IsHammingTrinomialEquiv`. -/
theorem isHammingPolycyclicEquiv_trinomialVec_iff [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
    IsHammingPolycyclicEquiv σ
        (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F)) ↔
      IsHammingTrinomialEquiv σ h0 hℓ a b :=
  Iff.rfl

/-- When $\sigma = \mathrm{id}$, Hamming $(n, \mathrm{id})$-equivalence reduces to
$a_i \alpha^{n - i} = b_i$ for all $0 \le i < n$. -/
theorem isHammingPolycyclicEquiv_id_iff [DecidableEq F] {n : ℕ} [NeZero n]
    (a b : Fin n → F) :
    IsHammingPolycyclicEquiv (AlgHom.id k F) a b ↔
      ∃ α : Fˣ, ∀ i : Fin n, a i * (α : F) ^ (n - (i : ℕ)) = b i := by
  rw [isHammingPolycyclicEquiv_iff_forall_coord]
  refine exists_congr fun α ↦ forall_congr' fun i ↦ ?_
  have hiter : ((AlgHom.id k F : F → F)^[(i : ℕ)]) (α : F) = (α : F) :=
    congrFun (Function.iterate_id (i : ℕ)) (α : F)
  rw [hiter, normPower_of_fixed (AlgHom.id k F) rfl]

/-- If $\vec{a}$ and $\vec{b}$ are Hamming $(n, \sigma)$-equivalent, then $a_i \ne 0 \iff b_i \ne 0$
for every coordinate $i : \mathrm{Fin}\ n$. -/
theorem ne_zero_iff_of_isHammingPolycyclicEquiv [DecidableEq F] {n : ℕ} [NeZero n]
    {a b : Fin n → F} (hab : IsHammingPolycyclicEquiv σ a b) (i : Fin n) :
    a i ≠ 0 ↔ b i ≠ 0 := by
  obtain ⟨α, hcoord⟩ := (isHammingPolycyclicEquiv_iff_forall_coord σ a b).mp hab
  have hαi : ((σ : F → F)^[(i : ℕ)] (α : F)) ≠ 0 := by
    have hiter : ∀ t : ℕ, (σ : F → F)^[t] (α : F) ≠ 0 := fun t ↦ by
      induction t with
      | zero => simp [Units.ne_zero α]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact fun hz ↦ ih (σ.toRingHom.injective (hz.trans (map_zero σ).symm))
    exact hiter (i : ℕ)
  have hn : normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) ≠ 0 :=
    normPower_ne_zero σ hαi (n - (i : ℕ))
  rw [← hcoord i, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨h, hn⟩, fun h ↦ h.1⟩

/-- Hamming $(n, \sigma)$-equivalent vectors have equal Hamming weight. -/
theorem hammingWeight_eq_of_isHammingPolycyclicEquiv [DecidableEq F] {n : ℕ} [NeZero n]
    {a b : Fin n → F} (hab : IsHammingPolycyclicEquiv σ a b) :
    hammingWeight a = hammingWeight b := by
  simp only [hammingWeight_eq_hammingNorm, hammingNorm]
  congr 1; ext i; simp [ne_zero_iff_of_isHammingPolycyclicEquiv σ hab i]

/-- Any vector $\vec{b}$ that is Hamming $(n, \sigma)$-equivalent to a skew
$(\ell, \sigma)$-trinomial vector `trinomialVec n ℓ a₀ aℓ` ($0 < \ell < n$, $a_0 \ne 0$,
$a_\ell \ne 0$) is itself a nonzero skew $(\ell, \sigma)$-trinomial vector. -/
theorem eq_trinomialVec_of_isHammingPolycyclicEquiv [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) {a₀ aℓ : F} (ha₀ : a₀ ≠ 0) (haℓ : aℓ ≠ 0) {b : Fin n → F} :
    have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
    IsHammingPolycyclicEquiv σ (trinomialVec n ℓ a₀ aℓ) b →
      b = trinomialVec n ℓ (b ⟨0, lt_trans h0 hℓ⟩) (b ⟨ℓ, hℓ⟩) ∧
        b ⟨0, lt_trans h0 hℓ⟩ ≠ 0 ∧ b ⟨ℓ, hℓ⟩ ≠ 0 := by
  intro _ hab
  have hiff := ne_zero_iff_of_isHammingPolycyclicEquiv σ hab
  have hb0 : b ⟨0, lt_trans h0 hℓ⟩ ≠ 0 :=
    (hiff ⟨0, lt_trans h0 hℓ⟩).mp (by simp [trinomialVec_apply, ha₀])
  have hbℓ : b ⟨ℓ, hℓ⟩ ≠ 0 :=
    (hiff ⟨ℓ, hℓ⟩).mp (by simp [trinomialVec_apply, Ne.symm (ne_of_lt h0), haℓ])
  refine ⟨funext fun i ↦ ?_, hb0, hbℓ⟩
  change b i = if (i : ℕ) = 0 then b ⟨0, _⟩ else if (i : ℕ) = ℓ then b ⟨ℓ, hℓ⟩ else 0
  split_ifs with hi0 hiℓ
  · congr 1; exact Fin.ext hi0
  · congr 1; exact Fin.ext hiℓ
  · by_contra hne
    have ha_ne : trinomialVec n ℓ a₀ aℓ i ≠ 0 := (hiff i).mpr hne
    simp [trinomialVec_apply, hi0, hiℓ] at ha_ne

/-- Extract the unit-valued restriction of `v : Fin n → F` on its support `S : Finset (Fin n)`. -/
def supportUnits {n : ℕ} (S : Finset (Fin n)) (v : Fin n → F)
    (hv : ∀ i : Fin n, v i ≠ 0 ↔ i ∈ S) : S → Fˣ :=
  fun i ↦ Units.mk0 (v i.1) ((hv i.1).mpr i.2)

@[simp, grind =]
theorem coe_supportUnits {n : ℕ} (S : Finset (Fin n)) (v : Fin n → F)
    (hv : ∀ i : Fin n, v i ≠ 0 ↔ i ∈ S) (i : S) :
    (supportUnits S v hv i : F) = v i.1 := rfl

/-- The group homomorphism $\alpha \mapsto (N_{n-i}^\sigma(\sigma^i(\alpha)))_{i \in S}$ from
$F^\times$ into $(S \to F^\times) \cong (F^\times)^m$. -/
def polycyclicNormHom {n : ℕ} (S : Finset (Fin n)) : Fˣ →* (S → Fˣ) where
  toFun α i := normPowerUnitsHom σ (n - (i.1 : ℕ)) (i.1 : ℕ) α
  map_one' := by ext i; simp
  map_mul' α β := by ext i; simp

@[simp, grind =]
theorem coe_polycyclicNormHom {n : ℕ} (S : Finset (Fin n)) (α : Fˣ) (i : S) :
    (polycyclicNormHom σ S α i : F) =
      normPower σ 0 ((σ : F → F)^[(i.1 : ℕ)] (α : F)) (n - (i.1 : ℕ)) := rfl

/-- The cyclic subgroup $H \le (S \to F^\times)$ generated by
$(N_{n-i}^\sigma(\sigma^i(\xi)))_{i \in S}$. -/
def hammingPolycyclicSubgroup {n : ℕ} (S : Finset (Fin n)) (ξ : Fˣ) : Subgroup (S → Fˣ) :=
  Subgroup.zpowers (polycyclicNormHom σ S ξ)

/-- Closed-form number of Hamming $(n, \sigma)$-equivalence classes on support $S$ of cardinality
$m = |S|$ over $\mathbb{F}_q$ with $\sigma(a) = a^{p^r}$:
$$N_{(n, \sigma)} =
  \frac{(q - 1)^m}{\mathrm{lcm}_{j \in S}\!\left(\frac{q - 1}{\gcd([n - j]_r, q - 1)}\right)}.$$
-/
def hammingPolycyclicClassCount (q p r n : ℕ) {n' : ℕ} (S : Finset (Fin n')) : ℕ :=
  (q - 1) ^ S.card /
    S.lcm (fun j ↦ (q - 1) / Nat.gcd (qInt p r (n - (j : ℕ))) (q - 1))

/-- Equivalent characterizations of `IsHammingPolycyclicEquiv σ a b` for vectors $\vec{a}, \vec{b}
\in F^n$ ($n \ge 1$) with common nonzero support $S \subseteq \mathrm{Fin}\ n$ and generator $\xi$
of $F^\times$: coordinatewise norm-power scaling on $S$, polynomial scaling of `modulusPoly`, orbit
equality under `polycyclicNormHom`, and coset membership in `hammingPolycyclicSubgroup`. -/
theorem isHammingPolycyclicEquiv_tfae [DecidableEq F] {n : ℕ} [NeZero n] (S : Finset (Fin n))
    {a b : Fin n → F} (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S)
    (hb : ∀ i : Fin n, b i ≠ 0 ↔ i ∈ S) {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) :
    (IsHammingPolycyclicEquiv σ a b ↔
      ∃ α : Fˣ, ∀ i ∈ S,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = b i) ∧
    (IsHammingPolycyclicEquiv σ a b ↔
      ∃ α : Fˣ,
        scaleSkewPoly σ (α : F) (modulusPoly σ b) =
          C (normPower σ 0 (α : F) n) * modulusPoly σ a) ∧
    (IsHammingPolycyclicEquiv σ a b ↔
      ∃ α : Fˣ, supportUnits S a ha * polycyclicNormHom σ S α = supportUnits S b hb) ∧
    (IsHammingPolycyclicEquiv σ a b ↔
      (supportUnits S a ha)⁻¹ * supportUnits S b hb ∈ hammingPolycyclicSubgroup σ S ξ) := by
  have h12 : IsHammingPolycyclicEquiv σ a b ↔
      ∃ α : Fˣ, ∀ i ∈ S,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = b i := by
    rw [isHammingPolycyclicEquiv_iff_forall_coord]
    refine exists_congr fun α ↦ ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
    by_cases hi : i ∈ S
    · exact h i hi
    · rw [not_not.mp ((ha i).not.mpr hi), not_not.mp ((hb i).not.mpr hi), zero_mul]
  have h13 : IsHammingPolycyclicEquiv σ a b ↔
      ∃ α : Fˣ, supportUnits S a ha * polycyclicNormHom σ S α = supportUnits S b hb := by
    rw [h12]
    refine exists_congr fun α ↦ ⟨fun h ↦ by ext ⟨i, hi⟩; exact h i hi, fun h i hi ↦ ?_⟩
    simpa using congrArg (fun u : S → Fˣ ↦ (u ⟨i, hi⟩ : F)) h
  refine ⟨h12, ?_, h13, ?_⟩
  · rw [isHammingPolycyclicEquiv_iff_forall_coord]
    exact exists_congr fun α ↦
      (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ (Units.ne_zero α) a b).symm
  · rw [h13, hammingPolycyclicSubgroup]
    exact ⟨fun ⟨α, hα⟩ ↦ by
        rcases Subgroup.mem_zpowers_iff.mp (hξ ▸ Subgroup.mem_top α) with ⟨m, rfl⟩
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, ← hα, inv_mul_cancel_left]⟩,
      fun hmem ↦ by
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
        exact ⟨ξ ^ m, by rw [map_zpow, hm, mul_inv_cancel_left]⟩⟩

/-- When $\sigma(a) = a^{p^r}$, $|F^\times| = q - 1$, $\xi$ generates $F^\times$ of order
$q - 1 > 0$, and $\gcd(p, q - 1) = 1$, the quotient group $(S \to F^\times) \⧸ H$ has cardinality
`hammingPolycyclicClassCount q p r n S`. -/
theorem card_quotient_hammingPolycyclicSubgroup [Fintype Fˣ] {q p r n : ℕ}
    (S : Finset (Fin n)) (hcard : Fintype.card Fˣ = q - 1) (hq : 1 < q)
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q - 1))
    {ξ : Fˣ} (horder : orderOf ξ = q - 1) :
    Nat.card ((S → Fˣ) ⧸ hammingPolycyclicSubgroup σ S ξ) =
      hammingPolycyclicClassCount q p r n S := by
  classical
  have hM : 0 < q - 1 := by omega
  have hord_gen : orderOf (polycyclicNormHom σ S ξ) =
      S.lcm (fun j ↦ (q - 1) / Nat.gcd (qInt p r (n - (j : ℕ))) (q - 1)) := by
    rw [orderOf_pi_finset]
    have hcoord_ord : ∀ i : S,
        orderOf (polycyclicNormHom σ S ξ i) =
          (q - 1) / Nat.gcd (qInt p r (n - (i.1 : ℕ))) (q - 1) := fun i ↦ by
      have hgen : polycyclicNormHom σ S ξ i =
          ξ ^ (p ^ (r * (i.1 : ℕ)) * qInt p r (n - (i.1 : ℕ))) := by
        ext
        simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ, ← pow_mul,
          mul_comm (p ^ (r * (i.1 : ℕ)))]
      rw [hgen, orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder,
        (hcop.pow_left (r * (i.1 : ℕ))).gcd_mul_left_cancel (qInt p r (n - (i.1 : ℕ)))]
    simp_rw [hcoord_ord]
    exact Nat.dvd_antisymm (Finset.lcm_dvd fun i _ ↦ Finset.dvd_lcm i.2)
      (Finset.lcm_dvd fun j hj ↦ Finset.dvd_lcm (Finset.mem_univ (⟨j, hj⟩ : S)))
  have hcard_H : Nat.card (hammingPolycyclicSubgroup σ S ξ) =
      orderOf (polycyclicNormHom σ S ξ) := Nat.card_zpowers _
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (hammingPolycyclicSubgroup σ S ξ)
  have hcard_pi : Nat.card (S → Fˣ) = (q - 1) ^ S.card := by
    rw [Nat.card_pi, Nat.card_eq_fintype_card, hcard, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  rw [hcard_pi, hcard_H, hord_gen] at hlag
  dsimp [hammingPolycyclicClassCount]
  rw [hlag, Nat.mul_div_left _ (by rw [← hord_gen, ← hcard_H]; exact Nat.card_pos)]

/-- The binary indicator vector $\vec{1}_S \in F^n$ whose entries are $1$ on $S$ and $0$ outside
$S$. -/
def polycyclicOnesVec {n : ℕ} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] : Fin n → F :=
  fun i ↦ if i ∈ S then 1 else 0

@[simp]
theorem polycyclicOnesVec_apply {n : ℕ} (S : Finset (Fin n)) [DecidablePred (· ∈ S)]
    (i : Fin n) :
    polycyclicOnesVec (F := F) S i = if i ∈ S then 1 else 0 :=
  rfl

/-- A vector $\vec{a} \in F^n$ with support $S$ is Hamming $(n, \sigma)$-equivalent to
`polycyclicOnesVec S` iff there exists $\alpha \in F^\times$ such that
$a_i N_{n-i}^\sigma(\sigma^i(\alpha)) = 1$ for all $i \in S$, equivalently $\exists \beta \in
F^\times$, $N_{n-i}^\sigma(\sigma^i(\beta)) = a_i$ for all $i \in S$. -/
theorem isHammingPolycyclicEquiv_ones_iff [DecidableEq F] {n : ℕ} [NeZero n]
    (S : Finset (Fin n)) {a : Fin n → F} (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S) :
    (IsHammingPolycyclicEquiv σ a (polycyclicOnesVec S) ↔
      ∃ α : Fˣ,
        ∀ i ∈ S, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = 1) ∧
    (IsHammingPolycyclicEquiv σ a (polycyclicOnesVec S) ↔
      ∃ β : Fˣ,
        ∀ i ∈ S, normPower σ 0 ((σ : F → F)^[(i : ℕ)] (β : F)) (n - (i : ℕ)) = a i) := by
  have h1 : IsHammingPolycyclicEquiv σ a (polycyclicOnesVec S) ↔
      ∃ α : Fˣ,
        ∀ i ∈ S, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = 1 := by
    rw [isHammingPolycyclicEquiv_iff_forall_coord]
    refine exists_congr fun α ↦ ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · have hi' := h i
      simpa [polycyclicOnesVec_apply, hi] using hi'
    · by_cases hi : i ∈ S
      · simpa [polycyclicOnesVec_apply, hi] using h i hi
      · have hai : a i = 0 := not_not.mp ((ha i).not.mpr hi)
        simp [polycyclicOnesVec_apply, hi, hai]
  refine ⟨h1, h1.trans ⟨?_, ?_⟩⟩
  · rintro ⟨α, hα⟩
    refine ⟨α⁻¹, fun i hi ↦ ?_⟩
    have hn0 : normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) ≠ 0 :=
      Units.ne_zero (normPowerUnitsHom σ (n - (i : ℕ)) (i : ℕ) α)
    apply mul_right_cancel₀ hn0
    rw [← normPower_mul, ← iterate_map_mul, Units.inv_mul, iterate_map_one, normPower_one_arg]
    exact (hα i hi).symm
  · rintro ⟨β, hβ⟩
    refine ⟨β⁻¹, fun i hi ↦ ?_⟩
    rw [← hβ i hi, ← normPower_mul, ← iterate_map_mul, Units.mul_inv, iterate_map_one,
      normPower_one_arg]

/-- Canonical representative vector $\sum_{j = 0}^{m - 1} \xi^{k_j} e_{i_j} \in F^n$ supported on
$S = \{i_0 < i_1 < \cdots < i_{m-1}\}$. -/
def polycyclicRepVec {n : ℕ} (S : Finset (Fin n)) (D : Fin S.card → ℕ) (ξ : Fˣ)
    (k : (j : Fin S.card) → Fin (D j)) : Fin n → F :=
  fun i ↦ by
    classical
    exact if hi : i ∈ S then (ξ ^ (k ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) : ℕ) : F) else 0

theorem polycyclicRepVec_apply_of_mem {n : ℕ} (S : Finset (Fin n)) (D : Fin S.card → ℕ)
    (ξ : Fˣ) (k : (j : Fin S.card) → Fin (D j)) {i : Fin n} (hi : i ∈ S) :
    polycyclicRepVec (F := F) S D ξ k i =
      (ξ ^ (k ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) : ℕ) : F) := by
  dsimp [polycyclicRepVec]
  simp [hi]

theorem polycyclicRepVec_apply_of_notMem {n : ℕ} (S : Finset (Fin n)) (D : Fin S.card → ℕ)
    (ξ : Fˣ) (k : (j : Fin S.card) → Fin (D j)) {i : Fin n} (hi : i ∉ S) :
    polycyclicRepVec (F := F) S D ξ k i = 0 := by
  dsimp [polycyclicRepVec]
  simp [hi]

theorem polycyclicRepVec_ne_zero_iff {n : ℕ} (S : Finset (Fin n)) (D : Fin S.card → ℕ)
    (ξ : Fˣ) (k : (j : Fin S.card) → Fin (D j)) (i : Fin n) :
    polycyclicRepVec (F := F) S D ξ k i ≠ 0 ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · rw [polycyclicRepVec_apply_of_mem S D ξ k hi]
    simp [hi, Units.ne_zero]
  · rw [polycyclicRepVec_apply_of_notMem S D ξ k hi]
    simp [hi]

/-- Given any support $S \subseteq \mathrm{Fin}\ n$ ($n \ge 1$) sorted as
$i_0 < i_1 < \cdots < i_{m-1}$ (`idx := S.orderIsoOfFin rfl`), under $\sigma(a) = a^{p^r}$ with
$|F^\times| = q - 1 > 0$, $\gcd(p, q - 1) = 1$, and primitive $\xi \in F^\times$, let
$L_j = \mathrm{lcm}_{u < j} \frac{q - 1}{\gcd([n - i_u]_r, q - 1)}$ and
$D_j = \gcd(L_j \cdot [n - i_j]_r, q - 1)$. Then every $\vec{a} \in F^n$ supported on $S$ is
Hamming $(n, \sigma)$-equivalent to a unique representative `polycyclicRepVec S D ξ k` with
$0 \le k_j < D_j$. -/
theorem existsUnique_hammingPolycyclicEquiv_rep [DecidableEq F] [Fintype Fˣ] {q p r n : ℕ}
    [NeZero n] (S : Finset (Fin n)) (hcard : Fintype.card Fˣ = q - 1) (hq : 1 < q)
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q - 1))
    {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) (horder : orderOf ξ = q - 1)
    {a : Fin n → F} (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S) :
    let idx := S.orderIsoOfFin rfl
    let B : Fin S.card → ℕ := fun j ↦ qInt p r (n - (idx j : ℕ))
    let D : Fin S.card → ℕ := fun j ↦ polycyclicRepBound (q - 1) S.card B j
    ∃! k : (j : Fin S.card) → Fin (D j),
      IsHammingPolycyclicEquiv σ (polycyclicRepVec S D ξ k) a := by
  intro idx B D
  have hM : 0 < q - 1 := by omega
  let A : Fin S.card → ℕ := fun j ↦ p ^ (r * (idx j : ℕ)) * B j
  have hgcd_eq : ∀ j : Fin S.card, Nat.gcd (A j) (q - 1) = Nat.gcd (B j) (q - 1) := fun j ↦
    (hcop.pow_left (r * (idx j : ℕ))).gcd_mul_left_cancel (B j)
  have hL_eq : ∀ u : ℕ,
      polycyclicCumLcm (q - 1) S.card A u = polycyclicCumLcm (q - 1) S.card B u := fun u ↦ by
    dsimp [polycyclicCumLcm]
    congr 1; ext v
    split_ifs with hv
    · rw [hgcd_eq ⟨v, hv⟩]
    · rfl
  have hD_eq : ∀ j : Fin S.card, polycyclicRepBound (q - 1) S.card A j = D j := fun j ↦ by
    dsimp [D, polycyclicRepBound, A]
    rw [hL_eq (j : ℕ), mul_left_comm]
    exact (hcop.pow_left (r * (idx j : ℕ))).gcd_mul_left_cancel _
  let e : ((j : Fin S.card) → Fin (D j)) ≃
      ((j : Fin S.card) → Fin (polycyclicRepBound (q - 1) S.card A j)) :=
    Equiv.piCongrRight fun j ↦ finCongr (hD_eq j).symm
  have hbijA := cyclicPi_coset_bijective hcard hM horder S.card A
  have hbij : Function.Bijective (fun k : (j : Fin S.card) → Fin (D j) ↦
      (QuotientGroup.mk (fun j : Fin S.card ↦ ξ ^ (k j : ℕ)) :
        (Fin S.card → Fˣ) ⧸ Subgroup.zpowers (fun j : Fin S.card ↦ ξ ^ A j))) := by
    simpa [e, Fin.val_cast] using hbijA.comp e.bijective
  let φ : (S → Fˣ) ≃* (Fin S.card → Fˣ) :=
    { toFun := fun f j ↦ f (idx j)
      invFun := fun g i ↦ g (idx.symm i)
      left_inv := fun f ↦ funext fun i ↦ by simp
      right_inv := fun g ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  have hgen : φ (polycyclicNormHom σ S ξ) = fun j ↦ ξ ^ A j := by
    ext j
    simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, coe_polycyclicNormHom,
      Units.val_pow_eq_pow_val]
    rw [iterate_frobeniusPow σ hσ, normPower_frobeniusPow_eq_pow_qInt σ hσ, ← pow_mul]
  have hRep_img : ∀ k : (j : Fin S.card) → Fin (D j),
      φ (supportUnits S (polycyclicRepVec S D ξ k)
        (polycyclicRepVec_ne_zero_iff S D ξ k)) = fun j ↦ ξ ^ (k j : ℕ) := fun k ↦ by
    ext j
    simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, coe_supportUnits, Units.val_pow_eq_pow_val]
    dsimp [polycyclicRepVec]
    simp only [(idx j).2]
    change (ξ ^ (k (idx.symm (idx j)) : ℕ) : F) = (ξ ^ (k j : ℕ) : F)
    rw [idx.symm_apply_apply]
  have hequiv_iff : ∀ k : (j : Fin S.card) → Fin (D j),
      IsHammingPolycyclicEquiv σ (polycyclicRepVec S D ξ k) a ↔
        (QuotientGroup.mk (fun j : Fin S.card ↦ ξ ^ (k j : ℕ)) :
          (Fin S.card → Fˣ) ⧸ Subgroup.zpowers (fun j : Fin S.card ↦ ξ ^ A j)) =
          QuotientGroup.mk (φ (supportUnits S a ha)) := fun k ↦ by
    rw [QuotientGroup.eq,
      (isHammingPolycyclicEquiv_tfae σ S (polycyclicRepVec_ne_zero_iff S D ξ k) ha hξ).2.2.2,
      hammingPolycyclicSubgroup, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmap := congrArg φ ht
      rw [map_zpow, hgen, map_mul, map_inv, hRep_img k] at hmap
      exact hmap
    · rintro ⟨t, ht⟩
      refine ⟨t, φ.injective ?_⟩
      rw [map_zpow, hgen, map_mul, map_inv, hRep_img k]
      exact ht
  simp_rw [hequiv_iff]
  exact hbij.existsUnique (QuotientGroup.mk (φ (supportUnits S a ha)))

/-- Over any field $F$ with $|F^\times| = 7$, $\sigma(x) = x^2$, primitive element $\xi \in
F^\times$, length $n = 6$, and support $S = \{0, 1, 2\}$ ($m = 3$), `hammingPolycyclicClassCount 8
2 1 6 S` equals $49$, whereas $d = \gcd(\gcd(7 / d_0, 7 / d_1), 7 / d_2) = 1$, $d d_0 d_1 d_2 = 7$,
$(\xi^2, 1, 1, 0, 0, 0)$ is not Hamming $(6, \sigma)$-equivalent to $(\xi^{k_0 + h [6]_1},
\xi^{k_1}, \xi^{k_2}, 0, 0, 0)$ for $k_j \le \gcd(6 - j, 7)$ and $h < d$, and
$(1, 1, \xi, 0, 0, 0)$ is not equivalent to any such vector for $k_j < d_j$ and $h < d$. -/
theorem cor4_21_paper_formula_fails [DecidableEq F] [Fintype Fˣ]
    (hcard : Fintype.card Fˣ = 7) (hσ : ∀ x : F, σ x = x ^ 2)
    {ξ : Fˣ} (horder : orderOf ξ = 7) :
    let S : Finset (Fin 6) := {0, 1, 2}
    let d₀ := Nat.gcd (qInt 2 1 6) 7
    let d₁ := Nat.gcd (qInt 2 1 5) 7
    let d₂ := Nat.gcd (qInt 2 1 4) 7
    let d := Nat.gcd (Nat.gcd (7 / d₀) (7 / d₁)) (7 / d₂)
    hammingPolycyclicClassCount 8 2 1 6 S = 49 ∧
      d = 1 ∧
      d * (d₀ * d₁ * d₂) = 7 ∧
      (∃ a : Fin 6 → F, (∀ i, a i ≠ 0 ↔ i ∈ S) ∧
        ∀ k₀ k₁ k₂ h : ℕ, k₀ ≤ Nat.gcd 6 7 → k₁ ≤ Nat.gcd 5 7 → k₂ ≤ Nat.gcd 4 7 → h < d →
          let b : Fin 6 → F := fun i ↦
            if (i : ℕ) = 0 then ((ξ ^ (k₀ + h * qInt 2 1 6) : Fˣ) : F)
            else if (i : ℕ) = 1 then ((ξ ^ k₁ : Fˣ) : F)
            else if (i : ℕ) = 2 then ((ξ ^ k₂ : Fˣ) : F) else 0
          ¬ IsHammingPolycyclicEquiv σ a b) ∧
      (∃ a' : Fin 6 → F, (∀ i, a' i ≠ 0 ↔ i ∈ S) ∧
        ∀ (k₀ : Fin d₀) (k₁ : Fin d₁) (k₂ : Fin d₂) (h : Fin d),
          let b : Fin 6 → F := fun i ↦
            if (i : ℕ) = 0 then ((ξ ^ ((k₀ : ℕ) + (h : ℕ) * qInt 2 1 6) : Fˣ) : F)
            else if (i : ℕ) = 1 then ((ξ ^ (k₁ : ℕ) : Fˣ) : F)
            else if (i : ℕ) = 2 then ((ξ ^ (k₂ : ℕ) : Fˣ) : F) else 0
          ¬ IsHammingPolycyclicEquiv σ a' b) := by
  intro S d₀ d₁ d₂ d
  have hcount : hammingPolycyclicClassCount 8 2 1 6 S = 49 := by decide
  have hd_eq : d = 1 := by decide
  have hprod_eq : d * (d₀ * d₁ * d₂) = 7 := by decide
  have hpow7 : ∀ α : Fˣ, α ^ 7 = 1 := fun α ↦ by
    have h := pow_card_eq_one (x := α)
    rwa [hcard] at h
  have hpow63 : ∀ α : Fˣ, α ^ 63 = 1 := fun α ↦ by
    calc α ^ 63 = (α ^ 7) ^ 9 := pow_mul α 7 9
      _ = 1 := by rw [hpow7 α, one_pow]
  have hξ_ne_one : ξ ≠ 1 := fun h ↦ by
    rw [h, orderOf_one] at horder; omega
  have hξ_sq_ne_one : ξ ^ 2 ≠ 1 := fun h ↦ by
    have hdvd : 7 ∣ 2 := horder ▸ orderOf_dvd_of_pow_eq_one h
    omega
  have hξ_sq_ne_ξ : ξ ^ 2 ≠ ξ := fun h ↦ by
    have h1 : ξ ^ 1 * ξ = ξ ^ 1 * 1 := by simpa [sq] using h
    exact hξ_ne_one (mul_left_cancel h1)
  have hσ_pr : ∀ x : F, σ x = x ^ (2 ^ 1) := by simpa using hσ
  refine ⟨hcount, hd_eq, hprod_eq, ?_, ?_⟩
  · let a : Fin 6 → F := fun i ↦
      if (i : ℕ) = 0 then ((ξ ^ 2 : Fˣ) : F)
      else if (i : ℕ) = 1 then 1
      else if (i : ℕ) = 2 then 1 else 0
    refine ⟨a, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [a, S, Units.ne_zero]
    · intro k₀ k₁ k₂ h hk0 hk1 hk2 hh b heq
      obtain ⟨α, hcoord⟩ := (isHammingPolycyclicEquiv_iff_forall_coord σ a b).mp heq
      have h0 := hcoord 0
      change a 0 * normPower σ 0 ((σ : F → F)^[(0 : ℕ)] (α : F)) (6 - (0 : ℕ)) = b 0 at h0
      have hh0 : h = 0 := by omega
      have hnorm6 : normPower σ 0 (α : F) 6 = 1 := by
        rw [normPower_frobeniusPow_eq_pow_qInt σ hσ_pr]
        change (α : F) ^ 63 = 1
        have h' := congrArg Units.val (hpow63 α)
        simpa using h'
      have hk0_le : k₀ ≤ 1 := le_trans hk0 (by decide)
      have ha0 : a 0 = ((ξ ^ 2 : Fˣ) : F) := by simp [a]
      have hb0 : b 0 = ((ξ ^ k₀ : Fˣ) : F) := by simp [b, hh0]
      simp only [Function.iterate_zero_apply, Nat.sub_zero] at h0
      rw [ha0, hb0, hnorm6, mul_one] at h0
      have h0u : ξ ^ 2 = ξ ^ k₀ := Units.ext h0
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk0_le with hk | hk
      · subst hk; simp only [pow_zero] at h0u; exact hξ_sq_ne_one h0u
      · subst hk; simp only [pow_one] at h0u; exact hξ_sq_ne_ξ h0u
  · let a' : Fin 6 → F := fun i ↦
      if (i : ℕ) = 0 then 1
      else if (i : ℕ) = 1 then 1
      else if (i : ℕ) = 2 then (ξ : F) else 0
    refine ⟨a', fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [a', S, Units.ne_zero]
    · intro k₀ k₁ k₂ h b heq
      obtain ⟨α, hcoord⟩ := (isHammingPolycyclicEquiv_iff_forall_coord σ a' b).mp heq
      have h1 := hcoord 1
      have h2 := hcoord 2
      change a' 1 * normPower σ 0 ((σ : F → F)^[(1 : ℕ)] (α : F)) (6 - (1 : ℕ)) = b 1 at h1
      change a' 2 * normPower σ 0 ((σ : F → F)^[(2 : ℕ)] (α : F)) (6 - (2 : ℕ)) = b 2 at h2
      have hk10 : (k₁ : ℕ) = 0 := by
        have hlt := k₁.isLt
        have hd1 : d₁ = 1 := by decide
        omega
      have hk20 : (k₂ : ℕ) = 0 := by
        have hlt := k₂.isLt
        have hd2 : d₂ = 1 := by decide
        omega
      have hnorm5 : normPower σ 0 ((σ : F → F)^[1] (α : F)) 5 = (α : F) ^ 62 := by
        rw [iterate_frobeniusPow σ hσ_pr, normPower_frobeniusPow_eq_pow_qInt σ hσ_pr, ← pow_mul]
        have hq5 : 2 ^ (1 * 1) * qInt 2 1 5 = 62 := by decide
        rw [hq5]
      have hα62 : (α : F) ^ 62 = 1 := by
        have ha1 : a' 1 = 1 := by simp [a']
        have hb1 : b 1 = 1 := by simp [b, hk10]
        rw [ha1, hb1, one_mul, show (6 - (1 : ℕ) : ℕ) = 5 from rfl, hnorm5] at h1
        exact h1
      have hα1 : α = 1 := by
        have hpow62 : α ^ 62 = 1 := Units.ext hα62
        have hmul : α ^ 63 = α ^ 62 * α := pow_succ α 62
        rw [hpow63 α, hpow62, one_mul] at hmul
        exact hmul.symm
      have hnorm4 : normPower σ 0 ((σ : F → F)^[2] (α : F)) 4 = 1 := by
        simp [hα1, iterate_map_one]
      have ha2 : a' 2 = (ξ : F) := by simp [a']
      have hb2 : b 2 = 1 := by simp [b, hk20]
      rw [ha2, hb2, show (6 - (2 : ℕ) : ℕ) = 4 from rfl, hnorm4, mul_one] at h2
      exact hξ_ne_one (Units.ext h2)

end HammingPolycyclicEquivalence

end Papers.arxiv_2507_17571
