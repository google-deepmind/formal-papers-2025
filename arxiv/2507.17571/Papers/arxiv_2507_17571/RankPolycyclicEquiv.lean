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

public import Papers.arxiv_2507_17571.HammingPolycyclicEquiv
public import Papers.arxiv_2507_17571.RankTrinomialEquiv

import Mathlib.GroupTheory.Coset.Card

/-!
# Rank Equivalence of General Skew Polycyclic Codes

This module formalizes rank $(n, \sigma, F_0)$-equivalence of general skew polycyclic codes over
subfields $F_0 \subseteq F$ (including the fixed subfield $F^\sigma$), iterated right greatest
common divisor characterizations, orbit counting, and sharp $(m, n')$-coset representative bounds
from the rank-metric portion of Section 4.3 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin,
*Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

- `IsRankPolycyclicEquiv`, `isEquivalence_isRankPolycyclicEquiv`,
  `isRightSkewPolycyclicCode_map_of_isRankPolycyclicEquiv`,
  `ne_zero_iff_of_isRankPolycyclicEquiv`, `hammingWeight_eq_of_isRankPolycyclicEquiv`:
  rank $(n, \sigma, F_0)$-equivalence, code transport, and support invariance.
- `rankPolycyclicSubgroup`, `rankPolycyclicClassCount`, `isRankPolycyclicEquiv_tfae`,
  `card_quotient_rankPolycyclicSubgroup`: cyclic subgroup characterizations and orbit counts.
- `rgcdList`, `rightDvd_rgcdList_iff`, `skewEval_rgcdList_eq_zero_iff`,
  `fixedRankPolycyclicClassCount`, `isRankPolycyclicEquiv_fixedSubfield_tfae`,
  `card_quotient_rankPolycyclicSubgroup_fixedSubfield`: fixed-subfield iterated right-gcd
  characterizations and orbit counts.
- `isRankPolycyclicEquiv_ones_iff`, `existsUnique_rankPolycyclicEquiv_rep`,
  `cor4_25_paper_formula_fails`: equivalence to $\vec{1}_S$ and unique coset representatives.

## Source correspondence

- Definition 4.22 (`Version_2.tex:1992-2003`): `IsRankPolycyclicEquiv`,
  `IsRankPolycyclicEquiv.exists_norm`, `isRankPolycyclicEquiv_iff_exists_norm`,
  `isEquivalence_isRankPolycyclicEquiv`, `IsRankPolycyclicEquiv.isHammingPolycyclicEquiv`,
  `ne_zero_iff_of_isRankPolycyclicEquiv`, `hammingWeight_eq_of_isRankPolycyclicEquiv`,
  `isRightSkewPolycyclicCode_map_of_isRankPolycyclicEquiv`,
  `isRankPolycyclicEquiv_constacyclicVec_iff`, `isRankPolycyclicEquiv_trinomialVec_iff`,
  `isRankPolycyclicEquiv_id_iff`.
- Theorem 4.23 (`Version_2.tex:2004-2031`): `rankPolycyclicSubgroup`, `rankPolycyclicClassCount`,
  `isRankPolycyclicEquiv_tfae`, `card_quotient_rankPolycyclicSubgroup`.
- Corollary 4.24 (`Version_2.tex:2034-2065`): `rgcdList`, `rightDvd_rgcdList_iff`,
  `skewEval_rgcdList_eq_zero_iff`, `fixedRankPolycyclicClassCount`,
  `isRankPolycyclicEquiv_fixedSubfield_tfae`, `card_quotient_rankPolycyclicSubgroup_fixedSubfield`.
- Corollary 4.25 (`Version_2.tex:2068-2075`): `isRankPolycyclicEquiv_ones_iff`,
  `existsUnique_rankPolycyclicEquiv_rep`, `cor4_25_paper_formula_fails`.

## Formalization Notes

- Corollary 4.25(2) (`Version_2.tex:2072-2075`): for $n' > 1$ or support size $m \ge 3$, the stated
  exponent ranges undercount rank-equivalence classes (`cor4_25_paper_formula_fails`); the sharp
  bounds $D_j = n' \cdot \gcd(L_j' [n - i_j]_r, q' - 1)$ are proved in
  `existsUnique_rankPolycyclicEquiv_rep`.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

section RankPolycyclicEquivalence

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Given $n \ge 1$ and a subfield $F_0 \subseteq F$, two vectors $\vec{a}, \vec{b} \in F^n$ are
*rank $(n, \sigma, F_0)$-equivalent* if there exists $\alpha \in F_0^\times$ such that
$f(x) \mapsto f(\alpha x)$ induces an $F$-morphism isometry between the Petit quotients modulo
$x^n - \vec{b}(x)$ and $x^n - \vec{a}(x)$ with respect to `rankDist F₀`. -/
def IsRankPolycyclicEquiv {n : ℕ} [NeZero n] (F₀ : Subfield F) (a b : Fin n → F) : Prop :=
  ∃ α : F₀ˣ, IsScalePetitIso σ (rankDist F₀) a b (subfieldUnitsHom F₀ α)

/-- Forward coordinatewise skew norm-power condition extracted unconditionally from
`IsRankPolycyclicEquiv`. -/
theorem IsRankPolycyclicEquiv.exists_norm {n : ℕ} [NeZero n] {F₀ : Subfield F}
    {a b : Fin n → F} (h : IsRankPolycyclicEquiv σ F₀ a b) :
    ∃ α : F₀ˣ, ∀ i : Fin n,
      a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) = b i := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α, hα.forall_coord⟩

/-- Characterization of `IsRankPolycyclicEquiv` via coordinatewise skew norm powers for any
$\sigma$-invariant subfield $F_0 \subseteq F$ (automatic on finite fields). -/
theorem isRankPolycyclicEquiv_iff_exists_norm {n : ℕ} [NeZero n] {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) (a b : Fin n → F) :
    IsRankPolycyclicEquiv σ F₀ a b ↔
      ∃ α : F₀ˣ, ∀ i : Fin n,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) = b i :=
  ⟨fun h ↦ h.exists_norm, fun ⟨α, h⟩ ↦ ⟨α, (isScalePetitIso_rank_of_invariant σ hσF₀ a b α).mpr h⟩⟩

/-- `IsRankPolycyclicEquiv σ F₀` is an equivalence relation on $F^n$. -/
theorem isEquivalence_isRankPolycyclicEquiv {n : ℕ} [NeZero n] (F₀ : Subfield F) :
    Equivalence (IsRankPolycyclicEquiv σ (n := n) F₀) where
  refl a := ⟨1, by simpa using isScalePetitIso_refl σ (rankDist F₀) a⟩
  symm := fun ⟨α, hα⟩ ↦ ⟨α⁻¹, by simpa using isScalePetitIso_symm σ hα⟩
  trans := fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α * β, by simpa using isScalePetitIso_trans σ hα hβ⟩

/-- Every rank $(n, \sigma, F_0)$-equivalence is also a Hamming $(n, \sigma)$-equivalence. -/
theorem IsRankPolycyclicEquiv.isHammingPolycyclicEquiv [DecidableEq F] {n : ℕ} [NeZero n]
    {F₀ : Subfield F} {a b : Fin n → F} (h : IsRankPolycyclicEquiv σ F₀ a b) :
    IsHammingPolycyclicEquiv σ a b := by
  obtain ⟨α, hcoord⟩ := h.exists_norm
  exact (isHammingPolycyclicEquiv_iff_forall_coord σ a b).mpr ⟨subfieldUnitsHom F₀ α, hcoord⟩

/-- Rank $(n, \sigma, F_0)$-equivalent vectors vanish at the exact same coordinates. -/
theorem ne_zero_iff_of_isRankPolycyclicEquiv {n : ℕ} [NeZero n] {F₀ : Subfield F}
    {a b : Fin n → F} (hab : IsRankPolycyclicEquiv σ F₀ a b) (i : Fin n) :
    a i ≠ 0 ↔ b i ≠ 0 := by
  obtain ⟨α, hcoord⟩ := hab.exists_norm
  have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
  have hiter : ∀ t : ℕ, (σ : F → F)^[t] ((α : F₀) : F) ≠ 0 := fun t ↦ by
    induction t with
    | zero => exact hα0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact fun hz ↦ ih (σ.toRingHom.injective (hz.trans (map_zero σ).symm))
  have hn : normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) ≠ 0 :=
    normPower_ne_zero σ (hiter (i : ℕ)) (n - (i : ℕ))
  rw [← hcoord i, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨h, hn⟩, fun h ↦ h.1⟩

/-- Rank $(n, \sigma, F_0)$-equivalent vectors have equal Hamming weight. -/
theorem hammingWeight_eq_of_isRankPolycyclicEquiv [DecidableEq F] {n : ℕ} [NeZero n]
    {F₀ : Subfield F} {a b : Fin n → F} (hab : IsRankPolycyclicEquiv σ F₀ a b) :
    hammingWeight a = hammingWeight b :=
  hammingWeight_eq_of_isHammingPolycyclicEquiv σ hab.isHammingPolycyclicEquiv

/-- Every rank $(n, \sigma, F_0)$-equivalence between $\vec{a}$ and $\vec{b}$ (over a
$\sigma$-invariant subfield $F_0 \subseteq F$) transports any right skew
$(\sigma, \vec{b})$-polycyclic code onto a rank-equivalent right skew $(\sigma, \vec{a})$-polycyclic
code of equal dimension and equal minimum rank distance over $F_0$. -/
theorem isRightSkewPolycyclicCode_map_of_isRankPolycyclicEquiv {n : ℕ} [NeZero n]
    {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) {a b : Fin n → F}
    (hab : IsRankPolycyclicEquiv σ F₀ a b) {C : Submodule F (Fin n → F)}
    (hC : IsRightSkewPolycyclicCode σ b C) :
    ∃ α : F₀ˣ,
      let α' := subfieldUnitsHom F₀ α
      let C' := C.map (schurNormPowerEquiv σ n α').toLinearMap
      IsRightSkewPolycyclicCode σ a C' ∧ IsRankEquivalentCode F₀ C' C ∧
        minRankDist F₀ C' = minRankDist F₀ C ∧ Module.finrank F C' = Module.finrank F C := by
  obtain ⟨α, hcoord⟩ := hab.exists_norm
  have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
  have hscale := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα0 a b).mpr hcoord
  exact ⟨α, isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hσF₀ α hscale hC⟩

/-- Specialization of rank $(n, \sigma, F_0)$-equivalence to skew constacyclic vectors. -/
theorem isRankPolycyclicEquiv_constacyclicVec_iff {n : ℕ} [NeZero n] {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) (lam mu : F) :
    IsRankPolycyclicEquiv σ F₀ (constacyclicVec n lam) (constacyclicVec n mu) ↔
      ∃ α : F₀ˣ, lam * normPower σ 0 ((α : F₀) : F) n = mu := by
  rw [isRankPolycyclicEquiv_iff_exists_norm σ hσF₀]
  refine exists_congr fun α ↦ ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := h ⟨0, NeZero.pos n⟩
    simpa [constacyclicVec_apply] using h0
  · simp only [constacyclicVec_apply]
    split_ifs with hi
    · rw [hi]; simpa using h
    · exact zero_mul _

/-- Specialization of rank $(n, \sigma, F_0)$-equivalence to skew $(\ell, \sigma)$-trinomial
vectors recovers `IsRankTrinomialEquiv`. -/
theorem isRankPolycyclicEquiv_trinomialVec_iff {n ℓ : ℕ} (F₀ : Subfield F)
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
    IsRankPolycyclicEquiv σ F₀
        (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F)) ↔
      IsRankTrinomialEquiv σ F₀ h0 hℓ a b :=
  Iff.rfl

/-- When $\sigma = \mathrm{id}$, rank $(n, \mathrm{id}, F_0)$-equivalence reduces to
$a_i \alpha^{n - i} = b_i$ for $\alpha \in F_0^\times$ and all $0 \le i < n$. -/
theorem isRankPolycyclicEquiv_id_iff {n : ℕ} [NeZero n] (F₀ : Subfield F) (a b : Fin n → F) :
    IsRankPolycyclicEquiv (AlgHom.id k F) F₀ a b ↔
      ∃ α : F₀ˣ, ∀ i : Fin n, a i * ((α : F₀) : F) ^ (n - (i : ℕ)) = b i := by
  have hinv : ∀ x ∈ F₀, (AlgHom.id k F) x ∈ F₀ := fun x hx ↦ hx
  rw [isRankPolycyclicEquiv_iff_exists_norm _ hinv]
  refine exists_congr fun α ↦ forall_congr' fun i ↦ ?_
  have hiter : ((AlgHom.id k F : F → F)^[(i : ℕ)]) ((α : F₀) : F) = ((α : F₀) : F) :=
    congrFun (Function.iterate_id (i : ℕ)) ((α : F₀) : F)
  rw [hiter, normPower_of_fixed (AlgHom.id k F) rfl]

/-- The cyclic subgroup $H_{n, F_0} \le (S \to F^\times)$ generated by
$(N_{n-i}^\sigma(\sigma^i(\zeta)))_{i \in S}$ for $\zeta \in F_0^\times$. -/
def rankPolycyclicSubgroup {n : ℕ} (F₀ : Subfield F) (S : Finset (Fin n)) (ζ : F₀ˣ) :
    Subgroup (S → Fˣ) :=
  Subgroup.zpowers (polycyclicNormHom σ S (subfieldUnitsHom F₀ ζ))

/-- Closed-form number of rank $(n, \sigma, \mathbb{F}_{q'})$-equivalence classes on support $S$
of cardinality $m = |S|$ over $\mathbb{F}_q$ relative to a subfield $\mathbb{F}_{q'}$ with
$\sigma(a) = a^{p^r}$:
$$N_{(n, \sigma, \mathbb{F}_{q'})} =
  \frac{(q - 1)^m}{\mathrm{lcm}_{j \in S}\!\left(\frac{q' - 1}{\gcd([n - j]_r, q' - 1)}\right)}.$$
-/
def rankPolycyclicClassCount (q q' p r n : ℕ) {n' : ℕ} (S : Finset (Fin n')) : ℕ :=
  (q - 1) ^ S.card /
    S.lcm (fun j ↦ (q' - 1) / Nat.gcd (qInt p r (n - (j : ℕ))) (q' - 1))

/-- Equivalent characterizations of `IsRankPolycyclicEquiv σ F₀ a b` for vectors $\vec{a}, \vec{b}
\in F^n$ ($n \ge 1$) with common nonzero support $S \subseteq \mathrm{Fin}\ n$, a $\sigma$-invariant
subfield $F_0 \subseteq F$, and generator $\zeta$ of $F_0^\times$: coordinatewise norm-power scaling
on $S$, polynomial scaling of `modulusPoly`, orbit equality under `polycyclicNormHom`, and coset
membership in `rankPolycyclicSubgroup`. -/
theorem isRankPolycyclicEquiv_tfae {n : ℕ} [NeZero n] {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) (S : Finset (Fin n)) {a b : Fin n → F}
    (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S) (hb : ∀ i : Fin n, b i ≠ 0 ↔ i ∈ S)
    {ζ : F₀ˣ} (hζ : Subgroup.zpowers ζ = ⊤) :
    (IsRankPolycyclicEquiv σ F₀ a b ↔
      ∃ α : F₀ˣ, ∀ i ∈ S,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) = b i) ∧
    (IsRankPolycyclicEquiv σ F₀ a b ↔
      ∃ α : F₀ˣ,
        scaleSkewPoly σ ((α : F₀) : F) (modulusPoly σ b) =
          C (normPower σ 0 ((α : F₀) : F) n) * modulusPoly σ a) ∧
    (IsRankPolycyclicEquiv σ F₀ a b ↔
      ∃ α : F₀ˣ,
        supportUnits S a ha * polycyclicNormHom σ S (subfieldUnitsHom F₀ α) =
          supportUnits S b hb) ∧
    (IsRankPolycyclicEquiv σ F₀ a b ↔
      (supportUnits S a ha)⁻¹ * supportUnits S b hb ∈ rankPolycyclicSubgroup σ F₀ S ζ) := by
  have h12 : IsRankPolycyclicEquiv σ F₀ a b ↔
      ∃ α : F₀ˣ, ∀ i ∈ S,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) = b i := by
    rw [isRankPolycyclicEquiv_iff_exists_norm σ hσF₀]
    refine exists_congr fun α ↦ ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
    by_cases hi : i ∈ S
    · exact h i hi
    · rw [not_not.mp ((ha i).not.mpr hi), not_not.mp ((hb i).not.mpr hi), zero_mul]
  have h13 : IsRankPolycyclicEquiv σ F₀ a b ↔
      ∃ α : F₀ˣ,
        supportUnits S a ha * polycyclicNormHom σ S (subfieldUnitsHom F₀ α) =
          supportUnits S b hb := by
    rw [h12]
    refine exists_congr fun α ↦ ⟨fun h ↦ by ext ⟨i, hi⟩; exact h i hi, fun h i hi ↦ ?_⟩
    simpa using congrArg (fun u : S → Fˣ ↦ (u ⟨i, hi⟩ : F)) h
  refine ⟨h12, ?_, h13, ?_⟩
  · rw [isRankPolycyclicEquiv_iff_exists_norm σ hσF₀]
    refine exists_congr fun α ↦ ?_
    have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
    exact (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα0 a b).symm
  · rw [h13, rankPolycyclicSubgroup]
    exact ⟨fun ⟨α, hα⟩ ↦ by
        rcases Subgroup.mem_zpowers_iff.mp (hζ ▸ Subgroup.mem_top α) with ⟨m, rfl⟩
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, ← map_zpow, ← hα,
          inv_mul_cancel_left]⟩,
      fun hmem ↦ by
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
        exact ⟨ζ ^ m, by rw [map_zpow, map_zpow, hm, mul_inv_cancel_left]⟩⟩

/-- When $\sigma(a) = a^{p^r}$, $|F^\times| = q - 1$, $\zeta \in F_0^\times$ has order $q' - 1 > 0$,
and $\gcd(p, q' - 1) = 1$, the quotient group $(S \to F^\times) \⧸ H_{n, F_0}$ has cardinality
`rankPolycyclicClassCount q q' p r n S`. -/
theorem card_quotient_rankPolycyclicSubgroup [Fintype Fˣ] {F₀ : Subfield F} {q q' p r n : ℕ}
    (S : Finset (Fin n)) (hcard : Fintype.card Fˣ = q - 1) (hq' : 1 < q')
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q' - 1))
    {ζ : F₀ˣ} (horder : orderOf (subfieldUnitsHom F₀ ζ) = q' - 1) :
    Nat.card ((S → Fˣ) ⧸ rankPolycyclicSubgroup σ F₀ S ζ) =
      rankPolycyclicClassCount q q' p r n S := by
  classical
  have hM : 0 < q' - 1 := by omega
  set ξ₀ := subfieldUnitsHom F₀ ζ
  have hord_gen : orderOf (polycyclicNormHom σ S ξ₀) =
      S.lcm (fun j ↦ (q' - 1) / Nat.gcd (qInt p r (n - (j : ℕ))) (q' - 1)) := by
    rw [orderOf_pi_finset]
    have hcoord_ord : ∀ i : S,
        orderOf (polycyclicNormHom σ S ξ₀ i) =
          (q' - 1) / Nat.gcd (qInt p r (n - (i.1 : ℕ))) (q' - 1) := fun i ↦ by
      have hgen : polycyclicNormHom σ S ξ₀ i =
          ξ₀ ^ (p ^ (r * (i.1 : ℕ)) * qInt p r (n - (i.1 : ℕ))) := by
        ext
        simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ, ← pow_mul,
          mul_comm (p ^ (r * (i.1 : ℕ)))]
      rw [hgen, orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder,
        (hcop.pow_left (r * (i.1 : ℕ))).gcd_mul_left_cancel (qInt p r (n - (i.1 : ℕ)))]
    simp_rw [hcoord_ord]
    exact Nat.dvd_antisymm (Finset.lcm_dvd fun i _ ↦ Finset.dvd_lcm i.2)
      (Finset.lcm_dvd fun j hj ↦ Finset.dvd_lcm (Finset.mem_univ (⟨j, hj⟩ : S)))
  have hcard_H : Nat.card (rankPolycyclicSubgroup σ F₀ S ζ) =
      orderOf (polycyclicNormHom σ S ξ₀) := Nat.card_zpowers _
  have hlag :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (rankPolycyclicSubgroup σ F₀ S ζ)
  have hcard_pi : Nat.card (S → Fˣ) = (q - 1) ^ S.card := by
    rw [Nat.card_pi, Nat.card_eq_fintype_card, hcard, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  rw [hcard_pi, hcard_H, hord_gen] at hlag
  dsimp [rankPolycyclicClassCount]
  rw [hlag, Nat.mul_div_left _ (by rw [← hord_gen, ← hcard_H]; exact Nat.card_pos)]

/-- Iterated greatest common right divisor $\mathrm{gcrd}(f_0, \ldots, f_{m-1})$ over a list of
skew polynomials (folding from the right with `rgcd` starting from `0`). -/
def rgcdList (L : List (SkewPoly σ)) : SkewPoly σ :=
  L.foldr rgcd 0

@[simp]
theorem rgcdList_nil : rgcdList σ [] = 0 := rfl

@[simp]
theorem rgcdList_cons (f : SkewPoly σ) (L : List (SkewPoly σ)) :
    rgcdList σ (f :: L) = rgcd f (rgcdList σ L) := rfl

/-- Universal right-divisor property of `rgcdList`: a skew polynomial $c$ right-divides
`rgcdList σ L` iff it right-divides every member of `L`. -/
theorem rightDvd_rgcdList_iff {c : SkewPoly σ} (L : List (SkewPoly σ)) :
    TauCeti.OreExtension.RightDvd c (rgcdList σ L) ↔
      ∀ p ∈ L, TauCeti.OreExtension.RightDvd c p := by
  induction L with
  | nil => simp [rightDvd_zero]
  | cons f L ih =>
    rw [rgcdList_cons]
    have hgcd := isRightGcd_rgcd f (rgcdList σ L)
    constructor
    · intro hc p hp
      rcases List.mem_cons.mp hp with rfl | hpL
      · exact hc.trans hgcd.rightDvd_left
      · exact (ih.mp (hc.trans hgcd.rightDvd_right)) p hpL
    · intro h
      exact hgcd.rightDvd_of_rightDvd
        (h f (List.mem_cons_self ..))
        (ih.mpr fun p hpL ↦ h p (List.mem_cons_of_mem f hpL))

/-- Right roots of `rgcdList σ L` are precisely common right roots of all members of `L`. -/
theorem skewEval_rgcdList_eq_zero_iff (α : F) (L : List (SkewPoly σ)) :
    skewEval α (rgcdList σ L) = 0 ↔ ∀ p ∈ L, skewEval α p = 0 := by
  rw [← rightDvd_X_sub_C_iff, rightDvd_rgcdList_iff]
  exact forall_congr' fun p ↦ imp_congr_right fun _ ↦ rightDvd_X_sub_C_iff

/-- Closed-form number of rank $(n, F^\sigma)$-equivalence classes over $\mathbb{F}_q$ with
fixed subfield $\mathbb{F}_{q_0} = F^\sigma$ on support $S$ of cardinality $m = |S|$:
$$N_{(n, F^\sigma)} =
  \frac{(q - 1)^m}{\mathrm{lcm}_{j \in S}\!\left(\frac{q_0 - 1}{\gcd(n - j, q_0 - 1)}\right)}.$$
-/
def fixedRankPolycyclicClassCount (q q₀ n : ℕ) {n' : ℕ} (S : Finset (Fin n')) : ℕ :=
  (q - 1) ^ S.card / S.lcm (fun j ↦ (q₀ - 1) / Nat.gcd (n - (j : ℕ)) (q₀ - 1))

/-- Over the fixed subfield `fixedSubfield σ`, for $\vec{a}, \vec{b} \in F^n$ ($n \ge 1$) with
common nonzero support $S \subseteq \mathrm{Fin}\ n$ and generator $\zeta$ of $(F^\sigma)^\times$,
`IsRankPolycyclicEquiv σ (fixedSubfield σ) a b` is equivalent to: existence of a common right root
$\alpha \in (F^\sigma)^\times$ of $\{a_i x^{n-i} - b_i \mid i \in S\}$, right-root membership in
`rgcdList` of those skew binomials or their monic normalizations, ordinary power equations
$a_i \alpha^{n - i} = b_i$ on $S$, and coset membership in `rankPolycyclicSubgroup`. -/
theorem isRankPolycyclicEquiv_fixedSubfield_tfae {n : ℕ} [NeZero n] (S : Finset (Fin n))
    {a b : Fin n → F} (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S)
    (hb : ∀ i : Fin n, b i ≠ 0 ↔ i ∈ S) {ζ : (fixedSubfield σ)ˣ} (hζ : Subgroup.zpowers ζ = ⊤) :
    (IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ, ∀ i ∈ S,
        skewEval ((α : fixedSubfield σ) : F)
          (C (σ := σ) (δ := 0) (a i) * X ^ (n - (i : ℕ)) - C (b i)) = 0) ∧
    (IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcdList σ ((S.sort (· ≤ ·)).map fun i : Fin n ↦
            C (σ := σ) (δ := 0) (a i) * X ^ (n - (i : ℕ)) - C (b i))) = 0) ∧
    (IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcdList σ ((S.sort (· ≤ ·)).map fun i : Fin n ↦
            (X : SkewPoly σ) ^ (n - (i : ℕ)) - C (b i * (a i)⁻¹))) = 0) ∧
    (IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ, ∀ i ∈ S,
        a i * ((α : fixedSubfield σ) : F) ^ (n - (i : ℕ)) = b i) ∧
    (IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      (supportUnits S a ha)⁻¹ * supportUnits S b hb ∈
        rankPolycyclicSubgroup σ (fixedSubfield σ) S ζ) := by
  have htfae := isRankPolycyclicEquiv_tfae σ (fixedSubfield_invariant σ) S ha hb hζ
  have hpow_iff : IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ, ∀ i ∈ S,
        a i * ((α : fixedSubfield σ) : F) ^ (n - (i : ℕ)) = b i := by
    rw [htfae.1]
    refine exists_congr fun α ↦ forall₂_congr fun i _ ↦ ?_
    have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
      (α : fixedSubfield σ).2
    have hiter : (σ : F → F)^[(i : ℕ)] ((α : fixedSubfield σ) : F) =
        ((α : fixedSubfield σ) : F) := Function.iterate_fixed hfix (i : ℕ)
    rw [hiter, normPower_of_fixed σ hfix]
  have hroot_iff : IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ, ∀ i ∈ S,
        skewEval ((α : fixedSubfield σ) : F)
          (C (σ := σ) (δ := 0) (a i) * X ^ (n - (i : ℕ)) - C (b i)) = 0 := by
    rw [hpow_iff]
    refine exists_congr fun α ↦ forall₂_congr fun i _ ↦ ?_
    have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
      (α : fixedSubfield σ).2
    rw [skewEval_C_mul_X_pow_sub_C_of_fixed σ hfix, sub_eq_zero]
  have hrgcd1 : IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcdList σ ((S.sort (· ≤ ·)).map fun i : Fin n ↦
            C (σ := σ) (δ := 0) (a i) * X ^ (n - (i : ℕ)) - C (b i))) = 0 := by
    rw [hroot_iff]
    refine exists_congr fun α ↦ ?_
    rw [skewEval_rgcdList_eq_zero_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun h i hi ↦ h i ((Finset.mem_sort (· ≤ ·)).mp hi),
      fun h i hi ↦ h i ((Finset.mem_sort (· ≤ ·)).mpr hi)⟩
  have hrgcd2 : IsRankPolycyclicEquiv σ (fixedSubfield σ) a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcdList σ ((S.sort (· ≤ ·)).map fun i : Fin n ↦
            (X : SkewPoly σ) ^ (n - (i : ℕ)) - C (b i * (a i)⁻¹))) = 0 := by
    rw [hpow_iff]
    refine exists_congr fun α ↦ ?_
    have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
      (α : fixedSubfield σ).2
    rw [skewEval_rgcdList_eq_zero_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h i hi
      have hiS : i ∈ S := (Finset.mem_sort _).mp hi
      have h' := h i hiS
      have hai : a i ≠ 0 := (ha i).mpr hiS
      rw [map_sub, skewEval_X_pow, skewEval_C, normPower_of_fixed σ hfix, sub_eq_zero, ← h',
        mul_comm (a i), mul_assoc, mul_inv_cancel₀ hai, mul_one]
    · intro h i hiS
      have h' := h i ((Finset.mem_sort _).mpr hiS)
      have hai : a i ≠ 0 := (ha i).mpr hiS
      rw [map_sub, skewEval_X_pow, skewEval_C, normPower_of_fixed σ hfix, sub_eq_zero] at h'
      rw [h', mul_comm (a i), mul_assoc, inv_mul_cancel₀ hai, mul_one]
  exact ⟨hroot_iff, hrgcd1, hrgcd2, hpow_iff, htfae.2.2.2⟩

/-- For any endomorphism $\sigma : F \to_{\mathrm{Alg}} F$ on a finite field $F$ with
$|F^\times| = q - 1$ and generator $\zeta \in (F^\sigma)^\times$ of order $q_0 - 1 > 0$,
$|(S \to F^\times) \⧸ H_{n, F^\sigma}| = \mathrm{fixedRankPolycyclicClassCount}\ q\ q_0\ n\ S$. -/
theorem card_quotient_rankPolycyclicSubgroup_fixedSubfield [Fintype Fˣ] {q q₀ n : ℕ}
    (S : Finset (Fin n)) (hcard : Fintype.card Fˣ = q - 1) (hq₀ : 1 < q₀)
    {ζ : (fixedSubfield σ)ˣ}
    (horder : orderOf (subfieldUnitsHom (fixedSubfield σ) ζ) = q₀ - 1) :
    Nat.card ((S → Fˣ) ⧸ rankPolycyclicSubgroup σ (fixedSubfield σ) S ζ) =
      fixedRankPolycyclicClassCount q q₀ n S := by
  classical
  have hM : 0 < q₀ - 1 := by omega
  set ξ₀ := subfieldUnitsHom (fixedSubfield σ) ζ
  have hfix : σ (ξ₀ : F) = (ξ₀ : F) := (ζ : fixedSubfield σ).2
  have hord_gen : orderOf (polycyclicNormHom σ S ξ₀) =
      S.lcm (fun j ↦ (q₀ - 1) / Nat.gcd (n - (j : ℕ)) (q₀ - 1)) := by
    rw [orderOf_pi_finset]
    have hcoord_ord : ∀ i : S,
        orderOf (polycyclicNormHom σ S ξ₀ i) =
          (q₀ - 1) / Nat.gcd (n - (i.1 : ℕ)) (q₀ - 1) := fun i ↦ by
      have hgen : polycyclicNormHom σ S ξ₀ i = ξ₀ ^ (n - (i.1 : ℕ)) := by
        ext
        simp [Function.iterate_fixed hfix (i.1 : ℕ), normPower_of_fixed σ hfix]
      rw [hgen, orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder]
    simp_rw [hcoord_ord]
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ ↦ Finset.dvd_lcm i.2)
      (Finset.lcm_dvd fun j hj ↦ ?_)
    exact Finset.dvd_lcm (Finset.mem_univ (⟨j, hj⟩ : S))
  have hcard_H : Nat.card (rankPolycyclicSubgroup σ (fixedSubfield σ) S ζ) =
      orderOf (polycyclicNormHom σ S ξ₀) := Nat.card_zpowers _
  have hlag :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup
      (rankPolycyclicSubgroup σ (fixedSubfield σ) S ζ)
  have hcard_pi : Nat.card (S → Fˣ) = (q - 1) ^ S.card := by
    rw [Nat.card_pi, Nat.card_eq_fintype_card, hcard, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  rw [hcard_pi, hcard_H, hord_gen] at hlag
  dsimp [fixedRankPolycyclicClassCount]
  rw [hlag, Nat.mul_div_left]
  rw [← hord_gen, ← hcard_H]
  exact Nat.card_pos

/-- A vector $\vec{a} \in F^n$ with support $S$ is rank $(n, \sigma, F_0)$-equivalent to
`polycyclicOnesVec S` over a $\sigma$-invariant subfield $F_0 \subseteq F$ iff there exists
$\alpha \in F_0^\times$ such that $a_i N_{n-i}^\sigma(\sigma^i(\alpha)) = 1$ for all $i \in S$,
equivalently $\exists \beta \in F_0^\times, N_{n-i}^\sigma(\sigma^i(\beta)) = a_i$ for all
$i \in S$. -/
theorem isRankPolycyclicEquiv_ones_iff {n : ℕ} [NeZero n]
    {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) (S : Finset (Fin n))
    {a : Fin n → F} (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S) :
    (IsRankPolycyclicEquiv σ F₀ a (polycyclicOnesVec S) ↔
      ∃ α : F₀ˣ, ∀ i ∈ S,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) = 1) ∧
    (IsRankPolycyclicEquiv σ F₀ a (polycyclicOnesVec S) ↔
      ∃ β : F₀ˣ, ∀ i ∈ S,
        normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((β : F₀) : F)) (n - (i : ℕ)) = a i) := by
  classical
  have h1 : IsRankPolycyclicEquiv σ F₀ a (polycyclicOnesVec S) ↔
      ∃ α : F₀ˣ, ∀ i ∈ S,
        a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) = 1 := by
    rw [isRankPolycyclicEquiv_iff_exists_norm σ hσF₀]
    refine exists_congr fun α ↦ ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · simpa [polycyclicOnesVec_apply, hi] using h i
    · by_cases hi : i ∈ S
      · simpa [polycyclicOnesVec_apply, hi] using h i hi
      · have hai : a i = 0 := not_not.mp ((ha i).not.mpr hi)
        simp [polycyclicOnesVec_apply, hi, hai]
  refine ⟨h1, h1.trans ⟨?_, ?_⟩⟩
  · rintro ⟨α, hα⟩
    refine ⟨α⁻¹, fun i hi ↦ ?_⟩
    have hn0 : normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) ≠ 0 :=
      Units.ne_zero (normPowerUnitsHom σ (n - (i : ℕ)) (i : ℕ) (subfieldUnitsHom F₀ α))
    apply mul_right_cancel₀ hn0
    have hinv : (((α⁻¹ : F₀ˣ) : F₀) : F) = ((subfieldUnitsHom F₀ α⁻¹ : Fˣ) : F) := rfl
    rw [hinv, ← coe_subfieldUnitsHom F₀ α, ← normPower_mul, ← iterate_map_mul, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one, Units.val_one, iterate_map_one, normPower_one_arg]
    exact (hα i hi).symm
  · rintro ⟨β, hβ⟩
    refine ⟨β⁻¹, fun i hi ↦ ?_⟩
    have hinv : (((β⁻¹ : F₀ˣ) : F₀) : F) = ((subfieldUnitsHom F₀ β⁻¹ : Fˣ) : F) := rfl
    rw [← hβ i hi, hinv, ← coe_subfieldUnitsHom F₀ β, ← normPower_mul, ← iterate_map_mul,
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, iterate_map_one,
      normPower_one_arg]

/-- Given any support $S \subseteq \mathrm{Fin}\ n$ ($n \ge 1$) sorted as
$i_0 < i_1 < \cdots < i_{m-1}$ (`idx := S.orderIsoOfFin rfl`), a subfield $F_0 \subseteq F$
with $|F^\times| = q - 1$, $|F_0^\times| = q' - 1$ ($q' - 1 \mid q - 1$),
$n' = (q - 1) / (q' - 1)$, $\sigma(a) = a^{p^r}$ with $\gcd(p, q' - 1) = 1$, primitive element
$\xi \in F^\times$, and generator $\zeta \in F_0^\times$ satisfying $\zeta = \xi^{n'}$ in
$F^\times$, let $L_j' = \mathrm{lcm}_{u < j} \frac{q' - 1}{\gcd([n - i_u]_r, q' - 1)}$ and
$D_j = n' \cdot \gcd(L_j' \cdot [n - i_j]_r, q' - 1)$. Then every $\vec{a} \in F^n$ supported on
$S$ is rank $(n, \sigma, F_0)$-equivalent to a unique representative `polycyclicRepVec S D ξ k`
with $0 \le k_j < D_j$. -/
theorem existsUnique_rankPolycyclicEquiv_rep [Fintype Fˣ] {F₀ : Subfield F}
    {q q' p r n : ℕ} [NeZero n] (S : Finset (Fin n)) (hcard : Fintype.card Fˣ = q - 1)
    (hdvd : (q' - 1) ∣ (q - 1)) (hσ : ∀ a : F, σ a = a ^ (p ^ r))
    (hcop : Nat.Coprime p (q' - 1)) {ξ : Fˣ} (horder : orderOf ξ = q - 1)
    {ζ : F₀ˣ} (hζ : Subgroup.zpowers ζ = ⊤)
    (hζ_pow : subfieldUnitsHom F₀ ζ = ξ ^ ((q - 1) / (q' - 1)))
    {a : Fin n → F} (ha : ∀ i : Fin n, a i ≠ 0 ↔ i ∈ S) :
    let n' := (q - 1) / (q' - 1)
    let idx := S.orderIsoOfFin rfl
    let B : Fin S.card → ℕ := fun j ↦ qInt p r (n - (idx j : ℕ))
    let D : Fin S.card → ℕ := fun j ↦ n' * polycyclicRepBound (q' - 1) S.card B j
    ∃! k : (j : Fin S.card) → Fin (D j),
      IsRankPolycyclicEquiv σ F₀ (polycyclicRepVec S D ξ k) a := by
  intro n' idx B D
  have hσF₀ := forall_mem_subfield_of_frobeniusPow σ hσ F₀
  have hM : 0 < q - 1 := hcard ▸ Fintype.card_pos
  have hn'_mul : n' * (q' - 1) = q - 1 := Nat.div_mul_cancel hdvd
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at hn'_mul; omega
  let A : Fin S.card → ℕ := fun j ↦ n' * (p ^ (r * (idx j : ℕ)) * B j)
  have hgcd_eq : ∀ j : Fin S.card,
      Nat.gcd (A j) (q - 1) = n' * Nat.gcd (B j) (q' - 1) := fun j ↦ by
    dsimp [A]
    conv_lhs => rw [← hn'_mul, Nat.gcd_mul_left]
    congr 1
    exact (hcop.pow_left (r * (idx j : ℕ))).gcd_mul_left_cancel (B j)
  have hL_eq : ∀ u : ℕ,
      polycyclicCumLcm (q - 1) S.card A u = polycyclicCumLcm (q' - 1) S.card B u := fun u ↦ by
    rw [polycyclicCumLcm_def, polycyclicCumLcm_def]
    congr 1; ext v
    split_ifs with hv
    · rw [hgcd_eq ⟨v, hv⟩]
      conv_lhs => rw [← hn'_mul, Nat.mul_div_mul_left _ _ hn'_pos]
    · rfl
  have hD_eq : ∀ j : Fin S.card, polycyclicRepBound (q - 1) S.card A j = D j := fun j ↦ by
    dsimp only [D, A]
    rw [polycyclicRepBound_def, polycyclicRepBound_def]
    have hmul :
        polycyclicCumLcm (q' - 1) S.card B (j : ℕ) * (n' * (p ^ (r * (idx j : ℕ)) * B j)) =
          n' * (p ^ (r * (idx j : ℕ)) *
            (polycyclicCumLcm (q' - 1) S.card B (j : ℕ) * B j)) := by ring
    rw [hL_eq (j : ℕ), hmul]
    conv_lhs => rw [← hn'_mul, Nat.gcd_mul_left]
    congr 1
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
  have hζ_val : ((ζ : F₀) : F) = ((ξ ^ n' : Fˣ) : F) := by
    change ((ζ : F₀) : F) = ((ξ ^ ((q - 1) / (q' - 1)) : Fˣ) : F)
    rw [← coe_subfieldUnitsHom, hζ_pow]
  have hgen : φ (polycyclicNormHom σ S (subfieldUnitsHom F₀ ζ)) = fun j ↦ ξ ^ A j := by
    ext j
    simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, coe_polycyclicNormHom, coe_subfieldUnitsHom,
      Units.val_pow_eq_pow_val]
    rw [hζ_val, iterate_frobeniusPow σ hσ, normPower_frobeniusPow_eq_pow_qInt σ hσ]
    simp only [Units.val_pow_eq_pow_val, ← pow_mul]
    congr 1; dsimp [A]; ring
  have hRep_img : ∀ k : (j : Fin S.card) → Fin (D j),
      φ (supportUnits S (polycyclicRepVec S D ξ k)
        (polycyclicRepVec_ne_zero_iff S D ξ k)) = fun j ↦ ξ ^ (k j : ℕ) := fun k ↦ by
    ext j
    simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, coe_supportUnits, Units.val_pow_eq_pow_val]
    rw [polycyclicRepVec_apply_of_mem S D ξ k (idx j).2]
    change (ξ ^ (k (idx.symm (idx j)) : ℕ) : F) = (ξ ^ (k j : ℕ) : F)
    rw [idx.symm_apply_apply]
  have hequiv_iff : ∀ k : (j : Fin S.card) → Fin (D j),
      IsRankPolycyclicEquiv σ F₀ (polycyclicRepVec S D ξ k) a ↔
        (QuotientGroup.mk (fun j : Fin S.card ↦ ξ ^ (k j : ℕ)) :
          (Fin S.card → Fˣ) ⧸ Subgroup.zpowers (fun j : Fin S.card ↦ ξ ^ A j)) =
          QuotientGroup.mk (φ (supportUnits S a ha)) := fun k ↦ by
    rw [QuotientGroup.eq,
      (isRankPolycyclicEquiv_tfae σ hσF₀ S (polycyclicRepVec_ne_zero_iff S D ξ k) ha hζ).2.2.2,
      rankPolycyclicSubgroup, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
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

/-- Concrete non-coverage witnesses on support $S = \{0, 1, 2\} \subseteq \mathrm{Fin}\ 6$:
1. For $q = 8, q' = 2$ ($n' = 7$), `rankPolycyclicClassCount 8 2 2 1 6 S = 343`, whereas
   $(\xi^2, 1, 1, 0, 0, 0)$ is not rank-equivalent to $(\xi^{k_0 + 7 h}, \xi^{k_1}, \xi^{k_2},
   0, 0, 0)$ for $k_j \le \gcd(6 - j, 1)$ and $h < 7^3$.
2. For $q = 16, q' = 4, p = 2, r = 2$ ($n' = 5$, $\sigma(x) = x^4$), `rankPolycyclicClassCount 16 4
   2 2 6 S = 1125` and $d = 1$, whereas $(1, 1, \xi^5, 0, 0, 0)$ is not rank $(6, \sigma,
   F^\sigma)$-equivalent to $(b_0, \xi^{k_1}, \xi^{k_2}, 0, 0, 0)$ for any $b_0$ and $k_1, k_2 <
   5$. -/
theorem cor4_25_paper_formula_fails :
    let S : Finset (Fin 6) := {0, 1, 2}
    (rankPolycyclicClassCount 8 2 2 1 6 S = 343 ∧
      ∀ {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)
        [DecidableEq F] [Fintype Fˣ] (F₀ : Subfield F) [Fintype F₀ˣ]
        (_ : Fintype.card Fˣ = 7) (_ : Fintype.card F₀ˣ = 1) {ξ : Fˣ} (_ : orderOf ξ = 7),
        ∃ a : Fin 6 → F, (∀ i, a i ≠ 0 ↔ i ∈ S) ∧
          ∀ k₀ k₁ k₂ h : ℕ, k₀ ≤ Nat.gcd 6 1 → k₁ ≤ Nat.gcd 5 1 → k₂ ≤ Nat.gcd 4 1 →
            h < 7 ^ 3 * 1 →
            let b : Fin 6 → F := fun i ↦
              if (i : ℕ) = 0 then ((ξ ^ (k₀ + h * 7) : Fˣ) : F)
              else if (i : ℕ) = 1 then ((ξ ^ k₁ : Fˣ) : F)
              else if (i : ℕ) = 2 then ((ξ ^ k₂ : Fˣ) : F) else 0
            ¬ IsRankPolycyclicEquiv σ F₀ a b) ∧
    (let d₀ := Nat.gcd (qInt 2 2 6) 3
     let d₁ := Nat.gcd (qInt 2 2 5) 3
     let d₂ := Nat.gcd (qInt 2 2 4) 3
     let d := Nat.gcd (Nat.gcd (3 / d₀) (3 / d₁)) (3 / d₂)
     rankPolycyclicClassCount 16 4 2 2 6 S = 1125 ∧
       fixedRankPolycyclicClassCount 16 4 6 S = 1125 ∧
       d = 1 ∧
       ∀ {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)
         [DecidableEq F] [Fintype Fˣ]
         (_ : Fintype.card Fˣ = 15) (_ : ∀ x : F, σ x = x ^ 4)
         {ξ : Fˣ} (_ : orderOf ξ = 15),
         ∃ a' : Fin 6 → F, (∀ i, a' i ≠ 0 ↔ i ∈ S) ∧
           ∀ (b₀ : F) (k₁ k₂ : ℕ), k₁ < 5 → k₂ < 5 →
             let b : Fin 6 → F := fun i ↦
               if (i : ℕ) = 0 then b₀
               else if (i : ℕ) = 1 then ((ξ ^ k₁ : Fˣ) : F)
               else if (i : ℕ) = 2 then ((ξ ^ k₂ : Fˣ) : F) else 0
             ¬ IsRankPolycyclicEquiv σ (fixedSubfield σ) a' b) := by
  intro S
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, by decide, by decide, ?_⟩⟩
  · intro k F _ _ _ σ _ _ F₀ _ hcard hF0card ξ horder
    have hpow7 : ξ ^ 7 = 1 := by
      have h := pow_card_eq_one (x := ξ)
      rwa [hcard] at h
    have hξ_ne_one : ξ ≠ 1 := fun h ↦ by rw [h, orderOf_one] at horder; omega
    have hξ_sq_ne_one : ξ ^ 2 ≠ 1 := fun h ↦ by
      have hdvd : 7 ∣ 2 := horder ▸ orderOf_dvd_of_pow_eq_one h
      omega
    have hξ_sq_ne_ξ : ξ ^ 2 ≠ ξ := fun h ↦ by
      have h1 : ξ ^ 1 * ξ = ξ ^ 1 * 1 := by simpa [sq] using h
      exact hξ_ne_one (mul_left_cancel h1)
    let a : Fin 6 → F := fun i ↦
      if (i : ℕ) = 0 then ((ξ ^ 2 : Fˣ) : F)
      else if (i : ℕ) = 1 then 1
      else if (i : ℕ) = 2 then 1 else 0
    refine ⟨a, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [a, S, Units.ne_zero]
    · intro k₀ k₁ k₂ h hk0 hk1 hk2 _ b heq
      obtain ⟨α, hcoord⟩ := heq.exists_norm
      have hα_one : α = 1 := by
        have h := pow_card_eq_one (x := α)
        rwa [hF0card, pow_one] at h
      have h0 := hcoord 0
      change a 0 * normPower σ 0 ((σ : F → F)^[(0 : ℕ)] ((α : F₀) : F)) 6 = b 0 at h0
      have ha0 : a 0 = ((ξ ^ 2 : Fˣ) : F) := by simp [a]
      have hb0 : b 0 = ((ξ ^ (k₀ + h * 7) : Fˣ) : F) := by simp [b]
      rw [hα_one] at h0
      simp only [Units.val_one, OneMemClass.coe_one, iterate_map_one, normPower_one_arg, mul_one,
        ha0, hb0] at h0
      have h0u : ξ ^ 2 = ξ ^ k₀ := by
        calc ξ ^ 2 = ξ ^ (k₀ + h * 7) := Units.ext h0
          _ = ξ ^ k₀ * (ξ ^ 7) ^ h := by rw [pow_add, mul_comm h 7, pow_mul]
          _ = ξ ^ k₀ := by rw [hpow7, one_pow, mul_one]
      have hk0_le : k₀ ≤ 1 := le_trans hk0 (by decide)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk0_le with hk | hk
      · subst hk; simp only [pow_zero] at h0u; exact hξ_sq_ne_one h0u
      · subst hk; simp only [pow_one] at h0u; exact hξ_sq_ne_ξ h0u
  · intro k F _ _ _ σ _ _ hcard hσ ξ horder
    let a' : Fin 6 → F := fun i ↦
      if (i : ℕ) = 0 then 1
      else if (i : ℕ) = 1 then 1
      else if (i : ℕ) = 2 then ((ξ ^ 5 : Fˣ) : F) else 0
    refine ⟨a', fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [a', S, Units.ne_zero]
    · intro b₀ k₁ k₂ hk₁ hk₂ b heq
      obtain ⟨α, hcoord⟩ := heq.exists_norm
      have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
        (α : fixedSubfield σ).2
      have hα_ne : ((α : fixedSubfield σ) : F) ≠ 0 :=
        fun h ↦ Units.ne_zero α (Subtype.ext h)
      have hα_cube : ((α : fixedSubfield σ) : F) ^ 3 = 1 := by
        have h4 : ((α : fixedSubfield σ) : F) ^ 4 = ((α : fixedSubfield σ) : F) :=
          (hσ _).symm.trans hfix
        apply mul_right_cancel₀ hα_ne
        calc
          ((α : fixedSubfield σ) : F) ^ 3 * ((α : fixedSubfield σ) : F) =
              ((α : fixedSubfield σ) : F) ^ 4 := by ring
          _ = 1 * ((α : fixedSubfield σ) : F) := by rw [h4, one_mul]
      have h1 := hcoord 1
      have h2 := hcoord 2
      change a' 1 *
          normPower σ 0 ((σ : F → F)^[(1 : ℕ)] ((α : fixedSubfield σ) : F)) (6 - 1) =
        b 1 at h1
      change a' 2 *
          normPower σ 0 ((σ : F → F)^[(2 : ℕ)] ((α : fixedSubfield σ) : F)) (6 - 2) =
        b 2 at h2
      rw [Function.iterate_fixed hfix, normPower_of_fixed σ hfix] at h1 h2
      have ha1 : a' 1 = 1 := by simp [a']
      have hb1 : b 1 = ((ξ ^ k₁ : Fˣ) : F) := by simp [b]
      have ha2 : a' 2 = ((ξ ^ 5 : Fˣ) : F) := by simp [a']
      have hb2 : b 2 = ((ξ ^ k₂ : Fˣ) : F) := by simp [b]
      rw [ha1, hb1, one_mul, show (6 - 1 : ℕ) = 5 from rfl] at h1
      rw [ha2, hb2, show (6 - 2 : ℕ) = 4 from rfl] at h2
      have hα5 : ((α : fixedSubfield σ) : F) ^ 5 = ((ξ ^ k₁ : Fˣ) : F) := h1
      have hξ3k : (ξ ^ k₁) ^ 3 = 1 := by
        apply Units.ext
        calc
          (((ξ ^ k₁ : Fˣ) ^ 3 : Fˣ) : F) = (((ξ ^ k₁ : Fˣ) : F)) ^ 3 := by
            simp only [Units.val_pow_eq_pow_val]
          _ = (((α : fixedSubfield σ) : F) ^ 5) ^ 3 := by rw [hα5]
          _ = (((α : fixedSubfield σ) : F) ^ 3) ^ 5 := by ring
          _ = 1 := by rw [hα_cube, one_pow]
      have hdvd15 : 15 ∣ 3 * k₁ := by
        rw [← pow_mul, mul_comm k₁ 3] at hξ3k
        have hdvd := orderOf_dvd_of_pow_eq_one hξ3k
        rwa [horder] at hdvd
      have hk10 : k₁ = 0 := by omega
      rw [hk10, pow_zero, Units.val_one] at hα5
      have hα_one : ((α : fixedSubfield σ) : F) = 1 := by
        calc
          ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) ^ 6 *
              (((α : fixedSubfield σ) : F) ^ 5)⁻¹ := by
            have h5ne : ((α : fixedSubfield σ) : F) ^ 5 ≠ 0 := pow_ne_zero 5 hα_ne
            rw [show ((α : fixedSubfield σ) : F) ^ 6 =
                ((α : fixedSubfield σ) : F) * ((α : fixedSubfield σ) : F) ^ 5 by ring,
              mul_assoc, mul_inv_cancel₀ h5ne, mul_one]
          _ = (((α : fixedSubfield σ) : F) ^ 3) ^ 2 * (1 : F)⁻¹ := by
            rw [hα5]; congr 1; ring
          _ = 1 := by rw [hα_cube]; simp
      rw [hα_one, one_pow, mul_one] at h2
      have h5k2 : ξ ^ 5 = ξ ^ k₂ := Units.ext h2
      have hk_dvd : 15 ∣ 5 - k₂ := by
        have hmul : ξ ^ (5 - k₂) * ξ ^ k₂ = 1 * ξ ^ k₂ := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), one_mul, h5k2]
        have hpow_one : ξ ^ (5 - k₂) = 1 := mul_right_cancel hmul
        have hdvd := orderOf_dvd_of_pow_eq_one hpow_one
        rwa [horder] at hdvd
      omega

end RankPolycyclicEquivalence

end Papers.arxiv_2507_17571
