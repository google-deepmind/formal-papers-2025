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

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2507_17571.RankPolycyclicEquiv

/-!
# Finite-Field Frobenius Bridges and Skew Trinomial Examples over $\mathbb{F}_4$

This module formalizes the `GaloisField` Frobenius, fixed-subfield, quotient-counting, and unique
representative bridges together with the Hamming-metric skew trinomial code classification over
$\mathbb{F}_4$ from Section 5.1 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and
Equivalence of Skew Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`), instantiated
directly on `GaloisField`, `FiniteField.frobeniusAlgHom`, `IntermediateField.frobeniusPow`,
`fixedSubfield`, and `hammingTrinomialSubgroup`.

## Main declarations

- `exampleHammingClassFormula`, `galoisField_units_card`, `frobeniusAlgHom_pow_galoisField_apply`,
  `exists_primitive_galoisField`, `zpowers_eq_top_of_orderOf_galoisField`,
  `fixedSubfield_frobeniusAlgHom_pow_eq`, `natCard_fixedSubfield_frobeniusAlgHom_pow`,
  `natCard_units_fixedSubfield_frobeniusAlgHom_pow`,
  `exists_fixedSubfield_primitive_of_galoisField`,
  `card_quotient_hammingTrinomialSubgroup_galoisField`,
  `existsUnique_hammingTrinomialEquiv_galoisField`, `gcd_qInt_pow_gcd_sub_one`,
  `existsUnique_rankTrinomialEquiv_fixedSubfield_galoisField`: general `GaloisField` Frobenius,
  fixed-subfield, quotient-counting, and unique-representative bridges.
- `example5_1_qInt_eq`, `example5_1_qInt_values`, `example5_1_three_dvd_qInt_four`,
  `example5_1_normPower_four_eq_one`, `example5_1_len4_counts`, `example5_1_gcd_qInt_three`,
  `example5_1_case1_odd_odd`, `example5_1_case2_even_even`, `example5_1_case3_odd_even`,
  `example5_1_case4_even_odd`, `example5_1_galoisField_normPower_four_eq_one`,
  `example5_1_galoisField_quotient_card_and_reps`: Hamming equivalence over $\mathbb{F}_4$.

## Source correspondence

- Section 5.0 / Finite-field Frobenius setup (`Version_2.tex:2087-2090, 2095, 2244-2246`):
  `galoisField_units_card`, `frobeniusAlgHom_pow_galoisField_apply`,
  `exists_primitive_galoisField`, `zpowers_eq_top_of_orderOf_galoisField`,
  `fixedSubfield_frobeniusAlgHom_pow_eq`, `natCard_fixedSubfield_frobeniusAlgHom_pow`,
  `natCard_units_fixedSubfield_frobeniusAlgHom_pow`,
  `exists_fixedSubfield_primitive_of_galoisField`,
  `card_quotient_hammingTrinomialSubgroup_galoisField`,
  `existsUnique_hammingTrinomialEquiv_galoisField`, `gcd_qInt_pow_gcd_sub_one`,
  `existsUnique_rankTrinomialEquiv_fixedSubfield_galoisField`.
- Section 5.1, Example 5.1 (`Version_2.tex:2093-2131`): `exampleHammingClassFormula`,
  `example5_1_qInt_eq`, `example5_1_qInt_values`, `example5_1_three_dvd_qInt_four`,
  `example5_1_normPower_four_eq_one`, `example5_1_gcd_qInt_three`, `example5_1_case1_odd_odd`,
  `example5_1_case2_even_even`, `example5_1_case3_odd_even`, `example5_1_case4_even_odd`,
  `example5_1_galoisField_normPower_four_eq_one`, `example5_1_galoisField_quotient_card_and_reps`,
  plus finite-length specialization corollary `example5_1_len4_counts` ($n = 4$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-- Closed-form arithmetic expression for the number of Hamming $(n, \ell, \sigma)$-equivalence
classes of skew trinomial codes over $\mathbb{F}_q$ with $\sigma(a) = a^{p^r}$ and second exponent
parameter $m$:
$$N = \frac{(q - 1)^2}{\mathrm{lcm}\!\left(\frac{q - 1}{\gcd([n]_r, q - 1)},
  \frac{q - 1}{\gcd([m]_r, q - 1)}\right)}.$$ -/
def exampleHammingClassFormula (q p r n m : ℕ) : ℕ :=
  (q - 1) ^ 2 /
    Nat.lcm ((q - 1) / Nat.gcd (qInt p r n) (q - 1))
      ((q - 1) / Nat.gcd (qInt p r m) (q - 1))

theorem exampleHammingClassFormula_apply (q p r n m : ℕ) :
    exampleHammingClassFormula q p r n m =
      (q - 1) ^ 2 /
        Nat.lcm ((q - 1) / Nat.gcd (qInt p r n) (q - 1))
          ((q - 1) / Nat.gcd (qInt p r m) (q - 1)) := rfl

/-! ### General `GaloisField` and `IntermediateField.frobeniusPow` bridges -/

section GaloisFieldBridge

lemma galoisField_units_card (p s : ℕ) [Fact p.Prime] (hs : s ≠ 0) :
    Nat.card (GaloisField p s)ˣ = p ^ s - 1 := by
  classical
  let _ := Fintype.ofFinite (GaloisField p s)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    GaloisField.card p s hs]

lemma frobeniusAlgHom_pow_galoisField_apply (p s r : ℕ) [Fact p.Prime] (a : GaloisField p s) :
    ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r) a = a ^ (p ^ r) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]

private lemma nat_coprime_pow_sub_one {p s : ℕ} (hp : 1 < p) (hs : s ≠ 0) :
    Nat.Coprime p (p ^ s - 1) := by
  have hps : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
  have hdvd : p ∣ p ^ s := dvd_pow_self p hs
  refine Nat.coprime_of_dvd' fun q _ hq1 hq2 ↦ ?_
  have hsub : q ∣ p ^ s - (p ^ s - 1) := Nat.dvd_sub (hq1.trans hdvd) hq2
  rwa [Nat.sub_sub_self hps] at hsub

lemma exists_primitive_galoisField (p s : ℕ) [Fact p.Prime] (hs : s ≠ 0) :
    ∃ ξ : (GaloisField p s)ˣ, Subgroup.zpowers ξ = ⊤ ∧ orderOf ξ = p ^ s - 1 := by
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := (GaloisField p s)ˣ)
  have htop : Subgroup.zpowers ξ = ⊤ := by ext x; simp [hξ]
  have hord : orderOf ξ = p ^ s - 1 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, galoisField_units_card p s hs]
  exact ⟨ξ, htop, hord⟩

lemma zpowers_eq_top_of_orderOf_galoisField (p s : ℕ) [Fact p.Prime] (hs : s ≠ 0)
    {ξ : (GaloisField p s)ˣ} (horder : orderOf ξ = p ^ s - 1) :
    Subgroup.zpowers ξ = ⊤ := by
  let _ := Fintype.ofFinite (GaloisField p s)ˣ
  refine Subgroup.eq_top_of_card_eq _ ?_
  rw [Nat.card_zpowers, horder, galoisField_units_card p s hs]

theorem fixedSubfield_frobeniusAlgHom_pow_eq (p s r : ℕ) [Fact p.Prime] :
    fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r) =
      (IntermediateField.frobeniusPow (ZMod p) (GaloisField p s) r).toSubfield := by
  ext x
  rw [mem_fixedSubfield_iff, frobeniusAlgHom_pow_galoisField_apply,
    IntermediateField.mem_toSubfield, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

theorem natCard_fixedSubfield_frobeniusAlgHom_pow (p s r : ℕ) [Fact p.Prime] (hs : s ≠ 0) :
    Nat.card (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r)) =
      p ^ Nat.gcd r s := by
  have hcard :
      Nat.card (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r)) =
        Nat.card (IntermediateField.frobeniusPow (ZMod p) (GaloisField p s) r) := by
    rw [fixedSubfield_frobeniusAlgHom_pow_eq]; rfl
  rw [hcard, IntermediateField.natCard_frobeniusPow, Nat.card_zmod, GaloisField.finrank p hs]

lemma natCard_units_fixedSubfield_frobeniusAlgHom_pow (p s r : ℕ) [Fact p.Prime]
    (hs : s ≠ 0) :
    Nat.card
        (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r))ˣ =
      p ^ Nat.gcd r s - 1 := by
  classical
  let _ := Fintype.ofFinite
    (fixedSubfield ((FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r))
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    natCard_fixedSubfield_frobeniusAlgHom_pow p s r hs]

private lemma pow_sub_one_dvd_of_dvd (p : ℕ) {a b : ℕ} (h : a ∣ b) : p ^ a - 1 ∣ p ^ b - 1 := by
  rcases h with ⟨k, rfl⟩
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (p ^ a) 1 k

theorem exists_fixedSubfield_primitive_of_galoisField (p s r : ℕ) [Fact p.Prime] (hs : s ≠ 0)
    {ξ : (GaloisField p s)ˣ} (horder : orderOf ξ = p ^ s - 1) :
    let σ := (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r
    ∃ ζ : (fixedSubfield σ)ˣ,
      Subgroup.zpowers ζ = ⊤ ∧
        orderOf (subfieldUnitsHom (fixedSubfield σ) ζ) = p ^ Nat.gcd r s - 1 ∧
        subfieldUnitsHom (fixedSubfield σ) ζ =
          ξ ^ ((p ^ s - 1) / (p ^ Nat.gcd r s - 1)) := by
  intro σ
  set l := Nat.gcd r s
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hl_dvd : l ∣ s := Nat.gcd_dvd_right r s
  have hl_pos : 0 < l := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hs)
  have hql_pos : 0 < p ^ l - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hl_pos.ne' hp1)
  have hdvd : p ^ l - 1 ∣ p ^ s - 1 := pow_sub_one_dvd_of_dvd p hl_dvd
  set n' := (p ^ s - 1) / (p ^ l - 1)
  have hn'_mul : n' * (p ^ l - 1) = p ^ s - 1 := Nat.div_mul_cancel hdvd
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hs hp1)) hdvd) hql_pos
  have hpow_self : (((ξ ^ n' : (GaloisField p s)ˣ) : GaloisField p s)) ^ (p ^ l) =
      ((ξ ^ n' : (GaloisField p s)ˣ) : GaloisField p s) := by
    have hpow1 : ξ ^ (n' * (p ^ l - 1)) = 1 := by
      rw [hn'_mul, ← horder, pow_orderOf_eq_one]
    have hpow2 : (ξ ^ n') ^ (p ^ l) = ξ ^ n' := by
      calc (ξ ^ n') ^ (p ^ l) = (ξ ^ n') ^ ((p ^ l - 1) + 1) := by congr 1; omega
        _ = ξ ^ (n' * (p ^ l - 1)) * ξ ^ n' := by rw [pow_succ, ← pow_mul]
        _ = ξ ^ n' := by rw [hpow1, one_mul]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow2
  have hmem : ((ξ ^ n' : (GaloisField p s)ˣ) : GaloisField p s) ∈ fixedSubfield σ := by
    rw [fixedSubfield_frobeniusAlgHom_pow_eq, IntermediateField.mem_toSubfield,
      IntermediateField.frobeniusPow_eq_gcd, GaloisField.finrank p hs,
      IntermediateField.mem_frobeniusPow, Nat.card_zmod]
    exact hpow_self
  let ζ : (fixedSubfield σ)ˣ :=
    Units.mk0 ⟨((ξ ^ n' : (GaloisField p s)ˣ) : GaloisField p s), hmem⟩
      (fun h ↦ Units.ne_zero (ξ ^ n') (congrArg Subtype.val h))
  have hsub : subfieldUnitsHom (fixedSubfield σ) ζ = ξ ^ n' := Units.ext rfl
  have hord_sub : orderOf (subfieldUnitsHom (fixedSubfield σ) ζ) = p ^ l - 1 := by
    have hpos : 0 < orderOf ξ := horder ▸ Nat.sub_pos_of_lt (Nat.one_lt_pow hs hp1)
    rw [hsub, orderOf_pow_eq_div_gcd ξ hpos, horder]
    have hgcd : Nat.gcd n' (p ^ s - 1) = n' := by
      conv_lhs => rw [← hn'_mul]
      exact Nat.gcd_eq_left ⟨p ^ l - 1, rfl⟩
    rw [hgcd, ← hn'_mul, Nat.mul_div_cancel_left _ hn'_pos]
  have hord_ζ : orderOf ζ = p ^ l - 1 := by
    rwa [← orderOf_injective (subfieldUnitsHom (fixedSubfield σ))
      (subfieldUnitsHom_injective (fixedSubfield σ)) ζ]
  let _ := Fintype.ofFinite (fixedSubfield σ)ˣ
  refine ⟨ζ, Subgroup.eq_top_of_card_eq _ ?_, hord_sub, hsub⟩
  rw [Nat.card_zpowers, hord_ζ, natCard_units_fixedSubfield_frobeniusAlgHom_pow p s r hs]

theorem card_quotient_hammingTrinomialSubgroup_galoisField (p s r n ℓ : ℕ) [Fact p.Prime]
    (hs : s ≠ 0) {ξ : (GaloisField p s)ˣ} (horder : orderOf ξ = p ^ s - 1) :
    let σ := (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r
    Nat.card (((GaloisField p s)ˣ × (GaloisField p s)ˣ) ⧸
        hammingTrinomialSubgroup σ n ℓ ξ) =
      exampleHammingClassFormula (p ^ s) p r n (n - ℓ) := by
  intro σ
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let _ := Fintype.ofFinite (GaloisField p s)ˣ
  have hcard : Fintype.card (GaloisField p s)ˣ = p ^ s - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact galoisField_units_card p s hs
  exact card_quotient_hammingTrinomialSubgroup σ hcard
    (Nat.one_lt_pow hs hp1) (frobeniusAlgHom_pow_galoisField_apply p s r)
    (nat_coprime_pow_sub_one hp1 hs) horder

/-- Every trinomial coefficient pair over `GaloisField p s` is Hamming
$(n, \ell, \sigma)$-equivalent to a unique coset representative $(\xi^{i + h [n]_r}, \xi^j)$ with
$0 \le i < d_0$, $0 \le j < d_\ell$, and $0 \le h < d$. -/
theorem existsUnique_hammingTrinomialEquiv_galoisField (p s r : ℕ) [Fact p.Prime] (hs : s ≠ 0)
    {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ξ : (GaloisField p s)ˣ} (horder : orderOf ξ = p ^ s - 1)
    (a : (GaloisField p s)ˣ × (GaloisField p s)ˣ) :
    let _ := Classical.decEq (GaloisField p s)
    let σ := (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r
    let d₀ := Nat.gcd (qInt p r n) (p ^ s - 1)
    let dℓ := Nat.gcd (qInt p r (n - ℓ)) (p ^ s - 1)
    let d := Nat.gcd ((p ^ s - 1) / d₀) ((p ^ s - 1) / dℓ)
    ∃! ijh : Fin d₀ × Fin dℓ × Fin d,
      IsHammingTrinomialEquiv σ h0 hℓ a
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt p r n), ξ ^ (ijh.2.1 : ℕ)) := by
  intro _ σ d₀ dℓ d
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let _ := Fintype.ofFinite (GaloisField p s)ˣ
  have hcard : Fintype.card (GaloisField p s)ˣ = p ^ s - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact galoisField_units_card p s hs
  have hrep := existsUnique_hammingTrinomialEquiv_rep σ h0 hℓ hcard (Nat.one_lt_pow hs hp1)
    (frobeniusAlgHom_pow_galoisField_apply p s r) (nat_coprime_pow_sub_one hp1 hs)
    (zpowers_eq_top_of_orderOf_galoisField p s hs horder) horder a
  have hsymm : ∀ u : (GaloisField p s)ˣ × (GaloisField p s)ˣ,
      IsHammingTrinomialEquiv σ h0 hℓ u a ↔ IsHammingTrinomialEquiv σ h0 hℓ a u :=
    fun u ↦ ⟨(isEquivalence_isHammingTrinomialEquiv σ h0 hℓ).symm,
      (isEquivalence_isHammingTrinomialEquiv σ h0 hℓ).symm⟩
  simpa only [hsymm] using hrep

private lemma le_and_dvd_qInt_sub {p r m : ℕ} (hp : 0 < p) (hm : m ∣ p ^ r - 1) :
    ∀ k : ℕ, k ≤ qInt p r k ∧ m ∣ qInt p r k - k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hle, hdvd⟩
    have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p hp
    rw [qInt_succ' p r k]
    have hle' : k + 1 ≤ p ^ r * qInt p r k + 1 :=
      Nat.add_le_add_right (le_trans (by simpa using hle) (Nat.mul_le_mul_right _ hpr)) 1
    refine ⟨hle', ?_⟩
    have hsub : p ^ r * qInt p r k + 1 - (k + 1) =
        (p ^ r - 1) * qInt p r k + (qInt p r k - k) := by
      have h1 : (p ^ r - 1) * qInt p r k + qInt p r k = p ^ r * qInt p r k := by
        calc (p ^ r - 1) * qInt p r k + qInt p r k = (p ^ r - 1 + 1) * qInt p r k := by ring
          _ = p ^ r * qInt p r k := by rw [Nat.sub_add_cancel hpr]
      omega
    rw [hsub]
    exact dvd_add (hm.trans (dvd_mul_right _ _)) hdvd

/-- Since $l = \gcd(r, s)$ divides $r$, $p^l - 1$ divides $p^r - 1$, so $[k]_r \equiv k \pmod{p^l -
1}$ and $\gcd([k]_r, p^l - 1) = \gcd(k, p^l - 1)$ for all $k \in \mathbb{N}$. -/
theorem gcd_qInt_pow_gcd_sub_one {p : ℕ} (hp : 0 < p) (r s k : ℕ) :
    Nat.gcd (qInt p r k) (p ^ Nat.gcd r s - 1) = Nat.gcd k (p ^ Nat.gcd r s - 1) := by
  set m := p ^ Nat.gcd r s - 1
  have hm : m ∣ p ^ r - 1 := pow_sub_one_dvd_of_dvd p (Nat.gcd_dvd_left r s)
  obtain ⟨hle, c, hc⟩ := le_and_dvd_qInt_sub hp hm k
  have hq : qInt p r k = k + m * c := by omega
  rw [hq]
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  · exact (Nat.dvd_add_left ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right m c))).mp
      (Nat.gcd_dvd_left _ _)
  · exact dvd_add (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right m c))

/-- Every trinomial coefficient pair over `GaloisField p s` is rank
$(n, \ell, \sigma, F^\sigma)$-equivalent to a unique coset representative
$(\xi^{i + h n' [n]_r}, \xi^j)$ with $0 \le i < n' d_0'$, $0 \le j < n' d_\ell'$, and
$0 \le h < d'$, where $l = \gcd(r, s)$, $n' = (p^s - 1) / (p^l - 1)$,
$d_0' = \gcd(n, p^l - 1)$, $d_\ell' = \gcd(n - \ell, p^l - 1)$, and
$d' = \gcd((p^l - 1) / d_0', (p^l - 1) / d_\ell')$. -/
theorem existsUnique_rankTrinomialEquiv_fixedSubfield_galoisField (p s r : ℕ) [Fact p.Prime]
    (hs : s ≠ 0) {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ξ : (GaloisField p s)ˣ} (horder : orderOf ξ = p ^ s - 1)
    (a : (GaloisField p s)ˣ × (GaloisField p s)ˣ) :
    let σ := (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p s)) ^ r
    let l := Nat.gcd r s
    let n' := (p ^ s - 1) / (p ^ l - 1)
    let d₀' := Nat.gcd n (p ^ l - 1)
    let dℓ' := Nat.gcd (n - ℓ) (p ^ l - 1)
    let d' := Nat.gcd ((p ^ l - 1) / d₀') ((p ^ l - 1) / dℓ')
    ∃! ijh : Fin (n' * d₀') × Fin (n' * dℓ') × Fin d',
      IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt p r n)), ξ ^ (ijh.2.1 : ℕ)) := by
  intro σ l n' d₀' dℓ' d'
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hl_pos : 0 < l := Nat.gcd_pos_of_pos_right r (Nat.pos_of_ne_zero hs)
  let _ := Fintype.ofFinite (GaloisField p s)ˣ
  have hcard : Fintype.card (GaloisField p s)ˣ = p ^ s - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact galoisField_units_card p s hs
  obtain ⟨ζ, hζ_gen, _, hζ_pow⟩ := exists_fixedSubfield_primitive_of_galoisField p s r hs horder
  have hrep := existsUnique_rankTrinomialEquiv_rep σ h0 hℓ hcard
    (pow_sub_one_dvd_of_dvd p (Nat.gcd_dvd_right r s))
    (frobeniusAlgHom_pow_galoisField_apply p s r)
    (nat_coprime_pow_sub_one hp1 hl_pos.ne') horder hζ_gen hζ_pow a
  dsimp only at hrep
  rw [gcd_qInt_pow_gcd_sub_one (by omega) r s n,
    gcd_qInt_pow_gcd_sub_one (by omega) r s (n - ℓ)] at hrep
  change ∃! ijh : Fin (n' * d₀') × Fin (n' * dℓ') × Fin d',
    IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ
      (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt p r n)), ξ ^ (ijh.2.1 : ℕ)) a at hrep
  exact (existsUnique_congr fun _ ↦
    ⟨(isEquivalence_isRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ).symm,
      (isEquivalence_isRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ).symm⟩).mp hrep

private lemma existsUnique_fin3_third {c : ℕ} {Q : Fin 1 × Fin 1 × Fin c → Prop}
    (hex : ∃! t : Fin 1 × Fin 1 × Fin c, Q t) :
    ∃! h : Fin c, Q (0, 0, h) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim i₀ 0, Subsingleton.elim j₀ 0] at hbase
  exact ⟨h₀, hbase, fun h hh ↦ congrArg (·.2.2) (huniq (0, 0, h) hh)⟩

private lemma existsUnique_fin3_second {b : ℕ} {Q : Fin 1 × Fin b × Fin 1 → Prop}
    (hex : ∃! t : Fin 1 × Fin b × Fin 1, Q t) :
    ∃! j : Fin b, Q (0, j, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim i₀ 0, Subsingleton.elim h₀ 0] at hbase
  exact ⟨j₀, hbase, fun j hj ↦ congrArg (·.2.1) (huniq (0, j, 0) hj)⟩

private lemma existsUnique_fin3_first {a : ℕ} {Q : Fin a × Fin 1 × Fin 1 → Prop}
    (hex : ∃! t : Fin a × Fin 1 × Fin 1, Q t) :
    ∃! i : Fin a, Q (i, 0, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim j₀ 0, Subsingleton.elim h₀ 0] at hbase
  exact ⟨i₀, hbase, fun i hi ↦ congrArg (·.1) (huniq (i, 0, 0) hi)⟩

private lemma existsUnique_fin3_first_second {a b : ℕ} {Q : Fin a × Fin b × Fin 1 → Prop}
    (hex : ∃! t : Fin a × Fin b × Fin 1, Q t) :
    ∃! ij : Fin a × Fin b, Q (ij.1, ij.2, 0) := by
  obtain ⟨⟨i₀, j₀, h₀⟩, hbase, huniq⟩ := hex
  rw [Subsingleton.elim h₀ 0] at hbase
  refine ⟨(i₀, j₀), hbase, fun ⟨i, j⟩ hij ↦ ?_⟩
  have heq := huniq (i, j, 0) hij
  exact Prod.ext (congrArg (·.1) heq) (congrArg (·.2.1) heq)

end GaloisFieldBridge

/-! ### Skew $(\ell, \sigma)$-trinomial codes over $\mathbb{F}_4$ -/

section Example5_1

/-- For $p = 2$ and $r = 1$, $[i]_1 = 2^i - 1$. -/
theorem example5_1_qInt_eq (i : ℕ) : qInt 2 1 i = 2 ^ i - 1 := by
  simpa using mul_qInt_eq_pow_sub_one 2 1 i

/-- Explicit values $[0]_1 = 0$, $[1]_1 = 1$, $[2]_1 = 3$, $[3]_1 = 7$, and $[4]_1 = 15$. -/
theorem example5_1_qInt_values :
    qInt 2 1 0 = 0 ∧ qInt 2 1 1 = 1 ∧ qInt 2 1 2 = 3 ∧
      qInt 2 1 3 = 7 ∧ qInt 2 1 4 = 15 := by
  decide

/-- $3$ divides $[4]_1 = 15$. -/
theorem example5_1_three_dvd_qInt_four : 3 ∣ qInt 2 1 4 := by
  decide

/-- Over any commutative ring $R$ with endomorphism $\sigma(a) = a^2$, any element $\alpha \in R$
satisfying $\alpha^3 = 1$ has $N_4^\sigma(\alpha) = \alpha^{15} = 1$. -/
theorem example5_1_normPower_four_eq_one {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (σ : R →ₐ[k] R) (hσ : ∀ a : R, σ a = a ^ 2) {α : R} (hα : α ^ 3 = 1) :
    normPower σ 0 α 4 = 1 := by
  have hσ' : ∀ a : R, σ a = a ^ (2 ^ 1) := by simpa using hσ
  rw [normPower_frobeniusPow_eq_pow_qInt σ hσ' α 4]
  change α ^ 15 = 1
  calc α ^ 15 = (α ^ 3) ^ 5 := by ring
    _ = 1 := by rw [hα, one_pow]

/-- Concrete specialization corollary at length $n = 4$ over $\mathbb{F}_4$ ($q = 4, p = 2, r = 1$):
$d_4 = d_2 = 3$, $d_1 = d_3 = 1$, $N_{(4, 1, \sigma)} = N_{(4, 3, \sigma)} = 3$, and
$N_{(4, 2, \sigma)} = 9$. -/
theorem example5_1_len4_counts :
    Nat.gcd (qInt 2 1 4) 3 = 3 ∧
      Nat.gcd (qInt 2 1 1) 3 = 1 ∧
      Nat.gcd (qInt 2 1 2) 3 = 3 ∧
      Nat.gcd (qInt 2 1 3) 3 = 1 ∧
      exampleHammingClassFormula 4 2 1 4 1 = 3 ∧
      exampleHammingClassFormula 4 2 1 4 (4 - 1) = 3 ∧
      exampleHammingClassFormula 4 2 1 4 2 = 9 ∧
      exampleHammingClassFormula 4 2 1 4 (4 - 2) = 9 ∧
      exampleHammingClassFormula 4 2 1 4 3 = 3 ∧
      exampleHammingClassFormula 4 2 1 4 (4 - 3) = 3 := by
  decide

private theorem qInt_two_one_mod_three (k : ℕ) :
    qInt 2 1 k % 3 = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qInt_succ' 2 1 k]
    have hmod : (2 ^ 1 * qInt 2 1 k + 1) % 3 = (2 * (qInt 2 1 k % 3) + 1) % 3 := by omega
    rw [hmod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp [hk0, hk1']
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp [hk1, hk0']

/-- For every $k \in \mathbb{N}$, $\gcd([k]_1, 3) = 3$ if $k$ is even and $1$ if $k$ is odd. -/
theorem example5_1_gcd_qInt_three (k : ℕ) :
    Nat.gcd (qInt 2 1 k) 3 = if k % 2 = 0 then 3 else 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 3 (qInt 2 1 k), qInt_two_one_mod_three]
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1 <;> simp [*]

/-- If $n$ and $\ell$ are odd ($\ell \le n$), then $d_0 = \gcd([n]_1, 3) = 1$,
$d_\ell = \gcd([n - \ell]_1, 3) = 3$, and the number of Hamming $(n, \ell, \sigma)$-equivalence
classes over $\mathbb{F}_4$ is $3$. -/
theorem example5_1_case1_odd_odd {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : n % 2 = 1) (hℓ_odd : ℓ % 2 = 1) :
    Nat.gcd (qInt 2 1 n) 3 = 1 ∧
      Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 3 ∧
      exampleHammingClassFormula 4 2 1 n (n - ℓ) = 3 := by
  have hsub : (n - ℓ) % 2 = 0 := by omega
  have hd0 : Nat.gcd (qInt 2 1 n) 3 = 1 := by rw [example5_1_gcd_qInt_three, hn]; rfl
  have hdℓ : Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 3 := by rw [example5_1_gcd_qInt_three, hsub]; rfl
  refine ⟨hd0, hdℓ, ?_⟩
  dsimp [exampleHammingClassFormula]; rw [hd0, hdℓ]; decide

/-- If $n$ and $\ell$ are even ($\ell \le n$), then $d_0 = \gcd([n]_1, 3) = 3$,
$d_\ell = \gcd([n - \ell]_1, 3) = 3$, and the number of Hamming $(n, \ell, \sigma)$-equivalence
classes over $\mathbb{F}_4$ is $9$. -/
theorem example5_1_case2_even_even {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : n % 2 = 0) (hℓ_even : ℓ % 2 = 0) :
    Nat.gcd (qInt 2 1 n) 3 = 3 ∧
      Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 3 ∧
      exampleHammingClassFormula 4 2 1 n (n - ℓ) = 9 := by
  have hsub : (n - ℓ) % 2 = 0 := by omega
  have hd0 : Nat.gcd (qInt 2 1 n) 3 = 3 := by rw [example5_1_gcd_qInt_three, hn]; rfl
  have hdℓ : Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 3 := by rw [example5_1_gcd_qInt_three, hsub]; rfl
  refine ⟨hd0, hdℓ, ?_⟩
  dsimp [exampleHammingClassFormula]; rw [hd0, hdℓ]; decide

/-- If $n$ is odd and $\ell$ is even ($\ell \le n$), then $d_0 = \gcd([n]_1, 3) = 1$,
$d_\ell = \gcd([n - \ell]_1, 3) = 1$, and the number of Hamming $(n, \ell, \sigma)$-equivalence
classes over $\mathbb{F}_4$ is $3$. -/
theorem example5_1_case3_odd_even {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : n % 2 = 1) (hℓ_even : ℓ % 2 = 0) :
    Nat.gcd (qInt 2 1 n) 3 = 1 ∧
      Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 1 ∧
      exampleHammingClassFormula 4 2 1 n (n - ℓ) = 3 := by
  have hsub : (n - ℓ) % 2 = 1 := by omega
  have hd0 : Nat.gcd (qInt 2 1 n) 3 = 1 := by rw [example5_1_gcd_qInt_three, hn]; rfl
  have hdℓ : Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 1 := by rw [example5_1_gcd_qInt_three, hsub]; rfl
  refine ⟨hd0, hdℓ, ?_⟩
  dsimp [exampleHammingClassFormula]; rw [hd0, hdℓ]; decide

/-- If $n$ is even and $\ell$ is odd ($\ell \le n$), then $d_0 = \gcd([n]_1, 3) = 3$,
$d_\ell = \gcd([n - \ell]_1, 3) = 1$, and the number of Hamming $(n, \ell, \sigma)$-equivalence
classes over $\mathbb{F}_4$ is $3$. -/
theorem example5_1_case4_even_odd {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hn : n % 2 = 0) (hℓ_odd : ℓ % 2 = 1) :
    Nat.gcd (qInt 2 1 n) 3 = 3 ∧
      Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 1 ∧
      exampleHammingClassFormula 4 2 1 n (n - ℓ) = 3 := by
  have hsub : (n - ℓ) % 2 = 1 := by omega
  have hd0 : Nat.gcd (qInt 2 1 n) 3 = 3 := by rw [example5_1_gcd_qInt_three, hn]; rfl
  have hdℓ : Nat.gcd (qInt 2 1 (n - ℓ)) 3 = 1 := by rw [example5_1_gcd_qInt_three, hsub]; rfl
  refine ⟨hd0, hdℓ, ?_⟩
  dsimp [exampleHammingClassFormula]; rw [hd0, hdℓ]; decide

/-- On $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$ with $\sigma = \mathrm{Frob}_{\mathbb{F}_2}$,
every $\alpha \in \mathbb{F}_4^\times$ satisfies $N_4^\sigma(\alpha) = 1$. -/
theorem example5_1_galoisField_normPower_four_eq_one (α : (GaloisField 2 2)ˣ) :
    normPower (FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 2)) 0
      (α : GaloisField 2 2) 4 = 1 := by
  let _ := Fintype.ofFinite (GaloisField 2 2)ˣ
  have hpow : (α : GaloisField 2 2) ^ 3 = 1 := by
    have h := pow_card_eq_one (x := α)
    rw [← Nat.card_eq_fintype_card, galoisField_units_card 2 2 two_ne_zero] at h
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  exact example5_1_normPower_four_eq_one
    (FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 2))
    (fun a ↦ by
      have h := frobeniusAlgHom_pow_galoisField_apply 2 2 1 a
      rwa [pow_one, pow_one] at h)
    hpow

/-- Over $F = \mathrm{GaloisField}\ 2\ 2$ with $\sigma = \mathrm{Frob}_{\mathbb{F}_2}$ and primitive
element $\xi \in F^\times$, the quotient $(F^\times \times F^\times) \⧸ H_{\ell,\sigma}$ has
cardinality $9$ when $n, \ell$ are both even and $3$ otherwise, with unique coset representatives
$(1, \xi^j)$ ($n, \ell$ odd), $(\xi^i, \xi^j)$ ($n, \ell$ even), $(\xi^{h [n]_1}, 1)$ ($n$ odd,
$\ell$ even), and $(\xi^i, 1)$ ($n$ even, $\ell$ odd). -/
theorem example5_1_galoisField_quotient_card_and_reps
    {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ξ : (GaloisField 2 2)ˣ} (horder : orderOf ξ = 3) :
    let F := GaloisField 2 2
    let _ := Classical.decEq F
    let σ := FiniteField.frobeniusAlgHom (ZMod 2) F
    Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ n ℓ ξ) =
        (if n % 2 = 0 ∧ ℓ % 2 = 0 then 9 else 3) ∧
      (n % 2 = 1 → ℓ % 2 = 1 → ∀ a : Fˣ × Fˣ,
        ∃! j : Fin 3, IsHammingTrinomialEquiv σ h0 hℓ a (1, ξ ^ (j : ℕ))) ∧
      (n % 2 = 0 → ℓ % 2 = 0 → ∀ a : Fˣ × Fˣ,
        ∃! ij : Fin 3 × Fin 3,
          IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ (ij.1 : ℕ), ξ ^ (ij.2 : ℕ))) ∧
      (n % 2 = 1 → ℓ % 2 = 0 → ∀ a : Fˣ × Fˣ,
        ∃! h : Fin 3, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ ((h : ℕ) * qInt 2 1 n), 1)) ∧
      (n % 2 = 0 → ℓ % 2 = 1 → ∀ a : Fˣ × Fˣ,
        ∃! i : Fin 3, IsHammingTrinomialEquiv σ h0 hℓ a (ξ ^ (i : ℕ), 1)) := by
  intro F _ σ
  have hσ1 : (FiniteField.frobeniusAlgHom (ZMod 2) F) ^ 1 = σ := pow_one _
  have hrep_of : ∀ a : Fˣ × Fˣ,
      ∃! ijh : Fin (Nat.gcd (qInt 2 1 n) 3) × Fin (Nat.gcd (qInt 2 1 (n - ℓ)) 3) ×
          Fin (Nat.gcd (3 / Nat.gcd (qInt 2 1 n) 3) (3 / Nat.gcd (qInt 2 1 (n - ℓ)) 3)),
        IsHammingTrinomialEquiv σ h0 hℓ a
          (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt 2 1 n), ξ ^ (ijh.2.1 : ℕ)) := fun a ↦ by
    have hrep := existsUnique_hammingTrinomialEquiv_galoisField 2 2 1 two_ne_zero h0 hℓ horder a
    dsimp only at hrep
    rwa [hσ1, show 2 ^ 2 - 1 = 3 by decide] at hrep
  refine ⟨?_, fun hn hℓ_odd a ↦ ?_, fun hn hℓ_even a ↦ ?_, fun hn hℓ_even a ↦ ?_,
    fun hn hℓ_odd a ↦ ?_⟩
  · have hq := card_quotient_hammingTrinomialSubgroup_galoisField 2 2 1 n ℓ two_ne_zero horder
    dsimp [exampleHammingClassFormula] at hq
    change Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ n ℓ ξ) = _
    rw [← hσ1, hq, example5_1_gcd_qInt_three n, example5_1_gcd_qInt_three (n - ℓ)]
    by_cases hn : n % 2 = 0 <;> by_cases hℓe : ℓ % 2 = 0
    · have hs : (n - ℓ) % 2 = 0 := by omega
      simp [hn, hℓe, hs]
    · have hs : (n - ℓ) % 2 = 1 := by omega
      simp [hn, hℓe, hs]
    · have hs : (n - ℓ) % 2 = 1 := by omega
      simp [hn, hℓe, hs]
    · have hs : (n - ℓ) % 2 = 0 := by omega
      simp [hn, hℓe, hs]
  · have hrep := hrep_of a
    have hd0 := (example5_1_case1_odd_odd hℓ.le hn hℓ_odd).1
    have hdℓ := (example5_1_case1_odd_odd hℓ.le hn hℓ_odd).2.1
    rw [hd0, hdℓ, show Nat.gcd (3 / 1) (3 / 3) = 1 by decide] at hrep
    simpa using existsUnique_fin3_second hrep
  · have hrep := hrep_of a
    have hd0 := (example5_1_case2_even_even hℓ.le hn hℓ_even).1
    have hdℓ := (example5_1_case2_even_even hℓ.le hn hℓ_even).2.1
    rw [hd0, hdℓ, show Nat.gcd (3 / 3) (3 / 3) = 1 by decide] at hrep
    simpa using existsUnique_fin3_first_second hrep
  · have hrep := hrep_of a
    have hd0 := (example5_1_case3_odd_even hℓ.le hn hℓ_even).1
    have hdℓ := (example5_1_case3_odd_even hℓ.le hn hℓ_even).2.1
    rw [hd0, hdℓ, show Nat.gcd (3 / 1) (3 / 1) = 3 by decide] at hrep
    simpa using existsUnique_fin3_third hrep
  · have hrep := hrep_of a
    have hd0 := (example5_1_case4_even_odd hℓ.le hn hℓ_odd).1
    have hdℓ := (example5_1_case4_even_odd hℓ.le hn hℓ_odd).2.1
    rw [hd0, hdℓ, show Nat.gcd (3 / 3) (3 / 1) = 1 by decide] at hrep
    simpa using existsUnique_fin3_first hrep

end Example5_1

end Papers.arxiv_2507_17571
