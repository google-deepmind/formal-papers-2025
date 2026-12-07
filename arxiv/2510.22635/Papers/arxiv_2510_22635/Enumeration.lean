module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "A Sieve on
   Rational Imbalances and the First Appearance of Denominators", arXiv:2510.22635 (v2),
   https://arxiv.org/abs/2510.22635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22635.Basic

/-!
# Completeness of the Enumeration and Lexicographic Coprime Sieve

Formalization of Section 6 of Paul Alexander Bilokon,
*A Sieve on Rational Imbalances and the First Appearance of Denominators*
(`arXiv:2510.22635v2`), establishing:
1. Bijectivity of the imbalance map $(p,q) \mapsto (p-q)/(p+q)$ from coprime pairs
   $p > q > 0$ onto $(0,1) \cap \mathbb{Q}$, and its symmetric extension from all coprime
   positive pairs $(p,q)$ onto $(-1,1) \cap \mathbb{Q}$.
2. Refutation of injectivity without coprimality, surjectivity onto $(-1,1) \cap \mathbb{Q}$
   under $p > q > 0$, and the sign-symmetry claim $\Phi(p, -q) = -\Phi(p, q)$.
3. Lexicographic coprime sieve enumeration `sieveUnitRatEnum` of $(0,1) \cap \mathbb{Q}$, and
   equivalence between coprimality of `sievePairOfIndex k` and non-repetition `isNewImbalanceAt k`.

## Main declarations

* `Papers.arxiv_2510_22635.imbalance_surjOn_Ioo_zero_one`:
  surjectivity onto $(0,1) \cap \mathbb{Q}$ via the parity witness construction (Section 6.1).
* `Papers.arxiv_2510_22635.imbalance_surjOn_Ioo_neg_one_one`:
  surjectivity onto $(-1,1) \cap \mathbb{Q}$ from coprime positive pairs.
* `Papers.arxiv_2510_22635.imbalance_injOn_coprime`:
  injectivity on coprime pairs $p > q > 0$ (Section 6.2).
* `Papers.arxiv_2510_22635.coprimePairEquivUnitRat`:
  equivalence $\{(p,q) \in \mathbb{N}^2 : 0 < q < p,\, \gcd(p,q)=1\} \simeq (0,1) \cap \mathbb{Q}$.
* `Papers.arxiv_2510_22635.coprimePosPairEquivSymmetricRat`:
  symmetric equivalence
  $\{(p,q) \in \mathbb{N}^2 : 0 < p, q,\, \gcd(p,q)=1\} \simeq (-1,1) \cap \mathbb{Q}$.
* `Papers.arxiv_2510_22635.isNewImbalanceAt`,
  `Papers.arxiv_2510_22635.isNewImbalanceAt_iff_coprime`:
  equivalence between first appearance of an imbalance in the lexicographic sieve and
  coprimality.
* `Papers.arxiv_2510_22635.sieveUnitRatEnum`,
  `Papers.arxiv_2510_22635.sieveUnitRatEnum_bijOn`:
  duplicate-free enumeration of $(0,1) \cap \mathbb{Q}$ in lexicographic sieve order.

## Source correspondence

* Section 6, Completeness of the Enumeration, `main__8_.tex:190-205`.
* Section 7 ("via the sieve"), lexicographic duplicate-free sieve, `main__8_.tex:222-233`.

## Formalization notes

* Section 6 (`main__8_.tex:192-205`) states
  $\Phi : \{(p,q) : p > q > 0\} \to (-1,1) \cap \mathbb{Q}$ is injective without restricting to
  coprime pairs $\gcd(p,q) = 1$, writes $(-1,1)$ for the image of $p > q > 0$ (which is
  $(0,1) \cap \mathbb{Q}$, with $(-1,1) \cap \mathbb{Q}$ arising under sign symmetry
  $(p,q) \mapsto (q,p)$ and $p = q = 1$), and states $\Phi(p,-q) = -\Phi(p,q)$ instead of
  $\Phi(q,p) = -\Phi(p,q)$. See `not_injOn_imbalance_admissible`,
  `not_surjOn_imbalance_pos_Ioo_neg_one_one`, and `not_imbalance_neg_snd_eq_neg`.
-/

public section

namespace Papers.arxiv_2510_22635

/-- Parity witness producing a coprime pair $(p,q)$ with $0 < q < p$ and $\delta(p,q) = a/d$
for coprime integers $0 < a < d$ (Section 6.1). -/
def parityWitnessPair (a d : ℕ) : ℕ × ℕ :=
  if Even (d + a) then ((d + a) / 2, (d - a) / 2) else (d + a, d - a)

theorem parityWitnessPair_def (a d : ℕ) :
    parityWitnessPair a d =
      if Even (d + a) then ((d + a) / 2, (d - a) / 2) else (d + a, d - a) := by
  unfold parityWitnessPair; rfl

/-- Unified signed parity witness producing a coprime positive pair $(p,q)$ with
$\delta(p,q) = a/d$ for all lowest-terms rationals $a/d \in (-1, 1)$ (`main__8_.tex:200`). -/
def signedParityWitnessPair (a : ℤ) (d : ℕ) : ℕ × ℕ :=
  if Even ((d : ℤ) + a) then
    (((d : ℤ) + a).natAbs / 2, ((d : ℤ) - a).natAbs / 2)
  else
    (((d : ℤ) + a).natAbs, ((d : ℤ) - a).natAbs)

theorem signedParityWitnessPair_def (a : ℤ) (d : ℕ) :
    signedParityWitnessPair a d =
      if Even ((d : ℤ) + a) then
        (((d : ℤ) + a).natAbs / 2, ((d : ℤ) - a).natAbs / 2)
      else
        (((d : ℤ) + a).natAbs, ((d : ℤ) - a).natAbs) := by
  unfold signedParityWitnessPair; rfl

theorem signedParityWitnessPair_spec {a : ℤ} {d : ℕ} (hd : 0 < d)
    (hlo : -(d : ℤ) < a) (hhi : a < (d : ℤ)) (hcop : Nat.Coprime a.natAbs d) :
    let pq := signedParityWitnessPair a d
    0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = (a : ℚ) / (d : ℚ) := by
  rw [signedParityWitnessPair_def]
  split_ifs with heven
  · dsimp only
    rcases heven with ⟨k, hk⟩
    have hp_eq : ((d : ℤ) + a).natAbs / 2 = k.natAbs := by
      rw [show (d : ℤ) + a = 2 * k by omega, Int.natAbs_mul,
        show (2 : ℤ).natAbs = 2 from rfl, Nat.mul_div_right _ (by omega)]
    have hq_eq : ((d : ℤ) - a).natAbs / 2 = (k - a).natAbs := by
      rw [show (d : ℤ) - a = 2 * (k - a) by omega, Int.natAbs_mul,
        show (2 : ℤ).natAbs = 2 from rfl, Nat.mul_div_right _ (by omega)]
    rw [hp_eq, hq_eq]
    have hp_cast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega)
    have hq_cast : ((k - a).natAbs : ℤ) = k - a := Int.natAbs_of_nonneg (by omega)
    have hadd_pq : k.natAbs + (k - a).natAbs = d := by omega
    have hcop_pq : Nat.Coprime k.natAbs (k - a).natAbs := by
      set g := Nat.gcd k.natAbs (k - a).natAbs
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd_d : g ∣ d := hadd_pq ▸ Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hdvd_a : g ∣ a.natAbs := by
        have hsub_z : (g : ℤ) ∣ a := by
          rw [show a = (k.natAbs : ℤ) - ((k - a).natAbs : ℤ) by omega]
          exact Int.dvd_sub (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
            (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _))
        exact Int.ofNat_dvd_left.mp hsub_z
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_a hdvd_d)
    have himb : imbalance (k.natAbs : ℤ) ((k - a).natAbs : ℤ) = (a : ℚ) / (d : ℚ) := by
      rw [imbalance_def, hp_cast, hq_cast, eq_div_iff (Nat.cast_ne_zero.mpr hd.ne'),
        show k - (k - a) = a by ring, show k + (k - a) = (d : ℤ) by omega]
      push_cast
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')
    exact ⟨Int.natAbs_pos.mpr (by omega), Int.natAbs_pos.mpr (by omega), hcop_pq, himb⟩
  · dsimp only
    have hp_cast : (((d : ℤ) + a).natAbs : ℤ) = (d : ℤ) + a :=
      Int.natAbs_of_nonneg (by omega)
    have hq_cast : (((d : ℤ) - a).natAbs : ℤ) = (d : ℤ) - a :=
      Int.natAbs_of_nonneg (by omega)
    have hcop_pq : Nat.Coprime ((d : ℤ) + a).natAbs ((d : ℤ) - a).natAbs := by
      have hgcd_da : Int.gcd (d : ℤ) a = 1 := by
        rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
        exact hcop.gcd_eq_one
      exact gcd_add_sub_eq_one_of_not_even hgcd_da heven
    have himb : imbalance (((d : ℤ) + a).natAbs : ℤ) (((d : ℤ) - a).natAbs : ℤ) =
        (a : ℚ) / (d : ℚ) := by
      rw [imbalance_def, hp_cast, hq_cast,
        show ((d : ℤ) + a) - ((d : ℤ) - a) = 2 * a by ring,
        show ((d : ℤ) + a) + ((d : ℤ) - a) = 2 * (d : ℤ) by ring]
      push_cast
      exact mul_div_mul_left _ _ (by norm_num)
    exact ⟨Int.natAbs_pos.mpr (by omega), Int.natAbs_pos.mpr (by omega), hcop_pq, himb⟩

private theorem parityWitnessPair_eq_signed {a d : ℕ} (had : a ≤ d) :
    parityWitnessPair a d = signedParityWitnessPair (a : ℤ) d := by
  rw [parityWitnessPair_def, signedParityWitnessPair_def]
  have hadd : ((d : ℤ) + (a : ℤ)).natAbs = d + a := by
    rw [← Nat.cast_add, Int.natAbs_natCast]
  have hsub : ((d : ℤ) - (a : ℤ)).natAbs = d - a := by
    rw [show (d : ℤ) - (a : ℤ) = ((d - a : ℕ) : ℤ) by omega, Int.natAbs_natCast]
  have hev : Even ((d : ℤ) + (a : ℤ)) ↔ Even (d + a) := by
    rw [← Nat.cast_add, Int.even_natCast]
  simp only [hev, hadd, hsub]

theorem parityWitnessPair_spec {a d : ℕ} (ha : 0 < a) (had : a < d)
    (hcop : Nat.Coprime a d) :
    let pq := parityWitnessPair a d
    0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = (a : ℚ) / (d : ℚ) := by
  rw [parityWitnessPair_eq_signed had.le]
  have hw := signedParityWitnessPair_spec (by omega : 0 < d) (by omega : -(d : ℤ) < (a : ℤ))
    (by omega : (a : ℤ) < d) (by simpa using hcop)
  refine ⟨hw.2.1, ?_, hw.2.2.1, by simpa using hw.2.2.2⟩
  set pq := signedParityWitnessPair (a : ℤ) d
  have himb_pos : (0 : ℚ) < ((pq.1 : ℤ) - (pq.2 : ℤ) : ℚ) / ((pq.1 : ℤ) + (pq.2 : ℤ) : ℚ) := by
    rw [← Int.cast_sub, ← Int.cast_add, ← imbalance_def, hw.2.2.2]
    exact div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (by omega))
  have hden : (0 : ℚ) < ((pq.1 : ℤ) + (pq.2 : ℤ) : ℚ) := by
    exact_mod_cast (by omega : (0 : ℤ) < pq.1 + pq.2)
  have hlt : (pq.2 : ℤ) < (pq.1 : ℤ) := by
    have : (0 : ℤ) < (pq.1 : ℤ) - (pq.2 : ℤ) := by
      exact_mod_cast (div_pos_iff_of_pos_right hden).mp himb_pos
    omega
  exact_mod_cast hlt

private theorem parityWitnessPair_of_unitRat {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) :
    let pq := parityWitnessPair r.num.natAbs r.den
    0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = r := by
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr0
  have ha_pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have ha_cast : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hr_eq : (r.num.natAbs : ℚ) / (r.den : ℚ) = r := by
    rw [← Int.cast_natCast, ha_cast]
    exact Rat.num_div_den r
  have had : r.num.natAbs < r.den := by
    have hd_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
    exact_mod_cast (div_lt_one hd_pos).mp (hr_eq ▸ hr1)
  have hw := parityWitnessPair_spec ha_pos had r.reduced
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.trans hr_eq⟩

/-- **Section 6.1 (Surjectivity)**: Every rational $r \in (0, 1)$ is realized as
$\delta(p,q)$ for a coprime pair $(p, q)$ with $0 < q < p$. -/
theorem imbalance_surjOn_Ioo_zero_one :
    Set.SurjOn (fun pq : ℕ × ℕ ↦ imbalance (pq.1 : ℤ) (pq.2 : ℤ))
      {pq : ℕ × ℕ | 0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2}
      {r : ℚ | 0 < r ∧ r < 1} := by
  rintro r ⟨hr0, hr1⟩
  have hw := parityWitnessPair_of_unitRat hr0 hr1
  exact ⟨parityWitnessPair r.num.natAbs r.den, ⟨hw.1, hw.2.1, hw.2.2.1⟩, hw.2.2.2⟩

/-- **Section 6.2 (Injectivity on coprime positive pairs)**: On positive pairs $(p, q)$ with
$\gcd(p, q) = 1$, $\delta(p, q)$ uniquely determines $(p, q)$. -/
theorem imbalance_injOn_coprime_pos :
    Set.InjOn (fun pq : ℕ × ℕ ↦ imbalance (pq.1 : ℤ) (pq.2 : ℤ))
      {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} := by
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁, hcop₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂, hcop₂⟩ heq
  dsimp only at hp₁ hq₁ hcop₁ hp₂ hq₂ hcop₂ heq
  rw [imbalance_def, imbalance_def] at heq
  have hden₁ : (((p₁ : ℤ) + (q₁ : ℤ) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (p₁ : ℤ) + q₁ ≠ 0)
  have hden₂ : (((p₂ : ℤ) + (q₂ : ℤ) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (p₂ : ℤ) + q₂ ≠ 0)
  rw [div_eq_div_iff hden₁ hden₂] at heq
  have hcross_z : ((p₁ : ℤ) - (q₁ : ℤ)) * ((p₂ : ℤ) + (q₂ : ℤ)) =
      ((p₂ : ℤ) - (q₂ : ℤ)) * ((p₁ : ℤ) + (q₁ : ℤ)) := by
    exact_mod_cast heq
  have hmul : p₁ * q₂ = p₂ * q₁ := by
    have : 2 * ((p₁ : ℤ) * (q₂ : ℤ)) = 2 * ((p₂ : ℤ) * (q₁ : ℤ)) := by linarith
    omega
  have hp_eq : p₁ = p₂ := Nat.dvd_antisymm
    (hcop₁.dvd_of_dvd_mul_right ⟨q₂, hmul.symm⟩)
    (hcop₂.dvd_of_dvd_mul_right ⟨q₁, hmul⟩)
  subst hp_eq
  have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hp₁ hmul.symm
  exact Prod.ext rfl hq_eq

theorem imbalance_injOn_coprime :
    Set.InjOn (fun pq : ℕ × ℕ ↦ imbalance (pq.1 : ℤ) (pq.2 : ℤ))
      {pq : ℕ × ℕ | 0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2} := by
  refine imbalance_injOn_coprime_pos.mono ?_
  rintro ⟨p, q⟩ ⟨hq, hqp, hcop⟩
  exact ⟨by omega, hq, hcop⟩

private def unitRatToCoprimePair (r : {r : ℚ // 0 < r ∧ r < 1}) :
    {pq : ℕ × ℕ // 0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2} :=
  let hw := parityWitnessPair_of_unitRat r.2.1 r.2.2
  ⟨parityWitnessPair r.1.num.natAbs r.1.den, hw.1, hw.2.1, hw.2.2.1⟩

private theorem unitRatToCoprimePair_right_inv (r : {r : ℚ // 0 < r ∧ r < 1}) :
    imbalance ((unitRatToCoprimePair r).1.1 : ℤ) ((unitRatToCoprimePair r).1.2 : ℤ) = r.1 :=
  (parityWitnessPair_of_unitRat r.2.1 r.2.2).2.2.2

/-- **Section 6**: Computable bijection between coprime pairs $0 < q < p$ and
$(0, 1) \cap \mathbb{Q}$. -/
def coprimePairEquivUnitRat :
    {pq : ℕ × ℕ // 0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2} ≃
      {r : ℚ // 0 < r ∧ r < 1} where
  toFun pq := ⟨imbalance (pq.1.1 : ℤ) (pq.1.2 : ℤ),
    imbalance_pos (Int.natCast_pos.mpr pq.2.1) (Int.ofNat_lt.mpr pq.2.2.1),
    imbalance_lt_one (Int.natCast_pos.mpr pq.2.1) (Int.ofNat_lt.mpr pq.2.2.1)⟩
  invFun := unitRatToCoprimePair
  left_inv pq := Subtype.ext (imbalance_injOn_coprime
    (unitRatToCoprimePair _).2 pq.2 (unitRatToCoprimePair_right_inv _))
  right_inv r := Subtype.ext (unitRatToCoprimePair_right_inv r)

@[simp]
theorem coprimePairEquivUnitRat_apply
    (pq : {pq : ℕ × ℕ // 0 < pq.2 ∧ pq.2 < pq.1 ∧ Nat.Coprime pq.1 pq.2}) :
    (coprimePairEquivUnitRat pq : ℚ) = imbalance (pq.1.1 : ℤ) (pq.1.2 : ℤ) := by
  unfold coprimePairEquivUnitRat; rfl

@[simp]
theorem coprimePairEquivUnitRat_symm_apply (r : {r : ℚ // 0 < r ∧ r < 1}) :
    (coprimePairEquivUnitRat.symm r : ℕ × ℕ) =
      parityWitnessPair r.1.num.natAbs r.1.den := by
  unfold coprimePairEquivUnitRat unitRatToCoprimePair; rfl

private theorem imbalance_mem_Ioo_neg_one_one {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    -1 < imbalance p q ∧ imbalance p q < 1 := by
  rw [imbalance_def]
  have hden : (0 : ℚ) < (((p + q : ℤ) : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 < p + q)
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden]
  have hpq : (0 : ℚ) < (p : ℚ) ∧ (0 : ℚ) < (q : ℚ) :=
    ⟨Int.cast_pos.mpr hp, Int.cast_pos.mpr hq⟩
  push_cast
  exact ⟨by linarith, by linarith⟩

private theorem signedParityWitnessPair_of_symmRat {r : ℚ} (hr0 : -1 < r) (hr1 : r < 1) :
    let pq := signedParityWitnessPair r.num r.den
    0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = r := by
  have hd : 0 < r.den := r.den_pos
  have hd_q : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr hd
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hlo : -(r.den : ℤ) < r.num := by
    have h1 : -(r.den : ℚ) < (r.num : ℚ) := by linarith [(lt_div_iff₀ hd_q).mp (hr_eq ▸ hr0)]
    exact_mod_cast h1
  have hhi : r.num < (r.den : ℤ) := by
    exact_mod_cast (div_lt_one hd_q).mp (hr_eq ▸ hr1)
  have hw := signedParityWitnessPair_spec hd hlo hhi r.reduced
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.trans hr_eq⟩

/-- **Section 6.1 (Symmetric surjectivity)**: Every rational $r \in (-1, 1)$ is realized as
$\delta(p, q)$ for a coprime positive pair $(p, q)$ with $0 < p$ and $0 < q$. -/
theorem imbalance_surjOn_Ioo_neg_one_one :
    Set.SurjOn (fun pq : ℕ × ℕ ↦ imbalance (pq.1 : ℤ) (pq.2 : ℤ))
      {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}
      {r : ℚ | -1 < r ∧ r < 1} := by
  rintro r ⟨hr0, hr1⟩
  have hw := signedParityWitnessPair_of_symmRat hr0 hr1
  exact ⟨signedParityWitnessPair r.num r.den, ⟨hw.1, hw.2.1, hw.2.2.1⟩, hw.2.2.2⟩

private def symmRatToCoprimePair (r : {r : ℚ // -1 < r ∧ r < 1}) :
    {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} :=
  let hw := signedParityWitnessPair_of_symmRat r.2.1 r.2.2
  ⟨signedParityWitnessPair r.1.num r.1.den, hw.1, hw.2.1, hw.2.2.1⟩

private theorem symmRatToCoprimePair_right_inv (r : {r : ℚ // -1 < r ∧ r < 1}) :
    imbalance ((symmRatToCoprimePair r).1.1 : ℤ) ((symmRatToCoprimePair r).1.2 : ℤ) = r.1 :=
  (signedParityWitnessPair_of_symmRat r.2.1 r.2.2).2.2.2

/-- **Section 6 (Symmetric extension to $(-1, 1) \cap \mathbb{Q}$)**:
Computable bijection between all coprime positive pairs $(p, q)$ ($p, q \ge 1$) and
$(-1, 1) \cap \mathbb{Q}$ via `signedParityWitnessPair`. -/
def coprimePosPairEquivSymmetricRat :
    {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2} ≃
      {r : ℚ // -1 < r ∧ r < 1} where
  toFun pq := ⟨imbalance (pq.1.1 : ℤ) (pq.1.2 : ℤ),
    imbalance_mem_Ioo_neg_one_one (Int.natCast_pos.mpr pq.2.1) (Int.natCast_pos.mpr pq.2.2.1)⟩
  invFun := symmRatToCoprimePair
  left_inv pq := Subtype.ext (imbalance_injOn_coprime_pos
    (symmRatToCoprimePair _).2 pq.2 (symmRatToCoprimePair_right_inv _))
  right_inv r := Subtype.ext (symmRatToCoprimePair_right_inv r)

@[simp]
theorem coprimePosPairEquivSymmetricRat_apply
    (pq : {pq : ℕ × ℕ // 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2}) :
    (coprimePosPairEquivSymmetricRat pq : ℚ) = imbalance (pq.1.1 : ℤ) (pq.1.2 : ℤ) := by
  unfold coprimePosPairEquivSymmetricRat; rfl

@[simp]
theorem coprimePosPairEquivSymmetricRat_symm_apply (r : {r : ℚ // -1 < r ∧ r < 1}) :
    (coprimePosPairEquivSymmetricRat.symm r : ℕ × ℕ) =
      signedParityWitnessPair r.1.num r.1.den := by
  unfold coprimePosPairEquivSymmetricRat symmRatToCoprimePair; rfl

/-- Counterexample showing coprimality is required for injectivity in Section 6:
$\delta(2, 1) = \delta(4, 2) = 1/3$. -/
theorem imbalance_two_one_eq_four_two :
    imbalance 2 1 = imbalance 4 2 := by
  simpa using
    (imbalance_mul_left (k := 2) (p := 2) (q := 1) (by omega)
      (by decide : (2 : ℤ) + 1 ≠ 0)).symm

/-- Explicit universal-quantifier refutation of Section 6 (`main__8_.tex:194-205`):
$\delta$ is not injective on all admissible pairs $p > q > 0$ without coprimality. -/
theorem not_injOn_imbalance_admissible :
    ¬ Set.InjOn (fun pq : ℕ × ℕ ↦ imbalance (pq.1 : ℤ) (pq.2 : ℤ))
      {pq : ℕ × ℕ | 2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1} := by
  intro hinj
  have heq := hinj (x₁ := (2, 1)) (by decide) (x₂ := (4, 2)) (by decide)
    imbalance_two_one_eq_four_two
  exact absurd heq (by decide)

/-- Explicit refutation of Section 6 (`main__8_.tex:194-196`): $\Phi(p, q) = (p - q)/(p + q)$
restricted to $p > q > 0$ does not surject onto $(-1, 1) \cap \mathbb{Q}$ (since $\delta(p, q) > 0$
for all $p > q > 0$, so $0$ is omitted). -/
theorem not_surjOn_imbalance_pos_Ioo_neg_one_one :
    ¬ Set.SurjOn (fun pq : ℕ × ℕ ↦ imbalance (pq.1 : ℤ) (pq.2 : ℤ))
      {pq : ℕ × ℕ | 0 < pq.2 ∧ pq.2 < pq.1}
      {r : ℚ | -1 < r ∧ r < 1} := by
  intro hsurj
  rcases hsurj (by norm_num : (0 : ℚ) ∈ {r : ℚ | -1 < r ∧ r < 1}) with ⟨⟨p, q⟩, ⟨hq, hqp⟩, heq⟩
  have hpos : 0 < imbalance (p : ℤ) (q : ℤ) :=
    imbalance_pos (Int.natCast_pos.mpr hq) (Int.ofNat_lt.mpr hqp)
  linarith

/-- Explicit universal-quantifier refutation of the sign symmetry claim
$\Phi(p, -q) = -\Phi(p, q)$ in Section 6 (`main__8_.tex:197`) under $p > q > 0$. -/
theorem not_imbalance_neg_snd_eq_neg :
    ¬ ∀ p q : ℤ, p > q → q > 0 → imbalance p (-q) = -imbalance p q := by
  intro hall
  have h := hall 2 1 (by omega) (by omega)
  rw [imbalance_def, imbalance_def] at h
  norm_num at h

/-- Existence of a coprime sieve index strictly above any bound `b`. -/
theorem exists_coprime_sieveIndex_gt (b : ℕ) :
    ∃ m : ℕ, b < m ∧ Nat.Coprime (sievePairOfIndex m).1 (sievePairOfIndex m).2 := by
  set k := b + 2
  refine ⟨iterationIndex (k + 2) (k + 1), ?_, ?_⟩
  · have hle : k ≤ k * (k + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_le_mul_left k (by omega))
    rw [iterationIndex_def, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
    omega
  · rw [sievePairOfIndex_iterationIndex (by omega) (by omega) (by omega)]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (k + 1))

/-- The index in `sievePairOfIndex` of the `n`-th coprime pair in lexicographic sieve order. -/
noncomputable def coprimeSieveIndex : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.find (exists_coprime_sieveIndex_gt (coprimeSieveIndex n))

theorem coprimeSieveIndex_zero : coprimeSieveIndex 0 = 0 := by
  simp only [coprimeSieveIndex]

theorem coprimeSieveIndex_succ (n : ℕ) :
    coprimeSieveIndex (n + 1) = Nat.find (exists_coprime_sieveIndex_gt (coprimeSieveIndex n)) := by
  simp only [coprimeSieveIndex]

theorem coprimeSieveIndex_lt_succ (n : ℕ) :
    coprimeSieveIndex n < coprimeSieveIndex (n + 1) := by
  rw [coprimeSieveIndex_succ]
  exact (Nat.find_spec (exists_coprime_sieveIndex_gt (coprimeSieveIndex n))).1

theorem coprimeSieveIndex_strictMono : StrictMono coprimeSieveIndex :=
  strictMono_nat_of_lt_succ coprimeSieveIndex_lt_succ

theorem coprimeSieveIndex_coprime (n : ℕ) :
    Nat.Coprime (sievePairOfIndex (coprimeSieveIndex n)).1
      (sievePairOfIndex (coprimeSieveIndex n)).2 := by
  cases n with
  | zero => rw [coprimeSieveIndex_zero, sievePairOfIndex_zero]; decide
  | succ n =>
    rw [coprimeSieveIndex_succ]
    exact (Nat.find_spec (exists_coprime_sieveIndex_gt (coprimeSieveIndex n))).2

theorem exists_coprimeSieveIndex_eq {idx : ℕ}
    (hcop : Nat.Coprime (sievePairOfIndex idx).1 (sievePairOfIndex idx).2) :
    ∃ n : ℕ, coprimeSieveIndex n = idx := by
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact ⟨0, coprimeSieveIndex_zero⟩
    · let prev := Nat.findGreatest
        (fun k ↦ Nat.Coprime (sievePairOfIndex k).1 (sievePairOfIndex k).2) (idx - 1)
      have hprev_le : prev ≤ idx - 1 := Nat.findGreatest_le (idx - 1)
      have hprev_lt : prev < idx := by omega
      have hprev_cop : Nat.Coprime (sievePairOfIndex prev).1 (sievePairOfIndex prev).2 :=
        Nat.findGreatest_spec
          (P := fun k ↦ Nat.Coprime (sievePairOfIndex k).1 (sievePairOfIndex k).2)
          (Nat.zero_le (idx - 1)) (by rw [sievePairOfIndex_zero]; decide)
      rcases ih prev hprev_lt hprev_cop with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      have hle_idx : coprimeSieveIndex (n + 1) ≤ idx := by
        rw [coprimeSieveIndex_succ]
        exact Nat.find_min' (exists_coprime_sieveIndex_gt (coprimeSieveIndex n)) ⟨by omega, hcop⟩
      have hnot_lt : ¬ coprimeSieveIndex (n + 1) < idx := by
        intro hlt
        have hle_prev : coprimeSieveIndex (n + 1) ≤ prev :=
          Nat.le_findGreatest (by omega) (coprimeSieveIndex_coprime (n + 1))
        have := coprimeSieveIndex_lt_succ n
        omega
      omega

/-- Predicate holding at sieve index `k` when the imbalance at `sievePairOfIndex k`
has not appeared at any earlier index `j < k`. -/
def isNewImbalanceAt (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k →
    imbalance ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
      imbalance ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ)

theorem isNewImbalanceAt_def (k : ℕ) :
    isNewImbalanceAt k =
      (∀ j : ℕ, j < k →
        imbalance ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
          imbalance ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ)) := by
  unfold isNewImbalanceAt; rfl

@[simp]
theorem isNewImbalanceAt_iff (k : ℕ) :
    isNewImbalanceAt k ↔
      ∀ j : ℕ, j < k →
        imbalance ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) ≠
          imbalance ((sievePairOfIndex k).1 : ℤ) ((sievePairOfIndex k).2 : ℤ) := by
  rw [isNewImbalanceAt_def]

/-- Filtering `sievePairOfIndex` to coprime pairs is equivalent to keeping each imbalance
on its first lexicographic appearance (Section 7's duplicate-free sieve). -/
theorem isNewImbalanceAt_iff_coprime (k : ℕ) :
    isNewImbalanceAt k ↔ Nat.Coprime (sievePairOfIndex k).1 (sievePairOfIndex k).2 := by
  have hk := sievePairOfIndex_admissible k
  set p := (sievePairOfIndex k).1
  set q := (sievePairOfIndex k).2
  constructor
  · intro hnew
    by_contra hncop
    set g := Nat.gcd p q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p (by omega)
    have hg_ne_one : g ≠ 1 := by rwa [Nat.coprime_iff_gcd_eq_one] at hncop
    have hg_ge_two : 2 ≤ g := by omega
    have hgdvd_p : g ∣ p := Nat.gcd_dvd_left p q
    have hgdvd_q : g ∣ q := Nat.gcd_dvd_right p q
    set p' := p / g
    set q' := q / g
    have hp_mul : g * p' = p := Nat.mul_div_cancel' hgdvd_p
    have hq_mul : g * q' = q := Nat.mul_div_cancel' hgdvd_q
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_q) hg_pos
    have hqp' : q' < p' := by
      by_contra hle
      have hle' : p' ≤ q' := by omega
      have : g * p' ≤ g * q' := Nat.mul_le_mul_left g hle'
      omega
    have hp'_ge : 2 ≤ p' := by omega
    have hp'_lt : p' < p := by
      have : 1 * p' < g * p' := Nat.mul_lt_mul_of_pos_right hg_ge_two (by omega)
      omega
    let j := iterationIndex p' q'
    have hj_eq : sievePairOfIndex j = (p', q') :=
      sievePairOfIndex_iterationIndex hp'_ge hq'_pos hqp'
    have hj_lt : j < k := by
      have hlt := iterationIndex_strictMono hq'_pos hqp' hk.2.1 hk.2.2 (Or.inl hp'_lt)
      rwa [iterationIndex_sievePairOfIndex k] at hlt
    have himb : imbalance ((sievePairOfIndex j).1 : ℤ) ((sievePairOfIndex j).2 : ℤ) =
        imbalance (p : ℤ) (q : ℤ) := by
      rw [hj_eq]
      have hmul := imbalance_mul_left (k := (g : ℤ)) (p := (p' : ℤ)) (q := (q' : ℤ))
        (by exact_mod_cast hg_pos.ne') (by exact_mod_cast (by omega : p' + q' ≠ 0))
      rw [← hmul]
      have hp_z : (g : ℤ) * (p' : ℤ) = (p : ℤ) := by exact_mod_cast hp_mul
      have hq_z : (g : ℤ) * (q' : ℤ) = (q : ℤ) := by exact_mod_cast hq_mul
      rw [hp_z, hq_z]
    exact hnew j hj_lt himb
  · intro hcop
    rw [isNewImbalanceAt_iff]
    intro j hj heq
    have hj_adm := sievePairOfIndex_admissible j
    set pj := (sievePairOfIndex j).1
    set qj := (sievePairOfIndex j).2
    set g := Nat.gcd pj qj
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right pj (by omega)
    have hgdvd_pj : g ∣ pj := Nat.gcd_dvd_left pj qj
    have hgdvd_qj : g ∣ qj := Nat.gcd_dvd_right pj qj
    set pj' := pj / g
    set qj' := qj / g
    have hpj_mul : g * pj' = pj := Nat.mul_div_cancel' hgdvd_pj
    have hqj_mul : g * qj' = qj := Nat.mul_div_cancel' hgdvd_qj
    have hqj'_pos : 0 < qj' := Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_qj) hg_pos
    have hqpj' : qj' < pj' := by
      by_contra hle
      have hle' : pj' ≤ qj' := by omega
      have : g * pj' ≤ g * qj' := Nat.mul_le_mul_left g hle'
      omega
    have hcop_j' : Nat.Coprime pj' qj' := Nat.coprime_div_gcd_div_gcd hg_pos
    have himb_j' : imbalance (pj' : ℤ) (qj' : ℤ) = imbalance (p : ℤ) (q : ℤ) := by
      have hmul := imbalance_mul_left (k := (g : ℤ)) (p := (pj' : ℤ)) (q := (qj' : ℤ))
        (by exact_mod_cast hg_pos.ne') (by exact_mod_cast (by omega : pj' + qj' ≠ 0))
      have hp_z : (g : ℤ) * (pj' : ℤ) = (pj : ℤ) := by exact_mod_cast hpj_mul
      have hq_z : (g : ℤ) * (qj' : ℤ) = (qj : ℤ) := by exact_mod_cast hqj_mul
      rw [← hmul, hp_z, hq_z]
      exact heq
    have hpq_eq : (pj', qj') = (p, q) :=
      imbalance_injOn_coprime ⟨hqj'_pos, hqpj', hcop_j'⟩ ⟨hk.2.1, hk.2.2, hcop⟩ himb_j'
    have hpj'_eq : pj' = p := congrArg Prod.fst hpq_eq
    have hqj'_eq : qj' = q := congrArg Prod.snd hpq_eq
    have hlex := sievePairOfIndex_lt_iff.mp hj
    rcases hlex with hlt_p | ⟨heq_p, hlt_q⟩
    · have : p ≤ pj := by
        rw [← hpj_mul, hpj'_eq]
        exact Nat.le_mul_of_pos_left p hg_pos
      omega
    · have hg_one : g = 1 := by
        have h1 : g * p = 1 * p := by
          calc g * p = g * pj' := by rw [hpj'_eq]
            _ = pj := hpj_mul
            _ = p := heq_p
            _ = 1 * p := (Nat.one_mul p).symm
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h1
      have : qj = q := by
        rw [← hqj_mul, hg_one, Nat.one_mul, hqj'_eq]
      omega

theorem coprimeSieveIndex_isNewImbalanceAt (n : ℕ) :
    isNewImbalanceAt (coprimeSieveIndex n) :=
  (isNewImbalanceAt_iff_coprime (coprimeSieveIndex n)).mpr (coprimeSieveIndex_coprime n)

theorem exists_coprimeSieveIndex_eq_of_isNewImbalanceAt {idx : ℕ}
    (hnew : isNewImbalanceAt idx) :
    ∃ n : ℕ, coprimeSieveIndex n = idx :=
  exists_coprimeSieveIndex_eq ((isNewImbalanceAt_iff_coprime idx).mp hnew)

/-- Canonical enumeration of $(0, 1) \cap \mathbb{Q}$ in lexicographic sieve order, obtained by
filtering `sievePairOfIndex` to coprime pairs. -/
noncomputable def sieveUnitRatEnum (n : ℕ) : ℚ :=
  let idx := coprimeSieveIndex n
  imbalance ((sievePairOfIndex idx).1 : ℤ) ((sievePairOfIndex idx).2 : ℤ)

theorem sieveUnitRatEnum_def (n : ℕ) :
    sieveUnitRatEnum n =
      imbalance ((sievePairOfIndex (coprimeSieveIndex n)).1 : ℤ)
        ((sievePairOfIndex (coprimeSieveIndex n)).2 : ℤ) := by
  unfold sieveUnitRatEnum; rfl

theorem sieveUnitRatEnum_bijOn :
    Set.BijOn sieveUnitRatEnum Set.univ {q : ℚ | 0 < q ∧ q < 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    have hadm := sievePairOfIndex_admissible (coprimeSieveIndex n)
    exact ⟨imbalance_pos (Int.natCast_pos.mpr hadm.2.1) (Int.ofNat_lt.mpr hadm.2.2),
      imbalance_lt_one (Int.natCast_pos.mpr hadm.2.1) (Int.ofNat_lt.mpr hadm.2.2)⟩
  · intro n₁ _ n₂ _ heq
    have h1 := sievePairOfIndex_admissible (coprimeSieveIndex n₁)
    have h2 := sievePairOfIndex_admissible (coprimeSieveIndex n₂)
    have hpq : sievePairOfIndex (coprimeSieveIndex n₁) =
        sievePairOfIndex (coprimeSieveIndex n₂) :=
      imbalance_injOn_coprime ⟨h1.2.1, h1.2.2, coprimeSieveIndex_coprime n₁⟩
        ⟨h2.2.1, h2.2.2, coprimeSieveIndex_coprime n₂⟩ heq
    have hidx : coprimeSieveIndex n₁ = coprimeSieveIndex n₂ := by
      have := congrArg (fun pq : ℕ × ℕ ↦ iterationIndex pq.1 pq.2) hpq
      rwa [iterationIndex_sievePairOfIndex, iterationIndex_sievePairOfIndex] at this
    exact coprimeSieveIndex_strictMono.injective hidx
  · rintro q hq
    rcases imbalance_surjOn_Ioo_zero_one hq with ⟨⟨p, q'⟩, ⟨hq', hqp', hcop'⟩, heq⟩
    dsimp only at hq' hqp' hcop' heq
    let idx := iterationIndex p q'
    have hpq : sievePairOfIndex idx = (p, q') :=
      sievePairOfIndex_iterationIndex (by omega) hq' hqp'
    have hmem : Nat.Coprime (sievePairOfIndex idx).1 (sievePairOfIndex idx).2 := by
      rw [hpq]; exact hcop'
    rcases exists_coprimeSieveIndex_eq hmem with ⟨n, hn⟩
    refine ⟨n, Set.mem_univ _, ?_⟩
    unfold sieveUnitRatEnum
    dsimp only
    rw [hn, hpq]
    exact heq

end Papers.arxiv_2510_22635
