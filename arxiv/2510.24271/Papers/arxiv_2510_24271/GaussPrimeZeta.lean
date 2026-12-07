module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, J. M. Luck, "Regularized
   products of Gauss and Eisenstein integers and primes", arXiv:2510.24271v2,
   https://arxiv.org/abs/2510.24271v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2510_24271.GaussZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
import PaperLib.NumberTheory.Zsqrtd.GaussianValuation

/-!
# Gaussian Prime Classification and Prime Zeta Functions

This module formalizes the first half of Section 3.2 of P. L. Krapivsky and J. M. Luck,
*"Regularized products of Gauss and Eisenstein integers and primes"* (`arXiv:2510.24271v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`1.tex`)

- **Section 3.2, Gaussian prime classification (lines 391–408)**: `infinite_gaussianPrimes`,
  `prime_one_add_i`, `prime_of_mod_four_eq_three`,
  `exists_gaussianPrime_splitting_of_mod_four_eq_one`, `gaussianPrime_classification`,
  `gaussianPrime_classification_exclusive`, `gaussianPrimeBase`, and fiber counts over
  `Nat.Primes`.
- **Section 3.2, Prime zeta `Z_4(s)`, typographical erratum (line 388), and Euler product `Z_4`
  (lines 379–417)**: `Z4`, `Z4_eq_coord`, `Z4_eq_partial_sum`,
  `not_summable_boldZ4_literal_sum` (repairing the `\sum` typo at `1.tex:388` to an Euler
  product), `boldZ4`, `boldZ4_eq_partial`, `boldZ4_eq_riemannZeta_mul_dirichletBeta`, and
  `boldZ4_eq_zeta4_div_four_pow`.
-/

public section

namespace Papers.arxiv_2510_24271

open Complex Filter Topology

/-! ### 1. Gaussian prime classification and multiplicities -/

/-- The finite $4$-element orbit $\{u z \mid u \in \mathbb{Z}[i]^\times\}$ of a Gaussian integer
$z$. -/
def gaussianUnitOrbit (z : GaussianInt) : Finset GaussianInt :=
  Finset.image (· * z) {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

/-- Definitional formula for `gaussianUnitOrbit`. -/
theorem gaussianUnitOrbit_def (z : GaussianInt) :
    gaussianUnitOrbit z = Finset.image (· * z) {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by rfl

private lemma unitFinset_eq_explicit :
    ({1, -1, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt) = GaussianInt.unitFinset := by
  ext u; simp [GaussianInt.mem_unitFinset_iff_isUnit, GaussianInt.isUnit_iff_eq]

/-- Membership in `gaussianUnitOrbit z` is equivalence up to associates in $\mathbb{Z}[i]$. -/
@[simp]
theorem mem_gaussianUnitOrbit {z w : GaussianInt} :
    w ∈ gaussianUnitOrbit z ↔ Associated z w := by
  rw [gaussianUnitOrbit_def, unitFinset_eq_explicit]
  simp only [Finset.mem_image, GaussianInt.mem_unitFinset_iff_isUnit]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨hu.unit, h ▸ mul_comm _ _⟩,
    fun ⟨u, h⟩ ↦ ⟨u, u.isUnit, h ▸ mul_comm _ _⟩⟩

/-- Every nonzero Gaussian integer has a $4$-element unit orbit. -/
theorem card_gaussianUnitOrbit_of_ne_zero {z : GaussianInt} (hz : z ≠ 0) :
    (gaussianUnitOrbit z).card = 4 := by
  rw [gaussianUnitOrbit_def, unitFinset_eq_explicit,
    Finset.card_image_of_injective _ (mul_left_injective₀ hz), GaussianInt.card_unitFinset]

private lemma norm_eq_of_associated {z w : GaussianInt} (h : Associated z w) :
    z.norm = w.norm := by
  obtain ⟨u, rfl⟩ := h
  rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit,
    mul_one]

private lemma norm_natCast_eq_sq (p : ℕ) : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
  simp [GaussianInt.norm_eq_sq_add_sq, sq]

private lemma norm_natAbs_dvd_sq_of_mul {z w : GaussianInt} {p : ℕ}
    (hw : (p : GaussianInt) = z * w) : z.norm.natAbs ∣ p ^ 2 := by
  have hn := congrArg (fun x : GaussianInt ↦ x.norm.natAbs) hw
  rw [Zsqrtd.norm_mul, norm_natCast_eq_sq, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast] at hn
  exact ⟨w.norm.natAbs, hn⟩

private lemma isUnit_of_norm_eq_sq_dvd {z w : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hz : z.norm = (p : ℤ) ^ 2) (hw : (p : GaussianInt) = z * w) : IsUnit w := by
  have hnorm := congrArg Zsqrtd.norm hw
  rw [Zsqrtd.norm_mul, norm_natCast_eq_sq, hz] at hnorm
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  exact (Zsqrtd.norm_eq_one_iff' (by decide) w).mp (by nlinarith)

/-- There are infinitely many Gaussian primes in $\mathbb{Z}[i]$. -/
theorem infinite_gaussianPrimes : Infinite {z : GaussianInt // Prime z} := by
  refine Infinite.of_not_fintype fun _ ↦ ?_
  let N : ℕ := Finset.univ.sup fun z : {z : GaussianInt // Prime z} ↦ z.1.norm.natAbs
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have hp_not_unit : ¬IsUnit (p : GaussianInt) := fun hu ↦ by
    have h1 := (Zsqrtd.norm_eq_one_iff' (by decide) (p : GaussianInt)).mpr hu
    rw [norm_natCast_eq_sq] at h1; have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  obtain ⟨π, hπ_irr, w, hw⟩ :=
    WfDvdMonoid.exists_irreducible_factor hp_not_unit (by exact_mod_cast hp.ne_zero)
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  obtain ⟨k, hk2, hpk⟩ := (Nat.dvd_prime_pow hp).mp (norm_natAbs_dvd_sq_of_mul hw)
  have hπ_ge2 := GaussianInt.two_le_norm_of_prime hπ_prime
  have hk0 : k ≠ 0 := by rintro rfl; simp at hpk; omega
  have hp_le : p ≤ π.norm.natAbs := hpk ▸ Nat.le_self_pow hk0 p
  have hle_N : π.norm.natAbs ≤ N := Finset.le_sup
    (f := fun z : {z : GaussianInt // Prime z} ↦ z.1.norm.natAbs) (Finset.mem_univ ⟨π, hπ_prime⟩)
  omega

/-- The ramified element $1 + i$ is prime in $\mathbb{Z}[i]$. -/
theorem prime_one_add_i : Prime (⟨1, 1⟩ : GaussianInt) :=
  (GaussianInt.mem_primeFinset.mp GaussianInt.one_add_i_mem_primeFinset_two).2

/-- A Gaussian integer is associated to $1 + i$ if and only if its norm equals $2$. -/
theorem associated_one_add_i_iff_norm_eq_two {z : GaussianInt} :
    Associated z ⟨1, 1⟩ ↔ z.norm = 2 := by
  refine ⟨fun h ↦ by rw [norm_eq_of_associated h]; decide, fun hnorm ↦ ?_⟩
  rw [GaussianInt.norm_eq_sq_add_sq] at hnorm
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩
  have him : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩
  rcases z with ⟨a, b⟩; dsimp at hre him hnorm
  rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
    rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;>
    first | omega | exact ⟨1, by decide⟩ | exact ⟨-1, by decide⟩ |
      exact ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, by decide⟩ |
      exact ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, by decide⟩

/-- The unit orbit of $1 + i$ has cardinality $4$. -/
theorem card_gaussianUnitOrbit_one_add_i : (gaussianUnitOrbit ⟨1, 1⟩).card = 4 :=
  card_gaussianUnitOrbit_of_ne_zero (by decide)

/-- Every rational prime $p \equiv 3 \pmod 4$ remains prime (inert) in $\mathbb{Z}[i]$. -/
theorem prime_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    Prime (p : GaussianInt) :=
  have : Fact p.Prime := ⟨hp⟩
  (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3

/-- For an inert prime $p \equiv 3 \pmod 4$, a Gaussian integer is associated to $p$ if and only
if its norm equals $p^2$. -/
theorem associated_inert_iff_norm_eq_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {z : GaussianInt} : Associated z (p : GaussianInt) ↔ z.norm = (p : ℤ) ^ 2 := by
  refine ⟨fun h ↦ by rw [norm_eq_of_associated h, norm_natCast_eq_sq], fun hnorm ↦ ?_⟩
  have hdvd_mul : (p : GaussianInt) ∣ z * star z := ⟨p, by
    have h1 : (z.norm : GaussianInt) = z * star z := Zsqrtd.norm_eq_mul_conj z
    rw [hnorm] at h1; simpa [sq] using h1.symm⟩
  have hdvd : (p : GaussianInt) ∣ z := by
    rcases (prime_of_mod_four_eq_three hp hp3).dvd_or_dvd hdvd_mul with hz | ⟨w, hw⟩
    · exact hz
    · exact ⟨star w, by simpa using congrArg star hw⟩
  obtain ⟨w, rfl⟩ := hdvd
  have hwn : w.norm = 1 := by
    rw [Zsqrtd.norm_mul, norm_natCast_eq_sq] at hnorm
    have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
    nlinarith
  exact associated_mul_unit_left (p : GaussianInt) w
    ((Zsqrtd.norm_eq_one_iff' (by decide) w).mp hwn)

/-- Every Gaussian integer whose norm is a rational prime $p$ is prime in $\mathbb{Z}[i]$. -/
theorem prime_of_norm_eq_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (hz : z.norm = p) :
    Prime z := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have := (Zsqrtd.norm_eq_one_iff' (by decide) z).mpr hu; have := hp.two_le; omega
  · have hnat : x.norm.natAbs * y.norm.natAbs = p := by
      have := congrArg Int.natAbs (show x.norm * y.norm = p by rw [← Zsqrtd.norm_mul, ← hxy, hz])
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    rcases (Nat.dvd_prime hp).mp ⟨y.norm.natAbs, hnat.symm⟩ with hx1 | hxp
    · exact Or.inl ((Zsqrtd.norm_eq_one_iff' (by decide) x).mp
        (by rw [← GaussianInt.abs_natCast_norm x, hx1]; rfl))
    · have hy1 : y.norm.natAbs = 1 := by nlinarith [hp.pos]
      exact Or.inr ((Zsqrtd.norm_eq_one_iff' (by decide) y).mp
        (by rw [← GaussianInt.abs_natCast_norm y, hy1]; rfl))

/-- Every rational prime $p \equiv 1 \pmod 4$ splits as $p = \pi \overline{\pi}$ in
$\mathbb{Z}[i]$ with $\pi = a + bi$, $\overline{\pi}$ non-associated primes of norm $p$, and
$b + ai = i\overline{\pi}$. -/
theorem exists_gaussianPrime_splitting_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧ Prime (⟨a, b⟩ : GaussianInt) ∧
      (⟨a, b⟩ : GaussianInt).norm = p ∧ (p : GaussianInt) = ⟨a, b⟩ * star ⟨a, b⟩ ∧
      ¬ Associated (⟨a, b⟩ : GaussianInt) (star ⟨a, b⟩) ∧
      (⟨b, a⟩ : GaussianInt) = ⟨0, 1⟩ * star ⟨a, b⟩ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
  let π : GaussianInt := ⟨a, b⟩
  have hnorm : π.norm = p := by rw [GaussianInt.norm_eq_sq_add_sq]; simp only [π]; norm_cast
  have hmul : (p : GaussianInt) = π * star π := by
    have h := Zsqrtd.norm_eq_mul_conj π; rw [hnorm] at h; simpa using h
  have hnot : ¬Associated π (star π) := fun ⟨u, hu⟩ ↦ by
    rcases GaussianInt.isUnit_iff_eq.mp u.isUnit with h | h | h | h
    · have : b = 0 := by have := congrArg Zsqrtd.im hu; simp [π, h] at this; omega
      rw [this] at hab; exact hp.not_isSquare ⟨a, by simp [sq] at hab ⊢; omega⟩
    · have : a = 0 := by have := congrArg Zsqrtd.re hu; simp [π, h] at this; omega
      rw [this] at hab; exact hp.not_isSquare ⟨b, by simp [sq] at hab ⊢; omega⟩
    · have : a = 0 ∧ b = 0 := by have := congrArg Zsqrtd.re hu; simp [π, h] at this; omega
      rw [this.1, this.2] at hab; have := hp.two_le; omega
    · have : a = b := by have := congrArg Zsqrtd.re hu; simp [π, h] at this; omega
      rw [this] at hab; omega
  exact ⟨a, b, hab, prime_of_norm_eq_prime hp hnorm, hnorm, hmul, hnot, by ext <;> simp⟩

/-- For a split prime $p \equiv 1 \pmod 4$, the two unit orbits of $\pi$ and $\overline{\pi}$ are
disjoint, their union consists exactly of all Gaussian integers of norm $p$, and it has
cardinality $8$. -/
theorem splitOrbitUnion_eq_norm_eq {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hπ_norm : π.norm = p) (hnot : ¬Associated π (star π)) :
    Disjoint (gaussianUnitOrbit π) (gaussianUnitOrbit (star π)) ∧
      (∀ z : GaussianInt, z ∈ gaussianUnitOrbit π ∪ gaussianUnitOrbit (star π) ↔ z.norm = p) ∧
      (gaussianUnitOrbit π ∪ gaussianUnitOrbit (star π)).card = 8 := by
  have hπ_prime : Prime π := prime_of_norm_eq_prime hp hπ_norm
  have hstar_norm : (star π).norm = p := by simpa using hπ_norm
  have hdisj : Disjoint (gaussianUnitOrbit π) (gaussianUnitOrbit (star π)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hnot ((mem_gaussianUnitOrbit.mp h1).trans (mem_gaussianUnitOrbit.mp h2).symm)
  have hmem : ∀ z : GaussianInt,
      z ∈ gaussianUnitOrbit π ∪ gaussianUnitOrbit (star π) ↔ z.norm = p := by
    intro z; simp only [Finset.mem_union, mem_gaussianUnitOrbit]
    refine ⟨fun h ↦ h.elim (fun hz ↦ (norm_eq_of_associated hz).symm.trans hπ_norm)
      (fun hz ↦ (norm_eq_of_associated hz).symm.trans hstar_norm), fun hzn ↦ ?_⟩
    have hdvd : π ∣ z * star z := ⟨star π, by
      rw [← Zsqrtd.norm_eq_mul_conj π, ← Zsqrtd.norm_eq_mul_conj z, hzn, hπ_norm]⟩
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    rcases hπ_prime.dvd_or_dvd hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
    · have hwn : w.norm = 1 := by rw [hw, Zsqrtd.norm_mul, hπ_norm] at hzn; nlinarith
      exact Or.inl (hw ▸ (associated_mul_unit_left π w
        ((Zsqrtd.norm_eq_one_iff' (by decide) w).mp hwn)).symm)
    · have hw' : z = star π * star w := by simpa [mul_comm] using congrArg star hw
      have hwn : (star w).norm = 1 := by rw [hw', Zsqrtd.norm_mul, hstar_norm] at hzn; nlinarith
      exact Or.inr (hw' ▸ (associated_mul_unit_left (star π) (star w)
        ((Zsqrtd.norm_eq_one_iff' (by decide) (star w)).mp hwn)).symm)
  exact ⟨hdisj, hmem, by rw [Finset.card_union_of_disjoint hdisj,
    card_gaussianUnitOrbit_of_ne_zero hπ_prime.ne_zero,
    card_gaussianUnitOrbit_of_ne_zero (prime_of_norm_eq_prime hp hstar_norm).ne_zero]⟩

private lemma prime_dvd_list_prod {α : Type*} [CommRing α] {z : α} (hz : Prime z)
    (l : List α) (h : z ∣ l.prod) : ∃ x ∈ l, z ∣ x := by
  induction l with
  | nil => simp only [List.prod_nil] at h; exact False.elim (hz.not_isUnit (isUnit_of_dvd_one h))
  | cons a t ih =>
    rw [List.prod_cons] at h
    rcases hz.dvd_or_dvd h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hzx⟩ := ih ht; exact ⟨x, List.mem_cons_of_mem a hx, hzx⟩

private lemma int_sq_mod_four (m : ℤ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  have := Int.emod_nonneg m (by decide : (4 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 4)
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
    simp [sq, Int.mul_emod, h]

/-- Classification trichotomy for Gaussian primes: every Gaussian prime is associated to $1 + i$
(ramified), associated to an inert prime $q \equiv 3 \pmod 4$, or has norm equal to a split prime
$p \equiv 1 \pmod 4$. -/
theorem gaussianPrime_classification {z : GaussianInt} (hz : Prime z) :
    Associated z ⟨1, 1⟩ ∨
      (∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Associated z q) ∨
      (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ z.norm = p) := by
  have hz2 : 2 ≤ z.norm := GaussianInt.two_le_norm_of_prime hz
  have hnat : z.norm = (z.norm.natAbs.primeFactorsList.prod : ℕ) := by
    rw [Nat.prod_primeFactorsList (by omega), GaussianInt.abs_natCast_norm]
  have hdvd_norm :
      z ∣ (z.norm.natAbs.primeFactorsList.map (Nat.cast : ℕ → GaussianInt)).prod := by
    rw [← Nat.cast_list_prod, ← Int.cast_natCast, ← hnat]
    exact ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩
  obtain ⟨y, hy_mem, hzy⟩ := prime_dvd_list_prod hz _ hdvd_norm
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hy_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  obtain ⟨w, hw⟩ := hzy
  obtain ⟨k, hk2, hpk⟩ := (Nat.dvd_prime_pow hp).mp (norm_natAbs_dvd_sq_of_mul hw)
  have hk0 : k ≠ 0 := by rintro rfl; simp at hpk; omega
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · have hzn : z.norm = p := by rw [← GaussianInt.abs_natCast_norm z, hpk, pow_one]
    rcases hp.eq_two_or_odd with rfl | _
    · exact Or.inl (associated_one_add_i_iff_norm_eq_two.mpr hzn)
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · exact Or.inr (Or.inr ⟨p, hp, hp1, hzn⟩)
      · have hsq : z.re ^ 2 + z.im ^ 2 = (p : ℤ) := by rw [← GaussianInt.norm_eq_sq_add_sq, hzn]
        rcases int_sq_mod_four z.re with hr | hr <;>
          rcases int_sq_mod_four z.im with hi | hi <;> omega
  · have hzn : z.norm = (p : ℤ) ^ 2 := by
      rw [← GaussianInt.abs_natCast_norm z, hpk]; push_cast; rfl
    have hassoc : Associated z (p : GaussianInt) := by
      simpa [← hw] using (associated_mul_unit_left z w (isUnit_of_norm_eq_sq_dvd hp hzn hw)).symm
    have hpp : Prime (p : GaussianInt) := hassoc.prime_iff.mp hz
    rcases hp.eq_two_or_odd with rfl | _
    · exfalso
      rcases hpp.irreducible.isUnit_or_isUnit (by decide : (2 : GaussianInt) = ⟨1, 1⟩ * ⟨1, -1⟩)
        with hu | hu <;>
        exact absurd ((Zsqrtd.norm_eq_one_iff' (by decide) _).mpr hu) (by decide)
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
      · exfalso; have : Fact p.Prime := ⟨hp⟩
        have := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mp hpp; omega
      · exact Or.inr (Or.inl ⟨p, hp, hp3, (associated_inert_iff_norm_eq_sq hp hp3).mpr hzn⟩)

/-- Mutual exclusivity of the three Gaussian prime classes: ramified ($1 + i$), inert
($q \equiv 3 \pmod 4$), and split ($\mathrm{Nm}(z) = p \equiv 1 \pmod 4$). -/
theorem gaussianPrime_classification_exclusive {z : GaussianInt} :
    ¬ (Associated z ⟨1, 1⟩ ∧ ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Associated z q) ∧
    ¬ (Associated z ⟨1, 1⟩ ∧ ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ z.norm = p) ∧
    ¬ ((∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ Associated z q) ∧
        ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ z.norm = p) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, q, hq, hq3, hq_assoc⟩
    have h2 := associated_one_add_i_iff_norm_eq_two.mp h1
    have hsq := (associated_inert_iff_norm_eq_sq hq hq3).mp hq_assoc
    have hq3le : (3 : ℤ) ≤ q := by exact_mod_cast hq.two_le.lt_of_ne' (by omega)
    nlinarith
  · rintro ⟨h1, p, _, hp1, hp_norm⟩
    have := associated_one_add_i_iff_norm_eq_two.mp h1; omega
  · rintro ⟨⟨q, hq, hq3, hq_assoc⟩, ⟨p, hp, _, hp_norm⟩⟩
    have hsq := (associated_inert_iff_norm_eq_sq hq hq3).mp hq_assoc
    have hnat : p = q * q := by
      exact_mod_cast (by linarith [sq (q : ℤ)] : (p : ℤ) = (q : ℤ) * q)
    exact Nat.not_prime_mul hq.one_lt.ne' hq.one_lt.ne' (hnat ▸ hp)

/-- Canonical projection from Gaussian primes to rational primes `Nat.Primes`, sending
ramified/split primes to their norm and inert primes to the square root of their norm. -/
def gaussianPrimeBase (z : {z : GaussianInt // Prime z}) : Nat.Primes :=
  if h : z.1.norm.natAbs.Prime then ⟨z.1.norm.natAbs, h⟩
  else if h2 : z.1.norm.natAbs.sqrt.Prime then ⟨z.1.norm.natAbs.sqrt, h2⟩
  else ⟨2, Nat.prime_two⟩

/-- Definitional formula for `gaussianPrimeBase`. -/
theorem gaussianPrimeBase_def (z : {z : GaussianInt // Prime z}) :
    gaussianPrimeBase z =
      if h : z.1.norm.natAbs.Prime then ⟨z.1.norm.natAbs, h⟩
      else if h2 : z.1.norm.natAbs.sqrt.Prime then ⟨z.1.norm.natAbs.sqrt, h2⟩
      else ⟨2, Nat.prime_two⟩ := by rfl

private lemma gaussianPrimeBase_eq_of_norm_eq_prime {z : {z : GaussianInt // Prime z}}
    {p : ℕ} (hp : p.Prime) (hz : z.1.norm = p) : (gaussianPrimeBase z : ℕ) = p := by
  have hnat : z.1.norm.natAbs = p := by omega
  simp [gaussianPrimeBase_def, hnat, hp]

private lemma gaussianPrimeBase_eq_of_norm_eq_sq {z : {z : GaussianInt // Prime z}}
    {q : ℕ} (hq : q.Prime) (hz : z.1.norm = (q : ℤ) ^ 2) : (gaussianPrimeBase z : ℕ) = q := by
  have hnat : z.1.norm.natAbs = q * q := by
    have := congrArg Int.natAbs hz; simpa [sq, Int.natAbs_mul] using this
  have hnp : ¬z.1.norm.natAbs.Prime := hnat ▸ Nat.not_prime_mul hq.one_lt.ne' hq.one_lt.ne'
  simp [gaussianPrimeBase_def, hnp, show z.1.norm.natAbs.sqrt = q by rw [hnat, Nat.sqrt_eq], hq]

/-- Norm characterization on each fiber of `gaussianPrimeBase`: $2$ on the ramified fiber,
$p$ on split fibers ($p \equiv 1 \pmod 4$), and $p^2$ on inert fibers ($p \equiv 3 \pmod 4$). -/
theorem norm_eq_of_gaussianPrimeBase {z : {z : GaussianInt // Prime z}} {p : Nat.Primes}
    (hz : gaussianPrimeBase z = p) :
    ((p : ℕ) = 2 → z.1.norm = 2) ∧ ((p : ℕ) % 4 = 1 → z.1.norm = (p : ℕ)) ∧
    ((p : ℕ) % 4 = 3 → z.1.norm = ((p : ℕ) : ℤ) ^ 2) := by
  have hp_eq : (gaussianPrimeBase z : ℕ) = p := congrArg Subtype.val hz
  rcases gaussianPrime_classification z.2 with h2 | ⟨q, hq, hq3, hzq⟩ | ⟨q, hq, hq1, hzp⟩
  · have hnorm := associated_one_add_i_iff_norm_eq_two.mp h2
    have := gaussianPrimeBase_eq_of_norm_eq_prime Nat.prime_two hnorm
    exact ⟨fun _ ↦ hnorm, fun h ↦ by omega, fun h ↦ by omega⟩
  · have hnorm : z.1.norm = (q : ℤ) ^ 2 := by rw [norm_eq_of_associated hzq, norm_natCast_eq_sq]
    have := gaussianPrimeBase_eq_of_norm_eq_sq hq hnorm
    exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ by rw [show (p : ℕ) = q by omega, hnorm]⟩
  · have := gaussianPrimeBase_eq_of_norm_eq_prime hq hzp
    exact ⟨fun h ↦ by omega, fun _ ↦ by rw [show (p : ℕ) = q by omega, hzp], fun h ↦ by omega⟩

private def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

private def fiberTwoEquiv :
    (gaussianPrimeBase ⁻¹' {(⟨2, Nat.prime_two⟩ : Nat.Primes)}) ≃ gaussianUnitOrbit ⟨1, 1⟩ :=
  ⟨fun z ↦ ⟨z.1.1, mem_gaussianUnitOrbit.mpr
      (associated_one_add_i_iff_norm_eq_two.mpr ((norm_eq_of_gaussianPrimeBase z.2).1 rfl)).symm⟩,
   fun w ↦ ⟨⟨w.1, (mem_gaussianUnitOrbit.mp w.2).prime_iff.mp prime_one_add_i⟩,
      Subtype.ext (gaussianPrimeBase_eq_of_norm_eq_prime Nat.prime_two
        (associated_one_add_i_iff_norm_eq_two.mp (mem_gaussianUnitOrbit.mp w.2).symm))⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private def fiberSplitEquiv {p : Nat.Primes} (hp1 : (p : ℕ) % 4 = 1) :
    (gaussianPrimeBase ⁻¹' {p}) ≃ GaussianInt.normShellFinset (p : ℕ) :=
  ⟨fun z ↦ ⟨z.1.1, GaussianInt.mem_normShellFinset.mpr
      ((norm_eq_of_gaussianPrimeBase z.2).2.1 hp1)⟩,
   fun w ↦ ⟨⟨w.1, prime_of_norm_eq_prime p.prop (GaussianInt.mem_normShellFinset.mp w.2)⟩,
      Subtype.ext (gaussianPrimeBase_eq_of_norm_eq_prime p.prop
        (GaussianInt.mem_normShellFinset.mp w.2))⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private def fiberInertEquiv {p : Nat.Primes} (hp3 : (p : ℕ) % 4 = 3) :
    (gaussianPrimeBase ⁻¹' {p}) ≃ gaussianUnitOrbit (p : GaussianInt) :=
  ⟨fun z ↦ ⟨z.1.1, mem_gaussianUnitOrbit.mpr
      ((associated_inert_iff_norm_eq_sq p.prop hp3).mpr
        ((norm_eq_of_gaussianPrimeBase z.2).2.2 hp3)).symm⟩,
   fun w ↦ ⟨⟨w.1, (mem_gaussianUnitOrbit.mp w.2).prime_iff.mp
        (prime_of_mod_four_eq_three p.prop hp3)⟩,
      Subtype.ext (gaussianPrimeBase_eq_of_norm_eq_sq p.prop
        ((associated_inert_iff_norm_eq_sq p.prop hp3).mp (mem_gaussianUnitOrbit.mp w.2).symm))⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every fiber of `gaussianPrimeBase` over `Nat.Primes` is finite. -/
theorem finite_gaussianPrimeBase_fiber (p : Nat.Primes) :
    Finite (gaussianPrimeBase ⁻¹' {p}) := by
  rcases p.prop.eq_two_or_odd with hp2 | _
  · rw [show p = ⟨2, Nat.prime_two⟩ from Subtype.ext hp2]
    exact fiberTwoEquiv.finite_iff.mpr inferInstance
  · rcases (by omega : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3) with hp1 | hp3
    · exact (fiberSplitEquiv hp1).finite_iff.mpr inferInstance
    · exact (fiberInertEquiv hp3).finite_iff.mpr inferInstance

/-- The fiber of Gaussian primes lying over $2$ has cardinality $4$. -/
theorem card_gaussianPrimeBase_fiber_two :
    Nat.card (gaussianPrimeBase ⁻¹' {(⟨2, Nat.prime_two⟩ : Nat.Primes)}) = 4 := by
  rw [Nat.card_congr fiberTwoEquiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_gaussianUnitOrbit_one_add_i]

/-- The fiber of Gaussian primes lying over a split prime $p \equiv 1 \pmod 4$ has cardinality
$8$. -/
theorem card_gaussianPrimeBase_fiber_mod_four_eq_one {p : Nat.Primes} (hp1 : (p : ℕ) % 4 = 1) :
    Nat.card (gaussianPrimeBase ⁻¹' {p}) = 8 := by
  obtain ⟨a, b, _, _, hnorm, _, hnot, _⟩ :=
    exists_gaussianPrime_splitting_of_mod_four_eq_one p.prop hp1
  obtain ⟨_, hmem, hcard⟩ := splitOrbitUnion_eq_norm_eq p.prop hnorm hnot
  have heq : GaussianInt.normShellFinset (p : ℕ) =
      gaussianUnitOrbit ⟨a, b⟩ ∪ gaussianUnitOrbit (star ⟨a, b⟩) := by
    ext z; rw [GaussianInt.mem_normShellFinset, hmem]
  rw [Nat.card_congr (fiberSplitEquiv hp1), Nat.card_eq_fintype_card, Fintype.card_coe, heq, hcard]

/-- The fiber of Gaussian primes lying over an inert prime $p \equiv 3 \pmod 4$ has cardinality
$4$. -/
theorem card_gaussianPrimeBase_fiber_mod_four_eq_three {p : Nat.Primes} (hp3 : (p : ℕ) % 4 = 3) :
    Nat.card (gaussianPrimeBase ⁻¹' {p}) = 4 := by
  rw [Nat.card_congr (fiberInertEquiv hp3), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_gaussianUnitOrbit_of_ne_zero (prime_of_mod_four_eq_three p.prop hp3).ne_zero]

/-! ### 2. Gaussian prime zeta `Z4`, literal-sum erratum, and Euler product `boldZ4` -/

/-- The Gaussian prime zeta function $Z_4(s) = \sum_{z \in \mathbb{Z}[i]\text{ prime}}
\mathrm{Nm}(z)^{-s}$. -/
noncomputable def Z4 (s : ℂ) : ℂ :=
  ∑' z : {z : GaussianInt // Prime z}, (z.1.norm : ℂ) ^ (-s)

/-- Definitional formula for `Z4`. -/
theorem Z4_def (s : ℂ) :
    Z4 s = ∑' z : {z : GaussianInt // Prime z}, (z.1.norm : ℂ) ^ (-s) := by rfl

/-- Coordinate form of `Z4`: $\sum_{a + bi \text{ prime}} (a^2 + b^2)^{-s}$. -/
theorem Z4_eq_coord (s : ℂ) :
    Z4 s = ∑' p : {p : ℤ × ℤ // Prime (⟨p.1, p.2⟩ : GaussianInt)},
      ((p.1.1 ^ 2 + p.1.2 ^ 2 : ℤ) : ℂ) ^ (-s) := by
  let e : {z : GaussianInt // Prime z} ≃ {p : ℤ × ℤ // Prime (⟨p.1, p.2⟩ : GaussianInt)} :=
    ⟨fun z ↦ ⟨(z.1.re, z.1.im), by simpa using z.2⟩, fun p ↦ ⟨⟨p.1.1, p.1.2⟩, p.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [Z4_def, ← e.tsum_eq]
  exact tsum_congr fun z ↦ by dsimp [e]; rw [GaussianInt.norm_eq_sq_add_sq]

/-- Absolute convergence of `Z4 s` on the half-plane $\mathrm{Re}(s) > 1$. -/
theorem summable_Z4 {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : GaussianInt // Prime z} ↦ (z.1.norm : ℂ) ^ (-s)) := by
  have h : Summable ((fun z : {z : GaussianInt // z ≠ 0} ↦ (z.1.norm : ℂ) ^ (-s)) ∘
      fun z : {z : GaussianInt // Prime z} ↦ ⟨z.1, z.2.ne_zero⟩) :=
    (summable_zeta4Sum hs).comp_injective fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {z : GaussianInt // z ≠ 0} ↦ x.1) h)
  exact h

private lemma norm_gaussianPrime_pos (z : {z : GaussianInt // Prime z}) :
    (0 : ℝ) < (z.1.norm : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 2)
    (GaussianInt.two_le_norm_of_prime z.2)

private lemma norm_gaussianNorm_cpow (z : {z : GaussianInt // Prime z}) (w : ℂ) :
    ‖(z.1.norm : ℂ) ^ w‖ = (z.1.norm : ℝ) ^ w.re := by
  rw [show (z.1.norm : ℂ) = ((z.1.norm : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_gaussianPrime_pos z)]

private lemma norm_gaussianPrime_cpow_lt_one (z : {z : GaussianInt // Prime z}) {s : ℂ}
    (hs : 0 < s.re) : ‖(z.1.norm : ℂ) ^ (-s)‖ < 1 := by
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  rw [norm_gaussianNorm_cpow, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)

private lemma tsum_natPrimes_partition {f : Nat.Primes → ℂ} (hf : Summable f) :
    (∑' p : Nat.Primes, f p) = f twoPrime +
      (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, f p.1) +
      (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, f p.1) := by
  let S : Set Nat.Primes := {p : Nat.Primes | p ≠ twoPrime}
  have hcompl := hf.tsum_subtype_add_tsum_subtype_compl S
  have h2 : (∑' p : ↑(Sᶜ), f p.1) = f twoPrime := by
    refine tsum_eq_single (⟨twoPrime, fun h ↦ h rfl⟩ : ↑(Sᶜ)) fun p hp ↦ ?_
    exact False.elim (hp (Subtype.ext (not_not.mp p.2)))
  have hdisj : Disjoint {p : Nat.Primes | (p : ℕ) % 4 = 1} {p : Nat.Primes | (p : ℕ) % 4 = 3} :=
    Set.disjoint_left.mpr fun p h1 h3 ↦ by
      change (p : ℕ) % 4 = 1 at h1; change (p : ℕ) % 4 = 3 at h3; omega
  have hunion : {p : Nat.Primes | (p : ℕ) % 4 = 1} ∪ {p : Nat.Primes | (p : ℕ) % 4 = 3} = S := by
    ext p
    change ((p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3) ↔ p ≠ twoPrime
    have hp2_iff : (p : ℕ) = 2 ↔ p = twoPrime := ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
    refine ⟨fun h hne ↦ by subst hne; change 2 % 4 = 1 ∨ 2 % 4 = 3 at h; omega, fun hp2 ↦ ?_⟩
    rcases p.prop.eq_two_or_odd with h2 | _ <;> [exact False.elim (hp2 (hp2_iff.mp h2)); omega]
  let e : ↑({p : Nat.Primes | (p : ℕ) % 4 = 1} ∪ {p : Nat.Primes | (p : ℕ) % 4 = 3}) ≃ S :=
    ⟨fun x ↦ ⟨x.1, hunion ▸ x.2⟩, fun x ↦ ⟨x.1, hunion.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS : (∑' p : S, f p.1) =
      (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, f p.1) +
      (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, f p.1) := by
    rw [← e.tsum_eq]; exact (hf.subtype _).tsum_union_of_disjoint hdisj (hf.subtype _)
  rw [← hcompl, hS, h2]; ring

private lemma tsum_gaussianPrime_eq_partial_of_norm {g : ℤ → ℂ}
    (hg : Summable (fun z : {z : GaussianInt // Prime z} ↦ g z.1.norm)) :
    (∑' z : {z : GaussianInt // Prime z}, g z.1.norm) =
      4 * g 2 +
        8 * (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, g (p.1 : ℕ)) +
        4 * (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, g (((p.1 : ℕ) : ℤ) ^ 2)) := by
  have hfib := hg.hasSum.tsum_fiberwise gaussianPrimeBase
  have hF2 : (∑' z : gaussianPrimeBase ⁻¹' {twoPrime}, g z.1.1.norm) = 4 * g 2 := by
    have hconst : ∀ z : gaussianPrimeBase ⁻¹' {twoPrime},
        g z.1.1.norm = g 2 := fun z ↦ by rw [(norm_eq_of_gaussianPrimeBase z.2).1 rfl]
    have hcard2 : Nat.card (gaussianPrimeBase ⁻¹' {twoPrime}) = 4 :=
      card_gaussianPrimeBase_fiber_two
    rw [tsum_congr hconst, tsum_const, hcard2, nsmul_eq_mul]; norm_num
  have hF1 : ∀ p : {p : Nat.Primes // (p : ℕ) % 4 = 1},
      (∑' z : gaussianPrimeBase ⁻¹' {p.1}, g z.1.1.norm) = 8 * g (p.1 : ℕ) := fun p ↦ by
    have hconst : ∀ z : gaussianPrimeBase ⁻¹' {p.1}, g z.1.1.norm = g (p.1 : ℕ) := fun z ↦ by
      rw [(norm_eq_of_gaussianPrimeBase z.2).2.1 p.2]
    rw [tsum_congr hconst, tsum_const, card_gaussianPrimeBase_fiber_mod_four_eq_one p.2,
      nsmul_eq_mul]; norm_num
  have hF3 : ∀ p : {p : Nat.Primes // (p : ℕ) % 4 = 3},
      (∑' z : gaussianPrimeBase ⁻¹' {p.1}, g z.1.1.norm) = 4 * g (((p.1 : ℕ) : ℤ) ^ 2) :=
    fun p ↦ by
      have hconst : ∀ z : gaussianPrimeBase ⁻¹' {p.1}, g z.1.1.norm = g (((p.1 : ℕ) : ℤ) ^ 2) :=
        fun z ↦ by rw [(norm_eq_of_gaussianPrimeBase z.2).2.2 p.2]
      rw [tsum_congr hconst, tsum_const, card_gaussianPrimeBase_fiber_mod_four_eq_three p.2,
        nsmul_eq_mul]; norm_num
  rw [← hfib.tsum_eq, tsum_natPrimes_partition hfib.summable, hF2, tsum_congr hF1,
    tsum_congr hF3, tsum_mul_left, tsum_mul_left]

/-- Decomposition of $Z_4(s)$ into ramified, split, and inert prime sums for
$\mathrm{Re}(s) > 1$. -/
theorem Z4_eq_partial_sum {s : ℂ} (hs : 1 < s.re) :
    Z4 s = 4 * (2 : ℂ) ^ (-s) +
      8 * (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, ((p.1 : ℕ) : ℂ) ^ (-s)) +
      4 * (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, ((p.1 : ℕ) : ℂ) ^ (-(2 * s))) := by
  rw [Z4_def, tsum_gaussianPrime_eq_partial_of_norm (g := fun n : ℤ ↦ (n : ℂ) ^ (-s))
    (summable_Z4 hs)]
  have h2 : ((2 : ℤ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) := by norm_num
  have h1 : (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (((p.1 : ℕ) : ℤ) : ℂ) ^ (-s)) =
      ∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, ((p.1 : ℕ) : ℂ) ^ (-s) :=
    tsum_congr fun p ↦ by norm_num
  have h3 : (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3},
        ((((p.1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) ^ (-s)) =
      ∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3}, ((p.1 : ℕ) : ℂ) ^ (-(2 * s)) := by
    refine tsum_congr fun p ↦ ?_
    rw [show ((((p.1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) = ((p.1 : ℕ) : ℂ) ^ (2 : ℕ) by push_cast; rfl,
      ← Complex.natCast_cpow_natCast_mul (p.1 : ℕ) 2 (-s)]
    congr 1; push_cast; ring
  rw [h2, h1, h3]

/-- The literal series $\sum_{z \text{ prime}} (1 - \mathrm{Nm}(z)^{-s})^{-1}$ diverges for
every $\mathrm{Re}(s) > 0$, since its terms have modulus strictly greater than $1/2$. -/
theorem not_summable_boldZ4_literal_sum {s : ℂ} (hs : 0 < s.re) :
    ¬ Summable (fun z : {z : GaussianInt // Prime z} ↦ (1 - (z.1.norm : ℂ) ^ (-s))⁻¹) := by
  intro hf
  have : Infinite {z : GaussianInt // Prime z} := infinite_gaussianPrimes
  obtain ⟨z, hz⟩ := (Metric.tendsto_nhds.mp hf.tendsto_cofinite_zero (1 / 2) (by norm_num)).exists
  have hpow := norm_gaussianPrime_cpow_lt_one z hs
  have hden_pos : 0 < ‖1 - (z.1.norm : ℂ) ^ (-s)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hpow; exact lt_irrefl 1 hpow)
  have hden_lt : ‖1 - (z.1.norm : ℂ) ^ (-s)‖ < 2 :=
    (norm_sub_le _ _).trans_lt (by rw [norm_one]; linarith)
  have hlt : (1 / 2 : ℝ) < ‖(1 - (z.1.norm : ℂ) ^ (-s))⁻¹‖ := by
    have h1 : 1 < 2 * ‖(1 - (z.1.norm : ℂ) ^ (-s))⁻¹‖ := by
      rw [norm_inv, ← div_eq_mul_inv]; exact (one_lt_div hden_pos).mpr hden_lt
    linarith
  rw [dist_zero_right] at hz; linarith

/-- The Gaussian prime Euler product $\mathbf{Z}_4(s) = \prod_{z \in \mathbb{Z}[i]\text{ prime}}
(1 - \mathrm{Nm}(z)^{-s})^{-1}$ (sharp Euler-product formulation). -/
noncomputable def boldZ4 (s : ℂ) : ℂ :=
  ∏' z : {z : GaussianInt // Prime z}, (1 - (z.1.norm : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `boldZ4`. -/
theorem boldZ4_def (s : ℂ) :
    boldZ4 s = ∏' z : {z : GaussianInt // Prime z}, (1 - (z.1.norm : ℂ) ^ (-s))⁻¹ := by rfl

private lemma one_sub_gaussianPrime_cpow_ne_zero (z : {z : GaussianInt // Prime z})
    {s : ℂ} (hs : 0 < s.re) : 1 - (z.1.norm : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
  have hnorm := norm_gaussianPrime_cpow_lt_one z hs
  rw [(sub_eq_zero.mp h).symm, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma summable_neg_log_gaussianPrime {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : GaussianInt // Prime z} ↦
      -Complex.log (1 - (z.1.norm : ℂ) ^ (-s))) := by
  have hnorm : Summable (fun z : {z : GaussianInt // Prime z} ↦ ‖(z.1.norm : ℂ) ^ (-s)‖) := by
    refine (summable_Z4 (by simpa using hs : 1 < (s.re : ℂ).re)).norm.congr fun z ↦ ?_
    rw [norm_gaussianNorm_cpow, norm_gaussianNorm_cpow, neg_re, neg_re, Complex.ofReal_re]
  exact (Summable.of_norm hnorm).clog_one_sub.neg

private lemma hasProd_boldZ4_exp_log {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun z : {z : GaussianInt // Prime z} ↦ (1 - (z.1.norm : ℂ) ^ (-s))⁻¹)
      (Complex.exp (∑' z : {z : GaussianInt // Prime z},
        -Complex.log (1 - (z.1.norm : ℂ) ^ (-s)))) := by
  refine (summable_neg_log_gaussianPrime hs).hasSum.cexp.congr_fun fun z ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.exp_neg,
    Complex.exp_log (one_sub_gaussianPrime_cpow_ne_zero z (zero_lt_one.trans hs))]

/-- Multipliability of the Gaussian prime Euler product `boldZ4 s` on $\mathrm{Re}(s) > 1$. -/
theorem multipliable_boldZ4 {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun z : {z : GaussianInt // Prime z} ↦ (1 - (z.1.norm : ℂ) ^ (-s))⁻¹) :=
  (hasProd_boldZ4_exp_log hs).multipliable

/-- Convergence (`HasProd`) of `boldZ4 s` on $\mathrm{Re}(s) > 1$. -/
theorem hasProd_boldZ4 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun z : {z : GaussianInt // Prime z} ↦ (1 - (z.1.norm : ℂ) ^ (-s))⁻¹)
      (boldZ4 s) :=
  (multipliable_boldZ4 hs).hasProd

/-- Exponential representation of `boldZ4 s` via logarithms on $\mathrm{Re}(s) > 1$:
$\mathbf{Z}_4(s) = \exp\bigl(\sum_{z \text{ prime}} -\log(1 - \mathrm{Nm}(z)^{-s})\bigr)$. -/
theorem boldZ4_eq_exp_tsum_neg_log {s : ℂ} (hs : 1 < s.re) :
    boldZ4 s = Complex.exp (∑' z : {z : GaussianInt // Prime z},
      -Complex.log (1 - (z.1.norm : ℂ) ^ (-s))) :=
  (hasProd_boldZ4 hs).unique (hasProd_boldZ4_exp_log hs)

/-- Nonvanishing of `boldZ4 s` on the half-plane $\mathrm{Re}(s) > 1$. -/
theorem boldZ4_ne_zero {s : ℂ} (hs : 1 < s.re) : boldZ4 s ≠ 0 := by
  rw [boldZ4_eq_exp_tsum_neg_log hs]; exact Complex.exp_ne_zero _

private lemma one_sub_natPrime_cpow_ne_zero (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma summable_neg_log_natPrime {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
  have hnorm : Summable (fun p : Nat.Primes ↦ ‖((p : ℕ) : ℂ) ^ (-s)‖) := by
    refine (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hs).congr fun p ↦ ?_
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), neg_re]
  exact (Summable.of_norm hnorm).clog_one_sub.neg

/-- Factorization of `boldZ4 s` into partial prime zeta functions for $\mathrm{Re}(s) > 1$:
$\mathbf{Z}_4(s) = \zeta_{4,3}(2s)^4\,\zeta_{4,1}(s)^8\,(1 - 2^{-s})^{-4}$. -/
theorem boldZ4_eq_partial {s : ℂ} (hs : 1 < s.re) :
    boldZ4 s = zeta43 (2 * s) ^ 4 * zeta41 s ^ 8 * ((1 - (2 : ℂ) ^ (-s))⁻¹) ^ 4 := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs2 : 1 < (2 * s).re := by
    rw [show (2 : ℂ) * s = ((2 : ℝ) : ℂ) * s by norm_num, Complex.re_ofReal_mul]; linarith
  have hs20 : 0 < (2 * s).re := zero_lt_one.trans hs2
  have hbold := boldZ4_eq_exp_tsum_neg_log hs
  have hpart := tsum_gaussianPrime_eq_partial_of_norm
    (g := fun n : ℤ ↦ -Complex.log (1 - (n : ℂ) ^ (-s))) (summable_neg_log_gaussianPrime hs)
  have hzeta41_exp : Complex.exp (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1},
      -Complex.log (1 - ((p.1 : ℕ) : ℂ) ^ (-s))) = zeta41 s := by
    refine (HasProd.unique ?_ (hasProd_zeta41 hs))
    refine ((summable_neg_log_natPrime hs).subtype _).hasSum.cexp.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_neg, Complex.exp_log (one_sub_natPrime_cpow_ne_zero p.1 hs0)]
  have hzeta43_exp : Complex.exp (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3},
      -Complex.log (1 - ((p.1 : ℕ) : ℂ) ^ (-(2 * s)))) = zeta43 (2 * s) := by
    refine (HasProd.unique ?_ (hasProd_zeta43 hs2))
    refine ((summable_neg_log_natPrime hs2).subtype _).hasSum.cexp.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_neg, Complex.exp_log (one_sub_natPrime_cpow_ne_zero p.1 hs20)]
  have h3_rew : (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3},
      -Complex.log (1 - ((((p.1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) ^ (-s))) =
      ∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 3},
        -Complex.log (1 - ((p.1 : ℕ) : ℂ) ^ (-(2 * s))) := by
    refine tsum_congr fun p ↦ ?_
    rw [show ((((p.1 : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) = ((p.1 : ℕ) : ℂ) ^ (2 : ℕ) by push_cast; rfl,
      ← Complex.natCast_cpow_natCast_mul (p.1 : ℕ) 2 (-s)]
    congr 4; push_cast; ring
  have h1_rew : (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1},
      -Complex.log (1 - (((p.1 : ℕ) : ℤ) : ℂ) ^ (-s))) =
      ∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1},
        -Complex.log (1 - ((p.1 : ℕ) : ℂ) ^ (-s)) :=
    tsum_congr fun p ↦ by norm_num
  have h2_eq : Complex.exp (-Complex.log (1 - ((2 : ℤ) : ℂ) ^ (-s))) =
      (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    have h12 : 1 - (2 : ℂ) ^ (-s) ≠ 0 := by
      simpa using one_sub_natPrime_cpow_ne_zero ⟨2, Nat.prime_two⟩ hs0
    rw [Complex.exp_neg]; norm_num; rw [Complex.exp_log h12]
  rw [hbold, hpart, Complex.exp_add, Complex.exp_add,
    show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, show (8 : ℂ) = ((8 : ℕ) : ℂ) by norm_num,
    Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul,
    h2_eq, h1_rew, hzeta41_exp, h3_rew, hzeta43_exp]
  ring

/-- Factorization of `boldZ4 s` into Riemann zeta and Dirichlet beta for $\mathrm{Re}(s) > 1$:
$\mathbf{Z}_4(s) = \zeta(s)^4\,L_4(s)^4$. -/
theorem boldZ4_eq_riemannZeta_mul_dirichletBeta {s : ℂ} (hs : 1 < s.re) :
    boldZ4 s = riemannZeta s ^ 4 * dirichletBeta s ^ 4 := by
  have h12 : 1 - (2 : ℂ) ^ (-s) ≠ 0 :=
    one_sub_natPrime_cpow_ne_zero ⟨2, Nat.prime_two⟩ (zero_lt_one.trans hs)
  have h43 := zeta43_ne_zero hs
  have hprod : riemannZeta s * dirichletBeta s =
      zeta43 (2 * s) * zeta41 s ^ 2 * (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    have hz : riemannZeta s = zeta41 s * zeta43 s / (1 - (2 : ℂ) ^ (-s)) := by
      rw [zeta41_mul_zeta43 hs, mul_div_cancel_left₀ _ h12]
    rw [hz, dirichletBeta_eq_partial hs]
    field_simp [h12, h43]
  rw [boldZ4_eq_partial hs, ← mul_pow, hprod]; ring

/-- Relation between `boldZ4 s` and the Gaussian Dedekind zeta function on $\mathrm{Re}(s) > 1$:
$\mathbf{Z}_4(s) = (\zeta_4(s) / 4)^4$. -/
theorem boldZ4_eq_zeta4_div_four_pow {s : ℂ} (hs : 1 < s.re) :
    boldZ4 s = (zeta4 s / 4) ^ 4 := by
  rw [boldZ4_eq_riemannZeta_mul_dirichletBeta hs, zeta4_def]
  rw [show (4 : ℂ) * riemannZeta s * dirichletBeta s / 4 =
    riemannZeta s * dirichletBeta s by ring, mul_pow]

end Papers.arxiv_2510_24271
