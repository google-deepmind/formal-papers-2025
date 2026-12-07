module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.Cohomology

/-!
# Section 3 Scalar Discrepancies, Counterexamples, and Repaired Coherence Identities

Formalizes finite-group counterexamples and universal repairs for three scalar statement
discrepancies in Section 3 of Noah Lanier, "Anomalous Actions of Groups on Tensor Categories"
(`arXiv:2505.01826v2`):

1. **Unnormalized monoidal and pseudonatural scalars** (`rawPsiScalar`, `rawChiScalar`):
   `rawPsiScalar ω sec q 1 1 = ω (sec q)⁻¹ (sec q) (sec q)⁻¹` need not equal `1` for normalized `ω`.
   On `G = Q = Multiplicative (ZMod 2)` with `ρ = id`, `sec = id`, `π = 1`, and
   `zmodTwoTwistedOmega`, `rawPsiScalar` fails strict unitality (`-1 ≠ 1`) and `(rawPsiScalar,
   rawChiScalar)` fails pseudonaturality (`1 ≠ -1`). Dividing by the unit values
   (`normalizedRawPsiScalar`, `normalizedRawChiScalar`) restores strict unitality, monoidal
   coherence, and pseudonaturality universally via gauge equivalence with `(psiScalar, chiScalar)`.
2. **Pseudonaturality proof diagram vs definition** (`rawChiDiagramScalar` vs `rawChiScalar`):
   On the non-split central extension `Multiplicative (ZMod 9) →* Multiplicative (ZMod 3)`, for a
   normalized 2-coboundary `zmodNineDiagramOmega` (`d ω = 1`), the right-hand path of the diagram in
   the pseudonaturality proof disagrees with `rawChiScalar` (`-1` vs `1`, raw and unit-normalized)
   and fails pseudonaturality (`-1 ≠ 1`), whereas `normalizedRawChiScalar` and `chiScalar` satisfy
   it. (On `ZMod 4 → ZMod 2`, `(1, 1)` multiplies to `0` so `sec (q * r) = 1` and both coincide.)
3. **Modification scalar on non-split extensions** (`naiveOmegaScalar` vs `omegaScalar`):
   Setting `Ω_{q, r, s} = ω (sec q) (sec r) (sec s)` fails both the simplified and full categorical
   pentagonator equations on `Multiplicative (ZMod 9) →* Multiplicative (ZMod 3)` (`-1 ≠ 1`), and
   already fails the simplified pentagonator equation on
   `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)` (`-1 ≠ 1`), whereas `omegaScalar` satisfies
   the full pentagonator identity unconditionally (`omegaScalar_eq_pentagonator`).

## Main declarations
* `rawPsiScalar`, `rawChiScalar`, `rawChiDiagramScalar`, `naiveOmegaScalar`,
  `normalizedRawPsiScalar`, `normalizedRawChiScalar`, `normalizedRawChiDiagramScalar`,
  `pseudonaturalLHS`, `pseudonaturalRHS`, `pentagonatorLHS`, `pentagonatorRHS`
* `zmodTwoTwistedOmega`, `rawPsiScalar_not_unital_and_rawChiScalar_fails_pseudonatural`,
  `normalizedRawPsiScalar_one_left`, `normalizedRawPsiScalar_one_right`,
  `normalizedRawPsiScalar_monoidal`, `normalizedRawChiScalar_pseudonatural`
* `coboundary₂Cochain`, `coboundary₃_coboundary₂Cochain`, `zmodNineToThree`,
  `zmodNineToThree_surjective`, `zmodNineToThree_not_split`, `zmodThreeToNineSec`,
  `zmodNineDiagramOmega`, `rawChiDiagramScalar_disagrees_and_fails_pseudonatural`
* `zmodNinePentagonOmega`, `naiveOmega_fails_pentagonator_on_nonSplit_extension`, `zmodFourToTwo`,
  `zmodFourToTwo_surjective`, `zmodFourToTwo_not_split`, `zmodTwoToFourSec`,
  `zmodFourSimplifiedOmega`, `naiveOmega_fails_simplified_pentagonator_zmodFour`,
  `omegaScalar_eq_pentagonator`

## Source correspondence
* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Definition 3.2 (line 779), Lemma 3.3 (lines 786–1063), Definition 3.4
  (line 1072), Lemma 3.5 and eq. (11) (lines 1076–1372, diagram line 1345), Definition 3.6
  (line 1434), and Theorem 1.1 proof (lines 1718–1866, eq. on line 1864).

## Formalization Notes
* Documents and repairs the three Section 3 scalar statement discrepancies of `arXiv:2505.01826v2`
  listed above, with compiling finite-group counterexamples satisfying all standing assumptions.
-/

public section
namespace Papers.arxiv_2505_01826

section RawDefinitions
/-- Unnormalized monoidal constraint scalar written in Section 3 for `\tilde\psi^q`. -/
def rawPsiScalar {G Q M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q : Q) (k l : G) : M :=
  (ω (k * (sec q)⁻¹) (sec q) (l * (sec q)⁻¹) * ω k l (sec q)⁻¹) *
    (ω (sec q) (k * (sec q)⁻¹) (conj (sec q) l) * ω k (sec q)⁻¹ (sec q))⁻¹

@[simp] theorem rawPsiScalar_one_one {G Q M : Type*} [Group G] [CommGroup M]
    (ω : NormalizedCochain₃ G M) (sec : Q → G) (q : Q) :
    rawPsiScalar ω sec q 1 1 = ω (sec q)⁻¹ (sec q) (sec q)⁻¹ := by
  have hconj : conj (sec q) (1 : G) = 1 := by rw [conj_def]; simp
  simp [rawPsiScalar, hconj]

/-- Unnormalized pseudonaturality scalar `λ` written in Section 3 for `\tilde\chi_{q, r}`. -/
def rawChiScalar {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) : M :=
  let γ := sectionFactorSet sec q r
  (ω (sec q) (sec r) (k * (sec r)⁻¹ * (sec q)⁻¹) * ω k (sec (q * r))⁻¹ γ⁻¹ *
      ω (sec (q * r)) (k * (sec (q * r))⁻¹) γ⁻¹) *
    (ω (sec r) (k * (sec r)⁻¹) (sec q)⁻¹ * ω k (sec r)⁻¹ (sec q)⁻¹ *
      ω γ (sec (q * r)) (k * (sec (q * r))⁻¹ * γ⁻¹) *
      ω γ (conj (sec (q * r)) k * γ⁻¹) γ * ω (conj (sec (q * r)) k) γ⁻¹ γ)⁻¹

/-- Composite scalar along the right-hand path of the Section 3 pseudonaturality proof diagram. -/
def rawChiDiagramScalar {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) : M :=
  let γ := sectionFactorSet sec q r
  (ω (sec q) (sec r) (k * (sec (q * r))⁻¹ * γ⁻¹) * ω (sec (q * r))⁻¹ γ⁻¹ γ *
      ω γ (sec (q * r)) (k * (sec (q * r))⁻¹)) *
    (ω (sec r) (k * (sec r)⁻¹) (sec q)⁻¹ * ω k (sec r)⁻¹ (sec q)⁻¹ *
      ω (γ * sec (q * r)) (k * (sec (q * r))⁻¹ * γ⁻¹) γ * ω k ((sec (q * r))⁻¹ * γ⁻¹) γ)⁻¹

/-- Naive modification scalar `ω (sec q) (sec r) (sec s)` omitting non-split factor-set terms. -/
def naiveOmegaScalar {G Q M : Type*} (ω : G → G → G → M) (sec : Q → G) (q r s : Q) : M :=
  ω (sec q) (sec r) (sec s)

/-- Unit-normalized monoidal constraint scalar `rawPsiScalar ω sec q k l / rawPsiScalar ... 1 1`. -/
def normalizedRawPsiScalar {G Q M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q : Q) (k l : G) : M :=
  rawPsiScalar ω sec q k l * (rawPsiScalar ω sec q 1 1)⁻¹

@[simp] theorem normalizedRawPsiScalar_one_one {G Q M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q : Q) :
    normalizedRawPsiScalar ω sec q 1 1 = 1 := mul_inv_cancel _

/-- Unit-normalized pseudonaturality scalar `rawChiScalar ω sec q r k / rawChiScalar ... 1`. -/
def normalizedRawChiScalar {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) : M :=
  rawChiScalar ω sec q r k * (rawChiScalar ω sec q r 1)⁻¹

@[simp] theorem normalizedRawChiScalar_one_k {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) :
    normalizedRawChiScalar ω sec q r 1 = 1 := mul_inv_cancel _

/-- Unit-normalized diagram scalar `rawChiDiagramScalar ω sec q r k / rawChiDiagramScalar ... 1`. -/
def normalizedRawChiDiagramScalar {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) (k : G) : M :=
  rawChiDiagramScalar ω sec q r k * (rawChiDiagramScalar ω sec q r 1)⁻¹

@[simp] theorem normalizedRawChiDiagramScalar_one_k {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (sec : Q → G) (q r : Q) :
    normalizedRawChiDiagramScalar ω sec q r 1 = 1 := mul_inv_cancel _

/-- Left-hand side of the pseudonaturality scalar equation for candidate families `ψ` and `χ`. -/
def pseudonaturalLHS {G Q M : Type*} [Group G] [Mul Q] [CommGroup M]
    (ω : G → G → G → M) (ψ : Q → G → G → M) (χ : Q → Q → G → M)
    (sec : Q → G) (q r : Q) (k l : G) : M :=
  (ω (conj (sec q * sec r) k) (conj (sec q * sec r) l) (sectionFactorSet sec q r))⁻¹ *
    χ q r l * ω (conj (sec q * sec r) k) (sectionFactorSet sec q r) (conj (sec (q * r)) l) *
    χ q r k * (ω (sectionFactorSet sec q r) (conj (sec (q * r)) k) (conj (sec (q * r)) l))⁻¹ *
    ψ (q * r) k l

/-- Right-hand side of the pseudonaturality scalar equation for candidate families `ψ` and `χ`. -/
def pseudonaturalRHS {G Q M : Type*} [Group G] [CommGroup M]
    (ψ : Q → G → G → M) (χ : Q → Q → G → M) (sec : Q → G) (q r : Q) (k l : G) : M :=
  ψ q (conj (sec r) k) (conj (sec r) l) * ψ r k l * χ q r (k * l)

/-- Left-hand side of the categorical pentagonator scalar equation in
`\mathrm{2-Aut}_\otimes(\mathcal{C} \rtimes_\omega K)`. -/
def pentagonatorLHS {G Q M : Type*} [Group G] [Semigroup Q] [CommGroup M]
    (ω : G → G → G → M) (ψ : Q → G → G → M) (Ω : Q → Q → Q → M)
    (sec : Q → G) (q r s t : Q) : M :=
  ψ q (conj (sec r) (sectionFactorSet sec s t)) (sectionFactorSet sec r (s * t)) * Ω r s t *
    (ψ q (sectionFactorSet sec r s) (sectionFactorSet sec (r * s) t))⁻¹ *
    (ω (conj (sec q) (sectionFactorSet sec r s)) (conj (sec q) (sectionFactorSet sec (r * s) t))
      (sectionFactorSet sec q (r * s * t)))⁻¹ * Ω q (r * s) t *
    ω (conj (sec q) (sectionFactorSet sec r s)) (sectionFactorSet sec q (r * s))
      (sectionFactorSet sec (q * r * s) t) * Ω q r s

/-- Right-hand side of the categorical pentagonator scalar equation in
`\mathrm{2-Aut}_\otimes(\mathcal{C} \rtimes_\omega K)`. -/
def pentagonatorRHS {G Q M : Type*} [Group G] [Semigroup Q] [CommGroup M]
    (ω : G → G → G → M) (χ : Q → Q → G → M) (Ω : Q → Q → Q → M)
    (π : Q → Q → Q → Q → M) (sec : Q → G) (q r s t : Q) : M :=
  π q r s t * ((ω (conj (sec q * sec r) (sectionFactorSet sec s t))
      (conj (sec q) (sectionFactorSet sec r (s * t))) (sectionFactorSet sec q (r * s * t)))⁻¹ *
    Ω q r (s * t) * ω (conj (sec q * sec r) (sectionFactorSet sec s t))
      (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) (s * t)) *
    χ q r (sectionFactorSet sec s t) *
    (ω (sectionFactorSet sec q r) (conj (sec (q * r)) (sectionFactorSet sec s t))
      (sectionFactorSet sec (q * r) (s * t)))⁻¹ * Ω (q * r) s t *
    ω (sectionFactorSet sec q r) (sectionFactorSet sec (q * r) s)
      (sectionFactorSet sec (q * r * s) t))
end RawDefinitions

section DiscrepancyOne
private lemma neg_one_ne_one_unitsC : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
  have hv := congrArg Units.val h; norm_num at hv

/-- Nontrivial generator `ofAdd 1` of `Multiplicative (ZMod 2)`. -/
def zmodTwoGen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Nontrivial normalized 3-cocycle on `Multiplicative (ZMod 2)` valued in `ℂˣ`, equal to `-1` on
`(zmodTwoGen, zmodTwoGen, zmodTwoGen)` and `1` elsewhere. -/
def zmodTwoTwistedOmega : NormalizedCochain₃ (Multiplicative (ZMod 2)) ℂˣ where
  toFun a b c := if a = zmodTwoGen ∧ b = zmodTwoGen ∧ c = zmodTwoGen then -1 else 1
  one_fst _ _ := by simp [zmodTwoGen, ← ofAdd_zero]
  one_snd _ _ := by simp [zmodTwoGen, ← ofAdd_zero]
  one_thd _ _ := by simp [zmodTwoGen, ← ofAdd_zero]

private lemma zmodTwo_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = zmodTwoGen := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa [zmodTwoGen] using h))

/-- Counterexample for `rawPsiScalar` and `rawChiScalar`: on `G = Q = Multiplicative (ZMod 2)` with
`ρ = MonoidHom.id _`, `sec = id`, `π = 1`, and `ω = zmodTwoTwistedOmega`, `d ω = ρ^* π` holds, yet
`rawPsiScalar ω id zmodTwoGen 1 1 = -1 ≠ 1` and `(rawPsiScalar, rawChiScalar)` fails the
pseudonaturality scalar identity (`1` on the left-hand side vs `-1` on the right-hand side). -/
theorem rawPsiScalar_not_unital_and_rawChiScalar_fails_pseudonatural :
    let ψ := rawPsiScalar zmodTwoTwistedOmega id; let χ := rawChiScalar zmodTwoTwistedOmega id
    (∀ x y z w : Multiplicative (ZMod 2), coboundary₃ zmodTwoTwistedOmega x y z w = 1) ∧
      ψ zmodTwoGen 1 1 = -1 ∧ ψ zmodTwoGen 1 1 ≠ 1 ∧
      pseudonaturalLHS (⇑zmodTwoTwistedOmega) ψ χ id zmodTwoGen zmodTwoGen 1 1 = 1 ∧
      pseudonaturalRHS ψ χ id zmodTwoGen zmodTwoGen 1 1 = -1 ∧
      pseudonaturalLHS (⇑zmodTwoTwistedOmega) ψ χ id zmodTwoGen zmodTwoGen 1 1 ≠
        pseudonaturalRHS ψ χ id zmodTwoGen zmodTwoGen 1 1 := by
  intro ψ χ
  have hmul : zmodTwoGen * zmodTwoGen = 1 :=
    Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)
  have hinv : zmodTwoGen⁻¹ = zmodTwoGen := inv_eq_of_mul_eq_one_right hmul
  have h1ne : (1 : Multiplicative (ZMod 2)) ≠ zmodTwoGen := fun h ↦
    absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hcob : ∀ x y z w : Multiplicative (ZMod 2), coboundary₃ zmodTwoTwistedOmega x y z w = 1 := by
    intro x y z w; let f := ⇑zmodTwoTwistedOmega
    rw [coboundary₃_def]
    rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
      rcases zmodTwo_cases z with rfl | rfl <;> rcases zmodTwo_cases w with rfl | rfl <;>
      simp [zmodTwoTwistedOmega, hmul]
  have hpsi : ψ zmodTwoGen 1 1 = -1 := by
    dsimp only [ψ]; rw [rawPsiScalar_one_one]; dsimp only [id_eq]; rw [hinv]
    simp [zmodTwoTwistedOmega]
  have hgam : sectionFactorSet (id : Multiplicative (ZMod 2) → _) zmodTwoGen zmodTwoGen = 1 := by
    rw [sectionFactorSet_def]; simp [hmul]
  have hconj1 (g : Multiplicative (ZMod 2)) : conj g 1 = 1 := by rw [conj_def]; simp
  have hchi : χ zmodTwoGen zmodTwoGen 1 = -1 := by
    simp only [χ, rawChiScalar, id_eq, hgam, hmul, hinv, hconj1, one_mul, mul_one, inv_one,
      NormalizedCochain₃.apply_one_fst, NormalizedCochain₃.apply_one_thd]
    simp [zmodTwoTwistedOmega]
  have hlhs : pseudonaturalLHS (⇑zmodTwoTwistedOmega) ψ χ id zmodTwoGen zmodTwoGen 1 1 = 1 := by
    simp [pseudonaturalLHS, ψ, hgam, hconj1, hmul, hchi, rawPsiScalar_one_one]
  have hrhs : pseudonaturalRHS ψ χ id zmodTwoGen zmodTwoGen 1 1 = -1 := by
    simp [pseudonaturalRHS, hconj1, hpsi, hchi]
  exact ⟨hcob, hpsi, hpsi ▸ neg_one_ne_one_unitsC, hlhs, hrhs,
    by rw [hlhs, hrhs]; exact neg_one_ne_one_unitsC.symm⟩

section UniversalNormalizationRepair
private def gaugeEta {G M : Type*} [Group G] [CommGroup M] (ω : G → G → G → M) (g k : G) : M :=
  ω g k g⁻¹ * (ω (conj g k) g g⁻¹)⁻¹
private lemma gaugeEta_one {G M : Type*} [Group G] [CommGroup M]
    (ω : NormalizedCochain₃ G M) (g : G) : gaugeEta ω g 1 = 1 := by
  simp [gaugeEta, conj_def]
private def cob₃AddLocal {G M : Type*} [Group G] [CommGroup M]
    (ω : G → G → G → M) (x y z w : G) : Additive M :=
  Additive.ofMul (ω y z w) - Additive.ofMul (ω (x * y) z w) +
    Additive.ofMul (ω x (y * z) w) - Additive.ofMul (ω x y (z * w)) + Additive.ofMul (ω x y z)
private lemma addZLocal {A : Type*} [AddCommGroup A] {x y : A} (hy : y = 0) (h : x + y = 0) :
    x = 0 := by rwa [hy, add_zero] at h
private lemma subZLocal {A : Type*} [AddCommGroup A] {x y : A} (hy : y = 0) (h : x - y = 0) :
    x = 0 := by rwa [hy, sub_zero] at h

variable {G Q M : Type*} [Group G] [Group Q] [CommGroup M]
  (ω : NormalizedCochain₃ G M) (ρ : G →* Q) (π : Q → Q → Q → Q → M)
  (hπ₁ : ∀ b c d : Q, π 1 b c d = 1) (hπ₂ : ∀ a c d : Q, π a 1 c d = 1)
  (hπ₃ : ∀ a b d : Q, π a b 1 d = 1) (hπ₄ : ∀ a b c : Q, π a b c 1 = 1)
  (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w))
include hπ₁ hπ₂ hπ₃ hπ₄ hω

private lemma cob₃AddLocal_eq_zero (x y z w : G)
    (hker : x ∈ ρ.ker ∨ y ∈ ρ.ker ∨ z ∈ ρ.ker ∨ w ∈ ρ.ker) : cob₃AddLocal ω x y z w = 0 := by
  have hc := congrArg Additive.ofMul
    (coboundary₃_eq_one_of_mem_ker (⇑ω) ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω hker)
  rw [ofMul_one, coboundary₃_def] at hc
  simpa only [cob₃AddLocal, ofMul_mul, ofMul_inv, sub_eq_add_neg] using hc

private lemma normalizedRawPsiScalar_gauge (sec : Q → G) (q : Q) (k l : ρ.ker) :
    normalizedRawPsiScalar ω sec q k.1 l.1 =
      psiScalar ω sec q k.1 l.1 * gaugeEta ω (sec q) k.1 * gaugeEta ω (sec q) l.1 *
        (gaugeEta ω (sec q) (k.1 * l.1))⁻¹ := by
  let hc := cob₃AddLocal_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω; let g := sec q
  have hkg := conj_mem_ker ρ g k.2; have hlg := conj_mem_ker ρ g l.2
  rw [psiScalar_def]; apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine addZLocal (hc k.1 g⁻¹ g (l.1 * g⁻¹) (Or.inl k.2)) <|
    addZLocal (hc g k.1 g⁻¹ (conj g l.1) (Or.inr (Or.inl k.2))) <|
    subZLocal (hc g k.1 l.1 g⁻¹ (Or.inr (Or.inl k.2))) <|
    addZLocal (hc (conj g k.1) g l.1 g⁻¹ (Or.inl hkg)) <|
    subZLocal (hc (conj g k.1) g g⁻¹ (conj g l.1) (Or.inl hkg)) <|
    subZLocal (hc (conj g k.1) (conj g l.1) g g⁻¹ (Or.inl hkg)) <|
    addZLocal (hc g⁻¹ g g⁻¹ (conj g l.1) (Or.inr (Or.inr (Or.inr hlg)))) ?_
  have hconj (u : G) : conj g u = g * u * g⁻¹ := conj_def g u
  simp only [cob₃AddLocal, normalizedRawPsiScalar, rawPsiScalar, gaugeEta, g, hconj,
    mul_assoc, inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_one, one_mul,
    NormalizedCochain₃.apply_one_fst, NormalizedCochain₃.apply_one_snd,
    NormalizedCochain₃.apply_one_thd, ofMul_mul, ofMul_inv, ofMul_one]; abel

/-- Left strict unitality of `normalizedRawPsiScalar` on `ρ.ker`. -/
theorem normalizedRawPsiScalar_one_left (sec : Q → G) (q : Q) (l : ρ.ker) :
    normalizedRawPsiScalar ω sec q 1 l.1 = 1 := by
  simpa only [psiScalar_one_left, gaugeEta_one, one_mul, mul_inv_cancel] using
    normalizedRawPsiScalar_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec q ⟨1, ρ.ker.one_mem⟩ l

/-- Right strict unitality of `normalizedRawPsiScalar` on `ρ.ker`. -/
theorem normalizedRawPsiScalar_one_right (sec : Q → G) (q : Q) (k : ρ.ker) :
    normalizedRawPsiScalar ω sec q k.1 1 = 1 := by
  simpa only [psiScalar_one_right, gaugeEta_one, one_mul, mul_one, mul_inv_cancel] using
    normalizedRawPsiScalar_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec q k ⟨1, ρ.ker.one_mem⟩

/-- Monoidal functor coherence for `normalizedRawPsiScalar` on `ρ.ker`. -/
theorem normalizedRawPsiScalar_monoidal (sec : Q → G) (q : Q) (k l m : ρ.ker) :
    normalizedRawPsiScalar ω sec q l.1 m.1 *
        normalizedRawPsiScalar ω sec q k.1 (l.1 * m.1) * ω k.1 l.1 m.1 =
      ω (conj (sec q) k.1) (conj (sec q) l.1) (conj (sec q) m.1) *
        normalizedRawPsiScalar ω sec q k.1 l.1 *
        normalizedRawPsiScalar ω sec q (k.1 * l.1) m.1 := by
  have hg := normalizedRawPsiScalar_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec q
  have hmon := congrArg Additive.ofMul (psiScalar_monoidal (⇑ω) ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec q k l m)
  rw [hg l m, hg k ⟨l.1 * m.1, ρ.ker.mul_mem l.2 m.2⟩, hg k l,
    hg ⟨k.1 * l.1, ρ.ker.mul_mem k.2 l.2⟩ m]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, mul_assoc] at hmon ⊢
  rw [← sub_eq_zero] at hmon ⊢; exact subZLocal hmon (by abel)

private def rawHalf (ω : G → G → G → M) (x y m : G) : M :=
  ω x y (m * y⁻¹ * x⁻¹) * (ω y (m * y⁻¹) x⁻¹)⁻¹ * (ω m y⁻¹ x⁻¹)⁻¹

private lemma rawHalf_gauge (x y : G) {m : G} (hm : m ∈ ρ.ker) :
    Additive.ofMul (rawHalf ω x y m) - Additive.ofMul (rawHalf ω x y 1) =
      -( -(Additive.ofMul (ω (conj (x * y) m) x y)) + Additive.ofMul (ω x (conj y m) y) -
          Additive.ofMul (ω x y m) ) +
        Additive.ofMul (gaugeEta ω x (conj y m)) + Additive.ofMul (gaugeEta ω y m) -
        Additive.ofMul (gaugeEta ω (x * y) m) := by
  let hc := cob₃AddLocal_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω; rw [← sub_eq_zero]
  refine addZLocal (hc x y m (x * y)⁻¹ (Or.inr (Or.inr (Or.inl hm)))) <|
    subZLocal (hc x (conj y m) y (x * y)⁻¹ (Or.inr (Or.inl (conj_mem_ker ρ y hm)))) <|
    addZLocal (hc y m y⁻¹ x⁻¹ (Or.inr (Or.inl hm))) <|
    subZLocal (hc (conj y m) y y⁻¹ x⁻¹ (Or.inl (conj_mem_ker ρ y hm))) <|
    addZLocal (hc (conj (x * y) m) x y (x * y)⁻¹ (Or.inl (conj_mem_ker ρ (x * y) hm))) ?_
  have hconj (a b : G) : conj a b = a * b * a⁻¹ := conj_def a b
  simp only [cob₃AddLocal, rawHalf, gaugeEta, hconj, mul_inv_rev, mul_assoc, inv_mul_cancel,
    mul_inv_cancel, mul_inv_cancel_left, mul_one, one_mul, NormalizedCochain₃.apply_one_fst,
    NormalizedCochain₃.apply_one_snd, ofMul_mul, ofMul_inv, ofMul_one]; abel

private lemma normalizedRawChiScalar_gauge (sec : Q → G)
    (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) (k : ρ.ker) :
    normalizedRawChiScalar ω sec q r k.1 =
      chiScalar ω sec q r k.1 * gaugeEta ω (sec q) (conj (sec r) k.1) *
        gaugeEta ω (sec r) k.1 * (gaugeEta ω (sec (q * r)) k.1)⁻¹ := by
  let hc := cob₃AddLocal_eq_zero ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω
  let sq := sec q; let sr := sec r; let sqr := sec (q * r); let γ := sectionFactorSet sec q r
  have hγ := sectionFactorSet_mem_ker ρ sec hsec q r
  have h1 := sub_eq_zero.mpr (rawHalf_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sq sr k.2)
  have h2 := sub_eq_zero.mpr (rawHalf_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω γ sqr k.2)
  have hprod : γ * sqr = sq * sr := sectionFactorSet_mul_sec sec q r
  have hinv_prod : sqr⁻¹ * γ⁻¹ = sr⁻¹ * sq⁻¹ := by rw [← mul_inv_rev γ sqr, hprod, mul_inv_rev]
  let u := conj sqr k.1
  rw [chiScalar_def]; apply Additive.ofMul.injective; rw [← sub_eq_zero]
  refine subZLocal h1 <| addZLocal h2 <| addZLocal (hc γ u γ⁻¹ γ (Or.inl hγ)) <|
    subZLocal (hc (conj γ u) γ γ⁻¹ γ (Or.inl (conj_mem_ker ρ γ (conj_mem_ker ρ sqr k.2)))) ?_
  have hconj (a b : G) : conj a b = a * b * a⁻¹ := conj_def a b
  have hinv_prod2 : k.1 * sr⁻¹ * sq⁻¹ = k.1 * sqr⁻¹ * γ⁻¹ := by
    rw [mul_assoc, ← hinv_prod, ← mul_assoc]
  have hcancel : sr⁻¹ * (sq⁻¹ * γ) = sqr⁻¹ := by
    rw [← mul_assoc, ← hinv_prod, mul_assoc, inv_mul_cancel, mul_one]
  simp only [normalizedRawChiScalar, rawChiScalar, rawHalf, gaugeEta, cob₃AddLocal, hprod,
    hinv_prod, hinv_prod2, hcancel, u, sq, sr, sqr, γ, hconj, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel, mul_inv_cancel, mul_one, one_mul, NormalizedCochain₃.apply_one_fst,
    NormalizedCochain₃.apply_one_snd, NormalizedCochain₃.apply_one_thd, ofMul_mul, ofMul_inv,
    ofMul_one]; abel

/-- Unit-normalizing `rawPsiScalar` and `rawChiScalar` restores exact pseudonaturality coherence on
`ρ.ker` for every group extension and every section `sec` of `ρ`. -/
theorem normalizedRawChiScalar_pseudonatural (sec : Q → G) (hsec : ∀ q : Q, ρ (sec q) = q)
    (q r : Q) (k l : ρ.ker) :
    pseudonaturalLHS (⇑ω) (normalizedRawPsiScalar ω sec) (normalizedRawChiScalar ω sec)
        sec q r k.1 l.1 =
      pseudonaturalRHS (normalizedRawPsiScalar ω sec) (normalizedRawChiScalar ω sec)
        sec q r k.1 l.1 := by
  have hp := normalizedRawPsiScalar_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec
  have hc := normalizedRawChiScalar_gauge ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec hsec
  have hbase := congrArg Additive.ofMul
    (chiScalar_pseudonatural (⇑ω) ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec q r k l)
  simp only [pseudonaturalLHS, pseudonaturalRHS]
  rw [hc q r l, hc q r k, hp (q * r) k l,
    hp q ⟨conj (sec r) k.1, conj_mem_ker ρ _ k.2⟩ ⟨conj (sec r) l.1, conj_mem_ker ρ _ l.2⟩,
    hp r k l, hc q r ⟨k.1 * l.1, ρ.ker.mul_mem k.2 l.2⟩, conj_mul_ker (sec r) k.1 l.1]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv] at hbase ⊢
  rw [← sub_eq_zero] at hbase ⊢; exact subZLocal hbase (by abel)
end UniversalNormalizationRepair
end DiscrepancyOne

section DiscrepancyTwo
/-- Normalized 3-cochain obtained as the multiplicative 2-coboundary `d β` of normalized `β`. -/
def coboundary₂Cochain {G M : Type*} [Group G] [CommGroup M] (β : G → G → M)
    (h₁ : ∀ y : G, β 1 y = 1) (h₂ : ∀ x : G, β x 1 = 1) : NormalizedCochain₃ G M where
  toFun a b c := β b c * (β (a * b) c)⁻¹ * β a (b * c) * (β a b)⁻¹
  one_fst _ _ := by simp [h₁]
  one_snd _ _ := by simp [h₁, h₂]
  one_thd _ _ := by simp [h₂]

/-- Every 2-coboundary `coboundary₂Cochain β` has trivial 3-coboundary `d (d β) = 1`. -/
theorem coboundary₃_coboundary₂Cochain {G M : Type*} [Group G] [CommGroup M] (β : G → G → M)
    (h₁ : ∀ y : G, β 1 y = 1) (h₂ : ∀ x : G, β x 1 = 1) (x y z w : G) :
    coboundary₃ (coboundary₂Cochain β h₁ h₂) x y z w = 1 := by
  rw [coboundary₃_def]
  apply Additive.ofMul.injective
  simp only [coboundary₂Cochain, NormalizedCochain₃.coe_mk, mul_assoc, ofMul_mul, ofMul_inv,
    ofMul_one]; abel

private noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
private lemma unitI_mul_self : unitI * unitI = -1 := by ext; simp [unitI]
private noncomputable def zmodFourUnitsHom : Multiplicative (ZMod 4) →* ℂˣ where
  toFun x := unitI ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    have h4 : unitI ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, unitI_mul_self]; norm_num
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 4
    have hval : (Multiplicative.toAdd (x * y)).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % 4 := by
      rw [toAdd_mul]; exact ZMod.val_add _ _
    rw [← pow_add, ← hdiv, pow_add, pow_mul, h4, one_pow, one_mul, hval]

private lemma zmodFourUnitsHom_zero : zmodFourUnitsHom (Multiplicative.ofAdd 0) = 1 := rfl
private lemma zmodFourUnitsHom_two : zmodFourUnitsHom (Multiplicative.ofAdd 2) = -1 := by
  change unitI ^ 2 = -1; rw [sq, unitI_mul_self]
private def addCob₂ {G : Type*} [Group G] (β : G → G → ZMod 4) (a b c : G) : ZMod 4 :=
  β b c - β (a * b) c + β a (b * c) - β a b
private lemma coboundary₂Cochain_zmodFour {G : Type*} [Group G] (β : G → G → ZMod 4)
    (h₁ : ∀ y : G, β 1 y = 0) (h₂ : ∀ x : G, β x 1 = 0) (a b c : G) :
    coboundary₂Cochain (fun x y ↦ zmodFourUnitsHom (Multiplicative.ofAdd (β x y)))
        (fun y ↦ by simp [h₁]) (fun x ↦ by simp [h₂]) a b c =
      zmodFourUnitsHom (Multiplicative.ofAdd (addCob₂ β a b c)) := by
  simp [coboundary₂Cochain, addCob₂, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv,
    mul_assoc]

/-- Canonical projection `Multiplicative (ZMod 9) →* Multiplicative (ZMod 3)` modulo `3`. -/
def zmodNineToThree : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom

/-- Unital section `Multiplicative (ZMod 3) → Multiplicative (ZMod 9)` sending `0, 1, 2 ↦ 0, 1, 2`.
-/
def zmodThreeToNineSec (q : Multiplicative (ZMod 3)) : Multiplicative (ZMod 9) :=
  Multiplicative.ofAdd (((Multiplicative.toAdd q).val : ℕ) : ZMod 9)

@[simp] theorem zmodThreeToNineSec_one : zmodThreeToNineSec 1 = 1 := by simp [zmodThreeToNineSec]
@[simp] theorem zmodNineToThree_sec (q : Multiplicative (ZMod 3)) :
    zmodNineToThree (zmodThreeToNineSec q) = q :=
  Multiplicative.toAdd.injective <|
    (by decide : ∀ a : ZMod 3, ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) ↑a.val = a) _

/-- The projection `zmodNineToThree` is surjective. -/
theorem zmodNineToThree_surjective : Function.Surjective zmodNineToThree :=
  fun q ↦ ⟨zmodThreeToNineSec q, zmodNineToThree_sec q⟩

/-- `Multiplicative (ZMod 9) →* Multiplicative (ZMod 3)` admits no group-homomorphism section. -/
theorem zmodNineToThree_not_split :
    ¬ ∃ s : Multiplicative (ZMod 3) →* Multiplicative (ZMod 9),
      ∀ q : Multiplicative (ZMod 3), zmodNineToThree (s q) = q := by
  rintro ⟨s, hs⟩; let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have hg3 : g * g * g = 1 :=
    Multiplicative.toAdd.injective (by change (1 : ZMod 3) + 1 + 1 = 0; decide)
  have hs3 : s g * s g * s g = 1 := by rw [← map_mul, ← map_mul, hg3, map_one]
  have h0 : zmodNineToThree (s g) = 1 := Multiplicative.toAdd.injective <|
    (by decide : ∀ a : ZMod 9, a + a + a = 0 → ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) a = 0) _
      (by simpa [toAdd_mul] using congrArg Multiplicative.toAdd hs3)
  rw [hs g] at h0; exact absurd (congrArg Multiplicative.toAdd h0) (by decide)

private def zmodNineAddBetaI (a b : Multiplicative (ZMod 9)) : ZMod 4 :=
  if Multiplicative.toAdd a = 3 ∧ Multiplicative.toAdd b = 3 then 1 else 0
private lemma zmodNineAddBetaI_fst (b : Multiplicative (ZMod 9)) : zmodNineAddBetaI 1 b = 0 := by
  simp only [zmodNineAddBetaI, toAdd_one]; rw [ite_eq_right_iff]; rintro ⟨h, _⟩; revert h; decide
private lemma zmodNineAddBetaI_snd (a : Multiplicative (ZMod 9)) : zmodNineAddBetaI a 1 = 0 := by
  simp only [zmodNineAddBetaI, toAdd_one]; rw [ite_eq_right_iff]; rintro ⟨_, h⟩; revert h; decide

/-- Normalized 3-cocycle `d β` on `Multiplicative (ZMod 9)` valued in `ℂˣ` separating
`rawChiDiagramScalar` from `rawChiScalar`. -/
noncomputable def zmodNineDiagramOmega : NormalizedCochain₃ (Multiplicative (ZMod 9)) ℂˣ :=
  coboundary₂Cochain (fun x y ↦ zmodFourUnitsHom (Multiplicative.ofAdd (zmodNineAddBetaI x y)))
    (fun y ↦ by simp [zmodNineAddBetaI_fst]) (fun x ↦ by simp [zmodNineAddBetaI_snd])

private lemma zmodNineDiagramOmega_apply (a b c : Multiplicative (ZMod 9)) :
    zmodNineDiagramOmega a b c =
      zmodFourUnitsHom (Multiplicative.ofAdd (addCob₂ zmodNineAddBetaI a b c)) :=
  coboundary₂Cochain_zmodFour zmodNineAddBetaI zmodNineAddBetaI_fst zmodNineAddBetaI_snd a b c

private lemma conj_ofAdd_zmod {n : ℕ} (a b : ZMod n) :
    conj (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) = Multiplicative.ofAdd b := by
  rw [conj_def, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]; congr 1; ring

/-- On `zmodNineToThree`, `zmodNineDiagramOmega` satisfies `d ω = 1`, yet at `q = r = ofAdd 2` and
`k = ofAdd 3 ∈ zmodNineToThree.ker` the right-hand path `rawChiDiagramScalar` disagrees with
`rawChiScalar` (`-1` vs `1`, both raw and unit-normalized) and fails the pseudonaturality equation
at `(k, l) = (ofAdd 3, ofAdd 6)` under both `normalizedRawPsiScalar` and `psiScalar`. -/
theorem rawChiDiagramScalar_disagrees_and_fails_pseudonatural :
    let ω := zmodNineDiagramOmega; let sec := zmodThreeToNineSec
    let q₀ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
    let k₀ : Multiplicative (ZMod 9) := Multiplicative.ofAdd 3
    let l₀ : Multiplicative (ZMod 9) := Multiplicative.ofAdd 6
    let χD := normalizedRawChiDiagramScalar ω sec
    (∀ x y z w : Multiplicative (ZMod 9), coboundary₃ ω x y z w = 1) ∧
      k₀ ∈ zmodNineToThree.ker ∧ l₀ ∈ zmodNineToThree.ker ∧
      rawChiScalar ω sec q₀ q₀ k₀ = 1 ∧ rawChiDiagramScalar ω sec q₀ q₀ k₀ = -1 ∧
      normalizedRawChiScalar ω sec q₀ q₀ k₀ = 1 ∧ χD q₀ q₀ k₀ = -1 ∧
      χD q₀ q₀ k₀ ≠ normalizedRawChiScalar ω sec q₀ q₀ k₀ ∧
      pseudonaturalLHS (⇑ω) (normalizedRawPsiScalar ω sec) χD sec q₀ q₀ k₀ l₀ ≠
        pseudonaturalRHS (normalizedRawPsiScalar ω sec) χD sec q₀ q₀ k₀ l₀ ∧
      pseudonaturalLHS (⇑ω) (psiScalar ω sec) χD sec q₀ q₀ k₀ l₀ ≠
        pseudonaturalRHS (psiScalar ω sec) χD sec q₀ q₀ k₀ l₀ := by
  intro ω sec q₀ k₀ l₀ χD
  have hcob : ∀ x y z w, coboundary₃ ω x y z w = 1 := coboundary₃_coboundary₂Cochain _ _ _
  have hk₀ : k₀ ∈ zmodNineToThree.ker :=
    MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective (by decide))
  have hl₀ : l₀ ∈ zmodNineToThree.ker :=
    MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective (by decide))
  have hsec2 : sec q₀ = Multiplicative.ofAdd 2 := rfl
  have hqr : q₀ * q₀ = Multiplicative.ofAdd 1 :=
    Multiplicative.toAdd.injective (by change (2 : ZMod 3) + 2 = 1; decide)
  have hsec1 : sec (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := rfl
  have hgam : sectionFactorSet sec q₀ q₀ = Multiplicative.ofAdd 3 := by
    rw [sectionFactorSet_def, hqr, hsec2, hsec1, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]; rfl
  have hraw34_1 : rawChiScalar ω sec q₀ q₀ 1 = 1 := by
    simp only [rawChiScalar, ω, hqr, hsec2, hsec1, hgam, ← ofAdd_zero, conj_ofAdd_zmod, ← ofAdd_neg,
      ← ofAdd_add, zmodNineDiagramOmega_apply, ← map_inv, ← map_mul]
    rw [← zmodFourUnitsHom_zero]; congr 2
  have hraw34_k : rawChiScalar ω sec q₀ q₀ k₀ = 1 := by
    simp only [rawChiScalar, ω, hqr, hsec2, hsec1, hgam, k₀, conj_ofAdd_zmod, ← ofAdd_neg,
      ← ofAdd_add, zmodNineDiagramOmega_apply, ← map_inv, ← map_mul]
    rw [← zmodFourUnitsHom_zero]; congr 2
  have hraw34_l : rawChiScalar ω sec q₀ q₀ l₀ = 1 := by
    simp only [rawChiScalar, ω, hqr, hsec2, hsec1, hgam, l₀, conj_ofAdd_zmod, ← ofAdd_neg,
      ← ofAdd_add, zmodNineDiagramOmega_apply, ← map_inv, ← map_mul]
    rw [← zmodFourUnitsHom_zero]; congr 2
  have hdiag_1 : rawChiDiagramScalar ω sec q₀ q₀ 1 = 1 := by
    simp only [rawChiDiagramScalar, ω, hqr, hsec2, hsec1, hgam, ← ofAdd_zero, ← ofAdd_neg,
      ← ofAdd_add, zmodNineDiagramOmega_apply, ← map_inv, ← map_mul]
    rw [← zmodFourUnitsHom_zero]; congr 2
  have hdiag_k : rawChiDiagramScalar ω sec q₀ q₀ k₀ = -1 := by
    simp only [rawChiDiagramScalar, ω, hqr, hsec2, hsec1, hgam, k₀, ← ofAdd_neg, ← ofAdd_add,
      zmodNineDiagramOmega_apply, ← map_inv, ← map_mul]; rw [← zmodFourUnitsHom_two]; congr 2
  have hdiag_l : rawChiDiagramScalar ω sec q₀ q₀ l₀ = 1 := by
    simp only [rawChiDiagramScalar, ω, hqr, hsec2, hsec1, hgam, l₀, ← ofAdd_neg, ← ofAdd_add,
      zmodNineDiagramOmega_apply, ← map_inv, ← map_mul]; rw [← zmodFourUnitsHom_zero]; congr 2
  have hnorm34 : normalizedRawChiScalar ω sec q₀ q₀ k₀ = 1 := by
    simp [normalizedRawChiScalar, hraw34_k, hraw34_1]
  have hnorm34_l : normalizedRawChiScalar ω sec q₀ q₀ l₀ = 1 := by
    simp [normalizedRawChiScalar, hraw34_l, hraw34_1]
  have hnormD_k : χD q₀ q₀ k₀ = -1 := by simp [χD, normalizedRawChiDiagramScalar, hdiag_k, hdiag_1]
  have hnormD_l : χD q₀ q₀ l₀ = 1 := by simp [χD, normalizedRawChiDiagramScalar, hdiag_l, hdiag_1]
  have hchi_c_k : chiScalar ω sec q₀ q₀ k₀ = 1 := by
    rw [chiScalar_def]
    simp only [ω, hqr, hsec2, hsec1, hgam, k₀, ← ofAdd_add, conj_ofAdd_zmod,
      zmodNineDiagramOmega_apply, ← map_inv, ← map_mul, ← ofAdd_neg]
    rw [← zmodFourUnitsHom_zero]; congr 2
  have hchi_c_l : chiScalar ω sec q₀ q₀ l₀ = 1 := by
    rw [chiScalar_def]
    simp only [ω, hqr, hsec2, hsec1, hgam, l₀, ← ofAdd_add, conj_ofAdd_zmod,
      zmodNineDiagramOmega_apply, ← map_inv, ← map_mul, ← ofAdd_neg]
    rw [← zmodFourUnitsHom_zero]; congr 2
  have hkl_one : k₀ * l₀ = 1 :=
    Multiplicative.toAdd.injective (by change (3 : ZMod 9) + 6 = 0; decide)
  have hrefute (ψ : Multiplicative (ZMod 3) → Multiplicative (ZMod 9) →
        Multiplicative (ZMod 9) → ℂˣ)
      (χ₀ : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 9) → ℂˣ)
      (hbase : pseudonaturalLHS (⇑ω) ψ χ₀ sec q₀ q₀ k₀ l₀ =
        pseudonaturalRHS ψ χ₀ sec q₀ q₀ k₀ l₀)
      (hk : χ₀ q₀ q₀ k₀ = 1) (hl : χ₀ q₀ q₀ l₀ = 1) (h1 : χ₀ q₀ q₀ 1 = 1) :
      pseudonaturalLHS (⇑ω) ψ χD sec q₀ q₀ k₀ l₀ ≠ pseudonaturalRHS ψ χD sec q₀ q₀ k₀ l₀ := by
    have hlhs : pseudonaturalLHS (⇑ω) ψ χD sec q₀ q₀ k₀ l₀ =
        -pseudonaturalLHS (⇑ω) ψ χ₀ sec q₀ q₀ k₀ l₀ := by
      simp [pseudonaturalLHS, hnormD_k, hnormD_l, hk, hl]
    have hrhs : pseudonaturalRHS ψ χD sec q₀ q₀ k₀ l₀ = pseudonaturalRHS ψ χ₀ sec q₀ q₀ k₀ l₀ := by
      simp [pseudonaturalRHS, χD, hkl_one, h1]
    intro heq; rw [hlhs, hrhs, hbase] at heq
    exact neg_one_ne_one_unitsC (mul_right_cancel
      (b := pseudonaturalRHS ψ χ₀ sec q₀ q₀ k₀ l₀) (by simp [heq]))
  exact ⟨hcob, hk₀, hl₀, hraw34_k, hdiag_k, hnorm34, hnormD_k,
    by rw [hnormD_k, hnorm34]; exact neg_one_ne_one_unitsC,
    hrefute _ _ (normalizedRawChiScalar_pseudonatural ω zmodNineToThree (fun _ _ _ _ ↦ 1)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hcob sec
      zmodNineToThree_sec q₀ q₀ ⟨k₀, hk₀⟩ ⟨l₀, hl₀⟩) hnorm34 hnorm34_l
      (normalizedRawChiScalar_one_k _ _ _ _),
    hrefute _ _ (chiScalar_pseudonatural (⇑ω) zmodNineToThree (fun _ _ _ _ ↦ 1)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hcob sec q₀ q₀
      ⟨k₀, hk₀⟩ ⟨l₀, hl₀⟩) hchi_c_k hchi_c_l (chiScalar_one_k ω sec q₀ q₀)⟩
end DiscrepancyTwo

section DiscrepancyThree
private def zmodNineAddBetaSign (a b : Multiplicative (ZMod 9)) : ZMod 4 :=
  if Multiplicative.toAdd a = 4 ∧ Multiplicative.toAdd b = 1 then 2 else 0
private lemma zmodNineAddBetaSign_fst (b : Multiplicative (ZMod 9)) :
    zmodNineAddBetaSign 1 b = 0 := by
  simp only [zmodNineAddBetaSign, toAdd_one]; rw [ite_eq_right_iff]; rintro ⟨h, _⟩; revert h; decide
private lemma zmodNineAddBetaSign_snd (a : Multiplicative (ZMod 9)) :
    zmodNineAddBetaSign a 1 = 0 := by
  simp only [zmodNineAddBetaSign, toAdd_one]; rw [ite_eq_right_iff]; rintro ⟨_, h⟩; revert h; decide

/-- Normalized 3-cocycle `d β` on `Multiplicative (ZMod 9)` valued in `ℂˣ` witnessing that
`naiveOmegaScalar` fails both the simplified and full categorical pentagonator equations. -/
noncomputable def zmodNinePentagonOmega : NormalizedCochain₃ (Multiplicative (ZMod 9)) ℂˣ :=
  coboundary₂Cochain
    (fun x y ↦ zmodFourUnitsHom (Multiplicative.ofAdd (zmodNineAddBetaSign x y)))
    (fun y ↦ by simp [zmodNineAddBetaSign_fst]) (fun x ↦ by simp [zmodNineAddBetaSign_snd])

private lemma zmodNinePentagonOmega_apply (a b c : Multiplicative (ZMod 9)) :
    zmodNinePentagonOmega a b c =
      zmodFourUnitsHom (Multiplicative.ofAdd (addCob₂ zmodNineAddBetaSign a b c)) :=
  coboundary₂Cochain_zmodFour zmodNineAddBetaSign zmodNineAddBetaSign_fst
    zmodNineAddBetaSign_snd a b c

/-- On `zmodNineToThree`, `zmodNinePentagonOmega` satisfies `d ω = 1`, yet at
`(ofAdd 2, ofAdd 1, ofAdd 1, ofAdd 1)` `naiveOmegaScalar` fails both the simplified pentagonator
equation and the full categorical pentagonator equation under `(psiScalar, chiScalar)` and under
`(normalizedRawPsiScalar, normalizedRawChiScalar)`. -/
theorem naiveOmega_fails_pentagonator_on_nonSplit_extension :
    let ω := zmodNinePentagonOmega; let sec := zmodThreeToNineSec
    let q : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
    let r : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let Ω := naiveOmegaScalar ω sec
    (∀ x y z w : Multiplicative (ZMod 9), coboundary₃ ω x y z w = 1) ∧
      Ω r r r * Ω q (r * r) r * Ω q r r ≠ (1 : ℂˣ) * Ω q r (r * r) * Ω (q * r) r r ∧
      pentagonatorLHS (⇑ω) (psiScalar ω sec) Ω sec q r r r ≠
        pentagonatorRHS (⇑ω) (chiScalar ω sec) Ω (fun _ _ _ _ ↦ 1) sec q r r r ∧
      pentagonatorLHS (⇑ω) (normalizedRawPsiScalar ω sec) Ω sec q r r r ≠
        pentagonatorRHS (⇑ω) (normalizedRawChiScalar ω sec) Ω (fun _ _ _ _ ↦ 1) sec q r r r := by
  intro ω sec q r Ω
  have hcob : ∀ x y z w, coboundary₃ ω x y z w = 1 := coboundary₃_coboundary₂Cochain _ _ _
  have hrr : r * r = q := Multiplicative.toAdd.injective (by change (1 : ZMod 3) + 1 = 2; decide)
  have hqr : q * r = 1 := Multiplicative.toAdd.injective (by change (2 : ZMod 3) + 1 = 0; decide)
  have h111 : Ω r r r = 1 := by
    dsimp only [Ω, naiveOmegaScalar, ω, sec, r]
    rw [zmodNinePentagonOmega_apply, ← zmodFourUnitsHom_zero]; congr 2
  have h211 : Ω q r r = 1 := by
    dsimp only [Ω, naiveOmegaScalar, ω, sec, q, r]
    rw [zmodNinePentagonOmega_apply, ← zmodFourUnitsHom_zero]; congr 2
  have h212 : Ω q r q = 1 := by
    dsimp only [Ω, naiveOmegaScalar, ω, sec, q, r]
    rw [zmodNinePentagonOmega_apply, ← zmodFourUnitsHom_zero]; congr 2
  have h221 : Ω q q r = -1 := by
    dsimp only [Ω, naiveOmegaScalar, ω, sec, q, r]
    rw [zmodNinePentagonOmega_apply, ← zmodFourUnitsHom_two]; congr 2
  have h011 : Ω 1 r r = 1 := by simp [Ω, naiveOmegaScalar, sec]
  have hsimp : Ω r r r * Ω q (r * r) r * Ω q r r ≠ (1 : ℂˣ) * Ω q r (r * r) * Ω (q * r) r r := by
    rw [hrr, hqr, h111, h221, h211, h212, h011]; simp
  have hf_rr : sectionFactorSet sec r r = 1 := by
    rw [sectionFactorSet_def, hrr]
    change Multiplicative.ofAdd (1 : ZMod 9) * Multiplicative.ofAdd 1 *
      (Multiplicative.ofAdd 2)⁻¹ = 1
    rw [← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]; rfl
  have hf_1r : sectionFactorSet sec 1 r = 1 := by
    rw [sectionFactorSet_def]; simp [sec]
  have hconj1 (g : Multiplicative (ZMod 9)) : conj g 1 = 1 := by rw [conj_def]; simp
  have hfull_for (ψ : Multiplicative (ZMod 3) → Multiplicative (ZMod 9) →
        Multiplicative (ZMod 9) → ℂˣ)
      (χ : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 9) → ℂˣ)
      (hψ : ∀ l ∈ zmodNineToThree.ker, ψ q 1 l = 1) (hχ : χ q r 1 = 1) :
      pentagonatorLHS (⇑ω) ψ Ω sec q r r r ≠
        pentagonatorRHS (⇑ω) χ Ω (fun _ _ _ _ ↦ 1) sec q r r r := by
    have hk1 := sectionFactorSet_mem_ker zmodNineToThree sec zmodNineToThree_sec r (r * r)
    have hk2 := sectionFactorSet_mem_ker zmodNineToThree sec zmodNineToThree_sec (r * r) r
    have hl : pentagonatorLHS (⇑ω) ψ Ω sec q r r r = -1 := by
      rw [pentagonatorLHS, hf_rr, hconj1, hconj1, hψ _ hk1, hψ _ hk2]; simp [hrr, h111, h221, h211]
    have hr : pentagonatorRHS (⇑ω) χ Ω (fun _ _ _ _ ↦ 1) sec q r r r = 1 := by
      simp [pentagonatorRHS, hf_rr, hconj1, hχ, hqr, hf_1r, hrr, h212, h011]
    rw [hl, hr]; exact neg_one_ne_one_unitsC
  exact ⟨hcob, hsimp,
    hfull_for _ _ (fun l _ ↦ psiScalar_one_left _ _ _ l) (chiScalar_one_k _ _ _ _),
    hfull_for _ _ (fun l hl ↦ normalizedRawPsiScalar_one_left ω zmodNineToThree
      (fun _ _ _ _ ↦ 1) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      hcob sec q ⟨l, hl⟩) (normalizedRawChiScalar_one_k _ _ _ _)⟩

/-- Canonical projection `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)` modulo `2`. -/
def zmodFourToTwo : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- Unital section `Multiplicative (ZMod 2) → Multiplicative (ZMod 4)` sending `0, 1 ↦ 0, 1`. -/
def zmodTwoToFourSec (q : Multiplicative (ZMod 2)) : Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd (((Multiplicative.toAdd q).val : ℕ) : ZMod 4)

@[simp] theorem zmodTwoToFourSec_one : zmodTwoToFourSec 1 = 1 := by simp [zmodTwoToFourSec]
@[simp] theorem zmodFourToTwo_sec (q : Multiplicative (ZMod 2)) :
    zmodFourToTwo (zmodTwoToFourSec q) = q :=
  Multiplicative.toAdd.injective <|
    (by decide : ∀ a : ZMod 2, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ↑a.val = a) _

/-- The projection `zmodFourToTwo` is surjective. -/
theorem zmodFourToTwo_surjective : Function.Surjective zmodFourToTwo :=
  fun q ↦ ⟨zmodTwoToFourSec q, zmodFourToTwo_sec q⟩

/-- `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)` admits no group-homomorphism section. -/
theorem zmodFourToTwo_not_split :
    ¬ ∃ s : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4),
      ∀ q : Multiplicative (ZMod 2), zmodFourToTwo (s q) = q := by
  rintro ⟨s, hs⟩
  have hg2 : zmodTwoGen * zmodTwoGen = 1 :=
    Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)
  have hs2 : s zmodTwoGen * s zmodTwoGen = 1 := by rw [← map_mul, hg2, map_one]
  have h0 : zmodFourToTwo (s zmodTwoGen) = 1 := Multiplicative.toAdd.injective <|
    (by decide : ∀ a : ZMod 4, a + a = 0 → ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0) _
      (by simpa [toAdd_mul] using congrArg Multiplicative.toAdd hs2)
  rw [hs zmodTwoGen] at h0; exact absurd (congrArg Multiplicative.toAdd h0) (by decide)

private def zmodFourAddBetaI (a b : Multiplicative (ZMod 4)) : ZMod 4 :=
  if Multiplicative.toAdd a = 1 ∧ Multiplicative.toAdd b = 2 then 1 else 0
private lemma zmodFourAddBetaI_fst (b : Multiplicative (ZMod 4)) : zmodFourAddBetaI 1 b = 0 := by
  simp only [zmodFourAddBetaI, toAdd_one]; rw [ite_eq_right_iff]; rintro ⟨h, _⟩; revert h; decide
private lemma zmodFourAddBetaI_snd (a : Multiplicative (ZMod 4)) : zmodFourAddBetaI a 1 = 0 := by
  simp only [zmodFourAddBetaI, toAdd_one]; rw [ite_eq_right_iff]; rintro ⟨_, h⟩; revert h; decide

/-- Normalized 3-cocycle `d β` on `Multiplicative (ZMod 4)` valued in `ℂˣ` witnessing failure of
the simplified pentagonator equation on `zmodFourToTwo` at `(1, 1, 1, 1)`. -/
noncomputable def zmodFourSimplifiedOmega : NormalizedCochain₃ (Multiplicative (ZMod 4)) ℂˣ :=
  coboundary₂Cochain
    (fun x y ↦ zmodFourUnitsHom (Multiplicative.ofAdd (zmodFourAddBetaI x y)))
    (fun y ↦ by simp [zmodFourAddBetaI_fst]) (fun x ↦ by simp [zmodFourAddBetaI_snd])

/-- On `zmodFourToTwo`, `zmodFourSimplifiedOmega` satisfies `d ω = 1`, yet evaluating
`naiveOmegaScalar` in the simplified pentagonator equation at `(zmodTwoGen, ..., zmodTwoGen)`
yields `-1` on the left-hand side and `1` on the right-hand side (`-1 ≠ 1`). -/
theorem naiveOmega_fails_simplified_pentagonator_zmodFour :
    let Ω := naiveOmegaScalar zmodFourSimplifiedOmega zmodTwoToFourSec; let g := zmodTwoGen
    (∀ x y z w : Multiplicative (ZMod 4), coboundary₃ zmodFourSimplifiedOmega x y z w = 1) ∧
      Ω g g g * Ω g (g * g) g * Ω g g g = -1 ∧ (1 : ℂˣ) * Ω g g (g * g) * Ω (g * g) g g = 1 ∧
      Ω g g g * Ω g (g * g) g * Ω g g g ≠ (1 : ℂˣ) * Ω g g (g * g) * Ω (g * g) g g := by
  intro Ω g
  have hcob : ∀ x y z w, coboundary₃ zmodFourSimplifiedOmega x y z w = 1 :=
    coboundary₃_coboundary₂Cochain _ _ _
  have hg2 : g * g = 1 := Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)
  have hl : Ω g g g * Ω g (g * g) g * Ω g g g = -1 := by
    have h111 : Ω g g g = zmodFourUnitsHom (Multiplicative.ofAdd 1) := by
      dsimp only [Ω, naiveOmegaScalar, zmodFourSimplifiedOmega, g, zmodTwoGen]
      rw [coboundary₂Cochain_zmodFour zmodFourAddBetaI zmodFourAddBetaI_fst zmodFourAddBetaI_snd]
      congr 2
    simp only [Ω, naiveOmegaScalar, hg2, zmodTwoToFourSec_one,
      NormalizedCochain₃.apply_one_snd, mul_one]
    change Ω g g g * Ω g g g = -1
    rw [h111, ← map_mul, ← ofAdd_add, ← zmodFourUnitsHom_two]; congr 2
  have hr : (1 : ℂˣ) * Ω g g (g * g) * Ω (g * g) g g = 1 := by simp [Ω, naiveOmegaScalar, hg2]
  exact ⟨hcob, hl, hr, by rw [hl, hr]; exact neg_one_ne_one_unitsC⟩

/-- Repaired full categorical pentagonator identity: `omegaScalar`, `psiScalar`, and `chiScalar`
satisfy `pentagonatorLHS = pentagonatorRHS` unconditionally for every extension `ρ : G →* Q`,
section `sec`, normalized `π`, and `ω` with `d ω = ρ^* π`. -/
theorem omegaScalar_eq_pentagonator {G Q M : Type*} [Group G] [Group Q] [CommGroup M]
    (ω : G → G → G → M) (ρ : G →* Q) (π : Q → Q → Q → Q → M)
    (hπ₁ : ∀ b c d : Q, π 1 b c d = 1) (hπ₂ : ∀ a c d : Q, π a 1 c d = 1)
    (hπ₃ : ∀ a b d : Q, π a b 1 d = 1) (hπ₄ : ∀ a b c : Q, π a b c 1 = 1)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π (ρ x) (ρ y) (ρ z) (ρ w))
    (sec : Q → G) (hsec : ∀ q : Q, ρ (sec q) = q) (q r s t : Q) :
    pentagonatorLHS ω (psiScalar ω sec) (omegaScalar ω sec) sec q r s t =
      pentagonatorRHS ω (chiScalar ω sec) (omegaScalar ω sec) π sec q r s t :=
  omegaScalar_pentagonator ω ρ π hπ₁ hπ₂ hπ₃ hπ₄ hω sec hsec q r s t
end DiscrepancyThree

end Papers.arxiv_2505_01826
