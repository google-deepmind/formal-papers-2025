module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "On key exchange
   protocol based on Two-side multiplication action", arXiv:2504.15880 (v2),
   https://arxiv.org/abs/2504.15880v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2504_15880.TwistedGroupRing

/-!
# Dihedral Twisted Group Ring, Star Involution, and Dihedral Key Exchange Cryptanalysis

This module formalizes the dihedral twisted group ring $K^\alpha D_{2m}$, its star operator
$h \mapsto h^*$, Proposition 2.18, and the dihedral key exchange protocol and linear cryptanalysis
from Section 2.2 (`\subsection{Finite ring}`, lines 370-454) of Alvaro Otero Sanchez, *On key
exchange protocol based on Two-side multiplication action* (`arXiv:2504.15880v2`):

1. **Dihedral presentation and normalized $2$-cocycle $\alpha$** (`dihedralRot`, `dihedralRefl`,
   `dihedralExponent`, `zmodPow`, `dihedralCocycle`, `instIsFactorSetDihedralCocycle`,
   `DihedralTwistedRing`): encoding $D_{2m} = \langle x, y \mid x^m = y^2 = 1, y x^i = x^{-i} y
   \rangle$ on Mathlib's `DihedralGroup m` and proving that $\alpha(x^i, x^j y^k) = 1$,
   $\alpha(x^i y, x^j y^k) = t^j$ is a normalized $2$-cocycle (`TauCeti.IsFactorSet`) whenever
   $t^m = 1$.
2. **Dihedral star map $h^*$, decomposition $R = R_1 \oplus R_2$, and symmetric subspaces $A_1,
   A_2$** (`dihedralStar`, `mkDihedralR1`, `mkDihedralR2`, `mkDihedralR1_zero`, `mkDihedralR1_add`,
   `mkDihedralR1_smul`, `mkDihedralR1_injective`, `mkDihedralR2_zero`, `mkDihedralR2_add`,
   `mkDihedralR2_smul`, `mkDihedralR2_injective`, `dihedralR1`, `dihedralR2`, `dihedralA1`,
   `dihedralA2`, `dihedralR1Submodule`, `mem_dihedralR1Submodule_iff`, `dihedralR2Submodule`,
   `mem_dihedralR2Submodule_iff`, `dihedralA1Submodule`, `mem_dihedralA1Submodule_iff`,
   `dihedralA1Submodule_le`, `dihedralA2Submodule`, `mem_dihedralA2Submodule_iff`,
   `dihedralA2Submodule_le`, `eq_mkDihedralR1_add_mkDihedralR2`,
   `eq_mkDihedralR1_add_mkDihedralR2_unique`, `disjoint_dihedralR1_dihedralR2`,
   `codisjoint_dihedralR1_dihedralR2`, `isCompl_dihedralR1_dihedralR2`, `dihedralR1Subalgebra`,
   `toSubmodule_dihedralR1Subalgebra`, `commRingDihedralR1Subalgebra`): Definition 2.17 and lines
   401-408.
3. **Proposition 2.18, dihedral key exchange protocol, and linear cryptanalysis**
   (`dihedralR1_mul_comm`, `isCommutativeSet_dihedralR1`, `dihedralA2_mul_star_comm`,
   `isRightAdjointOn_dihedralA2`, `dihedralA2_star_mul_comm`, `isLeftAdjointOn_dihedralA2`,
   `dihedralA1_mul_dihedralA2`, `dihedralKeyExchange_agreement`, `dihedral_attack_key_recovery`):
   proving all claims of Proposition 2.18, shared-key agreement $K_A = K_B$ for $(g_i, k_i) \in
   R_1 \times A_2$, and linear-algebraic key recovery over any central base ring $F$.

## Main declarations

- `Papers.arxiv_2504_15880.dihedralRot`, `Papers.arxiv_2504_15880.dihedralRefl`,
  `Papers.arxiv_2504_15880.dihedralCocycle`,
  `Papers.arxiv_2504_15880.instIsFactorSetDihedralCocycle`,
  `Papers.arxiv_2504_15880.DihedralTwistedRing`, `Papers.arxiv_2504_15880.dihedralStar`
- `Papers.arxiv_2504_15880.mkDihedralR1_zero`, `Papers.arxiv_2504_15880.mkDihedralR1_add`,
  `Papers.arxiv_2504_15880.mkDihedralR1_smul`, `Papers.arxiv_2504_15880.mkDihedralR1_injective`,
  `Papers.arxiv_2504_15880.mkDihedralR2_zero`, `Papers.arxiv_2504_15880.mkDihedralR2_add`,
  `Papers.arxiv_2504_15880.mkDihedralR2_smul`, `Papers.arxiv_2504_15880.mkDihedralR2_injective`,
  `Papers.arxiv_2504_15880.dihedralR1`, `Papers.arxiv_2504_15880.dihedralR2`,
  `Papers.arxiv_2504_15880.dihedralA1`, `Papers.arxiv_2504_15880.dihedralA2`,
  `Papers.arxiv_2504_15880.dihedralR1Submodule`, `Papers.arxiv_2504_15880.dihedralR2Submodule`,
  `Papers.arxiv_2504_15880.mem_dihedralR1Submodule_iff`,
  `Papers.arxiv_2504_15880.mem_dihedralR2Submodule_iff`,
  `Papers.arxiv_2504_15880.dihedralA1Submodule`, `Papers.arxiv_2504_15880.dihedralA2Submodule`,
  `Papers.arxiv_2504_15880.mem_dihedralA1Submodule_iff`,
  `Papers.arxiv_2504_15880.mem_dihedralA2Submodule_iff`,
  `Papers.arxiv_2504_15880.dihedralA1Submodule_le`,
  `Papers.arxiv_2504_15880.dihedralA2Submodule_le`,
  `Papers.arxiv_2504_15880.eq_mkDihedralR1_add_mkDihedralR2`,
  `Papers.arxiv_2504_15880.eq_mkDihedralR1_add_mkDihedralR2_unique`,
  `Papers.arxiv_2504_15880.disjoint_dihedralR1_dihedralR2`,
  `Papers.arxiv_2504_15880.codisjoint_dihedralR1_dihedralR2`,
  `Papers.arxiv_2504_15880.isCompl_dihedralR1_dihedralR2`,
  `Papers.arxiv_2504_15880.dihedralR1Subalgebra`,
  `Papers.arxiv_2504_15880.toSubmodule_dihedralR1Subalgebra`,
  `Papers.arxiv_2504_15880.commRingDihedralR1Subalgebra`
- `Papers.arxiv_2504_15880.dihedralR1_mul_comm`,
  `Papers.arxiv_2504_15880.dihedralA2_mul_star_comm`,
  `Papers.arxiv_2504_15880.dihedralA2_star_mul_comm`,
  `Papers.arxiv_2504_15880.dihedralA1_mul_dihedralA2`,
  `Papers.arxiv_2504_15880.dihedralKeyExchange_agreement`,
  `Papers.arxiv_2504_15880.dihedral_attack_key_recovery`

## Source correspondence

- `Arkiv.tex`, Section 2.2 (`\subsection{Finite ring}`):
  - Dihedral twisted group ring & Definition 2.17 (lines 370-408): `dihedralRot`, `dihedralRefl`,
    `zmodPow`, `dihedralCocycle`, `instIsFactorSetDihedralCocycle`, `dihedralStar`,
    `mkDihedralR1_zero`, `mkDihedralR1_add`, `mkDihedralR1_smul`, `mkDihedralR1_injective`,
    `mkDihedralR2_zero`, `mkDihedralR2_add`, `mkDihedralR2_smul`, `mkDihedralR2_injective`,
    `dihedralR1`, `dihedralR2`, `dihedralA1`, `dihedralA2`, `dihedralR1Submodule`,
    `mem_dihedralR1Submodule_iff`, `dihedralR2Submodule`, `mem_dihedralR2Submodule_iff`,
    `dihedralA1Submodule`, `mem_dihedralA1Submodule_iff`, `dihedralA1Submodule_le`,
    `dihedralA2Submodule`, `mem_dihedralA2Submodule_iff`, `dihedralA2Submodule_le`,
    `eq_mkDihedralR1_add_mkDihedralR2`, `eq_mkDihedralR1_add_mkDihedralR2_unique`,
    `disjoint_dihedralR1_dihedralR2`, `codisjoint_dihedralR1_dihedralR2`,
    `isCompl_dihedralR1_dihedralR2`, `dihedralR1Subalgebra`, `toSubmodule_dihedralR1Subalgebra`,
    `commRingDihedralR1Subalgebra`.
  - Proposition 2.18 (lines 410-417): `dihedralR1_mul_comm`, `dihedralA2_mul_star_comm`,
    `dihedralA2_star_mul_comm`, `dihedralA1_mul_dihedralA2`.
  - Dihedral key exchange & cryptanalysis (lines 419-454): `dihedralKeyExchange_agreement`,
    `dihedral_attack_key_recovery`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15880

section DihedralTwistedGroupRing

variable {m : ℕ} {K : Type*}

/-- Rotation element $x^i \in D_{2m}$ (`DihedralGroup.r i`) for $i \in \mathbb{Z}/m\mathbb{Z}$. -/
def dihedralRot (i : ZMod m) : DihedralGroup m :=
  DihedralGroup.r i

/-- Definitional equality for `dihedralRot`. -/
theorem dihedralRot_def (i : ZMod m) : dihedralRot i = DihedralGroup.r i := rfl

/-- Reflection element $x^i y = \mathrm{r}(i) \cdot \mathrm{sr}(0) = \mathrm{sr}(-i) \in D_{2m}$
for $i \in \mathbb{Z}/m\mathbb{Z}$. -/
def dihedralRefl (i : ZMod m) : DihedralGroup m :=
  DihedralGroup.sr (-i)

/-- Definitional equality for `dihedralRefl`. -/
theorem dihedralRefl_def (i : ZMod m) : dihedralRefl i = DihedralGroup.sr (-i) := rfl

/-- Product of two rotations: $x^i \cdot x^j = x^{i + j}$. -/
@[simp, grind =]
theorem dihedralRot_mul_dihedralRot (i j : ZMod m) :
    dihedralRot i * dihedralRot j = dihedralRot (i + j) := rfl

/-- Product of a rotation and a reflection: $x^i \cdot (x^j y) = x^{i + j} y$. -/
@[simp, grind =]
theorem dihedralRot_mul_dihedralRefl (i j : ZMod m) :
    dihedralRot i * dihedralRefl j = dihedralRefl (i + j) := by
  simp only [dihedralRot_def, dihedralRefl_def, DihedralGroup.r_mul_sr]
  congr 1
  abel

/-- Product of a reflection and a rotation: $(x^i y) \cdot x^j = x^{i - j} y$. -/
@[simp, grind =]
theorem dihedralRefl_mul_dihedralRot (i j : ZMod m) :
    dihedralRefl i * dihedralRot j = dihedralRefl (i - j) := by
  simp only [dihedralRot_def, dihedralRefl_def, DihedralGroup.sr_mul_r]
  congr 1
  abel

/-- Product of two reflections: $(x^i y) \cdot (x^j y) = x^{i - j}$. -/
@[simp, grind =]
theorem dihedralRefl_mul_dihedralRefl (i j : ZMod m) :
    dihedralRefl i * dihedralRefl j = dihedralRot (i - j) := by
  simp only [dihedralRot_def, dihedralRefl_def, DihedralGroup.sr_mul_sr]
  congr 1
  abel

/-- Rotation exponent $i \in \mathbb{Z}/m\mathbb{Z}$ of an element $x^i y^k \in D_{2m}$. -/
def dihedralExponent : DihedralGroup m → ZMod m
  | .r i => i
  | .sr i => -i

/-- Exponent of `dihedralRot i` is `i`. -/
@[simp, grind =]
theorem dihedralExponent_dihedralRot (i : ZMod m) :
    dihedralExponent (dihedralRot i) = i := rfl

/-- Exponent of `dihedralRefl i` is `i`. -/
@[simp, grind =]
theorem dihedralExponent_dihedralRefl (i : ZMod m) :
    dihedralExponent (dihedralRefl i) = i := neg_neg i

/-- Well-defined power $t^j \in K^\times$ for $j \in \mathbb{Z}/m\mathbb{Z}$ and an $m$-th root of
unity $t \in K^\times$. -/
def zmodPow [Monoid K] (t : K) (j : ZMod m) : K :=
  t ^ j.val

/-- Definitional equality for `zmodPow`. -/
theorem zmodPow_def [Monoid K] (t : K) (j : ZMod m) : zmodPow t j = t ^ j.val := rfl

private lemma pow_mod_eq_pow [Monoid K] {t : K} (ht : t ^ m = 1) (n : ℕ) :
    t ^ (n % m) = t ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, ht, one_pow, one_mul]

/-- $t^0 = 1$ for `zmodPow`. -/
@[simp, grind =]
theorem zmodPow_zero [Monoid K] (t : K) : zmodPow t (0 : ZMod m) = 1 := by
  simp [zmodPow_def]

/-- When $t^m = 1$ and $m \neq 0$, `zmodPow t` converts addition in `ZMod m` to multiplication:
$t^{i + j} = t^i \cdot t^j$. -/
theorem zmodPow_add [Monoid K] [NeZero m] {t : K} (ht : t ^ m = 1) (i j : ZMod m) :
    zmodPow t (i + j) = zmodPow t i * zmodPow t j := by
  rw [zmodPow_def, zmodPow_def, zmodPow_def, ZMod.val_add, pow_mod_eq_pow ht, pow_add]

/-- When $t^m = 1$ and $m \neq 0$ in a group, $t^{-i} = (t^i)^{-1}$. -/
theorem zmodPow_neg [Group K] [NeZero m] {t : K} (ht : t ^ m = 1) (i : ZMod m) :
    zmodPow t (-i) = (zmodPow t i)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← zmodPow_add ht (-i) i, neg_add_cancel, zmodPow_zero]

/-- When $t^m = 1$ and $m \neq 0$ in a group, $t^{i - j} = t^i \cdot (t^j)^{-1}$. -/
theorem zmodPow_sub [Group K] [NeZero m] {t : K} (ht : t ^ m = 1) (i j : ZMod m) :
    zmodPow t (i - j) = zmodPow t i * (zmodPow t j)⁻¹ := by
  rw [sub_eq_add_neg, zmodPow_add ht, zmodPow_neg ht]

/-- **The dihedral $2$-cocycle $\alpha : D_{2m} \times D_{2m} \to K^\times$ (lines 375-381)**:
$\alpha(x^i, x^j y^k) = 1$ and $\alpha(x^i y, x^j y^k) = t^j$. -/
def dihedralCocycle [CommSemiring K] (t : Kˣ) : DihedralGroup m → DihedralGroup m → Kˣ
  | .r _, _ => 1
  | .sr _, h => zmodPow t (dihedralExponent h)

/-- Value of `dihedralCocycle` when the first argument is a rotation $x^i$:
$\alpha(x^i, g) = 1$. -/
@[simp, grind =]
theorem dihedralCocycle_dihedralRot_left [CommSemiring K] (t : Kˣ) (i : ZMod m)
    (g : DihedralGroup m) :
    dihedralCocycle t (dihedralRot i) g = 1 := rfl

/-- Value of `dihedralCocycle` on $(x^i y, x^j)$: $\alpha(x^i y, x^j) = t^j$. -/
@[simp, grind =]
theorem dihedralCocycle_dihedralRefl_dihedralRot [CommSemiring K] (t : Kˣ) (i j : ZMod m) :
    dihedralCocycle t (dihedralRefl i) (dihedralRot j) = zmodPow t j := rfl

/-- Value of `dihedralCocycle` on $(x^i y, x^j y)$: $\alpha(x^i y, x^j y) = t^j$. -/
@[simp, grind =]
theorem dihedralCocycle_dihedralRefl_dihedralRefl [CommSemiring K] (t : Kˣ) (i j : ZMod m) :
    dihedralCocycle t (dihedralRefl i) (dihedralRefl j) = zmodPow t j := by
  change zmodPow t (dihedralExponent (dihedralRefl j)) = zmodPow t j
  rw [dihedralExponent_dihedralRefl]

/-- When $t^m = 1$ and $m \neq 0$, `dihedralCocycle t` is a normalized $2$-cocycle
(`TauCeti.IsFactorSet`). -/
instance instIsFactorSetDihedralCocycle [CommSemiring K] [NeZero m] (t : Kˣ)
    [Fact (t ^ m = 1)] : TauCeti.IsFactorSet (dihedralCocycle (m := m) t) where
  one_left _ := rfl
  cocycle g h l := by
    have ht : t ^ m = 1 := Fact.out
    rcases g with i | i
    · rcases h with j | j <;> simp [dihedralCocycle]
    · rcases h with j | j <;> rcases l with k | k
      · simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_r, dihedralCocycle,
          dihedralExponent, one_mul, ← zmodPow_add ht]
        congr 1
        abel
      · simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, dihedralCocycle,
          dihedralExponent, one_mul, ← zmodPow_add ht]
        congr 1
        abel
      · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_r, dihedralCocycle,
          dihedralExponent, one_mul, ← zmodPow_add ht]
        congr 1
        abel
      · simp only [DihedralGroup.sr_mul_sr, dihedralCocycle, dihedralExponent, one_mul,
          ← zmodPow_add ht]
        congr 1
        abel

/-- Shorthand for the dihedral twisted group ring $R = K^\alpha D_{2m}$. -/
abbrev DihedralTwistedRing (m : ℕ) [NeZero m] [CommRing K] (t : Kˣ)
    [Fact (t ^ m = 1)] : Type _ :=
  TauCeti.twistedMonoidAlgebra K (DihedralGroup m) (dihedralCocycle (m := m) t)

variable [CommRing K] [NeZero m] (t : Kˣ) [Fact (t ^ m = 1)]

/-- **The dihedral star map $h \mapsto h^*$ (Definition 2.17, lines 384-399)**: the $K$-linear
endomorphism of $K^\alpha D_{2m}$ sending each basis element $x^i y^k$ to $t^{-i} x^i y^k$. -/
noncomputable def dihedralStar :
    DihedralTwistedRing m t →ₗ[K] DihedralTwistedRing m t :=
  (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) (dihedralCocycle t)).constr K
    fun g ↦ ((zmodPow t (-dihedralExponent g) : Kˣ) : K) •
      TauCeti.TwistedMonoidAlgebra.of g

/-- Action of `dihedralStar` on any basis element $\overline{g} \in K^\alpha D_{2m}$. -/
@[simp, grind =]
theorem dihedralStar_of (g : DihedralGroup m) :
    dihedralStar t (TauCeti.TwistedMonoidAlgebra.of g) =
      ((zmodPow t (-dihedralExponent g) : Kˣ) : K) • TauCeti.TwistedMonoidAlgebra.of g :=
  TauCeti.TwistedMonoidAlgebra.constr_of _ g

/-- Action of `dihedralStar` on a rotation basis element $\overline{x^i}$:
$(\overline{x^i})^* = t^{-i} \overline{x^i}$. -/
@[grind =]
theorem dihedralStar_of_dihedralRot (i : ZMod m) :
    dihedralStar t (TauCeti.TwistedMonoidAlgebra.of (dihedralRot i)) =
      ((zmodPow t (-i) : Kˣ) : K) • TauCeti.TwistedMonoidAlgebra.of (dihedralRot i) := by
  simp [dihedralStar_of]

/-- Action of `dihedralStar` on a reflection basis element $\overline{x^i y}$:
$(\overline{x^i y})^* = t^{-i} \overline{x^i y}$. -/
@[grind =]
theorem dihedralStar_of_dihedralRefl (i : ZMod m) :
    dihedralStar t (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i)) =
      ((zmodPow t (-i) : Kˣ) : K) • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i) := by
  simp [dihedralStar_of]

/-- Construct an element $\sum_{i=0}^{m-1} r_i \overline{x^i} \in R_1 = K C_m$ from its coefficient
vector $r : \mathrm{ZMod}\ m \to K$. -/
noncomputable def mkDihedralR1 (r : ZMod m → K) : DihedralTwistedRing m t :=
  ∑ i : ZMod m, r i • TauCeti.TwistedMonoidAlgebra.of (dihedralRot i)

/-- Definitional equality for `mkDihedralR1`. -/
theorem mkDihedralR1_def (r : ZMod m → K) :
    mkDihedralR1 t r = ∑ i : ZMod m, r i • TauCeti.TwistedMonoidAlgebra.of (dihedralRot i) := rfl

/-- Construct an element $\sum_{i=0}^{m-1} r_i \overline{x^i y} \in R_2 = K^\alpha C_m y$ from its
coefficient vector $r : \mathrm{ZMod}\ m \to K$. -/
noncomputable def mkDihedralR2 (r : ZMod m → K) : DihedralTwistedRing m t :=
  ∑ i : ZMod m, r i • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i)

/-- Definitional equality for `mkDihedralR2`. -/
theorem mkDihedralR2_def (r : ZMod m → K) :
    mkDihedralR2 t r = ∑ i : ZMod m, r i • TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i) := rfl

/-- Action of `dihedralStar` on $\sum_i r_i \overline{x^i} \in R_1$:
$(\sum_i r_i \overline{x^i})^* = \sum_i r_i t^{-i} \overline{x^i}$. -/
@[simp, grind =]
theorem dihedralStar_mkDihedralR1 (r : ZMod m → K) :
    dihedralStar t (mkDihedralR1 t r) =
      mkDihedralR1 t (fun i ↦ r i * (zmodPow t (-i) : Kˣ)) := by
  simp only [mkDihedralR1_def, map_sum, map_smul, dihedralStar_of_dihedralRot, smul_smul]

/-- Action of `dihedralStar` on $\sum_i r_i \overline{x^i y} \in R_2$:
$(\sum_i r_i \overline{x^i y})^* = \sum_i r_i t^{-i} \overline{x^i y}$. -/
@[simp, grind =]
theorem dihedralStar_mkDihedralR2 (r : ZMod m → K) :
    dihedralStar t (mkDihedralR2 t r) =
      mkDihedralR2 t (fun i ↦ r i * (zmodPow t (-i) : Kˣ)) := by
  simp only [mkDihedralR2_def, map_sum, map_smul, dihedralStar_of_dihedralRefl, smul_smul]

/-- The rotation subspace $R_1 = K C_m = \{\sum_{i=0}^{m-1} r_i \overline{x^i} : r_i \in K\}
\subseteq K^\alpha D_{2m}$ (line 404). -/
def dihedralR1 : Set (DihedralTwistedRing m t) :=
  {h | ∃ r : ZMod m → K, h = mkDihedralR1 t r}

/-- Definitional equality for `dihedralR1`. -/
theorem dihedralR1_def :
    dihedralR1 (m := m) t = {h | ∃ r : ZMod m → K, h = mkDihedralR1 t r} := rfl

/-- The reflection subspace $R_2 = K^\alpha C_m y = \{\sum_{i=0}^{m-1} r_i \overline{x^i y} :
r_i \in K\} \subseteq K^\alpha D_{2m}$ (line 404). -/
def dihedralR2 : Set (DihedralTwistedRing m t) :=
  {h | ∃ r : ZMod m → K, h = mkDihedralR2 t r}

/-- Definitional equality for `dihedralR2`. -/
theorem dihedralR2_def :
    dihedralR2 (m := m) t = {h | ∃ r : ZMod m → K, h = mkDihedralR2 t r} := rfl

/-- The symmetric rotation subspace
$A_1 = \{\sum_{i=0}^{m-1} r_i \overline{x^i} \in R_1 : \forall i,\, r_i = r_{-i}\}$ (line 407). -/
def dihedralA1 : Set (DihedralTwistedRing m t) :=
  {h | ∃ r : ZMod m → K, (∀ i : ZMod m, r (-i) = r i) ∧ h = mkDihedralR1 t r}

/-- Definitional equality for `dihedralA1`. -/
theorem dihedralA1_def :
    dihedralA1 (m := m) t =
      {h | ∃ r : ZMod m → K, (∀ i : ZMod m, r (-i) = r i) ∧ h = mkDihedralR1 t r} := rfl

/-- The symmetric reflection subspace
$A_2 = \{\sum_{i=0}^{m-1} r_i \overline{x^i y} \in R_2 : \forall i,\, r_i = r_{-i}\}$
(line 407). -/
def dihedralA2 : Set (DihedralTwistedRing m t) :=
  {h | ∃ r : ZMod m → K, (∀ i : ZMod m, r (-i) = r i) ∧ h = mkDihedralR2 t r}

/-- Definitional equality for `dihedralA2`. -/
theorem dihedralA2_def :
    dihedralA2 (m := m) t =
      {h | ∃ r : ZMod m → K, (∀ i : ZMod m, r (-i) = r i) ∧ h = mkDihedralR2 t r} := rfl

/-- Every element of $A_1$ belongs to $R_1$. -/
theorem dihedralA1_subset_dihedralR1 : dihedralA1 (m := m) t ⊆ dihedralR1 t :=
  fun _ ⟨r, _, hr⟩ ↦ ⟨r, hr⟩

/-- Every element of $A_2$ belongs to $R_2$. -/
theorem dihedralA2_subset_dihedralR2 : dihedralA2 (m := m) t ⊆ dihedralR2 t :=
  fun _ ⟨r, _, hr⟩ ↦ ⟨r, hr⟩

/-- **Decomposition $R = R_1 \oplus R_2$ (line 403)**: every element $h \in K^\alpha D_{2m}$
decomposes as $h_1 + h_2$ with $h_1 \in R_1$ and $h_2 \in R_2$. -/
theorem eq_mkDihedralR1_add_mkDihedralR2 (h : DihedralTwistedRing m t) :
    let B := TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) (dihedralCocycle (m := m) t)
    h = mkDihedralR1 t (fun i ↦ B.repr h (dihedralRot i)) +
        mkDihedralR2 t (fun i ↦ B.repr h (dihedralRefl i)) := by
  intro B
  conv_lhs =>
    rw [← B.sum_repr h, ← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]
  congr 1
  · simp [B, mkDihedralR1_def, dihedralRot_def]
  · rw [mkDihedralR2_def, ← Equiv.sum_comp (Equiv.neg (ZMod m))]
    simp [B, dihedralRefl_def]

private lemma basis_repr_mkDihedralR1 (r : ZMod m → K) (i : ZMod m) :
    (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m)
      (dihedralCocycle (m := m) t)).repr (mkDihedralR1 t r) (dihedralRot i) = r i ∧
    (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m)
      (dihedralCocycle (m := m) t)).repr (mkDihedralR1 t r) (dihedralRefl i) = 0 := by
  simp [mkDihedralR1_def, ← TauCeti.TwistedMonoidAlgebra.basis_apply,
    Finsupp.single_apply, dihedralRot_def, dihedralRefl_def]

/-- Linearity of `mkDihedralR1` at zero. -/
@[simp, grind =] theorem mkDihedralR1_zero :
    mkDihedralR1 (m := m) t 0 = 0 := by simp [mkDihedralR1_def]

/-- Additivity of `mkDihedralR1`. -/
@[simp, grind =] theorem mkDihedralR1_add (r s : ZMod m → K) :
    mkDihedralR1 t (r + s) = mkDihedralR1 t r + mkDihedralR1 t s := by
  simp [mkDihedralR1_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `mkDihedralR1`. -/
@[simp, grind =] theorem mkDihedralR1_smul (c : K) (r : ZMod m → K) :
    mkDihedralR1 t (c • r) = c • mkDihedralR1 t r := by
  simp [mkDihedralR1_def, Finset.smul_sum, smul_smul]

/-- Injectivity of `mkDihedralR1` via linear independence of the twisted group algebra basis. -/
theorem mkDihedralR1_injective : Function.Injective (mkDihedralR1 (m := m) t) := fun r s h ↦
  funext fun i ↦ by rw [← (basis_repr_mkDihedralR1 t r i).1, h, (basis_repr_mkDihedralR1 t s i).1]

private lemma basis_repr_mkDihedralR2 (r : ZMod m → K) (i : ZMod m) :
    (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m)
      (dihedralCocycle (m := m) t)).repr (mkDihedralR2 t r) (dihedralRot i) = 0 ∧
    (TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m)
      (dihedralCocycle (m := m) t)).repr (mkDihedralR2 t r) (dihedralRefl i) = r i := by
  simp [mkDihedralR2_def, ← TauCeti.TwistedMonoidAlgebra.basis_apply,
    Finsupp.single_apply, dihedralRot_def, dihedralRefl_def]

/-- Linearity of `mkDihedralR2` at zero. -/
@[simp, grind =] theorem mkDihedralR2_zero :
    mkDihedralR2 (m := m) t 0 = 0 := by simp [mkDihedralR2_def]

/-- Additivity of `mkDihedralR2`. -/
@[simp, grind =] theorem mkDihedralR2_add (r s : ZMod m → K) :
    mkDihedralR2 t (r + s) = mkDihedralR2 t r + mkDihedralR2 t s := by
  simp [mkDihedralR2_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `mkDihedralR2`. -/
@[simp, grind =] theorem mkDihedralR2_smul (c : K) (r : ZMod m → K) :
    mkDihedralR2 t (c • r) = c • mkDihedralR2 t r := by
  simp [mkDihedralR2_def, Finset.smul_sum, smul_smul]

/-- Injectivity of `mkDihedralR2` via linear independence of the twisted group algebra basis. -/
theorem mkDihedralR2_injective : Function.Injective (mkDihedralR2 (m := m) t) := fun r s h ↦
  funext fun i ↦ by rw [← (basis_repr_mkDihedralR2 t r i).2, h, (basis_repr_mkDihedralR2 t s i).2]

/-- The rotation subspace $R_1 = K C_m$ as a $K$-submodule of $K^\alpha D_{2m}$. -/
noncomputable def dihedralR1Submodule : Submodule K (DihedralTwistedRing m t) where
  carrier := dihedralR1 t
  zero_mem' := ⟨0, (mkDihedralR1_zero t).symm⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, (mkDihedralR1_add t r s).symm⟩
  smul_mem' := by
    rintro c _ ⟨r, rfl⟩
    exact ⟨c • r, (mkDihedralR1_smul t c r).symm⟩

/-- Membership in `dihedralR1Submodule t` is membership in `dihedralR1 t`. -/
@[simp, grind =] theorem mem_dihedralR1Submodule_iff {h : DihedralTwistedRing m t} :
    h ∈ dihedralR1Submodule t ↔ h ∈ dihedralR1 t := Iff.rfl

/-- The reflection subspace $R_2 = K^\alpha C_m y$ as a $K$-submodule of $K^\alpha D_{2m}$. -/
noncomputable def dihedralR2Submodule : Submodule K (DihedralTwistedRing m t) where
  carrier := dihedralR2 t
  zero_mem' := ⟨0, (mkDihedralR2_zero t).symm⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, (mkDihedralR2_add t r s).symm⟩
  smul_mem' := by
    rintro c _ ⟨r, rfl⟩
    exact ⟨c • r, (mkDihedralR2_smul t c r).symm⟩

/-- Membership in `dihedralR2Submodule t` is membership in `dihedralR2 t`. -/
@[simp, grind =] theorem mem_dihedralR2Submodule_iff {h : DihedralTwistedRing m t} :
    h ∈ dihedralR2Submodule t ↔ h ∈ dihedralR2 t := Iff.rfl

/-- The symmetric rotation subspace $A_1 \le R_1$ as a $K$-submodule of $K^\alpha D_{2m}$. -/
noncomputable def dihedralA1Submodule : Submodule K (DihedralTwistedRing m t) where
  carrier := dihedralA1 t
  zero_mem' := ⟨0, fun _ ↦ rfl, (mkDihedralR1_zero t).symm⟩
  add_mem' := by
    rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s, fun i ↦ by simp [hr i, hs i], (mkDihedralR1_add t r s).symm⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩
    exact ⟨c • r, fun i ↦ by simp [hr i], (mkDihedralR1_smul t c r).symm⟩

/-- Membership in `dihedralA1Submodule t` is membership in `dihedralA1 t`. -/
@[simp, grind =] theorem mem_dihedralA1Submodule_iff {h : DihedralTwistedRing m t} :
    h ∈ dihedralA1Submodule t ↔ h ∈ dihedralA1 t := Iff.rfl

/-- Submodule inclusion $A_1 \le R_1$. -/
theorem dihedralA1Submodule_le : dihedralA1Submodule (m := m) t ≤ dihedralR1Submodule t :=
  dihedralA1_subset_dihedralR1 t

/-- The symmetric reflection subspace $A_2 \le R_2$ as a $K$-submodule of $K^\alpha D_{2m}$. -/
noncomputable def dihedralA2Submodule : Submodule K (DihedralTwistedRing m t) where
  carrier := dihedralA2 t
  zero_mem' := ⟨0, fun _ ↦ rfl, (mkDihedralR2_zero t).symm⟩
  add_mem' := by
    rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s, fun i ↦ by simp [hr i, hs i], (mkDihedralR2_add t r s).symm⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩
    exact ⟨c • r, fun i ↦ by simp [hr i], (mkDihedralR2_smul t c r).symm⟩

/-- Membership in `dihedralA2Submodule t` is membership in `dihedralA2 t`. -/
@[simp, grind =] theorem mem_dihedralA2Submodule_iff {h : DihedralTwistedRing m t} :
    h ∈ dihedralA2Submodule t ↔ h ∈ dihedralA2 t := Iff.rfl

/-- Submodule inclusion $A_2 \le R_2$. -/
theorem dihedralA2Submodule_le : dihedralA2Submodule (m := m) t ≤ dihedralR2Submodule t :=
  dihedralA2_subset_dihedralR2 t

/-- Uniqueness of the direct-sum decomposition $R = R_1 \oplus R_2$. -/
theorem eq_mkDihedralR1_add_mkDihedralR2_unique {r₁ r₂ s₁ s₂ : ZMod m → K}
    (h : mkDihedralR1 t r₁ + mkDihedralR2 t r₂ = mkDihedralR1 t s₁ + mkDihedralR2 t s₂) :
    r₁ = s₁ ∧ r₂ = s₂ := by
  let B := TauCeti.TwistedMonoidAlgebra.basis K (DihedralGroup m) (dihedralCocycle (m := m) t)
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [B, map_add, (basis_repr_mkDihedralR1 t r₁ i).1, (basis_repr_mkDihedralR2 t r₂ i).1,
      (basis_repr_mkDihedralR1 t s₁ i).1, (basis_repr_mkDihedralR2 t s₂ i).1] using
      congrArg (fun x ↦ B.repr x (dihedralRot i)) h
  · simpa [B, map_add, (basis_repr_mkDihedralR1 t r₁ i).2, (basis_repr_mkDihedralR2 t r₂ i).2,
      (basis_repr_mkDihedralR1 t s₁ i).2, (basis_repr_mkDihedralR2 t s₂ i).2] using
      congrArg (fun x ↦ B.repr x (dihedralRefl i)) h

/-- Disjointness $R_1 \cap R_2 = \{0\}$ in $K^\alpha D_{2m}$. -/
theorem disjoint_dihedralR1_dihedralR2 :
    Disjoint (dihedralR1Submodule (m := m) t) (dihedralR2Submodule t) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨r₁, rfl⟩ ⟨r₂, hr₂⟩
  have heq : mkDihedralR1 t r₁ + mkDihedralR2 t 0 = mkDihedralR1 t 0 + mkDihedralR2 t r₂ := by
    simp [hr₂]
  simp [(eq_mkDihedralR1_add_mkDihedralR2_unique t heq).1]

/-- Codisjointness $R_1 + R_2 = R$ in $K^\alpha D_{2m}$. -/
theorem codisjoint_dihedralR1_dihedralR2 :
    Codisjoint (dihedralR1Submodule (m := m) t) (dihedralR2Submodule t) := by
  rw [codisjoint_iff, eq_top_iff]
  intro h _
  exact Submodule.mem_sup.mpr ⟨mkDihedralR1 t _, ⟨_, rfl⟩, mkDihedralR2 t _, ⟨_, rfl⟩,
    (eq_mkDihedralR1_add_mkDihedralR2 t h).symm⟩

/-- Internal direct-sum decomposition $R = R_1 \oplus R_2$ (`IsCompl`). -/
theorem isCompl_dihedralR1_dihedralR2 :
    IsCompl (dihedralR1Submodule (m := m) t) (dihedralR2Submodule t) :=
  ⟨disjoint_dihedralR1_dihedralR2 t, codisjoint_dihedralR1_dihedralR2 t⟩

private lemma of_dihedralRot_mem_dihedralR1 (i : ZMod m) :
    (TauCeti.TwistedMonoidAlgebra.of (dihedralRot i) : DihedralTwistedRing m t) ∈
      dihedralR1Submodule t :=
  ⟨fun k ↦ if k = i then 1 else 0, by simp [mkDihedralR1_def]⟩

/-- The rotation subspace $R_1 = K C_m$ as a $K$-subalgebra of $K^\alpha D_{2m}$. -/
noncomputable def dihedralR1Subalgebra : Subalgebra K (DihedralTwistedRing m t) :=
  (dihedralR1Submodule (m := m) t).toSubalgebra
    ⟨fun i ↦ if i = 0 then 1 else 0, by
      simp [mkDihedralR1_def, show dihedralRot (0 : ZMod m) = 1 from rfl]⟩
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      simp only [mkDihedralR1_def, Finset.sum_mul, Finset.mul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
        dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRot,
        smul_smul]
      exact Submodule.smul_mem _ _ (of_dihedralRot_mem_dihedralR1 t (j + i)))

/-- The underlying $K$-submodule of `dihedralR1Subalgebra t` is `dihedralR1Submodule t`. -/
@[simp, grind =] theorem toSubmodule_dihedralR1Subalgebra :
    (dihedralR1Subalgebra (m := m) t).toSubmodule = dihedralR1Submodule t :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- **Proposition 2.18(1)**: if $h_1, h_2 \in R_1 = K C_m$, then $h_1 h_2 = h_2 h_1$. -/
theorem dihedralR1_mul_comm {h₁ h₂ : DihedralTwistedRing m t}
    (hh₁ : h₁ ∈ dihedralR1 t) (hh₂ : h₂ ∈ dihedralR1 t) :
    h₁ * h₂ = h₂ * h₁ := by
  rcases hh₁ with ⟨a, rfl⟩
  rcases hh₂ with ⟨b, rfl⟩
  simp only [mkDihedralR1_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
    dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRot,
    smul_smul, add_comm i j]
  congr 1
  ring

/-- The commutative ring structure on the rotation subalgebra $R_1 = K C_m$. -/
@[instance_reducible] noncomputable def commRingDihedralR1Subalgebra :
    CommRing (dihedralR1Subalgebra (m := m) t) :=
  { (inferInstance : Ring (dihedralR1Subalgebra (m := m) t)) with
    mul_comm := fun x y ↦ Subtype.ext (dihedralR1_mul_comm t x.2 y.2) }

/-- The rotation subspace $R_1 = K C_m$ is a commutative subset of $K^\alpha D_{2m}$. -/
theorem isCommutativeSet_dihedralR1 : IsCommutativeSet (dihedralR1 (m := m) t) :=
  fun _ hh₁ _ hh₂ ↦ dihedralR1_mul_comm t hh₁ hh₂

/-- **Proposition 2.18(2a)**: if $h_1, h_2 \in A_2$, then $h_1 h_2^* = h_2 h_1^*$. -/
theorem dihedralA2_mul_star_comm {h₁ h₂ : DihedralTwistedRing m t}
    (hh₁ : h₁ ∈ dihedralA2 t) (hh₂ : h₂ ∈ dihedralA2 t) :
    h₁ * dihedralStar t h₂ = h₂ * dihedralStar t h₁ := by
  have ht : t ^ m = 1 := Fact.out
  rcases hh₁ with ⟨a, ha, rfl⟩
  rcases hh₂ with ⟨b, hb, rfl⟩
  rw [dihedralStar_mkDihedralR2, dihedralStar_mkDihedralR2]
  have hterm : ∀ (x y : ZMod m → K) (i j : ZMod m),
      (x i • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i) : DihedralTwistedRing m t)) *
        ((y j * (zmodPow t (-j) : Kˣ)) •
          (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j) : DihedralTwistedRing m t)) =
      (x i * y j) •
        (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (i - j)) : DihedralTwistedRing m t) := by
    intro x y i j
    have hcancel : (zmodPow t (-j) : Kˣ) * zmodPow t j = 1 := by
      rw [← zmodPow_add ht (-j) j, neg_add_cancel, zmodPow_zero]
    simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRefl_dihedralRefl, dihedralRefl_mul_dihedralRefl, smul_smul]
    congr 1
    calc
      y j * (zmodPow t (-j) : Kˣ) * (x i * (zmodPow t j : Kˣ))
        = x i * y j * (((zmodPow t (-j) : Kˣ) * zmodPow t j : Kˣ) : K) := by
            simp only [Units.val_mul]
            ring
      _ = x i * y j := by rw [hcancel, Units.val_one, mul_one]
  simp only [mkDihedralR2_def, Finset.sum_mul]
  simp only [Finset.mul_sum, hterm]
  calc
    (∑ i : ZMod m, ∑ j : ZMod m,
        (a i * b j) •
          (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (i - j)) : DihedralTwistedRing m t))
      = ∑ i : ZMod m, ∑ j : ZMod m,
          (a (-i) * b (-j)) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (-i - -j)) :
              DihedralTwistedRing m t) := by
        rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
        rfl
    _ = ∑ i : ZMod m, ∑ j : ZMod m,
          (b j * a i) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j - i)) : DihedralTwistedRing m t) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : -i - -j = j - i := by abel
        rw [ha i, hb j, mul_comm (a i) (b j), hsub]
    _ = ∑ i : ZMod m, ∑ j : ZMod m,
          (b i * a j) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (i - j)) : DihedralTwistedRing m t) :=
        Finset.sum_comm

/-- The dihedral star map `dihedralStar t` is a right adjoint on $A_2$
(`IsRightAdjointOn (dihedralA2 t) (dihedralStar t)`). -/
theorem isRightAdjointOn_dihedralA2 :
    IsRightAdjointOn (dihedralA2 (m := m) t) (dihedralStar t) :=
  fun _ hh₁ _ hh₂ ↦ dihedralA2_mul_star_comm t hh₁ hh₂

/-- **Proposition 2.18(2b)**: if $h_1, h_2 \in A_2$, then $h_1^* h_2 = h_2^* h_1$. -/
theorem dihedralA2_star_mul_comm {h₁ h₂ : DihedralTwistedRing m t}
    (hh₁ : h₁ ∈ dihedralA2 t) (hh₂ : h₂ ∈ dihedralA2 t) :
    dihedralStar t h₁ * h₂ = dihedralStar t h₂ * h₁ := by
  have ht : t ^ m = 1 := Fact.out
  rcases hh₁ with ⟨a, ha, rfl⟩
  rcases hh₂ with ⟨b, hb, rfl⟩
  rw [dihedralStar_mkDihedralR2, dihedralStar_mkDihedralR2]
  have hterm : ∀ (x y : ZMod m → K) (i j : ZMod m),
      ((x i * (zmodPow t (-i) : Kˣ)) •
        (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl i) : DihedralTwistedRing m t)) *
        (y j • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j) : DihedralTwistedRing m t)) =
      (x i * y j * (zmodPow t (j - i) : Kˣ)) •
        (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (i - j)) : DihedralTwistedRing m t) := by
    intro x y i j
    have hpow : (zmodPow t (-i) : Kˣ) * zmodPow t j = zmodPow t (j - i) := by
      rw [← zmodPow_add ht (-i) j, sub_eq_neg_add]
    simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRefl_dihedralRefl, dihedralRefl_mul_dihedralRefl, smul_smul]
    congr 1
    calc
      y j * (x i * (zmodPow t (-i) : Kˣ) * (zmodPow t j : Kˣ))
        = x i * y j * (((zmodPow t (-i) : Kˣ) * zmodPow t j : Kˣ) : K) := by
            simp only [Units.val_mul]
            ring
      _ = x i * y j * (zmodPow t (j - i) : Kˣ) := by rw [hpow]
  simp only [mkDihedralR2_def, Finset.sum_mul]
  simp only [Finset.mul_sum, hterm]
  calc
    (∑ i : ZMod m, ∑ j : ZMod m,
        (a i * b j * (zmodPow t (j - i) : Kˣ)) •
          (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (i - j)) : DihedralTwistedRing m t))
      = ∑ i : ZMod m, ∑ j : ZMod m,
          (a (-i) * b (-j) * (zmodPow t (-j - -i) : Kˣ)) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (-i - -j)) :
              DihedralTwistedRing m t) := by
        rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
        rfl
    _ = ∑ i : ZMod m, ∑ j : ZMod m,
          (b j * a i * (zmodPow t (i - j) : Kˣ)) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (j - i)) : DihedralTwistedRing m t) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub₁ : -j - -i = i - j := by abel
        have hsub₂ : -i - -j = j - i := by abel
        rw [ha i, hb j, mul_comm (a i) (b j), hsub₁, hsub₂]
    _ = ∑ i : ZMod m, ∑ j : ZMod m,
          (b i * a j * (zmodPow t (j - i) : Kˣ)) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRot (i - j)) : DihedralTwistedRing m t) :=
        Finset.sum_comm

/-- The dihedral star map `dihedralStar t` is also a left adjoint on $A_2$
(`IsLeftAdjointOn (dihedralA2 t) (dihedralStar t)`). -/
theorem isLeftAdjointOn_dihedralA2 :
    IsLeftAdjointOn (dihedralA2 (m := m) t) (dihedralStar t) :=
  fun _ hh₁ _ hh₂ ↦ dihedralA2_star_mul_comm t hh₁ hh₂

/-- **Proposition 2.18(3)**: if $h_1 \in A_1$ and $h_2 \in A_2$, then $h_1 h_2 = h_2 h_1^*$. -/
theorem dihedralA1_mul_dihedralA2 {h₁ h₂ : DihedralTwistedRing m t}
    (hh₁ : h₁ ∈ dihedralA1 t) (hh₂ : h₂ ∈ dihedralA2 t) :
    h₁ * h₂ = h₂ * dihedralStar t h₁ := by
  have ht : t ^ m = 1 := Fact.out
  rcases hh₁ with ⟨a, ha, rfl⟩
  rcases hh₂ with ⟨b, _, rfl⟩
  rw [dihedralStar_mkDihedralR1]
  have hL : ∀ i j : ZMod m,
      (a i • (TauCeti.TwistedMonoidAlgebra.of (dihedralRot i) : DihedralTwistedRing m t)) *
        (b j • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j) : DihedralTwistedRing m t)) =
      (a i * b j) •
        (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (i + j)) : DihedralTwistedRing m t) := by
    intro i j
    simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRot_left, Units.val_one, one_smul, dihedralRot_mul_dihedralRefl,
      smul_smul, mul_comm (b j) (a i)]
  have hR : ∀ j i : ZMod m,
      (b j • (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl j) : DihedralTwistedRing m t)) *
        ((a i * (zmodPow t (-i) : Kˣ)) •
          (TauCeti.TwistedMonoidAlgebra.of (dihedralRot i) : DihedralTwistedRing m t)) =
      (a i * b j) •
        (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (j - i)) : DihedralTwistedRing m t) := by
    intro j i
    have hcancel : (zmodPow t (-i) : Kˣ) * zmodPow t i = 1 := by
      rw [← zmodPow_add ht (-i) i, neg_add_cancel, zmodPow_zero]
    simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TwistedMonoidAlgebra.of_mul_of,
      dihedralCocycle_dihedralRefl_dihedralRot, dihedralRefl_mul_dihedralRot, smul_smul]
    congr 1
    calc
      a i * (zmodPow t (-i) : Kˣ) * (b j * (zmodPow t i : Kˣ))
        = a i * b j * (((zmodPow t (-i) : Kˣ) * zmodPow t i : Kˣ) : K) := by
            simp only [Units.val_mul]
            ring
      _ = a i * b j := by rw [hcancel, Units.val_one, mul_one]
  simp only [mkDihedralR1_def, mkDihedralR2_def, Finset.sum_mul]
  simp only [Finset.mul_sum, hL, hR]
  calc
    (∑ i : ZMod m, ∑ j : ZMod m,
        (a i * b j) •
          (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (i + j)) : DihedralTwistedRing m t))
      = ∑ i : ZMod m, ∑ j : ZMod m,
          (a (-i) * b j) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (-i + j)) :
              DihedralTwistedRing m t) := by
        rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
        rfl
    _ = ∑ i : ZMod m, ∑ j : ZMod m,
          (a i * b j) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (j - i)) : DihedralTwistedRing m t) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : -i + j = j - i := by abel
        rw [ha i, hsub]
    _ = ∑ j : ZMod m, ∑ i : ZMod m,
          (a i * b j) •
            (TauCeti.TwistedMonoidAlgebra.of (dihedralRefl (j - i)) : DihedralTwistedRing m t) :=
        Finset.sum_comm

/-- **Dihedral key exchange shared-key agreement (lines 421-440)**: for any public element
$h \in K^\alpha D_{2m}$, if Alice selects $(g_1, k_1) \in R_1 \times A_2$ and sends
$p_A = g_1 h k_1$, and Bob selects $(g_2, k_2) \in R_1 \times A_2$ and sends $p_B = g_2 h k_2$,
then Alice's key $K_A = g_1 p_B k_1^*$ and Bob's key $K_B = g_2 p_A k_2^*$ are equal. -/
theorem dihedralKeyExchange_agreement (h : DihedralTwistedRing m t)
    {g₁ g₂ k₁ k₂ : DihedralTwistedRing m t}
    (hg₁ : g₁ ∈ dihedralR1 t) (hg₂ : g₂ ∈ dihedralR1 t)
    (hk₁ : k₁ ∈ dihedralA2 t) (hk₂ : k₂ ∈ dihedralA2 t) :
    aliceAdjointSharedKey (dihedralStar t) g₁ k₁ (twoSidedPublicKey h g₂ k₂) =
      bobAdjointSharedKey (dihedralStar t) g₂ k₂ (twoSidedPublicKey h g₁ k₁) :=
  (twistedGroupRing_key_agreement (isCommutativeSet_dihedralR1 t)
    (isRightAdjointOn_dihedralA2 t) h hg₁ hg₂ hk₁ hk₂).2.2.2

/-- **Linear cryptanalysis of the dihedral key exchange protocol (lines 442-454)**: over any
central base ring/field $F$ (such as $F = \mathbb{F}_p$), if $\{L_i^1\}_{i \in \iota_1} \subseteq
R_1$ and $\{L_j^2\}_{j \in \iota_2} \subseteq A_2$, and $z : \iota_1 \to \iota_2 \to F$ solves the
linear system $p_A = g_1 h k_1 = \sum_{i, j} z_{ij} \bullet (L_i^1 h L_j^2)$, then
$\sum_{i, j} z_{ij} \bullet (L_i^1 p_B (L_j^2)^*)$ recovers the shared secret key
$K_A = K_B = g_2 p_A k_2^* = g_1 p_B k_1^*$. -/
theorem dihedral_attack_key_recovery {F ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommSemiring F] [Algebra F (DihedralTwistedRing m t)]
    {L₁ : ι₁ → DihedralTwistedRing m t} (hL₁ : ∀ i, L₁ i ∈ dihedralR1 t)
    {L₂ : ι₂ → DihedralTwistedRing m t} (hL₂ : ∀ j, L₂ j ∈ dihedralA2 t)
    {g₁ g₂ k₁ k₂ : DihedralTwistedRing m t}
    (hg₁ : g₁ ∈ dihedralR1 t) (hg₂ : g₂ ∈ dihedralR1 t)
    (hk₁ : k₁ ∈ dihedralA2 t) (hk₂ : k₂ ∈ dihedralA2 t)
    (h : DihedralTwistedRing m t) (z : ι₁ → ι₂ → F)
    (hz : adjointBilinearExpansion z L₁ h L₂ = twoSidedPublicKey h g₁ k₁) :
    adjointAttackEval (dihedralStar t) z L₁ (twoSidedPublicKey h g₂ k₂) L₂ =
        bobAdjointSharedKey (dihedralStar t) g₂ k₂ (twoSidedPublicKey h g₁ k₁) ∧
      adjointAttackEval (dihedralStar t) z L₁ (twoSidedPublicKey h g₂ k₂) L₂ =
        aliceAdjointSharedKey (dihedralStar t) g₁ k₁ (twoSidedPublicKey h g₂ k₂) :=
  adjoint_attack_key_recovery (isCommutativeSet_dihedralR1 t)
    (isRightAdjointOn_dihedralA2 t) hL₁ hL₂ hg₁ hg₂ hk₁ hk₂ h z hz

end DihedralTwistedGroupRing

end Papers.arxiv_2504_15880
