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

public import PaperLib.Algebra.Semiring.AddIdempotent
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2504_15880.TwoSidedAction

/-!
# Digital Semiring and Circulant Matrix Subsemiring

This module formalizes the algebraic carriers of Section 2.1 (`\subsection{Digital semiring}`) of
Alvaro Otero Sanchez, *On key exchange protocol based on Two-side multiplication action*
(`arXiv:2504.15880v2`):

1. **Digits semiring $(W, \oplus, \otimes)$** (`natDigitSum`, `DigitsSemiring`,
   `DigitsSemiring.ofNat`, `DigitsSemiring.infty`, `DigitsSemiring.digitSum`,
   `DigitsSemiring.add_eq_ite`, `DigitsSemiring.mul_eq_ite`, `DigitsSemiring.le_iff_add_eq_right`,
   `DigitsSemiring.mul_le_left`, `DigitsSemiring.mul_le_right`): Definition 2.1 and Lemma 2.9,
   defining the carrier $W = \mathbb{N} \cup \{\infty\}$ with base-10 digit sum $\delta$, the
   piecewise operations $g_1 \oplus g_2$ and $g_1 \otimes g_2$, the induced linear order $\leq_W$
   ($a \leq_W b \iff a \oplus b = b$), and the `CommSemiring` and `AddIdempSemiring` instances on
   `DigitsSemiring`.
2. **Matrix semiring $\mathrm{Mat}_n(R)$ and circulant matrices $\mathrm{Circ}_n(R)$**
   (`matrix_add_self`, `IsCirculantMatrix`, `circulantSubsemiring`, `circulantSubsemiring_mul_comm`,
   `isCommutativeSet_circulantSubsemiring`, `circulantBasis`,
   `circulant_eq_sum_smul_circulantBasis`): Definitions 2.2-2.3, Theorem 2.4, and the canonical
   circulant basis $C_i = \mathrm{Circ}(e_i)$ satisfying $\mathrm{Circ}(a) = \sum_{i} a_i C_i$.

## Main declarations

- `Papers.arxiv_2504_15880.natDigitSum`,
  `Papers.arxiv_2504_15880.DigitsSemiring`,
  `Papers.arxiv_2504_15880.DigitsSemiring.digitSum`,
  `Papers.arxiv_2504_15880.DigitsSemiring.add_eq_ite`,
  `Papers.arxiv_2504_15880.DigitsSemiring.mul_eq_ite`,
  `Papers.arxiv_2504_15880.DigitsSemiring.mul_le_left`,
  `Papers.arxiv_2504_15880.DigitsSemiring.mul_le_right`
- `Papers.arxiv_2504_15880.IsCirculantMatrix`,
  `Papers.arxiv_2504_15880.circulantSubsemiring`,
  `Papers.arxiv_2504_15880.circulantSubsemiring_mul_comm`,
  `Papers.arxiv_2504_15880.circulantBasis`,
  `Papers.arxiv_2504_15880.circulant_eq_sum_smul_circulantBasis`

## Source correspondence

- `Arkiv.tex`, Section 2.1 (`\subsection{Digital semiring}`):
  - Definition 2.1 (lines 145-165): `natDigitSum`, `DigitsSemiring`, `DigitsSemiring.digitSum`,
    `DigitsSemiring.add_eq_ite`, `DigitsSemiring.mul_eq_ite`, `DigitsSemiring.le_iff_add_eq_right`.
  - Definition 2.2 (lines 170-177): `matrix_add_self`.
  - Definition 2.3 & Theorem 2.4 (lines 179-196): `IsCirculantMatrix`, `circulantSubsemiring`,
    `circulantSubsemiring_mul_comm`, `isCommutativeSet_circulantSubsemiring`.
  - Canonical circulant basis (lines 240-246): `circulantBasis`,
    `circulant_eq_sum_smul_circulantBasis`.
  - Lemma 2.9 (lines 249-254): `DigitsSemiring.mul_le_left`, `DigitsSemiring.mul_le_right`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15880

/-! ### 1. Base-10 Digit Sum and the Digits Semiring $W = \mathbb{N} \cup \{\infty\}$ -/

/-- Sum $\delta(g)$ of all base-10 digits of a natural number $g \in \mathbb{N}$. -/
def natDigitSum (g : ℕ) : ℕ :=
  (Nat.digits 10 g).sum

/-- Definitional equality for `natDigitSum`. -/
theorem natDigitSum_def (g : ℕ) : natDigitSum g = (Nat.digits 10 g).sum := rfl

/-- The digit sum of $0$ is $0$. -/
@[simp, grind =]
theorem natDigitSum_zero : natDigitSum 0 = 0 := rfl

/-- The base-10 digit sum of $g \in \mathbb{N}$ vanishes if and only if $g = 0$. -/
@[simp, grind =]
theorem natDigitSum_eq_zero_iff {g : ℕ} : natDigitSum g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  induction g using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [natDigitSum_def, Nat.digits_def' (by decide : 1 < 10) hpos, List.sum_cons,
        Nat.add_eq_zero_iff] at h
      have hdiv : n / 10 = 0 := ih (n / 10) (Nat.div_lt_self hpos (by decide)) h.2
      omega

/-- The **digits semiring** carrier $W = \mathbb{N} \cup \{\infty\}$, represented by
`WithTop ℕ`. -/
@[ext]
structure DigitsSemiring : Type where
  /-- Underlying element of $\mathbb{N} \cup \{\infty\}$ (`WithTop ℕ`). -/
  val : WithTop ℕ
  deriving DecidableEq

namespace DigitsSemiring

/-- Embed a natural number $g \in \mathbb{N}$ into the digits semiring $W$. -/
def ofNat (g : ℕ) : DigitsSemiring :=
  ⟨(g : WithTop ℕ)⟩

/-- Definitional equality for `ofNat`. -/
theorem ofNat_def (g : ℕ) : ofNat g = ⟨(g : WithTop ℕ)⟩ := rfl

/-- Underlying `WithTop ℕ` value of `ofNat g`. -/
@[simp, grind =]
theorem val_ofNat (g : ℕ) : (ofNat g).val = (g : WithTop ℕ) := rfl

/-- Injectivity of `ofNat : ℕ → DigitsSemiring`. -/
theorem ofNat_injective : Function.Injective ofNat :=
  fun _ _ h ↦ WithTop.coe_inj.mp (congrArg val h)

/-- Two embedded natural numbers in `DigitsSemiring` are equal iff the numbers are equal. -/
@[simp, grind =]
theorem ofNat_inj {a b : ℕ} : ofNat a = ofNat b ↔ a = b :=
  ofNat_injective.eq_iff

/-- The infinity element $\infty \in W = \mathbb{N} \cup \{\infty\}$. -/
def infty : DigitsSemiring :=
  ⟨⊤⟩

/-- Definitional equality for `infty`. -/
theorem infty_def : infty = ⟨⊤⟩ := rfl

/-- Underlying `WithTop ℕ` value of `infty`. -/
@[simp, grind =]
theorem val_infty : infty.val = ⊤ := rfl

/-- Extended digit sum $\delta : W \to \mathbb{N} \cup \{\infty\}$ mapping $g \in \mathbb{N}$ to
$\delta(g)$ and $\infty$ to $\infty$. -/
def digitSum (g : DigitsSemiring) : WithTop ℕ :=
  g.val.map natDigitSum

/-- Definitional equality for `digitSum`. -/
theorem digitSum_def (g : DigitsSemiring) : digitSum g = g.val.map natDigitSum := rfl

/-- Digit sum of a finite natural number $g \in \mathbb{N}$ in $W$. -/
@[simp, grind =]
theorem digitSum_ofNat (g : ℕ) : digitSum (ofNat g) = (natDigitSum g : WithTop ℕ) := rfl

/-- Digit sum of $\infty \in W$. -/
@[simp, grind =]
theorem digitSum_infty : digitSum infty = ⊤ := rfl

/-- The digit sum of $g \in W$ equals $0$ if and only if $g = 0_W$. -/
@[simp, grind =]
theorem digitSum_eq_zero_iff {g : DigitsSemiring} : digitSum g = 0 ↔ g = ofNat 0 := by
  rcases g with ⟨_ | n⟩
  · refine ⟨?_, ?_⟩
    · intro h
      nomatch h
    · intro h
      nomatch congrArg val h
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hn : natDigitSum n = 0 := WithTop.coe_inj.mp h
      rw [natDigitSum_eq_zero_iff.mp hn]
      rfl
    · have hn : n = 0 := WithTop.coe_inj.mp (congrArg val h)
      subst hn
      rfl

/-- Lexicographic key $g \mapsto (\delta(g), g)$ embedding $W$ into
$(\mathbb{N} \cup \{\infty\}) \times_{\mathrm{lex}} (\mathbb{N} \cup \{\infty\})$. -/
def toLexPair (g : DigitsSemiring) : WithTop ℕ ×ₗ WithTop ℕ :=
  toLex (digitSum g, g.val)

/-- Definitional equality for `toLexPair`. -/
theorem toLexPair_def (g : DigitsSemiring) :
    toLexPair g = toLex (digitSum g, g.val) := rfl

/-- `toLexPair` is injective since its second coordinate is `g.val`. -/
theorem toLexPair_injective : Function.Injective toLexPair :=
  fun _ _ h ↦ DigitsSemiring.ext (congrArg Prod.snd (ofLex_inj.mp h))

/-- Linear order $\leq_W$ on the digits semiring $W$, ordering elements first by digit sum
$\delta(g)$ and breaking ties by the natural order on $\mathbb{N} \cup \{\infty\}$. -/
noncomputable instance instLinearOrder : LinearOrder DigitsSemiring :=
  LinearOrder.lift' toLexPair toLexPair_injective

/-- Characterization of the induced order $\leq_W$ on `DigitsSemiring`. -/
theorem le_iff (g₁ g₂ : DigitsSemiring) :
    g₁ ≤ g₂ ↔ digitSum g₁ < digitSum g₂ ∨ (digitSum g₁ = digitSum g₂ ∧ g₁.val ≤ g₂.val) :=
  Prod.Lex.le_iff

/-- Characterization of strict inequality $<_W$ on `DigitsSemiring`. -/
theorem lt_iff (g₁ g₂ : DigitsSemiring) :
    g₁ < g₂ ↔ digitSum g₁ < digitSum g₂ ∨ (digitSum g₁ = digitSum g₂ ∧ g₁.val < g₂.val) :=
  Prod.Lex.lt_iff

/-- Addition $g_1 \oplus g_2$ on the digits semiring $W$, defined by comparing digit sums
$\delta(g_1)$ and $\delta(g_2)$ and taking $\max(g_1, g_2)$ when $\delta(g_1) = \delta(g_2)$. -/
noncomputable instance instAdd : Add DigitsSemiring where
  add g₁ g₂ := max g₁ g₂

/-- Multiplication $g_1 \otimes g_2$ on the digits semiring $W$, defined by comparing digit sums
$\delta(g_1)$ and $\delta(g_2)$ and taking $\min(g_1, g_2)$ when $\delta(g_1) = \delta(g_2)$. -/
noncomputable instance instMul : Mul DigitsSemiring where
  mul g₁ g₂ := min g₁ g₂

/-- Additive identity $0_W = 0 \in \mathbb{N}$ of the digits semiring $W$. -/
instance instZero : Zero DigitsSemiring where
  zero := ofNat 0

/-- Multiplicative identity $1_W = \infty$ of the digits semiring $W$. -/
instance instOne : One DigitsSemiring where
  one := infty

/-- Definitional unfolding of $g_1 \oplus g_2$ as $\max_{\leq_W}(g_1, g_2)$. -/
theorem add_def (g₁ g₂ : DigitsSemiring) : g₁ + g₂ = max g₁ g₂ := rfl

/-- Definitional unfolding of $g_1 \otimes g_2$ as $\min_{\leq_W}(g_1, g_2)$. -/
theorem mul_def (g₁ g₂ : DigitsSemiring) : g₁ * g₂ = min g₁ g₂ := rfl

/-- Definitional unfolding of $0 \in W$. -/
theorem zero_def : (0 : DigitsSemiring) = ofNat 0 := rfl

/-- Definitional unfolding of $1 \in W$. -/
theorem one_def : (1 : DigitsSemiring) = infty := rfl

/-- **Piecewise formula for $g_1 \oplus g_2$ (Definition 2.1)**:
$g_1 \oplus g_2 = g_1$ if $\delta(g_2) < \delta(g_1)$, $g_2$ if $\delta(g_1) < \delta(g_2)$, and
$\langle\max(g_1, g_2)\rangle$ if $\delta(g_1) = \delta(g_2)$. -/
theorem add_eq_ite (g₁ g₂ : DigitsSemiring) :
    g₁ + g₂ =
      if digitSum g₂ < digitSum g₁ then g₁
      else if digitSum g₁ < digitSum g₂ then g₂
      else ⟨max g₁.val g₂.val⟩ := by
  rw [add_def]
  split_ifs with h₁ h₂
  · exact max_eq_left (le_of_lt ((lt_iff g₂ g₁).mpr (Or.inl h₁)))
  · exact max_eq_right (le_of_lt ((lt_iff g₁ g₂).mpr (Or.inl h₂)))
  · have hsum : digitSum g₁ = digitSum g₂ := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
    rcases le_total g₁.val g₂.val with hv | hv
    · rw [max_eq_right ((le_iff g₁ g₂).mpr (Or.inr ⟨hsum, hv⟩)), max_eq_right hv]
    · rw [max_eq_left ((le_iff g₂ g₁).mpr (Or.inr ⟨hsum.symm, hv⟩)), max_eq_left hv]

/-- **Piecewise formula for $g_1 \otimes g_2$ (Definition 2.1)**:
$g_1 \otimes g_2 = g_1$ if $\delta(g_1) < \delta(g_2)$, $g_2$ if $\delta(g_2) < \delta(g_1)$, and
$\langle\min(g_1, g_2)\rangle$ if $\delta(g_1) = \delta(g_2)$. -/
theorem mul_eq_ite (g₁ g₂ : DigitsSemiring) :
    g₁ * g₂ =
      if digitSum g₁ < digitSum g₂ then g₁
      else if digitSum g₂ < digitSum g₁ then g₂
      else ⟨min g₁.val g₂.val⟩ := by
  rw [mul_def]
  split_ifs with h₁ h₂
  · exact min_eq_left (le_of_lt ((lt_iff g₁ g₂).mpr (Or.inl h₁)))
  · exact min_eq_right (le_of_lt ((lt_iff g₂ g₁).mpr (Or.inl h₂)))
  · have hsum : digitSum g₁ = digitSum g₂ := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
    rcases le_total g₁.val g₂.val with hv | hv
    · rw [min_eq_left ((le_iff g₁ g₂).mpr (Or.inr ⟨hsum, hv⟩)), min_eq_left hv]
    · rw [min_eq_right ((le_iff g₂ g₁).mpr (Or.inr ⟨hsum.symm, hv⟩)), min_eq_right hv]

/-- $0_W = \mathrm{ofNat}\ 0$ is the minimum element of $(W, \leq_W)$. -/
@[simp]
theorem zero_le (g : DigitsSemiring) : (0 : DigitsSemiring) ≤ g := by
  rw [le_iff, zero_def, digitSum_ofNat, natDigitSum_zero, val_ofNat]
  rcases eq_or_ne (digitSum g) 0 with h0 | hne
  · right
    rw [digitSum_eq_zero_iff.mp h0]
    exact ⟨rfl, le_rfl⟩
  · left
    exact bot_lt_iff_ne_bot.mpr hne

/-- $1_W = \infty$ is the maximum element of $(W, \leq_W)$. -/
@[simp]
theorem le_infty (g : DigitsSemiring) : g ≤ infty := by
  rw [le_iff, digitSum_infty, val_infty]
  rcases g with ⟨_ | n⟩
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (WithTop.coe_lt_top (natDigitSum n))

/-- Bounded order structure on `DigitsSemiring` with $\bot = 0_W$ and $\top = \infty = 1_W$. -/
noncomputable instance instBoundedOrder : BoundedOrder DigitsSemiring where
  top := infty
  le_top := le_infty
  bot := 0
  bot_le := zero_le

/-- The top element of `DigitsSemiring` is `infty`. -/
@[simp, grind =]
theorem top_eq_infty : (⊤ : DigitsSemiring) = infty := rfl

/-- The bottom element of `DigitsSemiring` is `0`. -/
@[simp, grind =]
theorem bot_eq_zero : (⊥ : DigitsSemiring) = 0 := rfl

/-- The Digits semiring $(W, \oplus, \otimes, 0_W, \infty)$ is a commutative semiring. -/
noncomputable instance instCommSemiring : CommSemiring DigitsSemiring where
  add_assoc a b c := max_assoc a b c
  zero_add a := max_eq_right (zero_le a)
  add_zero a := max_eq_left (zero_le a)
  add_comm a b := max_comm a b
  nsmul := nsmulRec
  mul_assoc a b c := min_assoc a b c
  one_mul a := min_eq_right (le_infty a)
  mul_one a := min_eq_left (le_infty a)
  zero_mul a := min_eq_left (zero_le a)
  mul_zero a := min_eq_right (zero_le a)
  mul_comm a b := min_comm a b
  left_distrib a b c := inf_sup_left a b c
  right_distrib a b c := inf_sup_right a b c

/-- Addition in the digits semiring is idempotent: $g \oplus g = g$. -/
@[grind =]
theorem add_self (g : DigitsSemiring) : g + g = g :=
  max_self g

/-- Multiplication in the digits semiring is idempotent: $g \otimes g = g$. -/
@[simp, grind =]
theorem mul_self (g : DigitsSemiring) : g * g = g :=
  min_self g

/-- The digits semiring is a constant-free additively idempotent semiring (`AddIdempSemiring`). -/
noncomputable instance instAddIdempSemiring : AddIdempSemiring DigitsSemiring where
  add_self := add_self

/-- The linear order $\leq_W$ on `DigitsSemiring` coincides with the natural additively idempotent
semiring order: $a \leq_W b \iff a \oplus b = b$. -/
theorem le_iff_add_eq_right (a b : DigitsSemiring) : a ≤ b ↔ a + b = b :=
  (max_eq_right_iff).symm

/-- The linear order $\leq_W$ on `DigitsSemiring` coincides with `AddIdempSemiring.natLE`. -/
@[grind =]
theorem natLE_iff_le (a b : DigitsSemiring) : AddIdempSemiring.natLE a b ↔ a ≤ b :=
  (le_iff_add_eq_right a b).symm

/-- **Product bound on the left (Lemma 2.9)**: for all $a, b \in W$, $a \otimes b \leq_W a$. -/
theorem mul_le_left (a b : DigitsSemiring) : a * b ≤ a :=
  min_le_left a b

/-- **Product bound on the right (Lemma 2.9)**: for all $a, b \in W$, $a \otimes b \leq_W b$. -/
theorem mul_le_right (a b : DigitsSemiring) : a * b ≤ b :=
  min_le_right a b

/-- Combined product inequality $a \otimes b \leq_W a \land a \otimes b \leq_W b$. -/
theorem mul_le_left_and_right (a b : DigitsSemiring) : a * b ≤ a ∧ a * b ≤ b :=
  ⟨mul_le_left a b, mul_le_right a b⟩

/-- In the digits semiring $W$, $x \otimes a \leq_W y$ holds if and only if $a \leq_W y$ or
$x \leq_W y$. -/
theorem mul_le_iff (x a y : DigitsSemiring) : x * a ≤ y ↔ a ≤ y ∨ x ≤ y := by
  rw [mul_def, min_le_iff, or_comm]

end DigitsSemiring

/-! ### 2. Matrix Semirings and Circulant Matrices -/

section CirculantMatrices

variable {n : ℕ} {R : Type*}

/-- If a semiring $R$ is additively idempotent ($\forall a : R, a + a = a$), then the matrix
semiring $\mathrm{Mat}_n(R)$ (`Matrix (Fin n) (Fin n) R`) is additively idempotent. -/
theorem matrix_add_self [Add R] (hidemp : ∀ a : R, a + a = a)
    (A : Matrix (Fin n) (Fin n) R) : A + A = A :=
  Matrix.ext fun i j ↦ hidemp (A i j)

/-- A matrix $C \in \mathrm{Mat}_n(R)$ is *circulant* if $C = \mathrm{Circ}(c_0, \dots, c_{n-1})$
for some vector $c : \mathrm{Fin}\ n \to R$, i.e. $C_{i, j} = c_{i - j}$. -/
def IsCirculantMatrix (C : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ c : Fin n → R, Matrix.circulant c = C

/-- Definitional equality for `IsCirculantMatrix`. -/
theorem isCirculantMatrix_def (C : Matrix (Fin n) (Fin n) R) :
    IsCirculantMatrix C = ∃ c : Fin n → R, Matrix.circulant c = C := rfl

/-- Unfolding equivalence for `IsCirculantMatrix`. -/
@[simp, grind =]
theorem isCirculantMatrix_iff {C : Matrix (Fin n) (Fin n) R} :
    IsCirculantMatrix C ↔ ∃ c : Fin n → R, Matrix.circulant c = C := Iff.rfl

/-- Every matrix of the form `Matrix.circulant c` is a circulant matrix. -/
theorem isCirculantMatrix_circulant (c : Fin n → R) :
    IsCirculantMatrix (Matrix.circulant c) :=
  ⟨c, rfl⟩

/-- The subsemiring $\mathrm{Circ}_n(R)$ of $n \times n$ circulant matrices inside
$\mathrm{Mat}_n(R)$. -/
def circulantSubsemiring (n : ℕ) (R : Type*) [Semiring R] :
    Subsemiring (Matrix (Fin n) (Fin n) R) where
  carrier := {C | IsCirculantMatrix C}
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨Matrix.mulVec (Matrix.circulant v) w, (Matrix.Fin.circulant_mul v w).symm⟩
  one_mem' := ⟨fun i ↦ ite (i.1 = 0) 1 0, Matrix.Fin.circulant_ite R n⟩
  add_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, Matrix.circulant_add v w⟩
  zero_mem' := ⟨0, Matrix.circulant_zero R (Fin n)⟩

/-- Membership in `circulantSubsemiring n R` is equivalent to `IsCirculantMatrix`. -/
@[simp, grind =]
theorem mem_circulantSubsemiring_iff [Semiring R] {C : Matrix (Fin n) (Fin n) R} :
    C ∈ circulantSubsemiring n R ↔ IsCirculantMatrix C := Iff.rfl

/-- **Circulant matrix commutativity (Theorem 2.4)**: over a commutative semiring $R$, any two
circulant matrices in $\mathrm{Circ}_n(R)$ commute. -/
theorem circulantSubsemiring_mul_comm [CommSemiring R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : A ∈ circulantSubsemiring n R)
    (hB : B ∈ circulantSubsemiring n R) : A * B = B * A := by
  rcases hA with ⟨v, rfl⟩
  rcases hB with ⟨w, rfl⟩
  exact Matrix.Fin.circulant_mul_comm v w

/-- Over a commutative semiring $R$, the carrier of $\mathrm{Circ}_n(R)$ is a commutative subset of
$\mathrm{Mat}_n(R)$. -/
theorem isCommutativeSet_circulantSubsemiring [CommSemiring R] :
    IsCommutativeSet (circulantSubsemiring n R : Set (Matrix (Fin n) (Fin n) R)) :=
  fun _ hA _ hB ↦ circulantSubsemiring_mul_comm hA hB

/-- Over a commutative semiring $R$, the subsemiring $\mathrm{Circ}_n(R)$ of $n \times n$ circulant
matrices is a commutative semiring. -/
instance instCommSemiringCirculantSubsemiring [CommSemiring R] :
    CommSemiring (circulantSubsemiring n R) where
  mul_comm a b := Subtype.ext (circulantSubsemiring_mul_comm a.2 b.2)

/-- The $i$-th canonical basis circulant matrix $C_i = \mathrm{Circ}(e_i) \in \mathrm{Circ}_n(R)$,
where $e_i$ is the $i$-th canonical basis vector `Pi.single i 1`. -/
def circulantBasis (n : ℕ) (R : Type*) [Semiring R] (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.circulant (Pi.single i 1)

/-- Definitional equality for `circulantBasis`. -/
theorem circulantBasis_def (n : ℕ) (R : Type*) [Semiring R] (i : Fin n) :
    circulantBasis n R i = Matrix.circulant (Pi.single i 1) := rfl

/-- Every canonical basis circulant matrix $C_i$ belongs to $\mathrm{Circ}_n(R)$. -/
theorem circulantBasis_mem_circulantSubsemiring [Semiring R] (i : Fin n) :
    circulantBasis n R i ∈ circulantSubsemiring n R :=
  ⟨Pi.single i 1, rfl⟩

/-- **Canonical basis expansion of a circulant matrix**: for every vector
$a = (a_0, \dots, a_{n-1}) \in R^n$,
$\mathrm{Circ}(a_0, \dots, a_{n-1}) = \sum_{i=0}^{n-1} a_i C_i$. -/
theorem circulant_eq_sum_smul_circulantBasis [Semiring R] (a : Fin n → R) :
    Matrix.circulant a = ∑ i : Fin n, a i • circulantBasis n R i := by
  ext r s
  simp [Matrix.circulant_apply, Matrix.sum_apply, Matrix.smul_apply, circulantBasis_def,
    Pi.single_apply]

end CirculantMatrices

end Papers.arxiv_2504_15880
