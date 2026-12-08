module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Paola Stefanelli,
   Magdalena Wiertel, "Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
   solutions of the Yang-Baxter equation", arXiv:2512.04215 (v2),
   https://arxiv.org/abs/2512.04215, DOI: https://doi.org/10.1142/s0219498827501982. Original
   paper copyright (c) 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04215.Defs
public import Papers.arxiv_2512_04215.Prerequisites.Algebra.YangBaxter.DualWeakBrace

/-!
# Preliminaries on Weak Braces, Dual Weak Braces, and Quasi Bijective Braid Solutions

This module formalizes Section 1.1 (*Basics on weak braces*, lines 346–442) of
Mazzotta, Stefanelli, and Wiertel, *Quasi racks, quasi bijective and quasi non-degenerate
set-theoretic solutions of the Yang--Baxter equation* (`arXiv:2512.04215v2`).

## Main declarations

- `Papers.arxiv_2512_04215.skewLeftBraceOfSubsingletonIdempotents`,
  `Papers.arxiv_2512_04215.exists_skewLeftBrace_iff_existsUnique_idempotent`: canonical
  `SkewLeftBrace` upgrade of a nonempty weak brace with a single idempotent (`|E(S)| = 1`).
- `Papers.arxiv_2512_04215.dualWeakBraceOp`: opposite trivial dual weak brace on a Clifford
  semigroup with reversed addition $x + y = y \cdot x$.
- `Papers.arxiv_2512_04215.isRelInv_toBraidSolution_op`,
  `Papers.arxiv_2512_04215.relInv_toBraidSolution`,
  `Papers.arxiv_2512_04215.isQuasiBijective_toBraidSolution`: commuting relative inverse
  $r_S^{\mathrm{op}}$ and quasi bijectivity of the braid solution $r_S$ of an arbitrary weak brace.
- `Papers.arxiv_2512_04215.skewBrace_leftInverse_toBraidSolutionOp`,
  `Papers.arxiv_2512_04215.skewBrace_rightInverse_toBraidSolutionOp`,
  `Papers.arxiv_2512_04215.skewBrace_bijective_toBraidSolution`,
  `Papers.arxiv_2512_04215.skewBrace_invFun_toBraidSolution`,
  `Papers.arxiv_2512_04215.skewBrace_isNondegenerateYBESolution_toBraidSolution`: bijectivity,
  two-sided inverse $r^{-1} = r^{\mathrm{op}}$, and non-degeneracy for skew left braces viewed as
  weak braces.
- `Papers.arxiv_2512_04215.isClifford_lambdaSubsemigroup`,
  `Papers.arxiv_2512_04215.mem_idempotents_lambdaSubsemigroup_iff`,
  `Papers.arxiv_2512_04215.idempotents_lambdaSubsemigroup`,
  `Papers.arxiv_2512_04215.isClifford_rhoSubsemigroup`,
  `Papers.arxiv_2512_04215.mem_idempotents_rhoSubsemigroup_iff`,
  `Papers.arxiv_2512_04215.idempotents_rhoSubsemigroup`: Clifford subsemigroups $\Lambda(S)$ and
  $\varrho(S)$ and explicit idempotent sets $E(\Lambda(S)) = \{\lambda_e \mid e \in E(S)\}$ and
  $E(\varrho(S)) = \{\rho_e \mid e \in E(S)\}$ on dual weak braces.
- `Papers.arxiv_2512_04215.bijOn_range_lambdaFun`,
  `Papers.arxiv_2512_04215.bijOn_range_rhoFun`,
  `Papers.arxiv_2512_04215.bijOn_range_lambdaFun_of_finite`,
  `Papers.arxiv_2512_04215.bijOn_range_rhoFun_of_finite`: range bijections `Set.BijOn` on dual
  weak braces and specialization to `[Finite S]`.
- `Papers.arxiv_2512_04215.exists_nontrivial_skewBrace_weakBrace_witness`: intended-domain
  non-vacuity witness on `ZMod4LeftBrace`.

## Source correspondence

- `arXiv:2512.04215v2`, Section 1.1 (`Basics on weak braces`, lines 346–442):
  - Line 372 (skew brace when $|E(S)| = 1$):
    `skewLeftBraceOfSubsingletonIdempotents`, `exists_skewLeftBrace_iff_existsUnique_idempotent`.
  - Line 374 (opposite trivial dual weak brace $x + y = y \circ x$ on a Clifford semigroup):
    `dualWeakBraceOp`, `trivialDualWeakBrace_val_val_add_op`,
    `trivialDualWeakBrace_val_val_mul_op`.
  - Theorem 1.2 (lines 400–409) & line 414:
    `isYBESolution_toBraidSolution`, `isRelInv_toBraidSolution_op`, `relInv_toBraidSolution`,
    `isQuasiBijective_toBraidSolution`, `skewBrace_leftInverse_toBraidSolutionOp`,
    `skewBrace_rightInverse_toBraidSolutionOp`, `skewBrace_bijective_toBraidSolution`,
    `skewBrace_invFun_toBraidSolution`, `skewBrace_isNondegenerateYBESolution_toBraidSolution`.
  - Proposition 1.3 (lines 418–432):
    `isClifford_lambdaSubsemigroup`, `mem_idempotents_lambdaSubsemigroup_iff`,
    `idempotents_lambdaSubsemigroup`, `isClifford_rhoSubsemigroup`,
    `mem_idempotents_rhoSubsemigroup_iff`, `idempotents_rhoSubsemigroup`.
  - Corollary 1.4 (lines 438–441):
    `bijOn_range_lambdaFun`, `bijOn_range_rhoFun`, `bijOn_range_lambdaFun_of_finite`,
    `bijOn_range_rhoFun_of_finite`.

## Formalization Notes

None in Section 1.1. Note that Corollary 1.4 holds for arbitrary (not necessarily finite) dual weak
braces (`bijOn_range_lambdaFun`, `bijOn_range_rhoFun`); the finite specialization matching the
statement in `arXiv:2512.04215v2` is recorded as `bijOn_range_lambdaFun_of_finite` and
`bijOn_range_rhoFun_of_finite`.
-/

public section

namespace Papers.arxiv_2512_04215

open YangBaxter

/-! ### 1. Single-Idempotent Weak Braces and Skew Left Braces -/

section SkewLeftBraceUpgrade
variable {S : Type*} [WeakBrace S]

/-- A nonempty weak brace $S$ whose set of idempotents $E(S)$ is a subsingleton carries a canonical
`SkewLeftBrace` structure with the same addition, negation, and multiplication, and with
multiplicative inversion given by `star` (`arXiv:2512.04215v2`, line 372). -/
@[instance_reducible]
noncomputable def skewLeftBraceOfSubsingletonIdempotents [Nonempty S]
    (hE : (InverseSemigroup.idempotents S).Subsingleton) : SkewLeftBrace S :=
  let s₀ : S := Classical.arbitrary S
  let e₀ : S := s₀ * star s₀
  have he₀ : e₀ ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents s₀
  have hmul_star : ∀ x : S, x * star x = e₀ :=
    fun x ↦ hE (InverseSemigroup.mul_star_self_mem_idempotents x) he₀
  have hstar_mul : ∀ x : S, star x * x = e₀ :=
    fun x ↦ hE (InverseSemigroup.star_mul_self_mem_idempotents x) he₀
  have hneg_add : ∀ x : S, -x + x = e₀ :=
    fun x ↦ hE (WeakBrace.neg_add_mem_idempotents x) he₀
  let nsmulFn : ℕ → S → S := fun n x ↦ Nat.rec e₀ (fun _ acc ↦ acc + x) n
  let zsmulFn : ℤ → S → S := fun z x ↦ match z with
    | Int.ofNat n => nsmulFn n x
    | Int.negSucc n => -(nsmulFn (n + 1) x)
  { add := (· + ·)
    add_assoc := add_assoc
    zero := e₀
    zero_add := fun x ↦ by
      change e₀ + x = x
      rw [← hneg_add x, WeakBrace.add_neg_add_left]
    add_zero := fun x ↦ by
      change x + e₀ = x
      rw [← hneg_add x, ← add_assoc, AddSemigroup.AddInverseSemigroup.add_neg_add_self]
    neg := Neg.neg
    sub := fun a b ↦ a + -b
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul := nsmulFn
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul := zsmulFn
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := hneg_add
    mul := (· * ·)
    mul_assoc := mul_assoc
    one := e₀
    one_mul := fun x ↦ by
      change e₀ * x = x
      rw [← hmul_star x, InverseSemigroup.mul_star_mul_self]
    mul_one := fun x ↦ by
      change x * e₀ = x
      rw [← hstar_mul x, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
    inv := star
    inv_mul_cancel := hstar_mul
    mul_add := WeakBrace.mul_add }

/-- Addition in `skewLeftBraceOfSubsingletonIdempotents` coincides with `+` on $S$. -/
@[simp, grind =]
theorem skewLeftBraceOfSubsingletonIdempotents_add [Nonempty S]
    (hE : (InverseSemigroup.idempotents S).Subsingleton) :
    (skewLeftBraceOfSubsingletonIdempotents hE).add = (· + ·) := by rfl

/-- Negation in `skewLeftBraceOfSubsingletonIdempotents` coincides with unary `-` on $S$. -/
@[simp, grind =]
theorem skewLeftBraceOfSubsingletonIdempotents_neg [Nonempty S]
    (hE : (InverseSemigroup.idempotents S).Subsingleton) :
    (skewLeftBraceOfSubsingletonIdempotents hE).neg = Neg.neg := by rfl

/-- Multiplication in `skewLeftBraceOfSubsingletonIdempotents` coincides with `*` on $S$. -/
@[simp, grind =]
theorem skewLeftBraceOfSubsingletonIdempotents_mul [Nonempty S]
    (hE : (InverseSemigroup.idempotents S).Subsingleton) :
    (skewLeftBraceOfSubsingletonIdempotents hE).mul = (· * ·) := by rfl

/-- Multiplicative inversion in `skewLeftBraceOfSubsingletonIdempotents` coincides with `star` on
$S$. -/
@[simp, grind =]
theorem skewLeftBraceOfSubsingletonIdempotents_inv [Nonempty S]
    (hE : (InverseSemigroup.idempotents S).Subsingleton) :
    (skewLeftBraceOfSubsingletonIdempotents hE).inv = star := by rfl

/-- The neutral element of `skewLeftBraceOfSubsingletonIdempotents` belongs to $E(S)$. -/
theorem skewLeftBraceOfSubsingletonIdempotents_zero_mem_idempotents [Nonempty S]
    (hE : (InverseSemigroup.idempotents S).Subsingleton) :
    (skewLeftBraceOfSubsingletonIdempotents hE).zero ∈ InverseSemigroup.idempotents S :=
  InverseSemigroup.mul_star_self_mem_idempotents _

/-- A weak brace $S$ admits a `SkewLeftBrace` structure extending its additive and multiplicative
semigroups if and only if $S$ has a unique idempotent (`|E(S)| = 1`). -/
theorem exists_skewLeftBrace_iff_existsUnique_idempotent :
    (∃ inst : SkewLeftBrace S,
        inst.toAddSemigroup = AddSemigroup.AddInverseSemigroup.toAddSemigroup ∧
          inst.toSemigroup = InverseSemigroup.toSemigroup) ↔
      ∃! e : S, e ∈ InverseSemigroup.idempotents S := by
  refine ⟨fun ⟨inst, _, hmul⟩ ↦ ?_, fun ⟨e₀, _, huniq⟩ ↦ ?_⟩
  · have hm : ∀ a b : S, InverseSemigroup.toSemigroup.mul a b = inst.mul a b := fun a b ↦ by
      change (InverseSemigroup.toSemigroup (S := S)).mul a b = inst.toSemigroup.mul a b
      rw [hmul]
    refine ⟨inst.one, ?_, fun e he ↦ ?_⟩
    · change InverseSemigroup.toSemigroup.mul inst.one inst.one = inst.one
      rw [hm]
      exact @mul_one S inst.toMulOneClass inst.one
    · have hee : inst.mul e e = e := (hm e e).symm.trans he
      calc e = inst.mul inst.one e := (@one_mul S inst.toMulOneClass e).symm
        _ = inst.mul (inst.mul (inst.inv e) e) e := by
            rw [show inst.one = inst.mul (inst.inv e) e from
              (@inv_mul_cancel S inst.toGroup e).symm]
        _ = inst.mul (inst.inv e) (inst.mul e e) := @mul_assoc S inst.toSemigroup _ _ _
        _ = inst.mul (inst.inv e) e := by rw [hee]
        _ = inst.one := @inv_mul_cancel S inst.toGroup e
  · have hNE : Nonempty S := ⟨e₀⟩
    have hSub : (InverseSemigroup.idempotents S).Subsingleton :=
      fun a ha b hb ↦ (huniq a ha).trans (huniq b hb).symm
    exact ⟨skewLeftBraceOfSubsingletonIdempotents hSub, rfl, rfl⟩

end SkewLeftBraceUpgrade

/-! ### 2. Opposite Trivial Dual Weak Brace on a Clifford Semigroup -/

section OppositeTrivialDualWeakBrace
variable {S : Type*} [InverseSemigroup S]

/-- Underlying coordinate formula $(x + y) = y \cdot x$ for addition on
`WeakBrace.AddOp (TrivialDualWeakBrace S)`. -/
@[simp, grind =]
theorem trivialDualWeakBrace_val_val_add_op
    (x y : WeakBrace.AddOp (TrivialDualWeakBrace S)) :
    (x + y).val.val = y.val.val * x.val.val := by rfl

/-- Underlying coordinate formula $(x \cdot y) = x \cdot y$ for multiplication on
`WeakBrace.AddOp (TrivialDualWeakBrace S)`. -/
@[simp, grind =]
theorem trivialDualWeakBrace_val_val_mul_op
    (x y : WeakBrace.AddOp (TrivialDualWeakBrace S)) :
    (x * y).val.val = x.val.val * y.val.val := by rfl

/-- Any Clifford semigroup $(S, \cdot)$ determines a second trivial dual weak brace on
`WeakBrace.AddOp (TrivialDualWeakBrace S)` with reversed addition $x + y = y \cdot x$ and
unchanged multiplication $x \cdot y$ (`arXiv:2512.04215v2`, line 374). -/
@[instance_reducible]
def dualWeakBraceOp (hC : Semigroup.IsCliffordSemigroup S) :
    DualWeakBrace (WeakBrace.AddOp (TrivialDualWeakBrace S)) :=
  @WeakBrace.AddOp.instDualWeakBrace (TrivialDualWeakBrace S)
    (TrivialDualWeakBrace.dualWeakBrace hC)

end OppositeTrivialDualWeakBrace

/-! ### 3. Theorem 1.2: Quasi Bijectivity of Weak Brace Solutions and Skew Brace Specialization -/

section QuasiBijectiveBraidSolution
variable {S : Type*} [WeakBrace S]

/-- For every weak brace $S$, the map `WeakBrace.toBraidSolution S` is a set-theoretic solution of
the Yang--Baxter equation. -/
theorem isYBESolution_toBraidSolution :
    IsYBESolution (WeakBrace.toBraidSolution S) :=
  WeakBrace.isYBESolution_toBraidSolution

/-- For every weak brace $S$, the opposite braid solution `WeakBrace.toBraidSolutionOp S` is the
commuting relative inverse of `WeakBrace.toBraidSolution S`:
$r_S \circ r_S^{\mathrm{op}} \circ r_S = r_S$,
$r_S^{\mathrm{op}} \circ r_S \circ r_S^{\mathrm{op}} = r_S^{\mathrm{op}}$, and
$r_S \circ r_S^{\mathrm{op}} = r_S^{\mathrm{op}} \circ r_S$. -/
theorem isRelInv_toBraidSolution_op :
    Function.IsRelInv (WeakBrace.toBraidSolution S) (WeakBrace.toBraidSolutionOp S) :=
  WeakBrace.isRelInv_toBraidSolution_toBraidSolutionOp S

/-- In any weak brace $S$, `Function.relInv (WeakBrace.toBraidSolution S)` equals
`WeakBrace.toBraidSolutionOp S`. -/
theorem relInv_toBraidSolution :
    Function.relInv (WeakBrace.toBraidSolution S) = WeakBrace.toBraidSolutionOp S :=
  (isRelInv_toBraidSolution_op (S := S)).eq_relInv.symm

/-- For every weak brace $S$ (not necessarily dual), the associated Yang--Baxter solution
`WeakBrace.toBraidSolution S` is quasi bijective with relative inverse
`WeakBrace.toBraidSolutionOp S`. -/
theorem isQuasiBijective_toBraidSolution :
    IsQuasiBijective (WeakBrace.toBraidSolution S) :=
  (isQuasiBijective_iff _).mpr ⟨WeakBrace.isYBESolution_toBraidSolution,
    WeakBrace.toBraidSolutionOp S, WeakBrace.isYBESolution_toBraidSolutionOp,
    isRelInv_toBraidSolution_op⟩

end QuasiBijectiveBraidSolution

section SkewBraceBraidSolution
variable {A : Type*} [SkewLeftBrace A]

/-- On `SkewLeftBraceAsWeakBrace A`, `WeakBrace.toBraidSolutionOp` is a left inverse to
`WeakBrace.toBraidSolution`. -/
theorem skewBrace_leftInverse_toBraidSolutionOp :
    Function.LeftInverse
      (WeakBrace.toBraidSolutionOp (SkewLeftBraceAsWeakBrace A))
      (WeakBrace.toBraidSolution (SkewLeftBraceAsWeakBrace A)) := by
  rintro ⟨a, b⟩
  rw [WeakBrace.toBraidSolutionOp_comp_toBraidSolution]
  refine Prod.ext (SkewLeftBraceAsWeakBrace.ext (mul_inv_cancel_right a.val b.val))
    (SkewLeftBraceAsWeakBrace.ext ?_)
  change a.val⁻¹ * a.val * b.val = b.val
  rw [inv_mul_cancel, one_mul]

/-- On `SkewLeftBraceAsWeakBrace A`, `WeakBrace.toBraidSolutionOp` is a right inverse to
`WeakBrace.toBraidSolution`. -/
theorem skewBrace_rightInverse_toBraidSolutionOp :
    Function.RightInverse
      (WeakBrace.toBraidSolutionOp (SkewLeftBraceAsWeakBrace A))
      (WeakBrace.toBraidSolution (SkewLeftBraceAsWeakBrace A)) := by
  rintro ⟨a, b⟩
  rw [WeakBrace.toBraidSolution_comp_toBraidSolutionOp]
  refine Prod.ext (SkewLeftBraceAsWeakBrace.ext (mul_inv_cancel_right a.val b.val))
    (SkewLeftBraceAsWeakBrace.ext ?_)
  change a.val⁻¹ * a.val * b.val = b.val
  rw [inv_mul_cancel, one_mul]

/-- On `SkewLeftBraceAsWeakBrace A`, `WeakBrace.toBraidSolution` is bijective with two-sided
inverse `WeakBrace.toBraidSolutionOp` (`arXiv:2512.04215v2`, line 414). -/
theorem skewBrace_bijective_toBraidSolution :
    Function.Bijective (WeakBrace.toBraidSolution (SkewLeftBraceAsWeakBrace A)) :=
  ⟨skewBrace_leftInverse_toBraidSolutionOp.injective,
    skewBrace_rightInverse_toBraidSolutionOp.surjective⟩

local instance instNonemptySkewLeftBraceAsWeakBrace :
    Nonempty (SkewLeftBraceAsWeakBrace A) := ⟨⟨0⟩⟩

/-- On `SkewLeftBraceAsWeakBrace A`, the set-theoretic inverse `Function.invFun` of
`WeakBrace.toBraidSolution` equals `WeakBrace.toBraidSolutionOp` ($r^{-1} = r^{\mathrm{op}}$,
`arXiv:2512.04215v2`, line 414). -/
theorem skewBrace_invFun_toBraidSolution :
    Function.invFun (WeakBrace.toBraidSolution (SkewLeftBraceAsWeakBrace A)) =
      WeakBrace.toBraidSolutionOp (SkewLeftBraceAsWeakBrace A) := by
  rw [← (Function.HasRelInv.of_bijective (skewBrace_bijective_toBraidSolution (A := A))).2.2,
    relInv_toBraidSolution]

/-- On `SkewLeftBraceAsWeakBrace A`, `WeakBrace.toBraidSolution` is a non-degenerate set-theoretic
solution of the Yang--Baxter equation (`arXiv:2512.04215v2`, line 414). -/
theorem skewBrace_isNondegenerateYBESolution_toBraidSolution :
    IsNondegenerateYBESolution (WeakBrace.toBraidSolution (SkewLeftBraceAsWeakBrace A)) := by
  refine ⟨WeakBrace.isYBESolution_toBraidSolution, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [WeakBrace.ybeLeft_toBraidSolution]
    refine ⟨Function.LeftInverse.injective (g := WeakBrace.lambdaFun (star x)) fun b ↦ ?_,
      Function.RightInverse.surjective (g := WeakBrace.lambdaFun (star x)) fun b ↦ ?_⟩
    · exact SkewLeftBraceAsWeakBrace.ext <| by
        rw [SkewLeftBraceAsWeakBrace.val_lambdaFun, SkewLeftBraceAsWeakBrace.val_lambdaFun,
          SkewLeftBraceAsWeakBrace.val_star, ← SkewLeftBrace.lambdaFun_mul, inv_mul_cancel,
          SkewLeftBrace.lambdaFun_one]
    · exact SkewLeftBraceAsWeakBrace.ext <| by
        rw [SkewLeftBraceAsWeakBrace.val_lambdaFun, SkewLeftBraceAsWeakBrace.val_lambdaFun,
          SkewLeftBraceAsWeakBrace.val_star, ← SkewLeftBrace.lambdaFun_mul, mul_inv_cancel,
          SkewLeftBrace.lambdaFun_one]
  · rw [WeakBrace.ybeRight_toBraidSolution]
    refine ⟨Function.LeftInverse.injective (g := WeakBrace.rhoFun (star y)) fun a ↦ ?_,
      Function.RightInverse.surjective (g := WeakBrace.rhoFun (star y)) fun a ↦ ?_⟩
    · exact SkewLeftBraceAsWeakBrace.ext <| by
        rw [SkewLeftBraceAsWeakBrace.val_rhoFun, SkewLeftBraceAsWeakBrace.val_rhoFun,
          SkewLeftBraceAsWeakBrace.val_star, SkewLeftBrace.rhoFun_inv_rhoFun]
    · exact SkewLeftBraceAsWeakBrace.ext <| by
        rw [SkewLeftBraceAsWeakBrace.val_rhoFun, SkewLeftBraceAsWeakBrace.val_rhoFun,
          SkewLeftBraceAsWeakBrace.val_star, SkewLeftBrace.rhoFun_rhoFun_inv]

end SkewBraceBraidSolution

/-! ### 4. Proposition 1.3 & Corollary 1.4: Clifford Subsemigroups and Range Bijections -/

section IdempotentsAndRangeBijOn
variable {S : Type*} [DualWeakBrace S]

variable (S) in
/-- In any dual weak brace $S$, $\Lambda(S) = \{\lambda_x \mid x \in S\}$ is a Clifford
subsemigroup of $S^S$. -/
theorem isClifford_lambdaSubsemigroup :
    Semigroup.IsCliffordSemigroup (DualWeakBrace.LambdaSubsemigroup S) :=
  DualWeakBrace.isCliffordSemigroup_lambdaSubsemigroup

/-- An element of `DualWeakBrace.LambdaSubsemigroup S` is idempotent if and only if it is of the
form $\lambda_e$ for some idempotent $e \in E(S)$ (Proposition 1.3, line 425). -/
theorem mem_idempotents_lambdaSubsemigroup_iff {f : DualWeakBrace.LambdaSubsemigroup S} :
    f ∈ InverseSemigroup.idempotents (DualWeakBrace.LambdaSubsemigroup S) ↔
      ∃ e ∈ InverseSemigroup.idempotents S,
        f = ⟨WeakBrace.lambdaFun e, ⟨e, rfl⟩⟩ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rcases f with ⟨_, a, rfl⟩
    have hsq : WeakBrace.lambdaFun a ∘ WeakBrace.lambdaFun a = WeakBrace.lambdaFun a :=
      congrArg Subtype.val (InverseSemigroup.mem_idempotents_iff.mp hf)
    have ha_eq : WeakBrace.lambdaFun a = WeakBrace.lambdaFun (DualWeakBrace.idem a) := by
      calc WeakBrace.lambdaFun a
          = (WeakBrace.lambdaFun a ∘ WeakBrace.lambdaFun (star a)) ∘ WeakBrace.lambdaFun a :=
            (DualWeakBrace.lambdaFun_comp_star_comp_self a).symm
        _ = WeakBrace.lambdaFun (star a) ∘ (WeakBrace.lambdaFun a ∘ WeakBrace.lambdaFun a) := by
            rw [DualWeakBrace.lambdaFun_comp_star_eq, Function.comp_assoc]
        _ = WeakBrace.lambdaFun (star a) ∘ WeakBrace.lambdaFun a := by rw [hsq]
        _ = WeakBrace.lambdaFun (DualWeakBrace.idem a) := by
            funext z
            change WeakBrace.lambdaFun (star a) (WeakBrace.lambdaFun a z) = _
            rw [← WeakBrace.lambdaFun_mul, ← DualWeakBrace.idem_eq_star_mul]
    exact ⟨DualWeakBrace.idem a, DualWeakBrace.idem_mem_idempotents a, Subtype.ext ha_eq⟩
  · rintro ⟨e, he, rfl⟩
    rw [InverseSemigroup.mem_idempotents_iff]
    refine Subtype.ext (funext fun z ↦ ?_)
    change WeakBrace.lambdaFun e (WeakBrace.lambdaFun e z) = WeakBrace.lambdaFun e z
    rw [← WeakBrace.lambdaFun_mul, InverseSemigroup.mem_idempotents_iff.mp he]

variable (S) in
/-- Explicit description $E(\Lambda(S)) = \{\lambda_e \mid e \in E(S)\}$ of the idempotents of
`DualWeakBrace.LambdaSubsemigroup S` (Proposition 1.3, line 425). -/
theorem idempotents_lambdaSubsemigroup :
    InverseSemigroup.idempotents (DualWeakBrace.LambdaSubsemigroup S) =
      {f : DualWeakBrace.LambdaSubsemigroup S |
        ∃ e ∈ InverseSemigroup.idempotents S,
          f = ⟨WeakBrace.lambdaFun e, ⟨e, rfl⟩⟩} :=
  Set.ext fun _ ↦ mem_idempotents_lambdaSubsemigroup_iff

variable (S) in
/-- In any dual weak brace $S$, $\varrho(S) = \{\rho_x \mid x \in S\}$ is a Clifford subsemigroup
of $S^S$. -/
theorem isClifford_rhoSubsemigroup :
    Semigroup.IsCliffordSemigroup (DualWeakBrace.RhoSubsemigroup S) :=
  DualWeakBrace.isCliffordSemigroup_rhoSubsemigroup

/-- An element of `DualWeakBrace.RhoSubsemigroup S` is idempotent if and only if it is of the form
$\rho_e$ for some idempotent $e \in E(S)$ (Proposition 1.3, line 430). -/
theorem mem_idempotents_rhoSubsemigroup_iff {f : DualWeakBrace.RhoSubsemigroup S} :
    f ∈ InverseSemigroup.idempotents (DualWeakBrace.RhoSubsemigroup S) ↔
      ∃ e ∈ InverseSemigroup.idempotents S,
        f = ⟨WeakBrace.rhoFun e, ⟨e, rfl⟩⟩ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rcases f with ⟨_, a, rfl⟩
    have hsq : WeakBrace.rhoFun a ∘ WeakBrace.rhoFun a = WeakBrace.rhoFun a :=
      congrArg Subtype.val (InverseSemigroup.mem_idempotents_iff.mp hf)
    have ha_eq : WeakBrace.rhoFun a = WeakBrace.rhoFun (DualWeakBrace.idem a) := by
      calc WeakBrace.rhoFun a
          = (WeakBrace.rhoFun a ∘ WeakBrace.rhoFun (star a)) ∘ WeakBrace.rhoFun a :=
            (DualWeakBrace.rhoFun_comp_star_comp_self a).symm
        _ = WeakBrace.rhoFun (star a) ∘ (WeakBrace.rhoFun a ∘ WeakBrace.rhoFun a) := by
            rw [DualWeakBrace.rhoFun_comp_star_eq, Function.comp_assoc]
        _ = WeakBrace.rhoFun (star a) ∘ WeakBrace.rhoFun a := by rw [hsq]
        _ = WeakBrace.rhoFun (DualWeakBrace.idem a) := by
            funext z
            change WeakBrace.rhoFun (star a) (WeakBrace.rhoFun a z) = _
            rw [← WeakBrace.rhoFun_mul, ← DualWeakBrace.idem_def]
    exact ⟨DualWeakBrace.idem a, DualWeakBrace.idem_mem_idempotents a, Subtype.ext ha_eq⟩
  · rintro ⟨e, he, rfl⟩
    rw [InverseSemigroup.mem_idempotents_iff]
    refine Subtype.ext (funext fun z ↦ ?_)
    change WeakBrace.rhoFun e (WeakBrace.rhoFun e z) = WeakBrace.rhoFun e z
    rw [← WeakBrace.rhoFun_mul, InverseSemigroup.mem_idempotents_iff.mp he]

variable (S) in
/-- Explicit description $E(\varrho(S)) = \{\rho_e \mid e \in E(S)\}$ of the idempotents of
`DualWeakBrace.RhoSubsemigroup S` (Proposition 1.3, line 430). -/
theorem idempotents_rhoSubsemigroup :
    InverseSemigroup.idempotents (DualWeakBrace.RhoSubsemigroup S) =
      {f : DualWeakBrace.RhoSubsemigroup S |
        ∃ e ∈ InverseSemigroup.idempotents S,
          f = ⟨WeakBrace.rhoFun e, ⟨e, rfl⟩⟩} :=
  Set.ext fun _ ↦ mem_idempotents_rhoSubsemigroup_iff

/-- In any dual weak brace $S$ (finite or infinite), each $\lambda_x$ restricts to a bijection from
its range onto itself. -/
theorem bijOn_range_lambdaFun (x : S) :
    Set.BijOn (WeakBrace.lambdaFun x)
      (Set.range (WeakBrace.lambdaFun x)) (Set.range (WeakBrace.lambdaFun x)) :=
  (DualWeakBrace.hasRelInv_lambdaFun x).bijective_restrict_range

/-- In any dual weak brace $S$ (finite or infinite), each $\rho_x$ restricts to a bijection from
its range onto itself. -/
theorem bijOn_range_rhoFun (x : S) :
    Set.BijOn (WeakBrace.rhoFun x)
      (Set.range (WeakBrace.rhoFun x)) (Set.range (WeakBrace.rhoFun x)) :=
  (DualWeakBrace.hasRelInv_rhoFun x).bijective_restrict_range

/-- Finite-carrier proof of Corollary 1.4: in a finite dual weak
brace $S$, injectivity of $\lambda_x$ on $\mathrm{range}(\lambda_x)$ gives bijectivity via
`Finite.injective_iff_surjective`. -/
theorem bijOn_range_lambdaFun_of_finite [Finite S] (x : S) :
    Set.BijOn (WeakBrace.lambdaFun x)
      (Set.range (WeakBrace.lambdaFun x)) (Set.range (WeakBrace.lambdaFun x)) := by
  have hinj := (bijOn_range_lambdaFun x).injOn
  let f : Set.range (WeakBrace.lambdaFun x) → Set.range (WeakBrace.lambdaFun x) :=
    fun y ↦ ⟨WeakBrace.lambdaFun x y.val, y.val, rfl⟩
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp
    fun y₁ y₂ h ↦ Subtype.ext (hinj y₁.2 y₂.2 (congrArg Subtype.val h))
  refine ⟨fun y _ ↦ ⟨y, rfl⟩, hinj, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hf_surj ⟨y, hy⟩
  exact ⟨z.val, z.2, congrArg Subtype.val hz⟩

/-- Finite-carrier proof of Corollary 1.4: in a finite dual weak
brace $S$, injectivity of $\rho_x$ on $\mathrm{range}(\rho_x)$ gives bijectivity via
`Finite.injective_iff_surjective`. -/
theorem bijOn_range_rhoFun_of_finite [Finite S] (x : S) :
    Set.BijOn (WeakBrace.rhoFun x)
      (Set.range (WeakBrace.rhoFun x)) (Set.range (WeakBrace.rhoFun x)) := by
  have hinj := (bijOn_range_rhoFun x).injOn
  let f : Set.range (WeakBrace.rhoFun x) → Set.range (WeakBrace.rhoFun x) :=
    fun y ↦ ⟨WeakBrace.rhoFun x y.val, y.val, rfl⟩
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp
    fun y₁ y₂ h ↦ Subtype.ext (hinj y₁.2 y₂.2 (congrArg Subtype.val h))
  refine ⟨fun y _ ↦ ⟨y, rfl⟩, hinj, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hf_surj ⟨y, hy⟩
  exact ⟨z.val, z.2, congrArg Subtype.val hz⟩

end IdempotentsAndRangeBijOn

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section SanityWitness

/-- Non-degenerate intended-domain witness on `SkewLeftBraceAsWeakBrace ZMod4LeftBrace`: a finite
nontrivial non-trivial-action skew left brace of order $4$ whose weak-brace braid solution is quasi
bijective, bijective with inverse $r^{\mathrm{op}}$, and non-degenerate. -/
theorem exists_nontrivial_skewBrace_weakBrace_witness :
    ∃ (S : Type) (_ : DualWeakBrace S) (_ : Nonempty S) (_ : Finite S),
      Nontrivial S ∧
      (InverseSemigroup.idempotents S).Subsingleton ∧
      (∃ x y : S, x * y ≠ x + y) ∧
      IsQuasiBijective (WeakBrace.toBraidSolution S) ∧
      IsNondegenerateYBESolution (WeakBrace.toBraidSolution S) ∧
      Function.Bijective (WeakBrace.toBraidSolution S) ∧
      Function.invFun (WeakBrace.toBraidSolution S) = WeakBrace.toBraidSolutionOp S := by
  let S := SkewLeftBraceAsWeakBrace ZMod4LeftBrace
  have hFin : Finite S := Finite.of_equiv ZMod4LeftBrace (SkewLeftBraceAsWeakBrace.equiv _).symm
  have hSub : (InverseSemigroup.idempotents S).Subsingleton := by
    rintro ⟨a⟩ ha ⟨b⟩ hb
    have ha1 : a = 1 := mul_left_cancel ((congrArg SkewLeftBraceAsWeakBrace.val ha).trans
      (mul_one a).symm)
    have hb1 : b = 1 := mul_left_cancel ((congrArg SkewLeftBraceAsWeakBrace.val hb).trans
      (mul_one b).symm)
    exact SkewLeftBraceAsWeakBrace.ext (ha1.trans hb1.symm)
  refine ⟨S, inferInstance, ⟨⟨0⟩⟩, hFin, inferInstance, hSub,
    ⟨⟨ZMod4LeftBrace.mk 1⟩, ⟨ZMod4LeftBrace.mk 1⟩, fun h ↦ by
      have hv := congrArg (fun x : S ↦ x.val.val) h
      rw [SkewLeftBraceAsWeakBrace.val_mul, SkewLeftBraceAsWeakBrace.val_add,
        ZMod4LeftBrace.val_mul, ZMod4LeftBrace.val_add] at hv
      revert hv; decide⟩,
    isQuasiBijective_toBraidSolution,
    skewBrace_isNondegenerateYBESolution_toBraidSolution,
    skewBrace_bijective_toBraidSolution,
    skewBrace_invFun_toBraidSolution (A := ZMod4LeftBrace)⟩

end SanityWitness

end Papers.arxiv_2512_04215
