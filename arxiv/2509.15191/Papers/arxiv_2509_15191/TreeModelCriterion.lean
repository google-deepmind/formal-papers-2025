module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.Defs

/-!
# Sufficient Tree-Like Criterion for Models of $\mathsf{Q} + \Theta$

This module formalizes the sufficient criterion of `arXiv:2509.15191v1`
(`cantor_robinson.tex`, lines 655–935, Theorem 5) ensuring that a
model $\mathcal{M}$ of Robinson's arithmetic $\mathsf{Q}$ satisfies the pairing injectivity axiom
$\Theta$:

1. **Plus-term iteration and acyclicity consequences** (`cantor_robinson.tex`, lines 677–695):
   iterated right-addition terms in `binMagmaLang`, non-standard addition irreflexivity
   `qAdd_ne_left_of_notMem_stdPart` and `qAdd_ne_right_of_notMem_stdPart`, the intermediate claim
   `qSucc_iterate_ne_self` showing $(\mathrm{S}^{\mathcal{M}})^k g \neq g$ for all $k > 0$ and
   $g \in M$, and exponent injectivity `qSucc_iterate_injective_exponent`.
2. **Non-standard square decomposition and pairing standardness** (`cantor_robinson.tex`,
   lines 710–736): `qMul_qPred_two_notMem_stdPart`, `qMul_self_eq_qAdd_qPred_two`, and
   `qPair_mem_stdPart_iff`.
3. **Tree-like model criterion for $\Theta$** (`cantor_robinson.tex`, lines 655–935):
   Cases (I), (II), (IIIa), and (IIIb) establishing `qPair_injective_of_treeModel`,
   `models_thetaSentence_of_treeModel`, `models_qThetaTheory_of_treeModel`, and the standard-model
   instantiation `stdNat_models_qThetaTheory_via_treeModel`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-!
## Iterated Addition Terms and the Non-Fixed-Point Claim for Successor
-/

/-- Left-associated binary-magma term $(((\dots(x_0 + x_1) + \dots) + x_1))$ with $m + 1$
occurrences of the binary operation symbol and variables $x_0, x_1$. -/
private def leftAddIterTerm : ℕ → binMagmaLang.Term (Fin 2)
  | 0 => binOpTerm (Term.var 0) (Term.var 1)
  | m + 1 => binOpTerm (leftAddIterTerm m) (Term.var 1)

private theorem leftAddIterTerm_ne_var (m : ℕ) (j : Fin 2) :
    leftAddIterTerm m ≠ Term.var j := by
  cases m <;> simp [leftAddIterTerm, binOpTerm_def]

private theorem zero_mem_varFinset_leftAddIterTerm (m : ℕ) :
    (0 : Fin 2) ∈ (leftAddIterTerm m).varFinset := by
  induction m with
  | zero => simp [leftAddIterTerm]
  | succ m ih => simp [leftAddIterTerm, ih]

private theorem one_mem_varFinset_leftAddIterTerm (m : ℕ) :
    (1 : Fin 2) ∈ (leftAddIterTerm m).varFinset := by
  cases m <;> simp [leftAddIterTerm]

private theorem isNonVarFullTerm_leftAddIterTerm (m : ℕ) :
    IsNonVarFullTerm (leftAddIterTerm m) := by
  rw [isNonVarFullTerm_iff]
  refine ⟨leftAddIterTerm_ne_var m, fun j ↦ ?_⟩
  rcases j with ⟨_ | _ | j, hj⟩
  · exact zero_mem_varFinset_leftAddIterTerm m
  · exact one_mem_varFinset_leftAddIterTerm m
  · omega

private theorem realize_leftAddIterTerm_coe {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (u g : ↥(stdPart M)ᶜ) (m : ℕ) :
    (@Term.realize binMagmaLang (↥(stdPart M)ᶜ)
      (mkBinMagmaStructure (fun x y : ↥(stdPart M)ᶜ ↦
        ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
      _ ![u, g] (leftAddIterTerm m)).1 =
      (fun z ↦ qAdd M z g.1)^[m + 1] u.1 := by
  induction m with
  | zero =>
    simp [leftAddIterTerm]
  | succ m ih =>
    rw [leftAddIterTerm, realize_binOpTerm]
    simp only [Term.realize_var, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [ih, ← Function.iterate_succ_apply' (fun z ↦ qAdd M z g.1) (m + 1) u.1]

/-- In any model of $\mathsf{Q}$, multiplying $x$ on the right by $(\mathrm{S}^{\mathcal{M}})^k y$
adds $x$ on the right $k$ times to $x \times^{\mathcal{M}} y$. -/
theorem qMul_qSucc_iterate_right {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (x y : M) (k : ℕ) :
    qMul M x ((qSucc M)^[k] y) = (fun z ↦ qAdd M z x)^[k] (qMul M x y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', qMul_qSucc, ih, Function.iterate_succ_apply']

/-- Under acyclicity of $+^{\mathcal{M}}$ on $M \setminus \mathbb{N}$, adding two non-standard
elements never yields the left summand. -/
theorem qAdd_ne_left_of_notMem_stdPart {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {u v : M} (hu : u ∉ stdPart M) (hv : v ∉ stdPart M) :
    qAdd M u v ≠ u := by
  intro heq
  rw [isAcyclicBinOp_iff] at h_acyc
  have hne := h_acyc 1 (leftAddIterTerm 0) (isNonVarFullTerm_leftAddIterTerm 0)
    ![⟨u, hu⟩, ⟨v, hv⟩] 0
  apply hne
  apply Subtype.ext
  simpa using (realize_leftAddIterTerm_coe (M := M) ⟨u, hu⟩ ⟨v, hv⟩ 0).trans heq

/-- Under acyclicity of $+^{\mathcal{M}}$ on $M \setminus \mathbb{N}$, adding two non-standard
elements never yields the right summand. -/
theorem qAdd_ne_right_of_notMem_stdPart {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {u v : M} (hu : u ∉ stdPart M) (hv : v ∉ stdPart M) :
    qAdd M u v ≠ v := by
  intro heq
  rw [isAcyclicBinOp_iff] at h_acyc
  have hne := h_acyc 1 (leftAddIterTerm 0) (isNonVarFullTerm_leftAddIterTerm 0)
    ![⟨u, hu⟩, ⟨v, hv⟩] 1
  apply hne
  apply Subtype.ext
  simpa using (realize_leftAddIterTerm_coe (M := M) ⟨u, hu⟩ ⟨v, hv⟩ 0).trans heq

private theorem qSucc_iterate_natEmbed {M : Type*} [robinsonLang.Structure M]
    (n k : ℕ) : (qSucc M)^[k] (natEmbed M n) = natEmbed M (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← natEmbed_succ, Nat.add_assoc]

/-- In any model $\mathcal{M} \models \mathsf{Q}$ whose non-standard addition is acyclic,
no positive iterate of $\mathrm{S}^{\mathcal{M}}$ has a fixed point:
$\forall x \, [(\mathrm{S}^{\mathcal{M}})^k x \neq x]$ for every $0 < k < \omega$. -/
theorem qSucc_iterate_ne_self {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {k : ℕ} (hk : 0 < k) (g : M) :
    (qSucc M)^[k] g ≠ g := by
  intro hfix
  by_cases hg : g ∈ stdPart M
  · rcases mem_stdPart_iff.mp hg with ⟨n, rfl⟩
    rw [qSucc_iterate_natEmbed] at hfix
    have hnk : n + k = n := natEmbed_injective M hfix
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hg0 : g ≠ qZero M := ne_qZero_of_notMem_stdPart hg
    have hgg : qMul M g g ∉ stdPart M := qMul_notMem_stdPart_of_ne_qZero hg hg0
    have hmul : (fun z ↦ qAdd M z g)^[m + 1] (qMul M g g) = qMul M g g := by
      rw [← qMul_qSucc_iterate_right, hfix]
    rw [isAcyclicBinOp_iff] at h_acyc
    have hne := h_acyc 1 (leftAddIterTerm m) (isNonVarFullTerm_leftAddIterTerm m)
      ![⟨qMul M g g, hgg⟩, ⟨g, hg⟩] 0
    apply hne
    apply Subtype.ext
    simpa using (realize_leftAddIterTerm_coe (M := M) ⟨qMul M g g, hgg⟩ ⟨g, hg⟩ m).trans hmul

/-- Under acyclicity of non-standard addition in $\mathcal{M} \models \mathsf{Q}$,
iterates of $\mathrm{S}^{\mathcal{M}}$ at any base point $g \in M$ are injective in the
exponent. -/
theorem qSucc_iterate_injective_exponent {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {g : M} {m n : ℕ} (h : (qSucc M)^[m] g = (qSucc M)^[n] g) :
    m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ n = m + d := ⟨n - m, by omega, by omega⟩
    rw [Function.iterate_add_apply] at h
    have hfix : (qSucc M)^[d] g = g := ((qSucc_injective M).iterate m) h.symm
    exact absurd hfix (qSucc_iterate_ne_self h_acyc hd g)
  · rfl
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 0 < d ∧ m = n + d := ⟨m - n, by omega, by omega⟩
    rw [Function.iterate_add_apply] at h
    have hfix : (qSucc M)^[d] g = g := ((qSucc_injective M).iterate n) h
    exact absurd hfix (qSucc_iterate_ne_self h_acyc hd g)

/-!
## Decomposition of Non-Standard Squares and Standardness of Pairs
-/

/-- For any non-standard element $w \in M \setminus \mathbb{N}$ in a model of $\mathsf{Q}$,
the element $w_0 := w \times^{\mathcal{M}} (\mathrm{P}^{\mathcal{M}})^2 w$ is also
non-standard. -/
theorem qMul_qPred_two_notMem_stdPart {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {w : M} (hw : w ∉ stdPart M) :
    qMul M w ((qPred M)^[2] w) ∉ stdPart M :=
  qMul_notMem_stdPart_of_ne_qZero hw
    (ne_qZero_of_notMem_stdPart (notMem_stdPart_qPred_iterate hw 2))

/-- Decomposition $w^2 = (w_0 +^{\mathcal{M}} w) +^{\mathcal{M}} w$ with
$w_0 = w \times^{\mathcal{M}} (\mathrm{P}^{\mathcal{M}})^2 w$ for every non-standard element
$w \in M \setminus \mathbb{N}$ in a model of $\mathsf{Q}$. -/
theorem qMul_self_eq_qAdd_qPred_two {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {w : M} (hw : w ∉ stdPart M) :
    qMul M w w = qAdd M (qAdd M (qMul M w ((qPred M)^[2] w)) w) w := by
  calc
    qMul M w w = qMul M w ((qSucc M)^[2] ((qPred M)^[2] w)) := by
      rw [qSucc_iterate_qPred_iterate hw 2]
    _ = qMul M w (qSucc M (qSucc M ((qPred M)^[2] w))) := rfl
    _ = qAdd M (qAdd M (qMul M w ((qPred M)^[2] w)) w) w := by
      rw [qMul_qSucc, qMul_qSucc]

/-- In any model of $\mathsf{Q}$, a quadratic pair $\pi(x, y)$ belongs to the standard part
$\mathbb{N}$ if and only if both coordinates $x$ and $y$ belong to $\mathbb{N}$. -/
theorem qPair_mem_stdPart_iff {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x y : M} :
    qPair M x y ∈ stdPart M ↔ x ∈ stdPart M ∧ y ∈ stdPart M := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · by_contra hnot
    have hxy : qAdd M x y ∉ stdPart M := by
      by_cases hx : x ∈ stdPart M
      · have hy : y ∉ stdPart M := fun hy ↦ hnot ⟨hx, hy⟩
        exact qAdd_notMem_stdPart_right hy
      · exact qAdd_notMem_stdPart_left hx
    have hsq : qMul M (qAdd M x y) (qAdd M x y) ∉ stdPart M :=
      qMul_notMem_stdPart_of_ne_qZero hxy (ne_qZero_of_notMem_stdPart hxy)
    have hp_not : qPair M x y ∉ stdPart M := by
      rw [qPair_apply]
      exact qAdd_notMem_stdPart_left hsq
    exact hp_not hp
  · rintro ⟨hx, hy⟩
    rcases mem_stdPart_iff.mp hx with ⟨m, rfl⟩
    rcases mem_stdPart_iff.mp hy with ⟨n, rfl⟩
    rw [qPair_natEmbed]
    exact natEmbed_mem_stdPart M _

/-- Negated characterization of standardness for quadratic pairs $\pi(x, y)$ in models of
$\mathsf{Q}$. -/
theorem qPair_notMem_stdPart_iff {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x y : M} :
    qPair M x y ∉ stdPart M ↔ x ∉ stdPart M ∨ y ∉ stdPart M := by
  rw [qPair_mem_stdPart_iff, not_and_or]

/-!
## Proof of the Tree-Like Model Criterion (Cases I, II, IIIa, and IIIb)
-/

private theorem qAdd_natEmbed_left_of_notMem_stdPart {M : Type*} [robinsonLang.Structure M]
    [M ⊨ qTheory]
    (h_comm_std : ∀ (m : ℕ) ⦃w : M⦄, w ∉ stdPart M →
      qAdd M (natEmbed M m) w = qAdd M w (natEmbed M m))
    (n : ℕ) {w : M} (hw : w ∉ stdPart M) :
    qAdd M (natEmbed M n) w = (qSucc M)^[n] w := by
  rw [h_comm_std n hw, qAdd_natEmbed_right]

private theorem qPair_natEmbed_left_decomp {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (n₀ : ℕ) {g₁ : M} (hg₁ : g₁ ∉ stdPart M) :
    let w := qAdd M (natEmbed M n₀) g₁
    let w₀ := qMul M w ((qPred M)^[2] w)
    qPair M (natEmbed M n₀) g₁ = qAdd M (qAdd M w₀ w) ((qSucc M)^[n₀] w) := by
  dsimp only
  set w := qAdd M (natEmbed M n₀) g₁
  have hw : w ∉ stdPart M := qAdd_notMem_stdPart_right hg₁
  rw [qPair_apply, qMul_self_eq_qAdd_qPred_two hw, qAdd_natEmbed_right,
    ← qAdd_qSucc_iterate_right]

private theorem qPair_case_one {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_inj : ∀ ⦃u₁ v₁ u₂ v₂ : M⦄,
      u₁ ∉ stdPart M → v₁ ∉ stdPart M → u₂ ∉ stdPart M → v₂ ∉ stdPart M →
        qAdd M u₁ v₁ = qAdd M u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    (h_comm_std : ∀ (m : ℕ) ⦃w : M⦄, w ∉ stdPart M →
      qAdd M (natEmbed M m) w = qAdd M w (natEmbed M m))
    {g₀ g₁ h₀ h₁ : M}
    (hg₀ : g₀ ∈ stdPart M) (hh₀ : h₀ ∈ stdPart M)
    (hg₁ : g₁ ∉ stdPart M) (hh₁ : h₁ ∉ stdPart M)
    (hp : qPair M g₀ g₁ = qPair M h₀ h₁) :
    g₀ = h₀ ∧ g₁ = h₁ := by
  rcases mem_stdPart_iff.mp hg₀ with ⟨n₀, rfl⟩
  rcases mem_stdPart_iff.mp hh₀ with ⟨m₀, rfl⟩
  set w := qAdd M (natEmbed M n₀) g₁
  set v := qAdd M (natEmbed M m₀) h₁
  have hw : w ∉ stdPart M := qAdd_notMem_stdPart_right hg₁
  have hv : v ∉ stdPart M := qAdd_notMem_stdPart_right hh₁
  set w₀ := qMul M w ((qPred M)^[2] w)
  set v₀ := qMul M v ((qPred M)^[2] v)
  have hw₀ : w₀ ∉ stdPart M := qMul_qPred_two_notMem_stdPart hw
  have hv₀ : v₀ ∉ stdPart M := qMul_qPred_two_notMem_stdPart hv
  have hp' : qAdd M (qAdd M w₀ w) ((qSucc M)^[n₀] w) =
      qAdd M (qAdd M v₀ v) ((qSucc M)^[m₀] v) := by
    calc
      qAdd M (qAdd M w₀ w) ((qSucc M)^[n₀] w)
          = qPair M (natEmbed M n₀) g₁ := (qPair_natEmbed_left_decomp n₀ hg₁).symm
      _ = qPair M (natEmbed M m₀) h₁ := hp
      _ = qAdd M (qAdd M v₀ v) ((qSucc M)^[m₀] v) := qPair_natEmbed_left_decomp m₀ hh₁
  obtain ⟨h_left, h_right⟩ := h_inj
    (qAdd_notMem_stdPart_right hw) ((notMem_stdPart_qSucc_iterate_iff n₀).mpr hw)
    (qAdd_notMem_stdPart_right hv) ((notMem_stdPart_qSucc_iterate_iff m₀).mpr hv) hp'
  have hwv : w = v := (h_inj hw₀ hw hv₀ hv h_left).2
  rw [hwv] at h_right
  have hnm : n₀ = m₀ := qSucc_iterate_injective_exponent h_acyc h_right
  subst hnm
  refine ⟨rfl, ?_⟩
  have h_iter : (qSucc M)^[n₀] g₁ = (qSucc M)^[n₀] h₁ := by
    calc
      (qSucc M)^[n₀] g₁ = w := (qAdd_natEmbed_left_of_notMem_stdPart h_comm_std n₀ hg₁).symm
      _ = v := hwv
      _ = (qSucc M)^[n₀] h₁ := qAdd_natEmbed_left_of_notMem_stdPart h_comm_std n₀ hh₁
  exact ((qSucc_injective M).iterate n₀) h_iter

private theorem not_qAdd_eq_of_natEmbed_of_notMem_stdPart {M : Type*} [robinsonLang.Structure M]
    [M ⊨ qTheory]
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {g₀ h₁ : M} (hg₀ : g₀ ∉ stdPart M) (n₁ : ℕ) (hh₁ : h₁ ∉ stdPart M) :
    qAdd M g₀ (natEmbed M n₁) ≠ qAdd M g₀ h₁ := by
  intro heq
  have hiter : (qSucc M)^[n₁] g₀ = (qSucc M)^[n₁] (qAdd M g₀ ((qPred M)^[n₁] h₁)) := by
    calc
      (qSucc M)^[n₁] g₀ = qAdd M g₀ (natEmbed M n₁) := (qAdd_natEmbed_right g₀ n₁).symm
      _ = qAdd M g₀ h₁ := heq
      _ = qAdd M g₀ ((qSucc M)^[n₁] ((qPred M)^[n₁] h₁)) := by
            rw [qSucc_iterate_qPred_iterate hh₁ n₁]
      _ = (qSucc M)^[n₁] (qAdd M g₀ ((qPred M)^[n₁] h₁)) :=
            qAdd_qSucc_iterate_right g₀ ((qPred M)^[n₁] h₁) n₁
  have hg₀_eq : g₀ = qAdd M g₀ ((qPred M)^[n₁] h₁) :=
    ((qSucc_injective M).iterate n₁) hiter
  exact qAdd_ne_left_of_notMem_stdPart h_acyc hg₀ (notMem_stdPart_qPred_iterate hh₁ n₁) hg₀_eq.symm

private theorem qPair_case_two {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_inj : ∀ ⦃u₁ v₁ u₂ v₂ : M⦄,
      u₁ ∉ stdPart M → v₁ ∉ stdPart M → u₂ ∉ stdPart M → v₂ ∉ stdPart M →
        qAdd M u₁ v₁ = qAdd M u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {g₀ g₁ h₀ h₁ : M}
    (hg₀ : g₀ ∉ stdPart M) (hh₀ : h₀ ∉ stdPart M)
    (hp : qPair M g₀ g₁ = qPair M h₀ h₁) :
    g₀ = h₀ ∧ g₁ = h₁ := by
  set w := qAdd M g₀ g₁
  set v := qAdd M h₀ h₁
  have hw : w ∉ stdPart M := qAdd_notMem_stdPart_left hg₀
  have hv : v ∉ stdPart M := qAdd_notMem_stdPart_left hh₀
  have hw2 : qMul M w w ∉ stdPart M :=
    qMul_notMem_stdPart_of_ne_qZero hw (ne_qZero_of_notMem_stdPart hw)
  have hv2 : qMul M v v ∉ stdPart M :=
    qMul_notMem_stdPart_of_ne_qZero hv (ne_qZero_of_notMem_stdPart hv)
  have hp' : qAdd M (qMul M w w) g₀ = qAdd M (qMul M v v) h₀ := by
    simpa only [qPair_apply] using hp
  obtain ⟨hw2_eq, hg₀h₀⟩ := h_inj hw2 hg₀ hv2 hh₀ hp'
  have hwv : w = v := by
    rw [qMul_self_eq_qAdd_qPred_two hw, qMul_self_eq_qAdd_qPred_two hv] at hw2_eq
    exact (h_inj (qAdd_notMem_stdPart_right hw) hw (qAdd_notMem_stdPart_right hv) hv hw2_eq).2
  have hstar : qAdd M g₀ g₁ = qAdd M g₀ h₁ := by
    calc
      qAdd M g₀ g₁ = w := rfl
      _ = v := hwv
      _ = qAdd M h₀ h₁ := rfl
      _ = qAdd M g₀ h₁ := by rw [hg₀h₀]
  refine ⟨hg₀h₀, ?_⟩
  by_cases hg₁ : g₁ ∈ stdPart M
  · rcases mem_stdPart_iff.mp hg₁ with ⟨n₁, rfl⟩
    by_cases hh₁ : h₁ ∈ stdPart M
    · rcases mem_stdPart_iff.mp hh₁ with ⟨m₁, rfl⟩
      rw [qAdd_natEmbed_right, qAdd_natEmbed_right] at hstar
      rw [qSucc_iterate_injective_exponent h_acyc hstar]
    · exact False.elim (not_qAdd_eq_of_natEmbed_of_notMem_stdPart h_acyc hg₀ n₁ hh₁ hstar)
  · by_cases hh₁ : h₁ ∈ stdPart M
    · rcases mem_stdPart_iff.mp hh₁ with ⟨m₁, rfl⟩
      exact False.elim (not_qAdd_eq_of_natEmbed_of_notMem_stdPart h_acyc hg₀ m₁ hg₁ hstar.symm)
    · exact (h_inj hg₀ hg₁ hg₀ hh₁ hstar).2

private theorem qPair_case_three_false {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_inj : ∀ ⦃u₁ v₁ u₂ v₂ : M⦄,
      u₁ ∉ stdPart M → v₁ ∉ stdPart M → u₂ ∉ stdPart M → v₂ ∉ stdPart M →
        qAdd M u₁ v₁ = qAdd M u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    {g₀ g₁ h₀ h₁ : M}
    (hg₀ : g₀ ∈ stdPart M) (hg₁ : g₁ ∉ stdPart M) (hh₀ : h₀ ∉ stdPart M)
    (hp : qPair M g₀ g₁ = qPair M h₀ h₁) :
    False := by
  rcases mem_stdPart_iff.mp hg₀ with ⟨n₀, rfl⟩
  set w := qAdd M (natEmbed M n₀) g₁
  set v := qAdd M h₀ h₁
  have hw : w ∉ stdPart M := qAdd_notMem_stdPart_right hg₁
  have hv : v ∉ stdPart M := qAdd_notMem_stdPart_left hh₀
  set w₀ := qMul M w ((qPred M)^[2] w)
  set v₀ := qMul M v ((qPred M)^[2] v)
  have hw₀ : w₀ ∉ stdPart M := qMul_qPred_two_notMem_stdPart hw
  have hp' : qAdd M (qAdd M w₀ w) ((qSucc M)^[n₀] w) =
      qAdd M (qAdd M (qAdd M v₀ v) v) h₀ := by
    calc
      qAdd M (qAdd M w₀ w) ((qSucc M)^[n₀] w)
          = qPair M (natEmbed M n₀) g₁ := (qPair_natEmbed_left_decomp n₀ hg₁).symm
      _ = qPair M h₀ h₁ := hp
      _ = qAdd M (qMul M v v) h₀ := qPair_apply M h₀ h₁
      _ = qAdd M (qAdd M (qAdd M v₀ v) v) h₀ := by rw [qMul_self_eq_qAdd_qPred_two hv]
  obtain ⟨h_left, hsw⟩ := h_inj
    (qAdd_notMem_stdPart_right hw) ((notMem_stdPart_qSucc_iterate_iff n₀).mpr hw)
    (qAdd_notMem_stdPart_right hv) hh₀ hp'
  have hwv : w = v :=
    (h_inj hw₀ hw (qAdd_notMem_stdPart_right hv) hv h_left).2
  by_cases hh₁ : h₁ ∈ stdPart M
  · -- Case (IIIa): h₁ ∈ stdPart M
    rcases mem_stdPart_iff.mp hh₁ with ⟨m₁, rfl⟩
    have hv_eq : v = (qSucc M)^[m₁] h₀ := qAdd_natEmbed_right h₀ m₁
    have hfix : (qSucc M)^[n₀ + m₁] h₀ = h₀ := by
      rw [Function.iterate_add_apply, ← hv_eq, ← hwv, hsw]
    have hsum_zero : n₀ + m₁ = 0 := by
      by_contra hne
      exact qSucc_iterate_ne_self h_acyc (Nat.pos_of_ne_zero hne) h₀ hfix
    have hn₀ : n₀ = 0 := by omega
    subst hn₀
    have hw2 : qMul M w w ∉ stdPart M :=
      qMul_notMem_stdPart_of_ne_qZero hw (ne_qZero_of_notMem_stdPart hw)
    have heq : qAdd M (qMul M w w) h₀ = qMul M w w := by
      calc
        qAdd M (qMul M w w) h₀ = qAdd M (qMul M v v) h₀ := by rw [hwv]
        _ = qPair M h₀ (natEmbed M m₁) := (qPair_apply M h₀ (natEmbed M m₁)).symm
        _ = qPair M (natEmbed M 0) g₁ := hp.symm
        _ = qAdd M (qMul M w w) (natEmbed M 0) := qPair_apply M (natEmbed M 0) g₁
        _ = qMul M w w := by rw [natEmbed_zero, qAdd_qZero]
    exact qAdd_ne_left_of_notMem_stdPart h_acyc hw2 hh₀ heq
  · -- Case (IIIb): h₁ ∉ stdPart M
    have heq : qAdd M h₀ ((qSucc M)^[n₀] h₁) = h₀ := by
      calc
        qAdd M h₀ ((qSucc M)^[n₀] h₁)
            = (qSucc M)^[n₀] (qAdd M h₀ h₁) := qAdd_qSucc_iterate_right h₀ h₁ n₀
        _ = (qSucc M)^[n₀] v := rfl
        _ = (qSucc M)^[n₀] w := by rw [hwv]
        _ = h₀ := hsw
    exact qAdd_ne_left_of_notMem_stdPart h_acyc hh₀
      ((notMem_stdPart_qSucc_iterate_iff n₀).mpr hh₁) heq

/-- Under the tree-like hypotheses on non-standard addition in $\mathcal{M} \models \mathsf{Q}$,
the quadratic pairing operation $\pi(x, y) = (x +^{\mathcal{M}} y)^2 +^{\mathcal{M}} x$ is
injective on $M \times M$. -/
theorem qPair_injective_of_treeModel (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_inj : ∀ ⦃u₁ v₁ u₂ v₂ : M⦄,
      u₁ ∉ stdPart M → v₁ ∉ stdPart M → u₂ ∉ stdPart M → v₂ ∉ stdPart M →
        qAdd M u₁ v₁ = qAdd M u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    (h_comm_std : ∀ (m : ℕ) ⦃w : M⦄, w ∉ stdPart M →
      qAdd M (natEmbed M m) w = qAdd M w (natEmbed M m)) :
    Function.Injective (fun p : M × M ↦ qPair M p.1 p.2) := by
  rintro ⟨g₀, g₁⟩ ⟨h₀, h₁⟩ (hp : qPair M g₀ g₁ = qPair M h₀ h₁)
  suffices g₀ = h₀ ∧ g₁ = h₁ from Prod.ext this.1 this.2
  by_cases hg_std : g₀ ∈ stdPart M ∧ g₁ ∈ stdPart M
  · have hh_std : h₀ ∈ stdPart M ∧ h₁ ∈ stdPart M := by
      rw [← qPair_mem_stdPart_iff, ← hp, qPair_mem_stdPart_iff]
      exact hg_std
    rcases mem_stdPart_iff.mp hg_std.1 with ⟨n₀, rfl⟩
    rcases mem_stdPart_iff.mp hg_std.2 with ⟨n₁, rfl⟩
    rcases mem_stdPart_iff.mp hh_std.1 with ⟨m₀, rfl⟩
    rcases mem_stdPart_iff.mp hh_std.2 with ⟨m₁, rfl⟩
    have hpair := qPair_natEmbed_injective M (a₁ := (n₀, n₁)) (a₂ := (m₀, m₁)) hp
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · have hh_nstd : ¬ (h₀ ∈ stdPart M ∧ h₁ ∈ stdPart M) := by
      intro hh_std
      apply hg_std
      rw [← qPair_mem_stdPart_iff, hp, qPair_mem_stdPart_iff]
      exact hh_std
    by_cases hg₀ : g₀ ∈ stdPart M
    · have hg₁ : g₁ ∉ stdPart M := fun hg₁ ↦ hg_std ⟨hg₀, hg₁⟩
      by_cases hh₀ : h₀ ∈ stdPart M
      · have hh₁ : h₁ ∉ stdPart M := fun hh₁ ↦ hh_nstd ⟨hh₀, hh₁⟩
        exact qPair_case_one h_inj h_acyc h_comm_std hg₀ hh₀ hg₁ hh₁ hp
      · exact False.elim (qPair_case_three_false h_inj h_acyc hg₀ hg₁ hh₀ hp)
    · by_cases hh₀ : h₀ ∈ stdPart M
      · have hh₁ : h₁ ∉ stdPart M := fun hh₁ ↦ hh_nstd ⟨hh₀, hh₁⟩
        exact False.elim (qPair_case_three_false h_inj h_acyc hh₀ hh₁ hg₀ hp.symm)
      · exact qPair_case_two h_inj h_acyc hg₀ hh₀ hp

/-- Sufficient criterion for a model $\mathcal{M} \models \mathsf{Q}$ to satisfy the pairing
injectivity sentence $\Theta$: if $+^{\mathcal{M}}$ restricted to $(M \setminus \mathbb{N})^2$ is
injective and acyclic with respect to non-variable $\{+\}$-terms, and standard elements commute
with non-standard elements under $+^{\mathcal{M}}$, then $\mathcal{M} \models \Theta$. -/
theorem models_thetaSentence_of_treeModel (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_inj : ∀ ⦃u₁ v₁ u₂ v₂ : M⦄,
      u₁ ∉ stdPart M → v₁ ∉ stdPart M → u₂ ∉ stdPart M → v₂ ∉ stdPart M →
        qAdd M u₁ v₁ = qAdd M u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    (h_comm_std : ∀ (m : ℕ) ⦃w : M⦄, w ∉ stdPart M →
      qAdd M (natEmbed M m) w = qAdd M w (natEmbed M m)) :
    M ⊨ thetaSentence := by
  rw [models_thetaSentence_iff]
  intro g₀ g₁ h₀ h₁ hp
  have hinj := qPair_injective_of_treeModel M h_inj h_acyc h_comm_std (a₁ := (g₀, g₁))
    (a₂ := (h₀, h₁)) hp
  exact Prod.mk.inj hinj

/-- Any model $\mathcal{M} \models \mathsf{Q}$ satisfying the tree-like conditions on
$M \setminus \mathbb{N}$ is a model of the combined theory $\mathsf{Q} + \Theta$. -/
theorem models_qThetaTheory_of_treeModel (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory]
    (h_inj : ∀ ⦃u₁ v₁ u₂ v₂ : M⦄,
      u₁ ∉ stdPart M → v₁ ∉ stdPart M → u₂ ∉ stdPart M → v₂ ∉ stdPart M →
        qAdd M u₁ v₁ = qAdd M u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂)
    (h_acyc : IsAcyclicBinOp
      (fun x y : ↥(stdPart M)ᶜ ↦ ⟨qAdd M x.1 y.1, qAdd_notMem_stdPart_right y.2⟩))
    (h_comm_std : ∀ (m : ℕ) ⦃w : M⦄, w ∉ stdPart M →
      qAdd M (natEmbed M m) w = qAdd M w (natEmbed M m)) :
    M ⊨ qThetaTheory := by
  rw [models_qThetaTheory_iff]
  refine ⟨inferInstance, ?_⟩
  rw [← models_thetaSentence_iff]
  exact models_thetaSentence_of_treeModel M h_inj h_acyc h_comm_std

/-- Instantiation of `models_thetaSentence_of_treeModel` on the standard model `StdNat`. -/
theorem stdNat_models_thetaSentence_via_treeModel : StdNat ⊨ thetaSentence := by
  refine models_thetaSentence_of_treeModel StdNat ?_ ?_ ?_
  · intro u₁ _ _ _ hu₁
    simp [stdPart_stdNat] at hu₁
  · rw [isAcyclicBinOp_iff]
    intro ℓ _ _ w
    have hw := (w 0).2
    simp [stdPart_stdNat] at hw
  · intro _ w hw
    simp [stdPart_stdNat] at hw

/-- Instantiation of `models_qThetaTheory_of_treeModel` on the standard model `StdNat`. -/
theorem stdNat_models_qThetaTheory_via_treeModel : StdNat ⊨ qThetaTheory := by
  refine models_qThetaTheory_of_treeModel StdNat ?_ ?_ ?_
  · intro u₁ _ _ _ hu₁
    simp [stdPart_stdNat] at hu₁
  · rw [isAcyclicBinOp_iff]
    intro ℓ _ _ w
    have hw := (w 0).2
    simp [stdPart_stdNat] at hw
  · intro _ w hw
    simp [stdPart_stdNat] at hw

end Papers.arxiv_2509_15191
