module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Coinductive
   well-foundedness", arXiv:2506.16433 (v2), https://arxiv.org/abs/2506.16433v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2506_16433.BishopSetsAndNat

/-!
# Coinductive Well-Foundedness and Complemented Subsets of `ℕ`

This module formalizes the end of Section 2 (`Constructive_LNP2.tex:1287-1298`), Section 3
(`\label{sec: PWF}`, `Constructive_LNP2.tex:1316-1416`), and Section 4 (`\label{sec: cs}`,
`Constructive_LNP2.tex:1427-1496`) of Iosif Petrakis, *Coinductive well-foundedness*
(`arXiv:2506.16433v2`), under standard Lean axioms.

## Main declarations

- `IsStronglyMonotone`, `nat_fun_stronglyExtensional`, `StrExtFun.ofNatFun`,
  `isStronglyMonotone_of_strictMono`, `isStronglyMonotone_of_monotone`,
  `IsStronglyMonotone.strictMono_of_injective`, `IsStronglyMonotone.monotone`.
- `ExistsWFNat`, `ForallWFNat`, `NoInfiniteDescendingNat`, `forallWFNat`, `existsWFNat`,
  `noInfiniteDescendingNat`, `forallWFNat_imp_existsWFNat`, `existsWFNat_imp_forallWFNat`,
  `existsWFNat_imp_leastNumberPrinciple`, `existsWFNat_imp_exists_le_succ`,
  `noInfiniteDescendingNat_imp_existsWFNat`.
- `IsCompositeNat`, `nat_prime_iff_gt_one_and_dvd`, `isCompositeNat_iff_dvd_ne`,
  `prime_or_isCompositeNat`, `exists_prime_dvd_of_isCompositeNat`, `exists_prime_dvd_of_gt_one`.
- `weakComplNat`, `strongComplNat`, `weakComplNat_eq_strongComplNat`, `weakEmptyNat`,
  `strongEmptyNat`, `IsWeaklyEmptyNat`, `IsStronglyEmptyNat`, `OverlapNat`,
  `StronglyDisjointNat`, `ComplementedSubsetNat`, `ComplementedSubsetNat.point`, `pemSubset`,
  `ComplementedSubsetNat.downset`, `ComplementedSubsetNat.comap`.

## Source correspondence

- `\label{prp: se}` (`Constructive_LNP2.tex:1287-1298`): `IsStronglyMonotone`,
  `nat_fun_stronglyExtensional`, `StrExtFun.ofNatFun`, `isStronglyMonotone_of_strictMono`,
  `isStronglyMonotone_of_monotone`, `IsStronglyMonotone.strictMono_of_injective`,
  `IsStronglyMonotone.monotone`, `isStronglyMonotone_const_zero_and_not_strictMono`.
- `Constructive_LNP2.tex:1320-1366`: `ExistsWFNat`, `ForallWFNat`, `NoInfiniteDescendingNat`,
  `forallWFNat`, `existsWFNat`, `noInfiniteDescendingNat`.
- `\label{prp: equiv}` (`Constructive_LNP2.tex:1371-1399`): `forallWFNat_imp_existsWFNat`,
  `existsWFNat_imp_forallWFNat`, `existsWFNat_imp_leastNumberPrinciple`,
  `existsWFNat_imp_exists_le_succ`, `exists_le_succ`, `noInfiniteDescendingNat_imp_existsWFNat`.
- `\label{prp: prime}` (`Constructive_LNP2.tex:1406-1415`): `nat_prime_iff_gt_one_and_dvd`,
  `IsCompositeNat`, `isCompositeNat_iff_dvd_ne`, `prime_or_isCompositeNat`,
  `exists_prime_dvd_of_isCompositeNat`, `exists_prime_dvd_of_gt_one`.
- `Constructive_LNP2.tex:1431-1450`: `weakComplNat`, `strongComplNat`,
  `weakComplNat_eq_strongComplNat`, `weakEmptyNat`, `strongEmptyNat`, `IsWeaklyEmptyNat`,
  `IsStronglyEmptyNat`, `weakEmptyNat_eq_strongEmptyNat`, `OverlapNat`, `StronglyDisjointNat`,
  `ComplementedSubsetNat`, `ComplementedSubsetNat.point`, `ComplementedSubsetNat.point_isTotal`.
- `\label{ex: nontotal}` (`Constructive_LNP2.tex:1451-1466`): `pemSubsetOne`, `pemSubsetZero`,
  `pemSubsetOne_eq`, `pemSubsetZero_eq`, `pemSubsetZero_eq_union`, `pemSubset`,
  `zero_mem_dom_pemSubset_imp`, `excludedMiddleNat_of_forall_pemSubset_isTotal`.
- `\label{def: lpart}` (`Constructive_LNP2.tex:1471-1480`): `ComplementedSubsetNat.downset`,
  `ComplementedSubsetNat.downset_zero_isStronglyEmptyNat`,
  `ComplementedSubsetNat.strongEmptyNat_subset_downset_zero`,
  `ComplementedSubsetNat.IsTotal.downset_zero_eq_strongEmptyNat`.
- `\label{prp: invcs}` (`Constructive_LNP2.tex:1493-1495`): `ComplementedSubsetNat.comap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16433

/-! ### 1. Strong extensionality and strong monotonicity of functions `ℕ → ℕ` -/

/-- Strong monotonicity for a function `f : ℕ → ℕ`: `f x < f y → x < y` for all `x, y : ℕ`.
Note that in this paper's terminology, "monotone" on `ℕ → ℕ` means strictly `<`-preserving
(`StrictMono`), while "strongly monotone" means `<`-reflecting. -/
def IsStronglyMonotone (f : ℕ → ℕ) : Prop :=
  ∀ ⦃x y : ℕ⦄, f x < f y → x < y

lemma isStronglyMonotone_def (f : ℕ → ℕ) :
    IsStronglyMonotone f = ∀ ⦃x y : ℕ⦄, f x < f y → x < y := by rfl

@[simp]
lemma isStronglyMonotone_iff (f : ℕ → ℕ) :
    IsStronglyMonotone f ↔ ∀ ⦃x y : ℕ⦄, f x < f y → x < y := by rfl

/-- Every function `f : ℕ → ℕ` is strongly extensional (`f x ≠ f y → x ≠ y`), proved in minimal
logic from decidability `(\mathrm{Ineq}_4)` of `=` on `ℕ`. -/
theorem nat_fun_stronglyExtensional (f : ℕ → ℕ) {x y : ℕ} (h : f x ≠ f y) : x ≠ y := by
  rcases nat_ineq₄ x y with heq | hne
  · exact botNat_imp_ne (nat_ineq₁ (congrArg f heq) h) x y
  · exact hne

/-- Canonical promotion of any function `f : ℕ → ℕ` to a strongly extensional function
`StrExtFun` on `(ℕ, =, ≠)`. -/
def StrExtFun.ofNatFun (f : ℕ → ℕ) :
    StrExtFun SetExtIneq.nat.toSetIneq SetExtIneq.nat.toSetIneq where
  toBishopFun := ⟨f, fun _ _ h ↦ congrArg f h⟩
  strongExt' _ _ h := nat_fun_stronglyExtensional f h

@[simp]
lemma StrExtFun.ofNatFun_apply (f : ℕ → ℕ) (x : ℕ) :
    StrExtFun.ofNatFun f x = f x := by rfl

/-- Every `≤`-monotone function `f : ℕ → ℕ` is strongly monotone (`f x < f y → x < y`). -/
theorem isStronglyMonotone_of_monotone {f : ℕ → ℕ} (hf : Monotone f) :
    IsStronglyMonotone f := by
  rw [isStronglyMonotone_iff]
  intro x y hlt
  rcases nat_lt_or_ge x y with hxy | hyx
  · exact hxy
  · have hbot : botNat := nat_ineq₁ rfl (nat_ne_of_lt (lt_of_lt_of_le hlt (hf hyx)))
    exact (botNat_imp_zero_eq hbot x) ▸ (botNat_imp_eq hbot 1 y) ▸ Nat.zero_lt_one

/-- Every `<`-preserving (`StrictMono`) function `f : ℕ → ℕ` is strongly monotone. -/
theorem isStronglyMonotone_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) :
    IsStronglyMonotone f :=
  isStronglyMonotone_of_monotone hf.monotone

/-- Every strongly monotone embedding (`Function.Injective`) `f : ℕ → ℕ` is `<`-preserving
(`StrictMono`). -/
theorem IsStronglyMonotone.strictMono_of_injective {f : ℕ → ℕ} (hsm : IsStronglyMonotone f)
    (hinj : Function.Injective f) : StrictMono f := by
  intro x y hxy
  have hne : f x ≠ f y := by
    rcases nat_ineq₄ (f x) (f y) with heq | hne
    · exact botNat_imp_ne (nat_ineq₁ (hinj heq) (nat_ne_of_lt hxy)) (f x) (f y)
    · exact hne
  rcases nat_lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · have hyx : y < x := (isStronglyMonotone_iff f).mp hsm hgt
    have hbot : botNat := nat_ineq₁ rfl (nat_ne_of_lt (lt_trans hxy hyx))
    exact (botNat_imp_zero_eq hbot (f x)) ▸ (botNat_imp_eq hbot 1 (f y)) ▸ Nat.zero_lt_one

lemma StrExtFun.ofNatFun_isEmbedding_iff (f : ℕ → ℕ) :
    (StrExtFun.ofNatFun f).toBishopFun.IsEmbedding ↔ Function.Injective f := by
  rw [BishopFun.isEmbedding_iff]
  rfl

/-- Every strongly monotone function `f : ℕ → ℕ` whose `BishopFun` is an embedding is
`<`-preserving (`StrictMono`). -/
theorem IsStronglyMonotone.strictMono_of_isEmbedding {f : ℕ → ℕ} (hsm : IsStronglyMonotone f)
    (hemb : (StrExtFun.ofNatFun f).toBishopFun.IsEmbedding) : StrictMono f :=
  hsm.strictMono_of_injective ((StrExtFun.ofNatFun_isEmbedding_iff f).mp hemb)

/-- Every strongly monotone function `f : ℕ → ℕ` is `≤`-monotone (`Monotone f`). -/
theorem IsStronglyMonotone.monotone {f : ℕ → ℕ} (hsm : IsStronglyMonotone f) :
    Monotone f := by
  intro x y hxy
  rcases nat_lt_or_ge (f y) (f x) with hlt | hge
  · have hyx : y < x := (isStronglyMonotone_iff f).mp hsm hlt
    have hbot : botNat := nat_ineq₁ rfl (nat_ne_of_lt (lt_of_le_of_lt hxy hyx))
    exact le_of_eq (botNat_imp_eq hbot (f x) (f y))
  · exact hge

/-- Sharpness of injectivity: the constant zero map is strongly monotone but not `StrictMono`. -/
theorem isStronglyMonotone_const_zero_and_not_strictMono :
    IsStronglyMonotone (fun _ : ℕ ↦ 0) ∧ ¬ StrictMono (fun _ : ℕ ↦ 0) :=
  ⟨(isStronglyMonotone_iff _).mpr (fun _ _ h ↦ nomatch h),
    fun h ↦ Nat.lt_irrefl 0 (h Nat.zero_lt_one)⟩

/-! ### 2. The coinductive principle `\exists\mathrm{WF}_{\mathbb{N}}` and equivalences -/

/-- The coinductive `\exists`-well-foundedness principle `\exists\mathrm{WF}_{\mathbb{N}}` on `ℕ`:
if `∃ x, Q x` and every `x` satisfying `Q x` either satisfies `P x` or admits `y < x` satisfying
`Q y`, then `∃ x, P x`. -/
def ExistsWFNat : Prop :=
  ∀ ⦃Q P : ℕ → Prop⦄, (∃ x : ℕ, Q x) →
    (∀ x : ℕ, Q x → P x ∨ ∃ y : ℕ, y < x ∧ Q y) → ∃ x : ℕ, P x

lemma existsWFNat_def :
    ExistsWFNat = ∀ ⦃Q P : ℕ → Prop⦄, (∃ x : ℕ, Q x) →
      (∀ x : ℕ, Q x → P x ∨ ∃ y : ℕ, y < x ∧ Q y) → ∃ x : ℕ, P x := by rfl

@[simp]
lemma existsWFNat_iff :
    ExistsWFNat ↔ ∀ ⦃Q P : ℕ → Prop⦄, (∃ x : ℕ, Q x) →
      (∀ x : ℕ, Q x → P x ∨ ∃ y : ℕ, y < x ∧ Q y) → ∃ x : ℕ, P x := by rfl

/-- Strong (course-of-values) induction `\forall\mathrm{WF}_{\mathbb{N}}` on `ℕ`. -/
def ForallWFNat : Prop :=
  ∀ ⦃P : ℕ → Prop⦄, (∀ x : ℕ, (∀ y : ℕ, y < x → P y) → P x) → ∀ x : ℕ, P x

lemma forallWFNat_def :
    ForallWFNat = ∀ ⦃P : ℕ → Prop⦄, (∀ x : ℕ, (∀ y : ℕ, y < x → P y) → P x) → ∀ x : ℕ, P x := by
  rfl

@[simp]
lemma forallWFNat_iff :
    ForallWFNat ↔ ∀ ⦃P : ℕ → Prop⦄, (∀ x : ℕ, (∀ y : ℕ, y < x → P y) → P x) → ∀ x : ℕ, P x := by
  rfl

/-- Non-existence of an infinite strictly descending sequence in `ℕ`. -/
def NoInfiniteDescendingNat : Prop :=
  ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ, α (n + 1) < α n

lemma noInfiniteDescendingNat_def :
    NoInfiniteDescendingNat = ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ, α (n + 1) < α n := by rfl

@[simp]
lemma noInfiniteDescendingNat_iff :
    NoInfiniteDescendingNat ↔ ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ, α (n + 1) < α n := by rfl

/-- Coquand's constructive proof that strong induction `\forall\mathrm{WF}_{\mathbb{N}}` implies
coinductive well-foundedness `\exists\mathrm{WF}_{\mathbb{N}}` without classical logic. -/
theorem forallWFNat_imp_existsWFNat (hForall : ForallWFNat) : ExistsWFNat := by
  rw [forallWFNat_iff] at hForall
  rw [existsWFNat_iff]
  intro Q P ⟨n₀, hn₀⟩ hstep
  let R : ℕ → Prop := fun n ↦
    (Q n ∧ ∀ x : ℕ, Q x → P x ∨ ∃ y : ℕ, y < x ∧ Q y) → ∃ x : ℕ, P x
  have hR : ∀ x : ℕ, R x := by
    apply hForall
    intro x ih ⟨hxQ, hst⟩
    rcases hst x hxQ with hxP | ⟨k, hkx, hkQ⟩
    · exact ⟨x, hxP⟩
    · exact ih k hkx ⟨hkQ, hst⟩
  exact hR n₀ ⟨hn₀, hstep⟩

/-- Strong induction `\forall\mathrm{WF}_{\mathbb{N}}` holds constructively on `ℕ`. -/
theorem forallWFNat : ForallWFNat := by
  rw [forallWFNat_iff]
  intro P hprog x
  have hbound : ∀ n y : ℕ, y < n → P y := by
    refine indNat (fun y hy ↦ nomatch hy) (fun n ih y hy ↦ ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hyn | rfl
    · exact ih y hyn
    · exact hprog y (ih)
  exact hprog x (hbound x)

/-- Coinductive well-foundedness `\exists\mathrm{WF}_{\mathbb{N}}` holds constructively on `ℕ`. -/
theorem existsWFNat : ExistsWFNat :=
  forallWFNat_imp_existsWFNat forallWFNat

/-- Classical derivation of `\forall\mathrm{WF}_{\mathbb{N}}` from
`\exists\mathrm{WF}_{\mathbb{N}}` via `Q'(x) := ¬ P(x)` and `P'(x) := P(x) ∧ ¬ P(x)`. -/
theorem existsWFNat_imp_forallWFNat (hExists : ExistsWFNat) : ForallWFNat := by
  rw [existsWFNat_iff] at hExists
  rw [forallWFNat_iff]
  intro P hprog
  by_contra hnot
  have hex : ∃ x : ℕ, ¬ P x := by
    by_contra hnone
    exact hnot fun x ↦ Classical.not_not.mp fun hx ↦ hnone ⟨x, hx⟩
  let Q' : ℕ → Prop := fun x ↦ ¬ P x
  let P' : ℕ → Prop := fun x ↦ P x ∧ ¬ P x
  have hstep : ∀ x : ℕ, Q' x → P' x ∨ ∃ y : ℕ, y < x ∧ Q' y := by
    intro x hxQ
    rcases x with _ | x'
    · exact Or.inl ⟨hprog 0 (fun y hy ↦ nomatch hy), hxQ⟩
    · by_cases hall : ∀ y : ℕ, y < x' + 1 → P y
      · exact Or.inl ⟨hprog (x' + 1) hall, hxQ⟩
      · push Not at hall
        exact Or.inr hall
  rcases hExists hex hstep with ⟨x, hPx, hnPx⟩
  exact hnPx hPx

/-- Classical derivation of `\mathrm{LNP}` from `\exists\mathrm{WF}_{\mathbb{N}}` applied to
`Q_A(x) := x ∈ A` and `P_A(x) := x ∈ A ∧ ∀ y ∈ A, x ≤ y`. -/
theorem existsWFNat_imp_leastNumberPrinciple (hExists : ExistsWFNat) :
    LeastNumberPrinciple := by
  rw [existsWFNat_iff] at hExists
  rw [leastNumberPrinciple_def]
  intro A hA
  let Q_A : ℕ → Prop := fun x ↦ x ∈ A
  let P_A : ℕ → Prop := fun x ↦ x ∈ A ∧ ∀ y ∈ A, x ≤ y
  have hstep : ∀ x : ℕ, Q_A x → P_A x ∨ ∃ y : ℕ, y < x ∧ Q_A y := by
    intro x hxA
    by_cases hmin : ∀ y ∈ A, x ≤ y
    · exact Or.inl ⟨hxA, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨y, hyA, hnle⟩
      exact Or.inr ⟨y, hnle, hyA⟩
  exact hExists hA hstep

/-- Constructive derivation from `\exists\mathrm{WF}_{\mathbb{N}}` that every sequence `α : ℕ → ℕ`
admits an index `i` with `α i ≤ α (i + 1)`. -/
theorem existsWFNat_imp_exists_le_succ (hExists : ExistsWFNat) (α : ℕ → ℕ) :
    ∃ i : ℕ, α i ≤ α (i + 1) := by
  rw [existsWFNat_iff] at hExists
  let Q_α : ℕ → Prop := fun x ↦ ∃ n : ℕ, x = α n
  let P_α : ℕ → Prop := fun x ↦ ∃ n : ℕ, x = α n ∧ α n ≤ α (n + 1)
  have hstep : ∀ x : ℕ, Q_α x → P_α x ∨ ∃ y : ℕ, y < x ∧ Q_α y := by
    rintro x ⟨n, rfl⟩
    rcases nat_lt_or_ge (α (n + 1)) (α n) with hlt | hle
    · exact Or.inr ⟨α (n + 1), hlt, n + 1, rfl⟩
    · exact Or.inl ⟨n, rfl, hle⟩
  rcases hExists ⟨α 0, 0, rfl⟩ hstep with ⟨_, i, _, hi⟩
  exact ⟨i, hi⟩

/-- Every sequence `α : ℕ → ℕ` constructively admits an index `i` with `α i ≤ α (i + 1)`. -/
theorem exists_le_succ (α : ℕ → ℕ) : ∃ i : ℕ, α i ≤ α (i + 1) :=
  existsWFNat_imp_exists_le_succ existsWFNat α

/-- Constructive derivation of `NoInfiniteDescendingNat` from
`\exists\mathrm{WF}_{\mathbb{N}}`. -/
theorem existsWFNat_imp_noInfiniteDescendingNat (hExists : ExistsWFNat) :
    NoInfiniteDescendingNat := by
  rw [noInfiniteDescendingNat_iff]
  rintro ⟨α, hdesc⟩
  rcases existsWFNat_imp_exists_le_succ hExists α with ⟨i, hi⟩
  exact Nat.not_lt_of_ge hi (hdesc i)

/-- There is constructively no infinite strictly descending sequence in `ℕ`. -/
theorem noInfiniteDescendingNat : NoInfiniteDescendingNat :=
  existsWFNat_imp_noInfiniteDescendingNat existsWFNat

/-- Classical derivation of `\exists\mathrm{WF}_{\mathbb{N}}` from `NoInfiniteDescendingNat` via
dependent choice on the descending witnesses. -/
theorem noInfiniteDescendingNat_imp_existsWFNat (hNoDesc : NoInfiniteDescendingNat) :
    ExistsWFNat := by
  rw [noInfiniteDescendingNat_iff] at hNoDesc
  rw [existsWFNat_iff]
  intro Q P ⟨x₀, hx₀⟩ hstep
  by_contra hnoP
  have hnext : ∀ x : ℕ, Q x → ∃ y : ℕ, y < x ∧ Q y := fun x hxQ ↦
    (hstep x hxQ).elim (fun hxP ↦ False.elim (hnoP ⟨x, hxP⟩)) id
  let seq : ℕ → {x : ℕ // Q x} := fun n ↦
    Nat.rec ⟨x₀, hx₀⟩
      (fun _ cur ↦
        let h := hnext cur.1 cur.2
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩) n
  exact hNoDesc ⟨fun n ↦ (seq n).1,
    fun n ↦ (Classical.choose_spec (hnext (seq n).1 (seq n).2)).1⟩

/-! ### 3. Constructive prime divisor theorem via `\exists\mathrm{WF}_{\mathbb{N}}` -/

/-- Characterization of `Nat.Prime x` as `1 < x ∧ ∀ y, y ∣ x → y = 1 ∨ y = x`. -/
theorem nat_prime_iff_gt_one_and_dvd {x : ℕ} :
    Nat.Prime x ↔ 1 < x ∧ ∀ y : ℕ, y ∣ x → y = 1 ∨ y = x :=
  Nat.prime_def

/-- Positive composite predicate (`\Coprime(x)` in the source's notation): `1 < x` together with a
proper divisor `1 < y < x` dividing `x`. -/
def IsCompositeNat (x : ℕ) : Prop :=
  1 < x ∧ ∃ y : ℕ, y ∣ x ∧ 1 < y ∧ y < x

lemma isCompositeNat_def (x : ℕ) :
    IsCompositeNat x = (1 < x ∧ ∃ y : ℕ, y ∣ x ∧ 1 < y ∧ y < x) := by rfl

@[simp]
lemma isCompositeNat_iff (x : ℕ) :
    IsCompositeNat x ↔ 1 < x ∧ ∃ y : ℕ, y ∣ x ∧ 1 < y ∧ y < x := by rfl

/-- Equivalence between proper strict-betweenness divisors (`1 < y < x`) and non-trivial divisors
(`y ≠ 1 ∧ y ≠ x`) for `1 < x`. -/
theorem isCompositeNat_iff_dvd_ne {x : ℕ} :
    IsCompositeNat x ↔ 1 < x ∧ ∃ y : ℕ, y ∣ x ∧ y ≠ 1 ∧ y ≠ x := by
  rw [isCompositeNat_iff]
  refine and_congr_right fun hx ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hyx, h1y, hy_lt⟩
    exact ⟨y, hyx, (nat_ne_of_lt h1y).symm, nat_ne_of_lt hy_lt⟩
  · rintro ⟨y, hyx, hy1, hy_ne⟩
    have hy_pos : 0 < y :=
      Nat.pos_of_ne_zero fun hy0 ↦ Nat.ne_zero_of_lt hx (zero_dvd_iff.mp (hy0 ▸ hyx))
    have hy_le : y ≤ x := Nat.le_of_dvd (Nat.zero_lt_of_lt hx) hyx
    exact ⟨y, hyx, lt_of_le_of_ne hy_pos hy1.symm, lt_of_le_of_ne hy_le hy_ne⟩

/-- Minimal-logic incompatibility of `Nat.Prime x` and `IsCompositeNat x`. -/
theorem not_prime_and_isCompositeNat {x : ℕ} (hp : Nat.Prime x) (hc : IsCompositeNat x) :
    botNat := by
  rcases (isCompositeNat_iff x).mp hc with ⟨_, y, hy_dvd, h1y, hyx⟩
  rcases (nat_prime_iff_gt_one_and_dvd.mp hp).2 y hy_dvd with hy1 | hy_eq
  · exact nat_ineq₁ hy1 (nat_ne_of_lt h1y).symm
  · exact nat_ineq₁ hy_eq (nat_ne_of_lt hyx)

private lemma bounded_no_divisor_or_exists_divisor (x k : ℕ) :
    (∀ y : ℕ, 1 < y → y < k → ¬ y ∣ x) ∨ (∃ y : ℕ, y ∣ x ∧ 1 < y ∧ y < k) := by
  induction k with
  | zero => exact Or.inl fun _ _ hy0 ↦ nomatch hy0
  | succ n ih =>
    rcases ih with hall | ⟨y, hyx, h1y, hyn⟩
    · rcases nat_lt_or_ge 1 n with h1n | hn1
      · rcases Decidable.em (n ∣ x) with hnx | hnnx
        · exact Or.inr ⟨n, hnx, h1n, Nat.lt_succ_self n⟩
        · refine Or.inl fun y h1y hyn1 ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hyn1 with hyn | rfl
          · exact hall y h1y hyn
          · exact hnnx
      · refine Or.inl fun y h1y hyn1 ↦ ?_
        exact False.elim (Nat.not_lt_of_ge (le_trans (Nat.le_of_lt_succ hyn1) hn1) h1y)
    · exact Or.inr ⟨y, hyx, h1y, Nat.lt_succ_of_lt hyn⟩

/-- Constructive decidability dichotomy `∀ x > 1, Prime(x) ∨ Coprime(x)` proved by primitive
recursive bounded search without classical logic. -/
theorem prime_or_isCompositeNat {x : ℕ} (hx : 1 < x) : Nat.Prime x ∨ IsCompositeNat x := by
  rcases bounded_no_divisor_or_exists_divisor x x with hall | hex
  · exact Or.inl (Nat.prime_def_lt'.mpr ⟨hx, fun m hm hmx ↦ hall m hm hmx⟩)
  · exact Or.inr ((isCompositeNat_iff x).mpr ⟨hx, hex⟩)

/-- Constructive proof via `\exists\mathrm{WF}_{\mathbb{N}}` that every composite natural
number `n` is divisible by a prime number `p`. -/
theorem exists_prime_dvd_of_isCompositeNat {n : ℕ} (hn : IsCompositeNat n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n := by
  rcases (isCompositeNat_iff n).mp hn with ⟨hn1, _⟩
  let Q_n : ℕ → Prop := fun x ↦ 1 < x ∧ x ∣ n
  let P_n : ℕ → Prop := fun x ↦ Nat.Prime x ∧ x ∣ n
  have hstep : ∀ x : ℕ, Q_n x → P_n x ∨ ∃ y : ℕ, y < x ∧ Q_n y := by
    rintro x ⟨h1x, hxn⟩
    rcases prime_or_isCompositeNat h1x with hpx | hcx
    · exact Or.inl ⟨hpx, hxn⟩
    · rcases (isCompositeNat_iff x).mp hcx with ⟨_, y, hyx, h1y, hy_lt⟩
      exact Or.inr ⟨y, hy_lt, h1y, dvd_trans hyx hxn⟩
  exact (existsWFNat_iff.mp existsWFNat) ⟨n, hn1, dvd_rfl⟩ hstep

/-- Every natural number `n > 1` is constructively divisible by a prime number `p`. -/
theorem exists_prime_dvd_of_gt_one {n : ℕ} (hn : 1 < n) : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n := by
  rcases prime_or_isCompositeNat hn with hpn | hcn
  · exact ⟨n, hpn, dvd_rfl⟩
  · exact exists_prime_dvd_of_isCompositeNat hcn

/-! ### 4. Complemented subsets of `ℕ`, non-total example, downsets, and preimages -/

/-- The weak complement `A^{\neg_{\mathbb{N}}} := {x : ℕ | ∀ a ∈ A, negNat (x = a)}`. -/
def weakComplNat (A : Set ℕ) : Set ℕ :=
  {x : ℕ | ∀ a ∈ A, negNat (x = a)}

lemma weakComplNat_def (A : Set ℕ) :
    weakComplNat A = {x : ℕ | ∀ a ∈ A, negNat (x = a)} := by rfl

lemma mem_weakComplNat_iff (A : Set ℕ) (x : ℕ) :
    x ∈ weakComplNat A ↔ ∀ a ∈ A, negNat (x = a) := by rfl

/-- The strong complement `A^{\neq_{\mathbb{N}}} := {x : ℕ | ∀ a ∈ A, x ≠ a}`. -/
def strongComplNat (A : Set ℕ) : Set ℕ :=
  {x : ℕ | ∀ a ∈ A, x ≠ a}

lemma strongComplNat_def (A : Set ℕ) :
    strongComplNat A = {x : ℕ | ∀ a ∈ A, x ≠ a} := by rfl

@[simp]
lemma mem_strongComplNat (A : Set ℕ) (x : ℕ) :
    x ∈ strongComplNat A ↔ ∀ a ∈ A, x ≠ a := by rfl

/-- Equality of weak and strong complements on `ℕ` in minimal logic. -/
theorem weakComplNat_eq_strongComplNat (A : Set ℕ) :
    weakComplNat A = strongComplNat A :=
  Set.ext fun _ ↦
    ⟨fun h a ha ↦ negNat_eq_imp_ne (h a ha), fun h a ha ↦ ne_imp_negNat_eq (h a ha)⟩

/-- The weak empty subset `\emptyset_{\mathbb{N}} := {x : ℕ | negNat (x = x)}`. -/
def weakEmptyNat : Set ℕ :=
  {x : ℕ | negNat (x = x)}

lemma weakEmptyNat_def : weakEmptyNat = {x : ℕ | negNat (x = x)} := by rfl

lemma mem_weakEmptyNat_iff (x : ℕ) : x ∈ weakEmptyNat ↔ negNat (x = x) := by rfl

/-- The strong empty subset `\emptys_{\mathbb{N}} := {x : ℕ | x ≠ x}`. -/
def strongEmptyNat : Set ℕ :=
  {x : ℕ | x ≠ x}

lemma strongEmptyNat_def : strongEmptyNat = {x : ℕ | x ≠ x} := by rfl

lemma mem_strongEmptyNat_iff (x : ℕ) : x ∈ strongEmptyNat ↔ x ≠ x := by rfl

@[simp]
lemma not_mem_strongEmptyNat (x : ℕ) : x ∉ strongEmptyNat := fun h ↦ h rfl

/-- A subset `A ⊆ ℕ` is weakly empty if `A ⊆ weakEmptyNat`. -/
def IsWeaklyEmptyNat (A : Set ℕ) : Prop :=
  A ⊆ weakEmptyNat

lemma isWeaklyEmptyNat_def (A : Set ℕ) : IsWeaklyEmptyNat A = (A ⊆ weakEmptyNat) := by rfl

@[simp]
lemma isWeaklyEmptyNat_iff (A : Set ℕ) : IsWeaklyEmptyNat A ↔ A ⊆ weakEmptyNat := by rfl

/-- A subset `A ⊆ ℕ` is strongly empty if `A ⊆ strongEmptyNat`. -/
def IsStronglyEmptyNat (A : Set ℕ) : Prop :=
  A ⊆ strongEmptyNat

lemma isStronglyEmptyNat_def (A : Set ℕ) : IsStronglyEmptyNat A = (A ⊆ strongEmptyNat) := by rfl

@[simp]
lemma isStronglyEmptyNat_iff (A : Set ℕ) : IsStronglyEmptyNat A ↔ A ⊆ strongEmptyNat := by rfl

/-- Equality of weak and strong empty subsets on `ℕ` in minimal logic. -/
theorem weakEmptyNat_eq_strongEmptyNat : weakEmptyNat = strongEmptyNat :=
  Set.ext fun _ ↦ ⟨negNat_eq_imp_ne, ne_imp_negNat_eq⟩

/-- Equivalence of weak and strong emptiness for subsets of `ℕ`. -/
theorem isWeaklyEmptyNat_iff_isStronglyEmptyNat (A : Set ℕ) :
    IsWeaklyEmptyNat A ↔ IsStronglyEmptyNat A := by
  rw [isWeaklyEmptyNat_iff, isStronglyEmptyNat_iff, weakEmptyNat_eq_strongEmptyNat]

/-- Strong overlap relation `A \between B := ∃ x ∈ A, ∃ y ∈ B, x = y` on subsets of `ℕ`. -/
def OverlapNat (A B : Set ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, x = y

lemma overlapNat_def (A B : Set ℕ) : OverlapNat A B = (∃ x ∈ A, ∃ y ∈ B, x = y) := by rfl

lemma overlapNat_iff_exists (A B : Set ℕ) : OverlapNat A B ↔ ∃ x ∈ A, ∃ y ∈ B, x = y := by rfl

@[simp]
lemma overlapNat_iff (A B : Set ℕ) : OverlapNat A B ↔ (A ∩ B).Nonempty :=
  ⟨fun ⟨x, hxA, _, hyB, hxy⟩ ↦ ⟨x, hxA, hxy ▸ hyB⟩,
    fun ⟨x, hxA, hxB⟩ ↦ ⟨x, hxA, x, hxB, rfl⟩⟩

/-- Strong disjointness `A \Disj B := ∀ x ∈ A, ∀ y ∈ B, x ≠ y` on subsets of `ℕ`. -/
def StronglyDisjointNat (A B : Set ℕ) : Prop :=
  ∀ ⦃x : ℕ⦄, x ∈ A → ∀ ⦃y : ℕ⦄, y ∈ B → x ≠ y

lemma stronglyDisjointNat_def (A B : Set ℕ) :
    StronglyDisjointNat A B = ∀ ⦃x : ℕ⦄, x ∈ A → ∀ ⦃y : ℕ⦄, y ∈ B → x ≠ y := by rfl

@[simp]
lemma stronglyDisjointNat_iff (A B : Set ℕ) :
    StronglyDisjointNat A B ↔ ∀ ⦃x : ℕ⦄, x ∈ A → ∀ ⦃y : ℕ⦄, y ∈ B → x ≠ y := by rfl

/-- A complemented subset `\boldsymbol{A} = (A^1, A^0) ∈ \mathcal{E}^{\Disj}(\mathbb{N})` of `ℕ`:
a pair of subsets `one` ("provers") and `zero` ("refuters") that are strongly disjoint. -/
@[ext]
structure ComplementedSubsetNat : Type where
  /-- Positive membership component `A^1 ⊆ ℕ` ("provers"). -/
  one : Set ℕ
  /-- Negative membership component `A^0 ⊆ ℕ` ("refuters"). -/
  zero : Set ℕ
  /-- Strong disjointness `A^1 \Disj A^0`. -/
  disj' : StronglyDisjointNat one zero

namespace ComplementedSubsetNat

/-- Strong disjointness of `A.one` and `A.zero`. -/
lemma disj (A : ComplementedSubsetNat) {x y : ℕ} (hx : x ∈ A.one) (hy : y ∈ A.zero) : x ≠ y :=
  A.disj' hx hy

/-- The domain `\mathrm{dom}(\boldsymbol{A}) := A^1 ∪ A^0` of a complemented subset of `ℕ`. -/
def dom (A : ComplementedSubsetNat) : Set ℕ :=
  A.one ∪ A.zero

lemma dom_def (A : ComplementedSubsetNat) : A.dom = A.one ∪ A.zero := by rfl

@[simp]
lemma mem_dom (A : ComplementedSubsetNat) (x : ℕ) :
    x ∈ A.dom ↔ x ∈ A.one ∨ x ∈ A.zero := by rfl

/-- A complemented subset `A` of `ℕ` is total if `A.dom = Set.univ`. -/
def IsTotal (A : ComplementedSubsetNat) : Prop :=
  A.dom = Set.univ

lemma isTotal_def (A : ComplementedSubsetNat) : A.IsTotal = (A.dom = Set.univ) := by rfl

@[simp]
lemma isTotal_iff (A : ComplementedSubsetNat) : A.IsTotal ↔ A.dom = Set.univ := by rfl

lemma IsTotal.mem_dom {A : ComplementedSubsetNat} (hA : A.IsTotal) (x : ℕ) : x ∈ A.dom := by
  rw [isTotal_iff] at hA
  exact hA ▸ Set.mem_univ x

lemma IsTotal.mem_one_or_mem_zero {A : ComplementedSubsetNat} (hA : A.IsTotal) (x : ℕ) :
    x ∈ A.one ∨ x ∈ A.zero :=
  (A.mem_dom x).mp (hA.mem_dom x)

/-- Chu/Bishop inclusion order on `ComplementedSubsetNat`:
`A ≤ B ↔ A.one ⊆ B.one ∧ B.zero ⊆ A.zero` ("more provers and fewer refuters"). -/
instance instPartialOrder : PartialOrder ComplementedSubsetNat where
  le A B := A.one ⊆ B.one ∧ B.zero ⊆ A.zero
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ hAB hBC := ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩
  le_antisymm _ _ hAB hBA :=
    ComplementedSubsetNat.ext (Set.Subset.antisymm hAB.1 hBA.1)
      (Set.Subset.antisymm hBA.2 hAB.2)

@[simp]
lemma le_iff (A B : ComplementedSubsetNat) : A ≤ B ↔ A.one ⊆ B.one ∧ B.zero ⊆ A.zero := Iff.rfl

/-- The complemented point `\boldsymbol{n} := ({n}, {n}^{\neq_{\mathbb{N}}})`. -/
def point (n : ℕ) : ComplementedSubsetNat where
  one := {n}
  zero := strongComplNat {n}
  disj' _ hx _ hy := hx.symm ▸ nat_ineq₂ (hy n rfl)

@[simp]
lemma point_one (n : ℕ) : (point n).one = {n} := by rfl

@[simp]
lemma point_zero (n : ℕ) : (point n).zero = strongComplNat {n} := by rfl

/-- Every complemented point `point n` is total by `(\mathrm{Ineq}_4)`. -/
theorem point_isTotal (n : ℕ) : (point n).IsTotal := by
  rw [isTotal_iff]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [mem_dom, point_one, point_zero, mem_strongComplNat]
  rcases nat_ineq₄ x n with heq | hne
  · exact Or.inl heq
  · exact Or.inr fun a ha ↦ ha ▸ hne

end ComplementedSubsetNat

/-- Positive part `P^1 := {x | x = 1} ∪ {x | x = 0 ∧ P}` of the Brouwerian counterexample
complemented subset associated to `P : Prop`. -/
def pemSubsetOne (P : Prop) : Set ℕ :=
  {x : ℕ | x = 1} ∪ {x : ℕ | x = 0 ∧ P}

/-- Negative part `P^0 := {1}^{\neq_{\mathbb{N}}} ∩ {x | x ≠ 0 ∨ negNat P}` of the Brouwerian
counterexample complemented subset associated to `P : Prop`. -/
def pemSubsetZero (P : Prop) : Set ℕ :=
  strongComplNat {x : ℕ | x = 1} ∩ {x : ℕ | x ≠ 0 ∨ negNat P}

lemma pemSubsetOne_eq (P : Prop) :
    pemSubsetOne P = {x : ℕ | x = 1 ∨ (x = 0 ∧ P)} := by rfl

lemma pemSubsetZero_eq (P : Prop) :
    pemSubsetZero P = {x : ℕ | x ≠ 1 ∧ (x ≠ 0 ∨ negNat P)} :=
  Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 1 rfl, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ha ↦ ha ▸ h1, h2⟩⟩

lemma pemSubsetZero_eq_union (P : Prop) :
    pemSubsetZero P = {x : ℕ | (x ≠ 1 ∧ x ≠ 0) ∨ (x ≠ 1 ∧ negNat P)} := by
  rw [pemSubsetZero_eq]
  exact Set.ext fun _ ↦ and_or_left

/-- Minimal-logic proof of `P^1 \Disj P^0` using extensionality of `≠` and `botNat_imp_ne`. -/
theorem pemSubset_stronglyDisjoint (P : Prop) :
    StronglyDisjointNat (pemSubsetOne P) (pemSubsetZero P) := by
  rw [stronglyDisjointNat_iff, pemSubsetOne_eq, pemSubsetZero_eq_union]
  rintro x₁ (hx₁ | ⟨hx₁0, hP⟩) x₀ (⟨hx₀1, hx₀0⟩ | ⟨hx₀1, hnP⟩)
  · exact nat_ineq₅ hx₁.symm rfl (nat_ineq₂ hx₀1)
  · exact nat_ineq₅ hx₁.symm rfl (nat_ineq₂ hx₀1)
  · exact nat_ineq₅ hx₁0.symm rfl (nat_ineq₂ hx₀0)
  · rw [negNat_def] at hnP
    exact botNat_imp_ne (hnP hP) x₁ x₀

/-- The Brouwerian counterexample complemented subset `\boldsymbol{P} := (P^1, P^0)`. -/
def pemSubset (P : Prop) : ComplementedSubsetNat :=
  ⟨pemSubsetOne P, pemSubsetZero P, pemSubset_stronglyDisjoint P⟩

@[simp]
lemma pemSubset_one (P : Prop) : (pemSubset P).one = pemSubsetOne P := by rfl

@[simp]
lemma pemSubset_zero (P : Prop) : (pemSubset P).zero = pemSubsetZero P := by rfl

/-- Minimal-logic derivation that `0 ∈ (pemSubset P).dom` implies `P ∨ negNat P`. -/
theorem zero_mem_dom_pemSubset_imp {P : Prop} (h0 : 0 ∈ (pemSubset P).dom) :
    P ∨ negNat P := by
  rw [ComplementedSubsetNat.mem_dom, pemSubset_one, pemSubset_zero,
    pemSubsetOne_eq, pemSubsetZero_eq] at h0
  rcases h0 with (h01 | ⟨_, hP⟩) | ⟨_, h00 | hnP⟩
  · exact Or.inr ((negNat_iff P).mpr fun _ ↦ h01)
  · exact Or.inl hP
  · exact Or.inr ((negNat_def P).symm ▸ fun _ ↦ nat_ineq₁ rfl h00)
  · exact Or.inr hnP

/-- If `pemSubset P` is total for every `P : Prop`, then `\mathrm{PEM}_{\mathbb{N}}` holds. -/
theorem excludedMiddleNat_of_forall_pemSubset_isTotal
    (h : ∀ P : Prop, (pemSubset P).IsTotal) : ExcludedMiddleNat := by
  rw [excludedMiddleNat_def]
  exact fun P ↦ zero_mem_dom_pemSubset_imp ((h P).mem_dom 0)

namespace ComplementedSubsetNat

/-- The downset `\mathcal{D}_{\boldsymbol{A}}(x) := {y ∈ \mathrm{dom}(\boldsymbol{A}) | y < x}` of
`x` in a complemented subset `A` of `ℕ`. -/
def downset (A : ComplementedSubsetNat) (x : ℕ) : Set ℕ :=
  {y ∈ A.dom | y < x}

lemma downset_def (A : ComplementedSubsetNat) (x : ℕ) :
    A.downset x = {y ∈ A.dom | y < x} := by rfl

@[simp]
lemma mem_downset (A : ComplementedSubsetNat) (x y : ℕ) :
    y ∈ A.downset x ↔ y ∈ A.dom ∧ y < x := by rfl

/-- Minimal-logic proof that `A.downset 0` is strongly empty (`A.downset 0 ⊆ strongEmptyNat`)
without *ex falso quodlibet*. -/
theorem downset_zero_isStronglyEmptyNat (A : ComplementedSubsetNat) :
    IsStronglyEmptyNat (A.downset 0) := by
  rw [isStronglyEmptyNat_iff]
  intro y hy
  rw [mem_downset] at hy
  rw [mem_strongEmptyNat_iff]
  exact nat_ne_of_lt (lt_of_lt_of_le hy.2 (Nat.zero_le y))

/-- Minimal-logic proof that `strongEmptyNat ⊆ A.downset 0` whenever `botNat → x ∈ A.dom` for
every `x : ℕ`. -/
theorem strongEmptyNat_subset_downset_zero (A : ComplementedSubsetNat)
    (hbot : ∀ x : ℕ, botNat → x ∈ A.dom) : strongEmptyNat ⊆ A.downset 0 := by
  intro x hx
  rw [mem_strongEmptyNat_iff] at hx
  have hb : botNat := nat_ineq₁ rfl hx
  have hxx : x < x := (nat_lt_or_gt_of_ne hx).elim id id
  rw [mem_downset]
  exact ⟨hbot x hb, (botNat_imp_zero_eq hb x).symm ▸ hxx⟩

/-- Minimal-logic proof that `A.downset 0 = strongEmptyNat` for any total complemented subset `A`
of `ℕ`. -/
theorem IsTotal.downset_zero_eq_strongEmptyNat {A : ComplementedSubsetNat} (hA : A.IsTotal) :
    A.downset 0 = strongEmptyNat :=
  Set.Subset.antisymm A.downset_zero_isStronglyEmptyNat
    (A.strongEmptyNat_subset_downset_zero fun x _ ↦ hA.mem_dom x)

/-- Preimage `f⁻¹(\boldsymbol{B}) := (f⁻¹(B^1), f⁻¹(B^0))` of a complemented subset `B` of `ℕ`
along any function `f : ℕ → ℕ`, using strong extensionality of `f`. -/
def comap (f : ℕ → ℕ) (B : ComplementedSubsetNat) : ComplementedSubsetNat where
  one := f ⁻¹' B.one
  zero := f ⁻¹' B.zero
  disj' _ hx _ hy := nat_fun_stronglyExtensional f (B.disj hx hy)

@[simp]
lemma comap_one (f : ℕ → ℕ) (B : ComplementedSubsetNat) :
    (B.comap f).one = f ⁻¹' B.one := by rfl

@[simp]
lemma comap_zero (f : ℕ → ℕ) (B : ComplementedSubsetNat) :
    (B.comap f).zero = f ⁻¹' B.zero := by rfl

@[simp]
lemma comap_dom (f : ℕ → ℕ) (B : ComplementedSubsetNat) :
    (B.comap f).dom = f ⁻¹' B.dom := by rfl

end ComplementedSubsetNat

end Papers.arxiv_2506_16433
