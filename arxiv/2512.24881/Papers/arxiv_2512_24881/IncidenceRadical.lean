module

/- Source paper attribution (adapted work):
   Adapted from: Mykola Khrypchenko, "Totally compatible structures on the
   radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881 (JoNAS 1(1), 2026, jonas:17219,
   DOI: 10.46298/jonas.17219). Copyright (c) 2026 Mykola Khrypchenko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source paper; no endorsement by the original
   author or licensor is implied.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Order.MobiusInversion.Radical
public import Papers.arxiv_2512_24881.PosetChains

/-!
# Jacobson Radical of an Incidence Algebra, Natural Basis, Annihilator, and Square

Incidence-algebraic foundations for studying totally compatible bilinear structures on the
Jacobson radical $J(I(X, K))$ of the incidence algebra of a locally finite poset $X$ over a
field $K$ (formalized under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`
inside `namespace Papers.arxiv_2512_24881`):

1. **Jacobson radical $J(I(X, K))$ as a non-unital $K$-subalgebra**:
   `jacobsonRadical` constructed from `Ring.jacobson (IncidenceAlgebra K X)`, entrywise
   evaluation lemmas, diagonal vanishing `mem_jacobsonRadical_iff`, and strict-pair
   extensionality `jacobsonRadical_ext`.
2. **Natural matrix-unit basis $\{e_{xy} : x \le y\}$ and strict basis $\{e_{xy} : x < y\}$**:
   standard basis multiplication `stdBasis_mul_of_le` and action formulas `stdBasis_mul_eq_sum`
   and `mul_stdBasis_eq_sum`, `radBasis`, multiplication table `radBasis_mul_radBasis`, linear
   equivalence `jacobsonRadicalEquivFun`, canonical basis `jacobsonRadicalBasis`, spanning
   characterizations `span_radBasis_eq_top` and `jacobsonRadical_eq_span`, and basis expansions
   `eq_sum_radBasis`, `radBasis_mul_eq_sum`, and `mul_radBasis_eq_sum`.
3. **Annihilator and square submodule characterizations**:
   exact membership criteria and spanning descriptions for
   `NonAssocAlgebra.annihilator K (jacobsonRadical K X)` (`mem_annihilator_jacobsonRadical_iff`,
   `annihilator_jacobsonRadical_eq_span`) and
   `NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X)`
   (`mem_squareSubmodule_jacobsonRadical_iff`, `squareSubmodule_jacobsonRadical_eq_span`).

## Main declarations

- `jacobsonRadical`, `mem_jacobsonRadical_iff`, `jacobsonRadical_ext`.
- `stdBasis_mul_of_le`, `stdBasis_mul_eq_sum`, `mul_stdBasis_eq_sum`.
- `radBasis`, `radBasis_val_eq_stdBasis`, `radBasis_ne_zero`, `radBasis_inj`,
  `radBasis_mul_val_apply`, `mul_radBasis_val_apply`, `radBasis_mul_radBasis`.
- `jacobsonRadicalEquivFun`, `jacobsonRadicalBasis`, `eq_sum_radBasis`, `span_radBasis_eq_top`,
  `jacobsonRadical_eq_span`, `radBasis_mul_eq_sum`, `mul_radBasis_eq_sum`.
- `mem_annihilator_jacobsonRadical_iff`, `radBasis_mem_annihilator_iff`,
  `annihilator_jacobsonRadical_eq_span`.
- `radBasis_mem_squareSubmodule_iff`, `mem_squareSubmodule_jacobsonRadical_iff`,
  `squareSubmodule_jacobsonRadical_eq_span`.

## Source correspondence

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`): Subsection 1.4 and Section 4.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_24881

open Finset IncidenceAlgebra

section JacobsonCommRing
variable (K X : Type*) [CommRing K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The Jacobson radical $J(I(X, K))$ realized as a non-unital $K$-subalgebra of
`IncidenceAlgebra K X`. -/
@[expose] def jacobsonRadical : NonUnitalSubalgebra K (IncidenceAlgebra K X) :=
  ((Ring.jacobson (IncidenceAlgebra K X)).restrictScalars K).toNonUnitalSubalgebra
    (fun _ _ _ hy ↦ (Ring.jacobson (IncidenceAlgebra K X)).mul_mem_left _ hy)

theorem jacobsonRadical_def :
    jacobsonRadical K X =
      ((Ring.jacobson (IncidenceAlgebra K X)).restrictScalars K).toNonUnitalSubalgebra
        (fun _ _ _ hy ↦ (Ring.jacobson (IncidenceAlgebra K X)).mul_mem_left _ hy) := rfl

variable {K X}

@[simp, grind =] theorem mem_jacobsonRadical_iff_mem_jacobson {f : IncidenceAlgebra K X} :
    f ∈ jacobsonRadical K X ↔ f ∈ Ring.jacobson (IncidenceAlgebra K X) := Iff.rfl

@[simp, grind =] theorem jacobsonRadical_zero_val_apply (a b : X) :
    (0 : jacobsonRadical K X).1 a b = 0 := rfl

@[simp, grind =] theorem jacobsonRadical_add_val_apply (f g : jacobsonRadical K X) (a b : X) :
    (f + g).1 a b = f.1 a b + g.1 a b := rfl

@[simp, grind =] theorem jacobsonRadical_sub_val_apply (f g : jacobsonRadical K X) (a b : X) :
    (f - g).1 a b = f.1 a b - g.1 a b := rfl

@[simp, grind =] theorem jacobsonRadical_smul_val_apply (c : K) (f : jacobsonRadical K X)
    (a b : X) : (c • f).1 a b = c * f.1 a b := rfl

/-- Entrywise evaluation of a finite sum in `jacobsonRadical K X`. -/
@[grind =] theorem jacobsonRadical_sum_val_apply {ι : Type*} (s : Finset ι)
    (g : ι → jacobsonRadical K X) (a b : X) :
    (∑ i ∈ s, g i).1 a b = ∑ i ∈ s, (g i).1 a b := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons _ _ _ ih => rw [sum_cons, jacobsonRadical_add_val_apply, ih, sum_cons]

end JacobsonCommRing

section JacobsonField
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Over a field $K$, $f \in J(I(X, K))$ iff $f(x, x) = 0$ for all $x \in X$. -/
@[grind =] theorem mem_jacobsonRadical_iff {f : IncidenceAlgebra K X} :
    f ∈ jacobsonRadical K X ↔ ∀ x : X, f x x = 0 := by
  rw [mem_jacobsonRadical_iff_mem_jacobson, jacobson_eq_strictIdeal, mem_strictIdeal_iff]

@[simp, grind =] theorem jacobsonRadical_val_apply_self (f : jacobsonRadical K X) (x : X) :
    f.1 x x = 0 := mem_jacobsonRadical_iff.mp f.2 x

/-- Any $f \in J(I(X, K))$ over a field $K$ vanishes at $(x, y)$ whenever $x \not< y$. -/
theorem jacobsonRadical_val_apply_eq_zero_of_not_lt (f : jacobsonRadical K X) {x y : X}
    (h : ¬ x < y) : f.1 x y = 0 := by
  by_cases hle : x ≤ y
  · exact (eq_of_le_of_not_lt hle h) ▸ jacobsonRadical_val_apply_self f x
  · exact f.1.apply_eq_zero_of_not_le hle

/-- Extensionality for `jacobsonRadical K X` over a field $K$ on strict pairs $x < y$. -/
theorem jacobsonRadical_ext {f g : jacobsonRadical K X}
    (h : ∀ x y : X, x < y → f.1 x y = g.1 x y) : f = g :=
  Subtype.ext <| IncidenceAlgebra.ext fun x y hxy ↦
    (eq_or_lt_of_le hxy).elim (fun heq ↦ by subst heq; simp) (h x y)

variable (K) in
/-- Natural basis element $e_{xy} \in J(I(X, K))$ associated to $x < y$ over a field $K$. -/
@[expose] def radBasis {x y : X} (hxy : x < y) : jacobsonRadical K X :=
  ⟨⟨fun a b ↦ if a = x ∧ b = y then 1 else 0, fun _ _ hab ↦ by
      rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hab hxy.le).elim⟩,
    mem_jacobsonRadical_iff.mpr fun _ ↦ by
      simp only [coe_mk, ite_eq_right_iff]; rintro ⟨rfl, h⟩; exact (hxy.ne h).elim⟩

theorem radBasis_def {x y : X} (hxy : x < y) :
    ⇑(radBasis K hxy).1 = fun a b ↦ if a = x ∧ b = y then (1 : K) else 0 := rfl

@[simp, grind =] theorem radBasis_val_apply {x y : X} (hxy : x < y) (a b : X) :
    (radBasis K hxy).1 a b = if a = x ∧ b = y then 1 else 0 := rfl

/-- Underlying `IncidenceAlgebra` element of `radBasis K hxy` agrees with `stdBasis x y`. -/
theorem radBasis_val_eq_stdBasis [DecidableLE X] {x y : X} (hxy : x < y) :
    (radBasis K hxy).1 = stdBasis x y := by
  ext a b _; simp [radBasis_val_apply, stdBasis_apply, hxy.le]

/-- Every natural basis element $e_{xy} \in J(I(X, K))$ is nonzero over a field $K$. -/
theorem radBasis_ne_zero {x y : X} (hxy : x < y) : radBasis K hxy ≠ 0 := fun h ↦ by
  have h1 : (radBasis K hxy).1 x y = (0 : jacobsonRadical K X).1 x y := by rw [h]
  simp at h1

@[simp] theorem radBasis_inj {x y u v : X} (hxy : x < y) (huv : u < v) :
    radBasis K hxy = radBasis K huv ↔ x = u ∧ y = v := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; rfl⟩
  have h1 : (radBasis K huv).1 x y = (radBasis K hxy).1 x y := by rw [h]
  simpa [radBasis_val_apply] using h1

/-- Entrywise left multiplication: $(e_{xy} \cdot f)(a, b) = f(y, b)$ if $a = x$, else $0$. -/
@[grind =] theorem radBasis_mul_val_apply {x y : X} (hxy : x < y)
    (f : jacobsonRadical K X) (a b : X) :
    (radBasis K hxy * f).1 a b = if a = x then f.1 y b else 0 := by
  change ((radBasis K hxy).1 * f.1) a b = _
  by_cases hab : a ≤ b
  · rw [IncidenceAlgebra.mul_apply]; split_ifs with h
    · subst h; by_cases hyb : y ≤ b
      · rw [sum_eq_single y (fun z _ hzy ↦ by simp [hzy])
          (fun hy ↦ (hy (mem_Icc.mpr ⟨hxy.le, hyb⟩)).elim)]; simp
      · rw [f.1.apply_eq_zero_of_not_le hyb]
        exact sum_eq_zero fun z hz ↦ by
          have hzy : z ≠ y := fun hzy ↦ hyb (hzy ▸ (mem_Icc.mp hz).2); simp [hzy]
    · exact sum_eq_zero fun _ _ ↦ by simp [h]
  · rw [((radBasis K hxy).1 * f.1).apply_eq_zero_of_not_le hab, eq_comm, ite_eq_right_iff]
    rintro rfl; exact f.1.apply_eq_zero_of_not_le fun hyb ↦ hab (hxy.le.trans hyb)

/-- Entrywise right multiplication: $(f \cdot e_{xy})(a, b) = f(a, x)$ if $b = y$, else $0$. -/
@[grind =] theorem mul_radBasis_val_apply (f : jacobsonRadical K X) {x y : X}
    (hxy : x < y) (a b : X) :
    (f * radBasis K hxy).1 a b = if b = y then f.1 a x else 0 := by
  change (f.1 * (radBasis K hxy).1) a b = _
  by_cases hab : a ≤ b
  · rw [IncidenceAlgebra.mul_apply]; split_ifs with h
    · subst h; by_cases hax : a ≤ x
      · rw [sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
          (fun hx ↦ (hx (mem_Icc.mpr ⟨hax, hxy.le⟩)).elim)]; simp
      · rw [f.1.apply_eq_zero_of_not_le hax]
        exact sum_eq_zero fun z hz ↦ by
          have hzx : z ≠ x := fun hzx ↦ hax (hzx ▸ (mem_Icc.mp hz).1); simp [hzx]
    · exact sum_eq_zero fun _ _ ↦ by simp [h]
  · rw [(f.1 * (radBasis K hxy).1).apply_eq_zero_of_not_le hab, eq_comm, ite_eq_right_iff]
    rintro rfl; exact f.1.apply_eq_zero_of_not_le fun hax ↦ hab (hax.trans hxy.le)

/-- Multiplication table of natural basis elements: $e_{xy} e_{uv} = \delta_{yu} e_{xv}$. -/
@[simp, grind =] theorem radBasis_mul_radBasis {x y u v : X} (hxy : x < y) (huv : u < v) :
    radBasis K hxy * radBasis K huv =
      if h : y = u then radBasis K (hxy.trans (h ▸ huv)) else 0 := by
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [radBasis_mul_val_apply, radBasis_val_apply]
  split_ifs with h₁ h₂ h₂ <;> simp_all

variable (K X) in
/-- Linear equivalence identifying `jacobsonRadical K X` with `StrictPair X → K`. -/
@[expose] noncomputable def jacobsonRadicalEquivFun :
    jacobsonRadical K X ≃ₗ[K] (StrictPair X → K) := by
  classical exact
    { toFun := fun f p ↦ f.1 p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨⟨fun a b ↦ if h : a < b then g ⟨(a, b), h⟩ else 0,
            fun _ _ hab ↦ dite_eq_right_iff.mpr fun hlt ↦ (hab hlt.le).elim⟩,
          mem_jacobsonRadical_iff.mpr fun _ ↦ by simp⟩
      left_inv := fun f ↦ jacobsonRadical_ext fun x y hxy ↦ by simp [hxy]
      right_inv := fun g ↦ funext fun ⟨⟨x, y⟩, hxy⟩ ↦ by simp [hxy] }

@[simp, grind =] theorem jacobsonRadicalEquivFun_apply (f : jacobsonRadical K X)
    (p : StrictPair X) : jacobsonRadicalEquivFun K X f p = f.1 p.1.1 p.1.2 := rfl

@[simp, grind =] theorem jacobsonRadicalEquivFun_symm_val_apply (g : StrictPair X → K)
    (a b : X) : ((jacobsonRadicalEquivFun K X).symm g).1 a b =
      (by classical exact if h : a < b then g ⟨(a, b), h⟩ else 0) := by
  simp [jacobsonRadicalEquivFun]

/-- Membership criterion for $\mathrm{Ann}(J(I(X, K)))$: $f \in \mathrm{Ann}(J)$ iff every
$f(x, y) \ne 0$ ($x < y$) has $x$ minimal and $y$ maximal. -/
theorem mem_annihilator_jacobsonRadical_iff {f : jacobsonRadical K X} :
    f ∈ NonAssocAlgebra.annihilator K (jacobsonRadical K X) ↔
      ∀ x y : X, x < y → f.1 x y ≠ 0 → IsMin x ∧ IsMax y := by
  rw [NonAssocAlgebra.mem_annihilator_iff]
  constructor
  · intro hf x y _ hne
    refine ⟨not_not.mp fun hxmin ↦ hne ?_, not_not.mp fun hymax ↦ hne ?_⟩
    · obtain ⟨u, hux⟩ := not_isMin_iff.mp hxmin
      have h0 : (radBasis K hux * f).1 u y = (0 : jacobsonRadical K X).1 u y := by
        rw [(hf (radBasis K hux)).2]
      rwa [radBasis_mul_val_apply, ite_eq_left rfl, jacobsonRadical_zero_val_apply] at h0
    · obtain ⟨v, hyv⟩ := not_isMax_iff.mp hymax
      have h0 : (f * radBasis K hyv).1 x v = (0 : jacobsonRadical K X).1 x v := by
        rw [(hf (radBasis K hyv)).1]
      rwa [mul_radBasis_val_apply, ite_eq_left rfl, jacobsonRadical_zero_val_apply] at h0
  · intro hf g
    refine ⟨jacobsonRadical_ext fun a b _ ↦ ?_, jacobsonRadical_ext fun a b _ ↦ ?_⟩
    · change (f.1 * g.1) a b = 0; rw [IncidenceAlgebra.mul_apply]
      refine sum_eq_zero fun z hz ↦ ?_
      rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with rfl | haz
      · simp
      · rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hzb
        · simp
        · by_cases h0 : f.1 a z = 0
          · simp [h0]
          · exact ((hf a z haz h0).2.not_lt hzb).elim
    · change (g.1 * f.1) a b = 0; rw [IncidenceAlgebra.mul_apply]
      refine sum_eq_zero fun z hz ↦ ?_
      rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with rfl | haz
      · simp
      · rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hzb
        · simp
        · by_cases h0 : f.1 z b = 0
          · simp [h0]
          · exact ((hf z b hzb h0).1.not_lt haz).elim

/-- $e_{xy} \in \mathrm{Ann}(J(I(X, K)))$ iff $x$ is minimal and $y$ is maximal. -/
@[grind =] theorem radBasis_mem_annihilator_iff {x y : X} (hxy : x < y) :
    radBasis K hxy ∈ NonAssocAlgebra.annihilator K (jacobsonRadical K X) ↔
      IsMin x ∧ IsMax y := by
  rw [mem_annihilator_jacobsonRadical_iff]
  refine ⟨fun h ↦ h x y hxy (by simp), fun h u v _ hne ↦ ?_⟩
  simp only [radBasis_val_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
  exact hne.1 ▸ hne.2 ▸ h

private lemma squareSubmodule_le_covBy_vanish :
    NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) ≤
      { carrier := {f | ∀ x y : X, x < y → intervalLength x y = 1 → f.1 x y = 0}
        add_mem' := fun {f g} hf hg x y hxy hl ↦ by
          change f.1 x y + g.1 x y = 0; rw [hf x y hxy hl, hg x y hxy hl, add_zero]
        zero_mem' := fun _ _ _ _ ↦ rfl
        smul_mem' := fun c {f} hf x y hxy hl ↦ by
          change c * f.1 x y = 0; rw [hf x y hxy hl, mul_zero] } := by
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  intro g _ h _ x y hxy hl
  have hcov : x ⋖ y := (intervalLength_eq_one_iff_covBy hxy).mp hl
  change (g.1 * h.1) x y = 0; rw [IncidenceAlgebra.mul_apply]
  refine sum_eq_zero fun z hz ↦ ?_
  rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with rfl | hxz
  · simp
  · rcases eq_or_lt_of_le (mem_Icc.mp hz).2 with rfl | hzy
    · simp
    · exact (hcov.2 hxz hzy).elim

/-- $e_{xy} \in J(I(X, K)) \cdot J(I(X, K))$ iff $1 < l(x, y)$. -/
@[simp, grind =] theorem radBasis_mem_squareSubmodule_iff {x y : X} (hxy : x < y) :
    radBasis K hxy ∈ NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) ↔
      1 < intervalLength x y := by
  refine ⟨fun hmem ↦ ?_, fun hlt ↦ ?_⟩
  · have h1 : 1 ≤ intervalLength x y := one_le_intervalLength_of_lt hxy
    by_contra hnotlt
    have h0 := squareSubmodule_le_covBy_vanish hmem x y hxy (by omega)
    simp at h0
  · obtain ⟨z, hxz, hzy⟩ := (one_lt_intervalLength_iff_exists_oo hxy).mp hlt
    have hmul : radBasis K hxz * radBasis K hzy = radBasis K hxy := by simp
    rw [← hmul]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _

end JacobsonField

section JacobsonFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X] [DecidableEq X]

variable (K X) in
/-- Canonical $K$-basis of `jacobsonRadical K X` indexed by `StrictPair X`. -/
noncomputable def jacobsonRadicalBasis :
    Module.Basis (StrictPair X) K (jacobsonRadical K X) :=
  Module.Basis.ofEquivFun (jacobsonRadicalEquivFun K X)

@[simp, grind =] theorem jacobsonRadicalBasis_repr_apply (f : jacobsonRadical K X)
    (p : StrictPair X) : (jacobsonRadicalBasis K X).repr f p = f.1 p.1.1 p.1.2 := by
  simp [jacobsonRadicalBasis]

@[simp, grind =] theorem jacobsonRadicalBasis_apply (p : StrictPair X) :
    jacobsonRadicalBasis K X p = radBasis K p.2 := by
  classical
  refine jacobsonRadical_ext fun a b hab ↦ ?_
  simp only [jacobsonRadicalBasis, Module.Basis.coe_ofEquivFun,
    jacobsonRadicalEquivFun_symm_val_apply, radBasis_val_apply, hab, ↓reduceDIte]
  by_cases h : (⟨(a, b), hab⟩ : StrictPair X) = p
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, eq_comm, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (h rfl).elim

private lemma mem_submodule_of_radBasis {M : Submodule K (jacobsonRadical K X)}
    {f : jacobsonRadical K X} (h : ∀ p : StrictPair X, f.1 p.1.1 p.1.2 ≠ 0 →
      radBasis K p.2 ∈ M) : f ∈ M := by
  classical
  cases nonempty_fintype X; rw [← (jacobsonRadicalBasis K X).sum_repr f]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [jacobsonRadicalBasis_repr_apply, jacobsonRadicalBasis_apply]
  exact if hfp : f.1 p.1.1 p.1.2 = 0 then by rw [hfp, zero_smul]; exact M.zero_mem
  else M.smul_mem _ (h p hfp)

/-- $\mathrm{Ann}(J(I(X, K))) = \mathrm{span}_K\{e_{xy} : \mathrm{IsMin}(x) \land x < y \land
\mathrm{IsMax}(y)\}$. -/
theorem annihilator_jacobsonRadical_eq_span :
    NonAssocAlgebra.annihilator K (jacobsonRadical K X) =
      Submodule.span K {e : jacobsonRadical K X | ∃ (x y : X) (h : x < y),
        IsMin x ∧ IsMax y ∧ e = radBasis K h} := by
  refine le_antisymm (fun f hf ↦ mem_submodule_of_radBasis fun p hfp ↦ ?_)
    (Submodule.span_le.mpr ?_)
  · obtain ⟨hmin, hmax⟩ := (mem_annihilator_jacobsonRadical_iff.mp hf) p.1.1 p.1.2 p.2 hfp
    exact Submodule.subset_span ⟨p.1.1, p.1.2, p.2, hmin, hmax, rfl⟩
  · rintro _ ⟨x, y, h, hmin, hmax, rfl⟩; exact (radBasis_mem_annihilator_iff h).mpr ⟨hmin, hmax⟩

/-- $f \in J(I(X, K)) \cdot J(I(X, K))$ iff $f(x, y) = 0$ whenever $x < y$ has $l(x, y) = 1$. -/
theorem mem_squareSubmodule_jacobsonRadical_iff {f : jacobsonRadical K X} :
    f ∈ NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) ↔
      ∀ x y : X, x < y → intervalLength x y = 1 → f.1 x y = 0 := by
  refine ⟨fun hf ↦ squareSubmodule_le_covBy_vanish hf, fun hf ↦
    mem_submodule_of_radBasis fun p hfp ↦ ?_⟩
  have h1 : 1 ≤ intervalLength p.1.1 p.1.2 := one_le_intervalLength_of_lt p.2
  have hne1 : intervalLength p.1.1 p.1.2 ≠ 1 := fun heq ↦ hfp (hf p.1.1 p.1.2 p.2 heq)
  exact (radBasis_mem_squareSubmodule_iff p.2).mpr (by omega)

/-- $J(I(X, K)) \cdot J(I(X, K)) = \mathrm{span}_K\{e_{xy} : x < y \land 1 < l(x, y)\}$. -/
theorem squareSubmodule_jacobsonRadical_eq_span :
    NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) =
      Submodule.span K {e : jacobsonRadical K X | ∃ (x y : X) (h : x < y),
        1 < intervalLength x y ∧ e = radBasis K h} := by
  refine le_antisymm (fun f hf ↦ mem_submodule_of_radBasis fun p hfp ↦ ?_)
    (Submodule.span_le.mpr ?_)
  · have h1 : 1 ≤ intervalLength p.1.1 p.1.2 := one_le_intervalLength_of_lt p.2
    have hne1 : intervalLength p.1.1 p.1.2 ≠ 1 := fun heq ↦
      hfp ((mem_squareSubmodule_jacobsonRadical_iff.mp hf) p.1.1 p.1.2 p.2 heq)
    exact Submodule.subset_span ⟨p.1.1, p.1.2, p.2, by omega, rfl⟩
  · rintro _ ⟨x, y, h, hlt, rfl⟩; exact (radBasis_mem_squareSubmodule_iff h).mpr hlt

end JacobsonFinite

private lemma incidence_sum_apply {K X ι : Type*} [AddCommMonoid K] [LE X]
    (s : Finset ι) (g : ι → IncidenceAlgebra K X) (a b : X) :
    (∑ i ∈ s, g i) a b = ∑ i ∈ s, g i a b := by
  induction s using Finset.cons_induction with
  | empty => simp [IncidenceAlgebra.zero_apply]
  | cons _ _ _ ih => simp [IncidenceAlgebra.add_apply, ih]

section StdBasis
variable {K X : Type*} [Semiring K] [PartialOrder X] [LocallyFiniteOrder X]
  [DecidableEq X] [DecidableLE X]

/-- Multiplication of natural basis elements: $e_{xy} \cdot e_{uv} = \delta_{yu} e_{xv}$ for
$x \le y$ and $u \le v$ in $X$. -/
theorem stdBasis_mul_of_le {x y u v : X} (hxy : x ≤ y) (huv : u ≤ v) :
    (stdBasis x y : IncidenceAlgebra K X) * stdBasis u v =
      if y = u then stdBasis x v else 0 := by
  simp [IncidenceAlgebra.stdBasis_mul_stdBasis, hxy, huv]

end StdBasis

section StdBasisFintype
variable {K X : Type*} [Semiring K] [PartialOrder X] [Fintype X] [LocallyFiniteOrder X]
  [DecidableEq X] [DecidableLE X]

/-- Left multiplication formula $e_{xy} \cdot f = \sum_{v \ge y} f(y, v) e_{xv}$ in $I(X, K)$. -/
theorem stdBasis_mul_eq_sum {x y : X} (hxy : x ≤ y) (f : IncidenceAlgebra K X) :
    (stdBasis x y : IncidenceAlgebra K X) * f =
      ∑ v : {v : X // y ≤ v}, f y v.1 • (stdBasis x v.1 : IncidenceAlgebra K X) := by
  ext a b hab
  rw [IncidenceAlgebra.mul_apply, incidence_sum_apply]
  simp_rw [constSMul_apply, smul_eq_mul, stdBasis_apply]
  by_cases hax : a = x
  · subst hax
    by_cases hyb : y ≤ b
    · rw [sum_eq_single y (fun z _ hzy ↦ by simp [hzy])
        (fun hy ↦ (hy (mem_Icc.mpr ⟨hxy, hyb⟩)).elim)]
      rw [sum_eq_single ⟨b, hyb⟩ (fun v _ hv ↦ ?_) (fun hb ↦ (hb (mem_univ _)).elim)]
      · simp [hxy, hab]
      · have hbv : b ≠ v.1 := fun heq ↦ hv (Subtype.ext heq.symm)
        simp [hbv]
    · rw [sum_eq_zero (s := Icc a b) fun z hz ↦ ?_]
      · refine (sum_eq_zero fun v _ ↦ ?_).symm
        have hbv : b ≠ v.1 := fun heq ↦ hyb (heq.symm ▸ v.2)
        simp [hbv]
      · have hzy : z ≠ y := fun hzy ↦ hyb (hzy ▸ (mem_Icc.mp hz).2)
        simp [hzy]
  · rw [sum_eq_zero (s := Icc a b) fun z _ ↦ by simp [hax]]
    exact (sum_eq_zero fun v _ ↦ by simp [hax]).symm

/-- Right multiplication formula $f \cdot e_{xy} = \sum_{u \le x} f(u, x) e_{uy}$ in $I(X, K)$. -/
theorem mul_stdBasis_eq_sum (f : IncidenceAlgebra K X) {x y : X} (hxy : x ≤ y) :
    f * (stdBasis x y : IncidenceAlgebra K X) =
      ∑ u : {u : X // u ≤ x}, f u.1 x • (stdBasis u.1 y : IncidenceAlgebra K X) := by
  ext a b hab
  rw [IncidenceAlgebra.mul_apply, incidence_sum_apply]
  simp_rw [constSMul_apply, smul_eq_mul, stdBasis_apply]
  by_cases hby : b = y
  · subst hby
    by_cases hax : a ≤ x
    · rw [sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
        (fun hx ↦ (hx (mem_Icc.mpr ⟨hax, hxy⟩)).elim)]
      rw [sum_eq_single ⟨a, hax⟩ (fun u _ hu ↦ ?_) (fun ha ↦ (ha (mem_univ _)).elim)]
      · simp [hxy, hab]
      · have hua : a ≠ u.1 := fun heq ↦ hu (Subtype.ext heq.symm)
        simp [hua]
    · rw [sum_eq_zero (s := Icc a b) fun z hz ↦ ?_]
      · refine (sum_eq_zero fun u _ ↦ ?_).symm
        have hua : a ≠ u.1 := fun heq ↦ hax (heq.symm ▸ u.2)
        simp [hua]
      · have hzx : z ≠ x := fun hzx ↦ hax (hzx ▸ (mem_Icc.mp hz).1)
        simp [hzx]
  · rw [sum_eq_zero (s := Icc a b) fun z _ ↦ by simp [hby]]
    exact (sum_eq_zero fun u _ ↦ by simp [hby]).symm

end StdBasisFintype

section JacobsonFintype
variable {K X : Type*} [Field K] [PartialOrder X] [Fintype X] [LocallyFiniteOrder X] [DecidableEq X]

/-- Expansion of any $f \in J(I(X, K))$ in the natural basis $\{e_{xy} : x < y\}$. -/
theorem eq_sum_radBasis [DecidableLT X] (f : jacobsonRadical K X) :
    f = ∑ p : StrictPair X, f.1 p.1.1 p.1.2 • radBasis K p.2 := by
  conv_lhs => rw [← (jacobsonRadicalBasis K X).sum_repr f]
  exact sum_congr rfl fun p _ ↦ by rw [jacobsonRadicalBasis_repr_apply, jacobsonRadicalBasis_apply]

/-- Left multiplication formula $e_{xy} \cdot f = \sum_{v > y} f(y, v) e_{xv}$. -/
theorem radBasis_mul_eq_sum [DecidableLT X] {x y : X} (hxy : x < y) (f : jacobsonRadical K X) :
    radBasis K hxy * f = ∑ v : {v : X // y < v}, f.1 y v.1 • radBasis K (hxy.trans v.2) := by
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [radBasis_mul_val_apply, jacobsonRadical_sum_val_apply]; split_ifs with h
  · subst h; by_cases hyb : y < b
    · rw [sum_eq_single ⟨b, hyb⟩ (fun v _ hv ↦ ?_) (fun hb ↦ (hb (mem_univ _)).elim)]
      · simp
      · have hvb : b ≠ v.1 := fun heq ↦ hv (Subtype.ext heq.symm); simp [hvb]
    · rw [jacobsonRadical_val_apply_eq_zero_of_not_lt f hyb]
      exact (sum_eq_zero fun v _ ↦ by
        have hvb : b ≠ v.1 := fun heq ↦ hyb (heq ▸ v.2); simp [hvb]).symm
  · exact (sum_eq_zero fun v _ ↦ by simp [h]).symm

/-- Right multiplication formula $f \cdot e_{xy} = \sum_{u < x} f(u, x) e_{uy}$. -/
theorem mul_radBasis_eq_sum [DecidableLT X] (f : jacobsonRadical K X) {x y : X} (hxy : x < y) :
    f * radBasis K hxy = ∑ u : {u : X // u < x}, f.1 u.1 x • radBasis K (u.2.trans hxy) := by
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [mul_radBasis_val_apply, jacobsonRadical_sum_val_apply]; split_ifs with h
  · subst h; by_cases hax : a < x
    · rw [sum_eq_single ⟨a, hax⟩ (fun u _ hu ↦ ?_) (fun ha ↦ (ha (mem_univ _)).elim)]
      · simp
      · have hua : a ≠ u.1 := fun heq ↦ hu (Subtype.ext heq.symm); simp [hua]
    · rw [jacobsonRadical_val_apply_eq_zero_of_not_lt f hax]
      exact (sum_eq_zero fun u _ ↦ by
        have hua : a ≠ u.1 := fun heq ↦ hax (heq ▸ u.2); simp [hua]).symm
  · exact (sum_eq_zero fun u _ ↦ by simp [h]).symm

end JacobsonFintype

section JacobsonSpanFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X] [DecidableEq X]

/-- The natural basis $\{e_{xy} : x < y\}$ spans $J(I(X, K))$ over $K$. -/
theorem span_radBasis_eq_top :
    Submodule.span K (Set.range fun p : StrictPair X ↦ radBasis K p.2) = ⊤ := by
  classical
  cases nonempty_fintype X
  refine eq_top_iff.mpr fun f _ ↦ ?_
  rw [eq_sum_radBasis f]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- In $I(X, K)$, $J(I(X, K)) = \mathrm{span}_K\{e_{xy} : x < y\}$. -/
theorem jacobsonRadical_eq_span [DecidableLE X] :
    (jacobsonRadical K X).toSubmodule =
      Submodule.span K {e : IncidenceAlgebra K X | ∃ x y : X, x < y ∧ e = stdBasis x y} := by
  classical
  cases nonempty_fintype X
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsum : (⟨f, hf⟩ : jacobsonRadical K X) =
        ∑ p : StrictPair X, f p.1.1 p.1.2 • radBasis K p.2 :=
      eq_sum_radBasis ⟨f, hf⟩
    have hval : f = ∑ p : StrictPair X, f p.1.1 p.1.2 • (stdBasis p.1.1 p.1.2 :
        IncidenceAlgebra K X) := by
      ext a b _
      have h1 := congr_arg (fun g : jacobsonRadical K X ↦ g.1 a b) hsum
      dsimp only at h1
      rw [h1, jacobsonRadical_sum_val_apply, incidence_sum_apply]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [jacobsonRadical_smul_val_apply, radBasis_val_eq_stdBasis p.2, constSMul_apply,
        smul_eq_mul]
    rw [hval]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1.1, p.1.2, p.2, rfl⟩)
  · rintro _ ⟨x, y, hxy, rfl⟩
    change (stdBasis x y : IncidenceAlgebra K X) ∈ jacobsonRadical K X
    rw [mem_jacobsonRadical_iff_mem_jacobson, jacobson_eq_strictIdeal]
    exact stdBasis_mem_strictIdeal_of_lt hxy

end JacobsonSpanFinite

end Papers.arxiv_2512_24881
