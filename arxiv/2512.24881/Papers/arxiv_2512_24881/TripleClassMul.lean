module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Khrypchenko, "Totally compatible
   structures on the radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881, DOI: https://doi.org/10.46298/jonas.17219. Original paper
   copyright (c) 2025 the author(s), licensed CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Compatible
public import Papers.arxiv_2512_24881.IncidenceRadical

/-!
# Equivalence-Class Bilinear Structures on the Radical of an Incidence Algebra

Construction and compatibility properties of the $K$-bilinear products $*_{\mathcal{C}}$ on the
Jacobson radical $J(I(X, K))$ of the incidence algebra of a locally finite or finite poset $X$
over a field $K$ (formalized under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound` inside `namespace Papers.arxiv_2512_24881`):

1. **Class multiplications $*_{\mathcal{C}}$**:
   for each $\approx$-equivalence class $\mathcal{C} \in X^3_< / {\approx}$
   (`StrictTripleQuot X`), the $K$-bilinear multiplication `tripleClassMul K C` on
   `jacobsonRadical K X` acting on natural basis elements $e_{xy}, e_{uv}$ by
   $e_{xy} *_{\mathcal{C}} e_{uv} = e_{xv}$ when $y = u$ and $[(x, y, v)]_{\approx} = \mathcal{C}$
   and $0$ otherwise (`tripleClassMul`, `tripleClassMul_def`, `tripleClassMul_val_apply`,
   `tripleClassMul_radBasis`).
2. **Total compatibility and mutual annihilation**:
   proof that each $*_{\mathcal{C}}$ is a totally compatible structure on $J(I(X, K))$
   (`isTotallyCompatibleStructure_tripleClassMul`), that distinct classes $*_{\mathcal{C}}$ and
   $*_{\mathcal{D}}$ ($\mathcal{C} \ne \mathcal{D}$) are mutually annihilating and totally
   compatible (`areMutuallyAnnihilating_tripleClassMul_of_ne`,
   `isTotallyCompatible_tripleClassMul_of_ne`), and that over a finite poset $X$ each
   $*_{\mathcal{C}}$ is mutually annihilating and totally compatible with every
   annihilator-valued bilinear product
   (`areMutuallyAnnihilating_tripleClassMul_of_isAnnihilatorValuedBilin`,
   `isTotallyCompatible_tripleClassMul_of_isAnnihilatorValuedBilin`).
3. **Closure under sums with annihilator-valued structures**:
   characterization and sufficiency for $\bullet + \mathrm{lin}$ and
   $\bullet + \sum_{\mathcal{C}} \alpha_{\mathcal{C}} *_{\mathcal{C}}$ to be totally compatible
   structures on $J(I(X, K))$, together with the basis evaluation formula
   `finsum_tripleClassMul_radBasis`.

## Main declarations

- `tripleClassMul`, `tripleClassMul_def`, `tripleClassMul_val_apply`,
  `tripleClassMul_radBasis_of_ne`, `tripleClassMul_radBasis_same_of_mk_eq`,
  `tripleClassMul_radBasis_same_of_mk_ne`, `tripleClassMul_radBasis`.
- `isTotallyCompatibleStructure_tripleClassMul`, `areMutuallyAnnihilating_tripleClassMul_of_ne`,
  `isTotallyCompatible_tripleClassMul_of_ne`.
- `areMutuallyAnnihilating_tripleClassMul_of_isAnnihilatorValuedBilin`,
  `isTotallyCompatible_tripleClassMul_of_isAnnihilatorValuedBilin`,
  `isTotallyCompatibleStructure_add_iff_of_mem_span_tripleClassMul`,
  `isTotallyCompatibleStructure_add_of_mem_span_tripleClassMul`,
  `finsum_smul_tripleClassMul_mem_span`, `isTotallyCompatibleStructure_add_finsum_tripleClassMul`,
  `finsum_tripleClassMul_radBasis`.

## Source correspondence

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`), Section 5:
- `\label{e_xy*_Ce_uv=e_xz-or-0}`, `\label{*_C-tot-comp-with-cdot}`:
  `tripleClassMul`, `tripleClassMul_radBasis`, `isTotallyCompatibleStructure_tripleClassMul`.
- `\label{*_C-tot-comp-with-bl}`:
  `areMutuallyAnnihilating_tripleClassMul_of_isAnnihilatorValuedBilin`,
  `isTotallyCompatible_tripleClassMul_of_isAnnihilatorValuedBilin`.
- `\label{*_C-tot-comp-with-*_D}`: `areMutuallyAnnihilating_tripleClassMul_of_ne`,
  `isTotallyCompatible_tripleClassMul_of_ne`.
- `\label{bl+lin-comb-*_C-tot-comp}`:
  `isTotallyCompatibleStructure_add_of_mem_span_tripleClassMul`,
  `isTotallyCompatibleStructure_add_finsum_tripleClassMul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_24881

open Finset IncidenceAlgebra

/-! ### 1. Combinatorial helpers for chained strict triples and iterated intervals -/

section CombinatorialHelpers

private lemma mk_chainedSetoid_four_eq {X : Type*} [PartialOrder X] {a b c d : X}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Quotient.mk (StrictTriple.chainedSetoid X) ⟨(a, b, c), hab, hbc⟩ =
      Quotient.mk (StrictTriple.chainedSetoid X) ⟨(a, c, d), hab.trans hbc, hcd⟩ ∧
    Quotient.mk (StrictTriple.chainedSetoid X) ⟨(a, c, d), hab.trans hbc, hcd⟩ =
      Quotient.mk (StrictTriple.chainedSetoid X) ⟨(b, c, d), hbc, hcd⟩ ∧
    Quotient.mk (StrictTriple.chainedSetoid X) ⟨(b, c, d), hbc, hcd⟩ =
      Quotient.mk (StrictTriple.chainedSetoid X) ⟨(a, b, d), hab, hbc.trans hcd⟩ := by
  obtain ⟨h1, h2, h3⟩ := StrictTriple.chainedSetoid_four_chain hab hbc hcd
  exact ⟨Quotient.sound h1, Quotient.sound h2, Quotient.sound h3⟩

private lemma sum_Ioo_Ioo_swap {K X : Type*} [AddCommMonoid K] [PartialOrder X]
    [LocallyFiniteOrder X] (a d : X) (G : ∀ b c : X, a < b → b < c → c < d → K) :
    (∑ c ∈ (Finset.Ioo a d).attach, ∑ b ∈ (Finset.Ioo a c.1).attach,
      G b.1 c.1 (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp b.2).2 (Finset.mem_Ioo.mp c.2).2) =
    ∑ b ∈ (Finset.Ioo a d).attach, ∑ c ∈ (Finset.Ioo b.1 d).attach,
      G b.1 c.1 (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨⟨p.2.1, Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp p.2.2).1,
        (Finset.mem_Ioo.mp p.2.2).2.trans (Finset.mem_Ioo.mp p.1.2).2⟩⟩,
      ⟨p.1.1, Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp p.2.2).2, (Finset.mem_Ioo.mp p.1.2).2⟩⟩⟩)
    (fun q _ ↦ ⟨⟨q.2.1, Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp q.1.2).1.trans
        (Finset.mem_Ioo.mp q.2.2).1, (Finset.mem_Ioo.mp q.2.2).2⟩⟩,
      ⟨q.1.1, Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp q.1.2).1, (Finset.mem_Ioo.mp q.2.2).1⟩⟩⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
    (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ rfl) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ rfl)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ rfl)

end CombinatorialHelpers

/-! ### 2. Bilinear structures $*_{\mathcal{C}}$ on locally finite posets -/

section TripleClassMulLocallyFinite
variable {K X : Type*} [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

private noncomputable def tripleClassEntry (C : StrictTripleQuot X)
    (f g : jacobsonRadical K X) (a b : X) : K :=
  ∑ y ∈ (Finset.Ioo a b).attach,
    (by
      classical
      exact if Quotient.mk (StrictTriple.chainedSetoid X)
          ⟨(a, y.1, b), (Finset.mem_Ioo.mp y.2).1, (Finset.mem_Ioo.mp y.2).2⟩ = C
        then f.1 a y.1 * g.1 y.1 b else 0)

private lemma tripleClassEntry_eq_zero_of_not_le (C : StrictTripleQuot X)
    (f g : jacobsonRadical K X) {a b : X} (hab : ¬ a ≤ b) :
    tripleClassEntry C f g a b = 0 :=
  Finset.sum_eq_zero fun y _ ↦
    (hab ((Finset.mem_Ioo.mp y.2).1.trans (Finset.mem_Ioo.mp y.2).2).le).elim

private lemma tripleClassEntry_self (C : StrictTripleQuot X)
    (f g : jacobsonRadical K X) (x : X) :
    tripleClassEntry C f g x x = 0 :=
  Finset.sum_eq_zero fun y _ ↦
    (((Finset.mem_Ioo.mp y.2).1.trans (Finset.mem_Ioo.mp y.2).2).ne rfl).elim

variable (K) in
/-- The $K$-bilinear multiplication $*_{\mathcal{C}}$ on $J(I(X, K))$ associated to an
$\approx$-equivalence class $\mathcal{C} \in X^3_< / {\approx}$, summing $f(a, y) g(y, b)$ over
intermediate elements $a < y < b$ with $[(a, y, b)]_{\approx} = \mathcal{C}$. -/
noncomputable def tripleClassMul (C : StrictTripleQuot X) :
    jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X where
  toFun f :=
    { toFun := fun g ↦
        ⟨⟨tripleClassEntry C f g, fun _ _ hab ↦ tripleClassEntry_eq_zero_of_not_le C f g hab⟩,
          mem_jacobsonRadical_iff.mpr (tripleClassEntry_self C f g)⟩
      map_add' := fun g₁ g₂ ↦ jacobsonRadical_ext fun a b _ ↦ by
        classical
        change tripleClassEntry C f (g₁ + g₂) a b =
          tripleClassEntry C f g₁ a b + tripleClassEntry C f g₂ a b
        simp only [tripleClassEntry, jacobsonRadical_add_val_apply, mul_add,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      map_smul' := fun r g ↦ jacobsonRadical_ext fun a b _ ↦ by
        classical
        change tripleClassEntry C f (r • g) a b = r * tripleClassEntry C f g a b
        simp only [tripleClassEntry, jacobsonRadical_smul_val_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ jacobsonRadical_ext fun a b _ ↦ by
    classical
    change tripleClassEntry C (f₁ + f₂) g a b =
      tripleClassEntry C f₁ g a b + tripleClassEntry C f₂ g a b
    simp only [tripleClassEntry, jacobsonRadical_add_val_apply, add_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' r f := LinearMap.ext fun g ↦ jacobsonRadical_ext fun a b _ ↦ by
    classical
    change tripleClassEntry C (r • f) g a b = r * tripleClassEntry C f g a b
    simp only [tripleClassEntry, jacobsonRadical_smul_val_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

variable (K) in
/-- Unapplied function-valued definition of `tripleClassMul K C f g`. -/
theorem tripleClassMul_def (C : StrictTripleQuot X) (f g : jacobsonRadical K X) :
    ⇑(tripleClassMul K C f g).1 = fun a b ↦
      ∑ y ∈ (Finset.Ioo a b).attach,
        (by
          classical
          exact if Quotient.mk (StrictTriple.chainedSetoid X)
              ⟨(a, y.1, b), (Finset.mem_Ioo.mp y.2).1, (Finset.mem_Ioo.mp y.2).2⟩ = C
            then f.1 a y.1 * g.1 y.1 b else 0) := by rfl

/-- Entrywise formula for `tripleClassMul K C f g` at $(a, b) \in X \times X$. -/
@[grind =] theorem tripleClassMul_val_apply (C : StrictTripleQuot X)
    (f g : jacobsonRadical K X) (a b : X) :
    (tripleClassMul K C f g).1 a b =
      ∑ y ∈ (Finset.Ioo a b).attach,
        (by
          classical
          exact if Quotient.mk (StrictTriple.chainedSetoid X)
              ⟨(a, y.1, b), (Finset.mem_Ioo.mp y.2).1, (Finset.mem_Ioo.mp y.2).2⟩ = C
            then f.1 a y.1 * g.1 y.1 b else 0) := by rfl

/-- When $y \ne u$, $e_{xy} *_{\mathcal{C}} e_{uv} = 0$. -/
theorem tripleClassMul_radBasis_of_ne (C : StrictTripleQuot X)
    {x y u v : X} (hxy : x < y) (huv : u < v) (hne : y ≠ u) :
    tripleClassMul K C (radBasis K hxy) (radBasis K huv) = 0 := by
  classical
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [tripleClassMul_val_apply, jacobsonRadical_zero_val_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [radBasis_val_apply, radBasis_val_apply]
  by_cases hwy : w.1 = y; · simp [show w.1 ≠ u from hwy ▸ hne]
  · simp [hwy]

/-- When $[(x, y, v)]_{\approx} = \mathcal{C}$, $e_{xy} *_{\mathcal{C}} e_{yv} = e_{xv}$. -/
theorem tripleClassMul_radBasis_same_of_mk_eq {C : StrictTripleQuot X}
    {x y v : X} (hxy : x < y) (hyv : y < v)
    (hC : Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, hyv⟩ = C) :
    tripleClassMul K C (radBasis K hxy) (radBasis K hyv) = radBasis K (hxy.trans hyv) := by
  classical
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [tripleClassMul_val_apply, radBasis_val_apply]
  by_cases hab : a = x ∧ b = v
  · rcases hab with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single ⟨y, Finset.mem_Ioo.mpr ⟨hxy, hyv⟩⟩]
    · simp [hC]
    · intro w _ hw; simp [show w.1 ≠ y from fun heq ↦ hw (Subtype.ext heq)]
    · intro hmem; exact (hmem (Finset.mem_attach _ _)).elim
  · rw [ite_eq_right hab]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [radBasis_val_apply, radBasis_val_apply]
    by_cases hax : a = x; · simp [show b ≠ v from fun hbv ↦ hab ⟨hax, hbv⟩]
    · simp [hax]

/-- When $[(x, y, v)]_{\approx} \ne \mathcal{C}$, $e_{xy} *_{\mathcal{C}} e_{yv} = 0$. -/
theorem tripleClassMul_radBasis_same_of_mk_ne {C : StrictTripleQuot X}
    {x y v : X} (hxy : x < y) (hyv : y < v)
    (hC : Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, hyv⟩ ≠ C) :
    tripleClassMul K C (radBasis K hxy) (radBasis K hyv) = 0 := by
  classical
  refine jacobsonRadical_ext fun a b _ ↦ ?_
  rw [tripleClassMul_val_apply, jacobsonRadical_zero_val_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [radBasis_val_apply, radBasis_val_apply]
  by_cases haby : a = x ∧ w.1 = y ∧ b = v
  · rcases haby with ⟨rfl, hwy, rfl⟩
    rcases w with ⟨w₀, hw₀⟩; dsimp only at hwy; subst hwy; simp [hC]
  · split_ifs <;> simp_all

/-- Multiplication table of $*_{\mathcal{C}}$ on natural basis elements $e_{xy}, e_{uv}$. -/
@[simp, grind =] theorem tripleClassMul_radBasis (C : StrictTripleQuot X)
    {x y u v : X} (hxy : x < y) (huv : u < v) :
    tripleClassMul K C (radBasis K hxy) (radBasis K huv) =
      if h : y = u then
        (by
          classical
          exact if Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, h ▸ huv⟩ = C
            then radBasis K (hxy.trans (h ▸ huv)) else 0)
      else 0 := by
  classical
  split_ifs with hyu hC
  · subst hyu; exact tripleClassMul_radBasis_same_of_mk_eq hxy huv hC
  · subst hyu; exact tripleClassMul_radBasis_same_of_mk_ne hxy huv hC
  · exact tripleClassMul_radBasis_of_ne C hxy huv hyu

private lemma jacobsonRadical_mul_val_eq_sum_Ioo (f g : jacobsonRadical K X) (a c : X) :
    (f * g).1 a c = ∑ b ∈ (Finset.Ioo a c).attach, f.1 a b.1 * g.1 b.1 c := by
  by_cases hac : a < c
  · change (f.1 * g.1) a c = _
    rw [IncidenceAlgebra.mul_apply,
      Finset.sum_attach (s := Finset.Ioo a c) (f := fun b ↦ f.1 a b * g.1 b c)]
    exact (Finset.sum_subset Finset.Ioo_subset_Icc_self fun b hb hnot ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hb).1 with rfl | hab
      · simp
      · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hb).2 with rfl | hbc
        · simp
        · exact (hnot (Finset.mem_Ioo.mpr ⟨hab, hbc⟩)).elim).symm
  · rw [jacobsonRadical_val_apply_eq_zero_of_not_lt (f * g) hac]
    exact (Finset.sum_eq_zero fun b _ ↦
      (hac ((Finset.mem_Ioo.mp b.2).1.trans (Finset.mem_Ioo.mp b.2).2)).elim).symm

/-- For every $\approx$-equivalence class $\mathcal{C} \in X^3_< / {\approx}$, the bilinear product
$*_{\mathcal{C}}$ is a totally compatible structure on $(J(I(X, K)), \cdot)$. -/
theorem isTotallyCompatibleStructure_tripleClassMul (C : StrictTripleQuot X) :
    NonAssocAlgebra.IsTotallyCompatibleStructure K (A := jacobsonRadical K X)
      (tripleClassMul K C) := by
  classical
  rw [NonAssocAlgebra.isTotallyCompatibleStructure_iff, LinearMap.isAssociative_iff,
    LinearMap.isTotallyCompatible_iff]
  refine ⟨fun f g h ↦ jacobsonRadical_ext fun a d _ ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [tripleClassMul_val_apply]
    refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
      (Eq.trans (sum_Ioo_Ioo_swap a d fun b c hab hbc _ ↦
        if Quotient.mk (StrictTriple.chainedSetoid X) ⟨(a, b, c), hab, hbc⟩ = C
        then f.1 a b * g.1 b c * h.1 c d else 0)
        (Finset.sum_congr rfl fun b _ ↦ ?_).symm)
    · rw [Finset.sum_mul]
      split_ifs with hc
      · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> simp
      · symm; refine Finset.sum_eq_zero fun b _ ↦ ?_
        obtain ⟨h1, -, -⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp b.2).2 (Finset.mem_Ioo.mp c.2).2
        rw [h1]; simp [hc]
    · rw [Finset.mul_sum]
      split_ifs with hb
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        obtain ⟨h1, h2, h3⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2
        rw [h1, h2]; simp [h3, hb, mul_assoc]
      · symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
        obtain ⟨h1, h2, h3⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2
        rw [h1, h2, h3]; simp [hb]
  · simp only [LinearMap.mul_apply']
    refine ⟨jacobsonRadical_ext fun a d _ ↦ ?_, jacobsonRadical_ext fun a d _ ↦ ?_,
      jacobsonRadical_ext fun a d _ ↦ ?_⟩
    · rw [tripleClassMul_val_apply, jacobsonRadical_mul_val_eq_sum_Ioo]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [jacobsonRadical_mul_val_eq_sum_Ioo, tripleClassMul_val_apply,
        Finset.sum_mul, Finset.sum_mul]
      split_ifs with hc
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        obtain ⟨h1, -, -⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp b.2).2 (Finset.mem_Ioo.mp c.2).2
        simp [h1, hc]
      · symm; refine Finset.sum_eq_zero fun b _ ↦ ?_
        obtain ⟨h1, -, -⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp b.2).2 (Finset.mem_Ioo.mp c.2).2
        simp [h1, hc]
    · rw [jacobsonRadical_mul_val_eq_sum_Ioo, jacobsonRadical_mul_val_eq_sum_Ioo]
      refine Eq.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
        (Eq.trans (sum_Ioo_Ioo_swap a d fun b c hab hbc _ ↦
          if Quotient.mk (StrictTriple.chainedSetoid X) ⟨(a, b, c), hab, hbc⟩ = C
          then f.1 a b * g.1 b c * h.1 c d else 0)
          (Finset.sum_congr rfl fun b _ ↦ ?_).symm)
      · rw [tripleClassMul_val_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs <;> simp
      · rw [tripleClassMul_val_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        obtain ⟨h1, h2, -⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2
        rw [h1, h2]; split_ifs <;> simp [mul_assoc]
    · rw [jacobsonRadical_mul_val_eq_sum_Ioo, tripleClassMul_val_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [tripleClassMul_val_apply, jacobsonRadical_mul_val_eq_sum_Ioo,
        Finset.mul_sum, Finset.mul_sum]
      split_ifs with hb
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        obtain ⟨-, -, h3⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2
        simp [h3, hb]
      · refine Finset.sum_eq_zero fun c _ ↦ ?_
        obtain ⟨-, -, h3⟩ := mk_chainedSetoid_four_eq
          (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2
        simp [h3, hb]

private lemma tripleClassMul_tripleClassMul_eq_zero_of_ne {C D : StrictTripleQuot X}
    (hCD : C ≠ D) (f g h : jacobsonRadical K X) :
    tripleClassMul K D (tripleClassMul K C f g) h = 0 ∧
      tripleClassMul K C f (tripleClassMul K D g h) = 0 := by
  classical
  refine ⟨jacobsonRadical_ext fun a d _ ↦ ?_, jacobsonRadical_ext fun a d _ ↦ ?_⟩
  · rw [tripleClassMul_val_apply, jacobsonRadical_zero_val_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with hcD
    · rw [tripleClassMul_val_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      obtain ⟨h1, -, -⟩ := mk_chainedSetoid_four_eq
        (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp b.2).2 (Finset.mem_Ioo.mp c.2).2
      rw [h1, hcD]; simp [hCD.symm]
    · rfl
  · rw [tripleClassMul_val_apply, jacobsonRadical_zero_val_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hbC
    · rw [tripleClassMul_val_apply, Finset.mul_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      obtain ⟨-, -, h3⟩ := mk_chainedSetoid_four_eq
        (Finset.mem_Ioo.mp b.2).1 (Finset.mem_Ioo.mp c.2).1 (Finset.mem_Ioo.mp c.2).2
      rw [h3, hbC]; simp [hCD]
    · rfl

/-- Distinct $\approx$-classes $\mathcal{C} \ne \mathcal{D}$ induce mutually annihilating
bilinear products $*_{\mathcal{C}}$ and $*_{\mathcal{D}}$ on $J(I(X, K))$. -/
theorem areMutuallyAnnihilating_tripleClassMul_of_ne {C D : StrictTripleQuot X}
    (hCD : C ≠ D) :
    LinearMap.AreMutuallyAnnihilating (tripleClassMul K C) (tripleClassMul K D) := fun f g h ↦
  ⟨(tripleClassMul_tripleClassMul_eq_zero_of_ne hCD f g h).1,
    (tripleClassMul_tripleClassMul_eq_zero_of_ne hCD.symm f g h).1,
    (tripleClassMul_tripleClassMul_eq_zero_of_ne hCD f g h).2,
    (tripleClassMul_tripleClassMul_eq_zero_of_ne hCD.symm f g h).2⟩

/-- Distinct $\approx$-classes $\mathcal{C} \ne \mathcal{D}$ induce totally compatible bilinear
products $*_{\mathcal{C}}$ and $*_{\mathcal{D}}$ on $J(I(X, K))$. -/
theorem isTotallyCompatible_tripleClassMul_of_ne {C D : StrictTripleQuot X}
    (hCD : C ≠ D) :
    LinearMap.IsTotallyCompatible (tripleClassMul K C) (tripleClassMul K D) :=
  (areMutuallyAnnihilating_tripleClassMul_of_ne hCD).isTotallyCompatible

end TripleClassMulLocallyFinite

/-! ### 3. Compatibility with annihilator-valued structures on finite posets -/

section TripleClassMulFinite
variable {K X : Type*} [Field K] [PartialOrder X] [Finite X] [LocallyFiniteOrder X]
  [DecidableEq X]

private lemma tripleClassMul_mem_squareSubmodule (C : StrictTripleQuot X)
    (f g : jacobsonRadical K X) :
    tripleClassMul K C f g ∈ NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) := by
  rw [mem_squareSubmodule_jacobsonRadical_iff]
  intro x z hxz hlen
  have hcov : x ⋖ z := (intervalLength_eq_one_iff_covBy hxz).mp hlen
  rw [tripleClassMul_val_apply]
  exact Finset.sum_eq_zero fun y _ ↦
    (hcov.2 (Finset.mem_Ioo.mp y.2).1 (Finset.mem_Ioo.mp y.2).2).elim

/-- On a finite poset $X$, $*_{\mathcal{C}}$ and every annihilator-valued bilinear product
$\bullet$ on $J(I(X, K))$ are mutually annihilating. -/
theorem areMutuallyAnnihilating_tripleClassMul_of_isAnnihilatorValuedBilin
    {C : StrictTripleQuot X}
    {bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hbl : NonAssocAlgebra.IsAnnihilatorValuedBilin K bl) :
    LinearMap.AreMutuallyAnnihilating (tripleClassMul K C) bl := by
  classical
  obtain ⟨hmul, hsq⟩ := NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules.mp hbl
  intro f g h
  have hfg_sq : tripleClassMul K C f g ∈ NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) :=
    tripleClassMul_mem_squareSubmodule C f g
  have hgh_sq : tripleClassMul K C g h ∈ NonAssocAlgebra.squareSubmodule K (jacobsonRadical K X) :=
    tripleClassMul_mem_squareSubmodule C g h
  have hfg_bl : bl f g ∈ NonAssocAlgebra.annihilator K (jacobsonRadical K X) :=
    hmul (LinearMap.mul_mem_mulSpan bl f g)
  have hgh_bl : bl g h ∈ NonAssocAlgebra.annihilator K (jacobsonRadical K X) :=
    hmul (LinearMap.mul_mem_mulSpan bl g h)
  refine ⟨(LinearMap.mem_bilinAnnihilator_iff.mp (hsq hfg_sq) h).1,
    jacobsonRadical_ext fun a b _ ↦ ?_, jacobsonRadical_ext fun a b _ ↦ ?_,
    (LinearMap.mem_bilinAnnihilator_iff.mp (hsq hgh_sq) f).2⟩
  · rw [tripleClassMul_val_apply, jacobsonRadical_zero_val_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have h0 : (bl f g).1 a y.1 = 0 := by
      by_contra hne
      exact ((mem_annihilator_jacobsonRadical_iff.mp hfg_bl a y.1
        (Finset.mem_Ioo.mp y.2).1 hne).2.not_lt (Finset.mem_Ioo.mp y.2).2)
    simp [h0]
  · rw [tripleClassMul_val_apply, jacobsonRadical_zero_val_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have h0 : (bl g h).1 y.1 b = 0 := by
      by_contra hne
      exact ((mem_annihilator_jacobsonRadical_iff.mp hgh_bl y.1 b
        (Finset.mem_Ioo.mp y.2).2 hne).1.not_lt (Finset.mem_Ioo.mp y.2).1)
    simp [h0]

/-- On a finite poset $X$, $*_{\mathcal{C}}$ and every annihilator-valued bilinear product
$\bullet$ on $J(I(X, K))$ are totally compatible. -/
theorem isTotallyCompatible_tripleClassMul_of_isAnnihilatorValuedBilin
    {C : StrictTripleQuot X}
    {bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hbl : NonAssocAlgebra.IsAnnihilatorValuedBilin K bl) :
    LinearMap.IsTotallyCompatible (tripleClassMul K C) bl :=
  (areMutuallyAnnihilating_tripleClassMul_of_isAnnihilatorValuedBilin hbl).isTotallyCompatible

/-- On a finite poset $X$, for any annihilator-valued bilinear product $\bullet$ and any linear
combination `lin` in the $K$-span of $\{*_{\mathcal{C}}\}$, $\bullet + \mathrm{lin}$ is a totally
compatible structure on $J(I(X, K))$ if and only if $\bullet$ is associative. -/
theorem isTotallyCompatibleStructure_add_iff_of_mem_span_tripleClassMul
    {bl lin : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hbl : NonAssocAlgebra.IsAnnihilatorValuedBilin K bl)
    (hlin : lin ∈ Submodule.span K (Set.range (tripleClassMul K (X := X)))) :
    NonAssocAlgebra.IsTotallyCompatibleStructure K (bl + lin) ↔ LinearMap.IsAssociative bl := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hlin
  change NonAssocAlgebra.IsTotallyCompatibleStructure K
      (bl + ∑ C ∈ c.support, c C • tripleClassMul K C) ↔ _
  have hlin_assoc : LinearMap.IsAssociative (∑ C ∈ c.support, c C • tripleClassMul K C) :=
    LinearMap.isAssociative_sum_of_pairwise_isCompatibleAssoc c.support c (tripleClassMul K)
      (fun C _ ↦ (isTotallyCompatibleStructure_tripleClassMul C).1)
      (fun _ _ _ _ hne ↦
        ((isTotallyCompatible_tripleClassMul_of_ne hne).isSigmaMatching 1).isCompatibleAssoc)
  have hlin_mul : LinearMap.IsTotallyCompatible (LinearMap.mul K (jacobsonRadical K X))
      (∑ C ∈ c.support, c C • tripleClassMul K C) :=
    LinearMap.isTotallyCompatible_sum_right c.support c (tripleClassMul K)
      (fun C _ ↦ (isTotallyCompatibleStructure_tripleClassMul C).2)
  have hlin_bl : LinearMap.IsTotallyCompatible
      (∑ C ∈ c.support, c C • tripleClassMul K C) bl :=
    (LinearMap.isTotallyCompatible_sum_right c.support c (tripleClassMul K)
      (fun _ _ ↦ (isTotallyCompatible_tripleClassMul_of_isAnnihilatorValuedBilin hbl).symm)).symm
  rw [add_comm]
  exact NonAssocAlgebra.isTotallyCompatibleStructure_add_iff_isAssociative
    ⟨hlin_assoc, hlin_mul⟩ hbl.isTotallyCompatible hlin_bl

/-- The sum of an annihilator-valued structure $\bullet$ on $(J(I(X, K)), \cdot)$ and any element
of the $K$-linear span of $\{*_{\mathcal{C}} : \mathcal{C} \in X^3_< / {\approx}\}$ is a totally
compatible structure on $(J(I(X, K)), \cdot)$. -/
theorem isTotallyCompatibleStructure_add_of_mem_span_tripleClassMul
    {bl lin : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hbl : NonAssocAlgebra.IsAnnihilatorValuedStructure K bl)
    (hlin : lin ∈ Submodule.span K (Set.range (tripleClassMul K (X := X)))) :
    NonAssocAlgebra.IsTotallyCompatibleStructure K (bl + lin) :=
  (isTotallyCompatibleStructure_add_iff_of_mem_span_tripleClassMul hbl.2 hlin).mpr hbl.1

/-- On a finite poset $X$, every `∑ᶠ`-combination $\sum_{\mathcal{C}} \alpha_{\mathcal{C}}
*_{\mathcal{C}}$ belongs to the $K$-linear span of $\{*_{\mathcal{C}}\}$. -/
theorem finsum_smul_tripleClassMul_mem_span (α : StrictTripleQuot X → K) :
    (∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C) ∈
      Submodule.span K (Set.range (tripleClassMul K (X := X))) := by
  classical
  let _ : Fintype (StrictTripleQuot X) := Fintype.ofFinite (StrictTripleQuot X)
  rw [finsum_eq_sum_of_fintype]
  exact Submodule.sum_mem _ fun C _ ↦
    Submodule.smul_mem _ (α C) (Submodule.subset_span ⟨C, rfl⟩)

/-- The sum $\bullet + \sum_{\mathcal{C} \in X^3_< / {\approx}} \alpha_{\mathcal{C}}
*_{\mathcal{C}}$ of an annihilator-valued structure $\bullet$ on $(J(I(X, K)), \cdot)$ and any
linear combination of the structures $*_{\mathcal{C}}$ is a totally compatible structure on
$(J(I(X, K)), \cdot)$. -/
theorem isTotallyCompatibleStructure_add_finsum_tripleClassMul
    {bl : jacobsonRadical K X →ₗ[K] jacobsonRadical K X →ₗ[K] jacobsonRadical K X}
    (hbl : NonAssocAlgebra.IsAnnihilatorValuedStructure K bl)
    (α : StrictTripleQuot X → K) :
    NonAssocAlgebra.IsTotallyCompatibleStructure K
      (bl + ∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C) :=
  isTotallyCompatibleStructure_add_of_mem_span_tripleClassMul hbl
    (finsum_smul_tripleClassMul_mem_span α)

/-- Evaluation of $\sum_{\mathcal{C} \in X^3_< / {\approx}} \alpha_{\mathcal{C}} *_{\mathcal{C}}$
on natural basis elements $e_{xy}, e_{uv}$. -/
theorem finsum_tripleClassMul_radBasis (α : StrictTripleQuot X → K)
    {x y u v : X} (hxy : x < y) (huv : u < v) :
    (∑ᶠ C : StrictTripleQuot X, α C • tripleClassMul K C)
        (radBasis K hxy) (radBasis K huv) =
      if h : y = u then
        α (Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, h ▸ huv⟩) •
          radBasis K (hxy.trans (h ▸ huv))
      else 0 := by
  classical
  let _ : Fintype (StrictTripleQuot X) := Fintype.ofFinite (StrictTripleQuot X)
  rw [finsum_eq_sum_of_fintype]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  split_ifs with hyu
  · subst hyu
    let C₀ : StrictTripleQuot X :=
      Quotient.mk (StrictTriple.chainedSetoid X) ⟨(x, y, v), hxy, huv⟩
    rw [Finset.sum_eq_single C₀]
    · rw [tripleClassMul_radBasis_same_of_mk_eq hxy huv rfl]
    · intro C _ hne
      rw [tripleClassMul_radBasis_same_of_mk_ne hxy huv hne.symm, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ C₀)).elim
  · refine Finset.sum_eq_zero fun C _ ↦ ?_
    rw [tripleClassMul_radBasis_of_ne C hxy huv hyu, smul_zero]

end TripleClassMulFinite

end Papers.arxiv_2512_24881
