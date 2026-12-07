module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.GeneralizedPoissonCriteria

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.WellFounded
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Odd-Order Criterion, Scalar Multiples, and Decomposable Generalized `m`-Poisson Structures

Formalization of the odd-order branch and unified statement of Proposition 2.1, scalar-multiple
self-half-bracket and constant-of-motion rescaling criteria, and Remark 2.3 from Section 2 of
C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*
(`arXiv:2510.08307v1`), proved under standard Lean axioms.

## Main declarations

- `SmoothMultivector.bracket_wedge_eq_unshuffle_sum`,
  `SmoothMultivector.halfSchouten_smul_smooth_self`
- `SmoothMultivector.IsGeneralizedPoisson.smul_of_wedge_interiorFunction_eq_zero`,
  `SmoothMultivector.IsGeneralizedPoisson.smul_of_finrank_lt`,
  `SmoothMultivector.isGeneralizedPoisson_of_odd_of_finrank_lt`
- `SmoothMultivector.IsGeneralizedPoisson.smul_of_eq_ofVectorField_wedge`,
  `SmoothMultivector.IsGeneralizedPoisson.smul_of_eq_wedge_ofVectorField`
- `SmoothMultivector.isGeneralizedPoisson_iff_plucker_and_coordLieDeriv`,
  `SmoothMultivector.isGeneralizedPoisson_iff`,
  `SmoothMultivector.IsGeneralizedPoisson.of_isDecomposable`

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, Proposition 2.1 and Remark 2.3,
  `main.tex:224-264`; scalar-multiple criterion in Theorems 3.1 and 3.3).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307
noncomputable section
namespace SmoothMultivector
section WedgeUnshuffle

private abbrev pCard (N k : ℕ) := Set.powersetCard (Fin N) k
private abbrev embOfCard {N k : ℕ} (s : pCard N k) : Fin k ↪o Fin N :=
  Set.powersetCard.ofFinEmbEquiv.symm s
private lemma mem_embOfCard_iff {N k : ℕ} (s : pCard N k) (x : Fin N) :
    (∃ i : Fin k, embOfCard s i = x) ↔ x ∈ s.val :=
  Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x
private lemma strictMono_eq_of_range_eq {k N : ℕ} {f g : Fin k → Fin N}
    (hf : StrictMono f) (hg : StrictMono g) (himg : Set.range f = Set.range g) : f = g :=
  (hf.range_inj_of_wellFoundedLT hg).mp himg
private lemma bilinear_exteriorPower_eq {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {k l : ℕ} (B₁ B₂ : ⋀[ℝ]^k V →ₗ[ℝ] ⋀[ℝ]^l V →ₗ[ℝ] W)
    (h : ∀ u v, B₁ (exteriorPower.ιMulti ℝ k u) (exteriorPower.ιMulti ℝ l v) =
      B₂ (exteriorPower.ιMulti ℝ k u) (exteriorPower.ιMulti ℝ l v)) : B₁ = B₂ :=
  exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ h u v
private lemma multivectorEval_wedge {V : Type*} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (θ₁ : ⋀[ℝ]^k V) (θ₂ : ⋀[ℝ]^l V) (α : Fin (k + l) → Dual ℝ V) :
    multivectorEval (k + l) (exteriorPower.wedge ℝ V k l θ₁ θ₂) α =
      ∑ s : pCard (k + l) l, (Equiv.Perm.sign (permOfCard s) : ℝ) *
        multivectorEval k θ₁ (α ∘ embOfCard (complCard s)) *
        multivectorEval l θ₂ (α ∘ embOfCard s) := by
  have hθ₁ : θ₁ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hθ₁ using Submodule.span_induction with
  | mem _ hx₁ =>
    obtain ⟨u, rfl⟩ := hx₁
    have hθ₂ : θ₂ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ l)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hθ₂ using Submodule.span_induction with
    | mem _ hx₂ =>
      obtain ⟨v, rfl⟩ := hx₂; rw [exteriorPower.wedge_ιMulti, multivectorEval_ιMulti,
        ← Matrix.det_transpose]
      let A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ := Matrix.of fun j i ↦ α i (Fin.append u v j)
      change A.det = _; rw [det_laplace_add A]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [multivectorEval_ιMulti, multivectorEval_ιMulti]
      have h1 : (Matrix.of fun a r ↦ A (Fin.castAdd l a) (embOfCard (complCard s) r)).det =
          (Matrix.of fun r a ↦ ((α ∘ embOfCard (complCard s)) r) (u a)).det := by
        rw [← Matrix.det_transpose]; congr 1; ext r a; simp [A, Fin.append_left]
      have h2 : (Matrix.of fun b c ↦ A (Fin.natAdd k b) (embOfCard s c)).det =
          (Matrix.of fun c b ↦ ((α ∘ embOfCard s) c) (v b)).det := by
        rw [← Matrix.det_transpose]; congr 1; ext c b; simp [A, Fin.append_right]
      rw [h1, h2]
    | zero => rw [map_zero, multivectorEval_zero]; simp
    | add _ _ _ _ hy₁ hy₂ => rw [map_add, multivectorEval_add, hy₁, hy₂, ← Finset.sum_add_distrib]
                             exact Finset.sum_congr rfl fun _ _ ↦ by rw [multivectorEval_add]; ring
    | smul _ _ _ hy => rw [map_smul, multivectorEval_smul, hy, Finset.mul_sum]
                       exact Finset.sum_congr rfl fun _ _ ↦ by rw [multivectorEval_smul]; ring
  | zero => rw [map_zero, LinearMap.zero_apply, multivectorEval_zero]; simp
  | add _ _ _ _ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, multivectorEval_add, hx₁, hx₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [multivectorEval_add]; ring
  | smul _ _ _ hx =>
    rw [map_smul, LinearMap.smul_apply, multivectorEval_smul, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [multivectorEval_smul]; ring
private lemma coe_wedge_comm {V : Type*} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (θ₁ : ⋀[ℝ]^k V) (θ₂ : ⋀[ℝ]^l V) : (exteriorPower.wedge ℝ V k l θ₁ θ₂ : ExteriorAlgebra ℝ V) =
      (-1 : ℝ) ^ (l * k) • (exteriorPower.wedge ℝ V l k θ₂ θ₁ : ExteriorAlgebra ℝ V) := by
  have h := bilinear_exteriorPower_eq
    (LinearMap.compr₂ (exteriorPower.wedge ℝ V k l) (⋀[ℝ]^(k + l) V).subtype)
    ((-1 : ℝ) ^ (l * k) • LinearMap.compr₂ (exteriorPower.wedge ℝ V l k).flip
      (⋀[ℝ]^(l + k) V).subtype) fun u v ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.smul_apply,
        Submodule.coe_subtype, exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe]
      exact TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul u v
  exact DFunLike.congr_fun (DFunLike.congr_fun h θ₁) θ₂
private lemma wedge_comm_of_even {V : Type*} [AddCommGroup V] [Module ℝ V] {p : ℕ} (hp : Even p)
    (θ₁ θ₂ : ⋀[ℝ]^p V) : exteriorPower.wedge ℝ V p p θ₁ θ₂ = exteriorPower.wedge ℝ V p p θ₂ θ₁ := by
  apply Subtype.ext; rw [coe_wedge_comm, (hp.mul_left p).neg_one_pow, one_smul]
private lemma multivectorEval_eq_of_coe_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) {θ₁ : ⋀[ℝ]^n₁ V} {θ₂ : ⋀[ℝ]^n₂ V}
    (hθ : (θ₁ : ExteriorAlgebra ℝ V) = (θ₂ : ExteriorAlgebra ℝ V)) (α : Fin n₂ → Dual ℝ V) :
    multivectorEval n₁ θ₁ (α ∘ finCongr hn) = multivectorEval n₂ θ₂ α := by
  subst hn; simp [Subtype.ext hθ]
private lemma interiorCovector_add {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (α₁ α₂ : Dual ℝ V) (θ : ⋀[ℝ]^(r + 1) V) :
    interiorCovector (α₁ + α₂) θ = interiorCovector α₁ θ + interiorCovector α₂ θ := by
  apply Subtype.ext; simp [map_add]
private lemma interiorCovector_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (c : ℝ) (α : Dual ℝ V) (θ : ⋀[ℝ]^(r + 1) V) :
    interiorCovector (c • α) θ = c • interiorCovector α θ := by apply Subtype.ext; simp [map_smul]
private lemma interiorCovector_sum {ι V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (s : Finset ι) (α : ι → Dual ℝ V) (θ : ⋀[ℝ]^(r + 1) V) :
    interiorCovector (∑ u ∈ s, α u) θ = ∑ u ∈ s, interiorCovector (α u) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Subtype.ext; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, interiorCovector_add, ih]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Bracket of `P.wedge Q` (`P ∈ 𝔛^{p+1}(M)`, `Q ∈ 𝔛^q(M)`) via `(p + 1, q)`-unshuffles. -/
theorem bracket_wedge_eq_unshuffle_sum {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M q) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    (∑ s : Set.powersetCard (Fin (p + q + 1)) q, (Equiv.Perm.sign (unshufflePerm s) : ℝ) •
      (P.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) *
        Q.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s))) =
      (P.wedge Q).bracket (f ∘ finCongr (by omega : (p + 1) + q = p + q + 1)) := by
  let c : Fin ((p + 1) + q) ≃ Fin (p + q + 1) := finCongr (by omega : (p + 1) + q = p + q + 1)
  let e_set : pCard (p + q + 1) q ≃ pCard ((p + 1) + q) q :=
    { toFun := fun s ↦ ⟨s.val.map c.symm.toEmbedding, by
        change (s.val.map c.symm.toEmbedding).card = q; rw [Finset.card_map, s.prop]⟩
      invFun := fun t ↦ ⟨t.val.map c.toEmbedding, by
        change (t.val.map c.toEmbedding).card = q; rw [Finset.card_map, t.prop]⟩
      left_inv := fun s ↦ by apply Subtype.ext; ext x; simp [c]
      right_inv := fun t ↦ by apply Subtype.ext; ext x; simp [c] }
  ext x; rw [ContMDiffMap.coe_sum, Finset.sum_apply, bracket_apply, wedge_apply,
    multivectorEval_wedge, ← Equiv.sum_comp e_set]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; let t := e_set s
  have hmap_emb : ∀ {r : ℕ} (u : pCard (p + q + 1) r) (v : pCard ((p + 1) + q) r),
      v.val = u.val.map c.symm.toEmbedding → c ∘ embOfCard v = embOfCard u := by
    intro r u v hvu; refine strictMono_eq_of_range_eq ((Fin.castOrderIso (by omega)).strictMono.comp
      (embOfCard v).strictMono) (embOfCard u).strictMono ?_
    ext y; simp only [Set.mem_range, Function.comp_apply]; constructor
    · rintro ⟨j, rfl⟩; obtain ⟨z, hz, hzc⟩ := Finset.mem_map.mp
        (hvu ▸ (mem_embOfCard_iff v _).mp ⟨j, rfl⟩)
      exact (mem_embOfCard_iff u _).mpr ((by rw [← hzc]; simp : z = c (embOfCard v j)) ▸ hz)
    · rintro ⟨j, rfl⟩; obtain ⟨j', hj'⟩ := (mem_embOfCard_iff v _).mpr
        (hvu.symm ▸ Finset.mem_map.mpr ⟨_, (mem_embOfCard_iff u _).mp ⟨j, rfl⟩, rfl⟩)
      exact ⟨j', by rw [hj', Equiv.coe_toEmbedding, c.apply_symm_apply]⟩
  have h_s : c ∘ embOfCard t = embOfCard s := hmap_emb s t rfl
  have h_uc : c ∘ embOfCard (complCard t) = embOfCard (unshuffleCompl s) :=
    hmap_emb (unshuffleCompl s) (complCard t) (by
      have hc_t : (complCard t).val = Finset.univ \ s.val.map c.symm.toEmbedding :=
        Finset.eq_of_subset_of_card_le
          (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, disjoint_complCard t⟩)
          (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_map, s.prop, (complCard t).prop]; omega)
      ext z; rw [hc_t]; simp only [unshuffleCompl_def, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨c z, fun hs ↦ h ⟨c z, hs, c.symm_apply_apply z⟩, c.symm_apply_apply z⟩,
        by rintro ⟨w, hw, rfl⟩ ⟨w', hw', hww'⟩; exact hw (c.symm.injective hww' ▸ hw')⟩)
  have hperm : permOfCard t = unshufflePerm s := by ext y; cases y using Fin.addCases with
    | left i => rw [permOfCard_apply, Fin.addCases_left, unshufflePerm_apply, Fin.addCases_left]
                exact congrArg Fin.val (congrFun h_uc i)
    | right j => rw [permOfCard_apply, Fin.addCases_right, unshufflePerm_apply, Fin.addCases_right]
                 exact congrArg Fin.val (congrFun h_s j)
  change ((Equiv.Perm.sign (unshufflePerm s) : ℝ) •
      (P.bracket (f ∘ embOfCard (unshuffleCompl s)) * Q.bracket (f ∘ embOfCard s))) x =
    (Equiv.Perm.sign (permOfCard t) : ℝ) * multivectorEval (p + 1) (P x)
      ((fun i ↦ covectorOfFunction ((f ∘ c) i) x) ∘ embOfCard (complCard t)) *
      multivectorEval q (Q x) ((fun i ↦ covectorOfFunction ((f ∘ c) i) x) ∘ embOfCard t)
  rw [hperm, ContMDiffMap.coe_smul, Pi.smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    smul_eq_mul, mul_assoc, bracket_apply, bracket_apply,
    show ((fun i ↦ covectorOfFunction ((f ∘ c) i) x) ∘ embOfCard (complCard t)) =
      fun i ↦ covectorOfFunction ((f ∘ embOfCard (unshuffleCompl s)) i) x from
        funext fun i ↦ congrArg (fun z ↦ covectorOfFunction (f z) x) (congrFun h_uc i),
    show ((fun i ↦ covectorOfFunction ((f ∘ c) i) x) ∘ embOfCard t) =
      fun j ↦ covectorOfFunction ((f ∘ embOfCard s) j) x from
        funext fun j ↦ congrArg (fun z ↦ covectorOfFunction (f z) x) (congrFun h_s j)]

/-- Self-half-bracket: `halfSchouten (φ • P) (φ • P) = φ² halfSchouten P P + φ (P ∧ i_dφ P)`. -/
theorem halfSchouten_smul_smooth_self {p : ℕ} (φ : C^∞⟮I, M; ℝ⟯)
    (P : SmoothMultivector I M (p + 1)) (f : Fin (p + p + 1) → C^∞⟮I, M; ℝ⟯) :
    (φ • P).halfSchouten (φ • P) f = (φ * φ) * P.halfSchouten P f +
      φ * (P.wedge (P.interiorFunction φ)).bracket
        (f ∘ finCongr (by omega : (p + 1) + p = p + p + 1)) := by
  rw [halfSchouten_def, halfSchouten_def, ← bracket_wedge_eq_unshuffle_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, bracket_smul_smooth, bracket_smul_smooth]
  set h_s := P.bracket (f ∘ embOfCard (unshuffleCompl s)); set g_s := f ∘ embOfCard s
  have hcons : ∀ u : C^∞⟮I, M; ℝ⟯, Fin.cons u g_s =
      Function.update (Fin.cons (0 : C^∞⟮I, M; ℝ⟯) g_s : Fin (p + 1) → C^∞⟮I, M; ℝ⟯) 0 u := by
    intro u; ext k; cases k using Fin.cases <;> simp
  rw [hcons (φ * h_s), P.bracket_update_mul, ← hcons h_s, ← hcons φ,
    ← bracket_interiorFunction P φ g_s]
  ext x; simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- If `P` is generalized `(p + 1)`-Poisson and `P ∧ i(dφ) P = 0`, then `φ • P` is generalized
`(p + 1)`-Poisson. -/
theorem IsGeneralizedPoisson.smul_of_wedge_interiorFunction_eq_zero {p : ℕ}
    {P : SmoothMultivector I M (p + 1)} (hP : P.IsGeneralizedPoisson) {φ : C^∞⟮I, M; ℝ⟯}
    (hw : P.wedge (P.interiorFunction φ) = 0) : (φ • P).IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_iff_halfSchouten_self_eq_zero] at hP ⊢; funext f
  simp [halfSchouten_smul_smooth_self, hP, hw]

/-- If `P` is generalized `(p + 1)`-Poisson and `dim M < 2p + 1`, then `φ • P` is generalized
`(p + 1)`-Poisson for every smooth `φ ∈ C^∞(M)`. -/
theorem IsGeneralizedPoisson.smul_of_finrank_lt {p : ℕ} {P : SmoothMultivector I M (p + 1)}
    (hP : P.IsGeneralizedPoisson) (hdim : Module.finrank ℝ E < (p + 1) + p) (φ : C^∞⟮I, M; ℝ⟯) :
    (φ • P).IsGeneralizedPoisson :=
  hP.smul_of_wedge_interiorFunction_eq_zero <| by
    ext x; exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt ((p + 1) + p) hdim _)

variable [BoundarylessManifold I M] in
/-- Every even-order multivector field `P ∈ 𝔛^{p+1}(M)` (`Odd p`) with `dim M < 2p + 1` defines a
generalized `(p + 1)`-Poisson structure. -/
theorem isGeneralizedPoisson_of_odd_of_finrank_lt {p : ℕ} (hp : Odd p)
    (hdim : Module.finrank ℝ E < p + p + 1) (P : SmoothMultivector I M (p + 1)) :
    P.IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_iff_schoutenBracket_eq_zero hp]; ext x
  exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt (p + p + 1) hdim _)

/-- If `P ∈ 𝔛^{q+1}(M)` factors pointwise as `Γ ∧ Q`, `P` is generalized `(q + 1)`-Poisson, and
`φ` is a constant of motion of `Γ`, then `φ • P` is generalized `(q + 1)`-Poisson. -/
theorem IsGeneralizedPoisson.smul_of_eq_ofVectorField_wedge {q : ℕ}
    {P : SmoothMultivector I M (q + 1)} (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Q : SmoothMultivector I M q) (hPQ : ∀ x : M, (P x : ExteriorAlgebra ℝ (TangentSpace I x)) =
      (((ofVectorField Γ).wedge Q) x : ExteriorAlgebra ℝ (TangentSpace I x)))
    (hP : P.IsGeneralizedPoisson) {φ : C^∞⟮I, M; ℝ⟯} (hφ : IsConstantOfMotion Γ φ) :
    (φ • P).IsGeneralizedPoisson := by
  refine hP.smul_of_wedge_interiorFunction_eq_zero ?_; ext x
  let EA := ExteriorAlgebra ℝ (TangentSpace I x)
  change ((P.wedge (P.interiorFunction φ)) x : EA) = 0
  have hΓ0 : covectorOfFunction φ x (Γ x) = 0 := by
    have hx := DFunLike.congr_fun (show vectorFieldDerivation Γ φ = 0 from hφ) x
    simpa only [covectorOfFunction_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply] using hx
  have hofV : ((ofVectorField Γ) x : EA) = ExteriorAlgebra.ι ℝ (Γ x) := by
    rw [ofVectorField_apply, exteriorPower.oneEquiv_symm_apply, exteriorPower.ιMulti_apply_coe]
    simp [ExteriorAlgebra.ιMulti]
  have hPx : (P x : EA) = ExteriorAlgebra.ι ℝ (Γ x) * (Q x : EA) := by
    rw [hPQ x, wedge_apply, exteriorPower.coe_wedge, hofV]
  have hint : ((P.interiorFunction φ) x : EA) = -(ExteriorAlgebra.ι ℝ (Γ x) *
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (TangentSpace I x)))
        (covectorOfFunction φ x) (Q x : EA)) := by
    rw [interiorFunction_apply, coe_interiorCovector, hPx, CliffordAlgebra.contractLeft_ι_mul, hΓ0,
      zero_smul, zero_sub]
  have hcomm : (Q x : EA) * ExteriorAlgebra.ι ℝ (Γ x) =
      (-1 : ℝ) ^ q • (ExteriorAlgebra.ι ℝ (Γ x) * (Q x : EA)) := by
    have h1 := congrArg ((-1 : ℝ) ^ q • ·)
      (ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (Q x).2 (Γ x))
    have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simpa only [smul_smul, hsq, one_smul] using h1.symm
  have hzero_mul : ExteriorAlgebra.ι ℝ (Γ x) * (ExteriorAlgebra.ι ℝ (Γ x) * (Q x : EA) *
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (TangentSpace I x)))
        (covectorOfFunction φ x) (Q x : EA)) = 0 := by
    rw [mul_assoc (ExteriorAlgebra.ι ℝ (Γ x)) (Q x : EA), ← mul_assoc _ (ExteriorAlgebra.ι ℝ (Γ x)),
      ExteriorAlgebra.ι_sq_zero, zero_mul]
  rw [wedge_apply, exteriorPower.coe_wedge, hPx, hint, mul_neg, mul_assoc, ← mul_assoc (Q x : EA),
    hcomm, smul_mul_assoc, mul_smul_comm, hzero_mul, smul_zero, neg_zero]

/-- If `P = Q.wedge (ofVectorField Γ)` is generalized `(q + 1)`-Poisson and `φ` is a constant of
motion of `Γ`, then `φ • P` is generalized `(q + 1)`-Poisson. -/
theorem IsGeneralizedPoisson.smul_of_eq_wedge_ofVectorField {q : ℕ}
    {P : SmoothMultivector I M (q + 1)} (Q : SmoothMultivector I M q)
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hPQ : P = Q.wedge (ofVectorField Γ))
    (hP : P.IsGeneralizedPoisson) {φ : C^∞⟮I, M; ℝ⟯} (hφ : IsConstantOfMotion Γ φ) :
    (φ • P).IsGeneralizedPoisson := by
  refine hP.smul_of_eq_ofVectorField_wedge Γ (((-1 : ℝ) ^ q) • Q) (fun x ↦ ?_) hφ
  rw [hPQ, wedge_apply, wedge_apply, coe_wedge_comm (Q x) ((ofVectorField Γ) x), one_mul,
    coe_smul_real, map_smul, SetLike.val_smul]

end WedgeUnshuffle
section OddOrderCriteria

private def consOnePermOdd {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv x := by cases x using Fin.cases <;> simp
private lemma sign_consOnePermOdd {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (consOnePermOdd σ) = Equiv.Perm.sign σ := by
  have heq : consOnePermOdd σ = σ.viaFintypeEmbedding (Fin.succEmb n) := by
    refine Equiv.ext fun x ↦ ?_; cases x using Fin.cases with
    | zero => exact (σ.viaFintypeEmbedding_apply_notMem_range (Fin.succEmb n)
        (by rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk)).symm
    | succ j => exact (σ.viaFintypeEmbedding_apply_image (Fin.succEmb n) j).symm
  rw [heq, Equiv.Perm.viaFintypeEmbedding_sign]
private def insertSubsetOdd {p : ℕ} (i : Fin (p + p + 1)) (s₀ : pCard (p + p) p) :
    pCard (p + p + 1) p := ⟨Finset.image i.succAbove s₀.val, by
  change (Finset.image i.succAbove s₀.val).card = p
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.succAbove_right_injective h), s₀.prop]⟩
private lemma mem_unshuffleCompl_insertSubsetOdd {p : ℕ} (i : Fin (p + p + 1))
    (s₀ : pCard (p + p) p) : i ∈ (unshuffleCompl (insertSubsetOdd i s₀)).val := by
  rw [unshuffleCompl_def, Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
  simp only [insertSubsetOdd, Finset.mem_image, not_exists, not_and]
  exact fun r _ ↦ Fin.succAbove_ne i r
private def insertComplIdxOdd {p : ℕ} (i : Fin (p + p + 1)) (s₀ : pCard (p + p) p) : Fin (p + 1) :=
  Classical.choose ((mem_embOfCard_iff (unshuffleCompl (insertSubsetOdd i s₀)) i).mpr
    (mem_unshuffleCompl_insertSubsetOdd i s₀))
private lemma embOfCard_insertComplIdxOdd {p : ℕ} (i : Fin (p + p + 1)) (s₀ : pCard (p + p) p) :
    embOfCard (unshuffleCompl (insertSubsetOdd i s₀)) (insertComplIdxOdd i s₀) = i :=
  Classical.choose_spec ((mem_embOfCard_iff (unshuffleCompl (insertSubsetOdd i s₀)) i).mpr
    (mem_unshuffleCompl_insertSubsetOdd i s₀))
private lemma image_filter_succAbove_mem {p : ℕ} (s : pCard (p + p + 1) p) (l : Fin (p + 1)) :
    Finset.image (embOfCard (unshuffleCompl s) l).succAbove
      (Finset.univ.filter fun r : Fin (p + p) ↦
        (embOfCard (unshuffleCompl s) l).succAbove r ∈ s.val) = s.val := by
  ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hy ↦ ?_⟩
  have hne : y ≠ embOfCard (unshuffleCompl s) l := fun h ↦
    (Finset.mem_sdiff.mp ((mem_embOfCard_iff (unshuffleCompl s) y).mp ⟨l, h.symm⟩)).2 hy
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨r, hy, rfl⟩
private def removeComplIdxOdd {p : ℕ} (s : pCard (p + p + 1) p) (l : Fin (p + 1)) :
    pCard (p + p) p := ⟨Finset.univ.filter fun r : Fin (p + p) ↦
    (embOfCard (unshuffleCompl s) l).succAbove r ∈ s.val, by
  change (Finset.univ.filter _).card = p
  have hcard := congrArg Finset.card (image_filter_succAbove_mem s l)
  rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.succAbove_right_injective h),
    s.prop] at hcard⟩
private def unshufflePairEquivOdd (p : ℕ) :
    pCard (p + p + 1) p × Fin (p + 1) ≃ Fin (p + p + 1) × pCard (p + p) p where
  toFun := fun ⟨s, l⟩ ↦ ⟨embOfCard (unshuffleCompl s) l, removeComplIdxOdd s l⟩
  invFun := fun ⟨i, s₀⟩ ↦ ⟨insertSubsetOdd i s₀, insertComplIdxOdd i s₀⟩
  left_inv := fun ⟨s, l⟩ ↦ by
    have hs_eq : insertSubsetOdd (embOfCard (unshuffleCompl s) l) (removeComplIdxOdd s l) = s :=
      Subtype.ext (image_filter_succAbove_mem s l)
    refine Prod.ext hs_eq ((embOfCard (unshuffleCompl s)).injective ?_)
    have hch := embOfCard_insertComplIdxOdd (embOfCard (unshuffleCompl s) l) (removeComplIdxOdd s l)
    convert hch using 2; exact congrArg (fun t ↦ embOfCard (unshuffleCompl t)) hs_eq.symm
  right_inv := fun ⟨i, s₀⟩ ↦ by
    dsimp only; have hi_eq := embOfCard_insertComplIdxOdd i s₀
    refine Prod.ext hi_eq (Subtype.ext ?_); ext r; change r ∈ Finset.univ.filter _ ↔ r ∈ s₀.val
    rw [Finset.mem_filter, hi_eq]
    simp only [Finset.mem_univ, true_and, insertSubsetOdd, Finset.mem_image]
    exact ⟨fun ⟨r', hr', h⟩ ↦ Fin.succAbove_right_injective h ▸ hr', fun hr ↦ ⟨r, hr, rfl⟩⟩

private lemma unshuffle_slot_sum_eq_wedge {V : Type*} [AddCommGroup V] [Module ℝ V] {p : ℕ}
    (θ : ⋀[ℝ]^(p + 1) V) (η : ⋀[ℝ]^p V) (α β : Fin (p + p + 1) → Dual ℝ V) :
    (∑ s : pCard (p + p + 1) p, ∑ l : Fin (p + 1), (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
      multivectorEval (p + 1) θ (Function.update (α ∘ embOfCard (unshuffleCompl s)) l
        (β (embOfCard (unshuffleCompl s) l))) * multivectorEval p η (α ∘ embOfCard s)) =
      ∑ i : Fin (p + p + 1), (-1 : ℝ) ^ (i : ℕ) * multivectorEval (p + p)
        (exteriorPower.wedge ℝ V p p (interiorCovector (β i) θ) η) (α ∘ i.succAbove) := by
  let F : pCard (p + p + 1) p × Fin (p + 1) → ℝ := fun p_sl ↦
    (Equiv.Perm.sign (unshufflePerm p_sl.1) : ℝ) * multivectorEval (p + 1) θ
      (Function.update (α ∘ embOfCard (unshuffleCompl p_sl.1)) p_sl.2
        (β (embOfCard (unshuffleCompl p_sl.1) p_sl.2))) * multivectorEval p η (α ∘ embOfCard p_sl.1)
  let G : Fin (p + p + 1) × pCard (p + p) p → ℝ := fun p_is ↦
    (-1 : ℝ) ^ (p_is.1 : ℕ) * ((Equiv.Perm.sign (permOfCard p_is.2) : ℝ) *
      multivectorEval p (interiorCovector (β p_is.1) θ)
        ((α ∘ p_is.1.succAbove) ∘ embOfCard (complCard p_is.2)) *
      multivectorEval p η ((α ∘ p_is.1.succAbove) ∘ embOfCard p_is.2))
  have hterm : ∀ p_sl, F p_sl = G (unshufflePairEquivOdd p p_sl) := by
    rintro ⟨s, l⟩; set i := embOfCard (unshuffleCompl s) l
    let s₀ : pCard (p + p) p := removeComplIdxOdd s l
    have hcols_s : ⇑(embOfCard s) = i.succAbove ∘ ⇑(embOfCard s₀) := by
      refine strictMono_eq_of_range_eq (embOfCard s).strictMono
        ((Fin.strictMono_succAbove i).comp (embOfCard s₀).strictMono) ?_
      ext y; simp only [Set.mem_range, Function.comp_apply]; constructor
      · rintro ⟨c, rfl⟩; have hmem := (mem_embOfCard_iff s _).mp ⟨c, rfl⟩
        have hi_uc := (mem_embOfCard_iff (unshuffleCompl s) _).mp ⟨l, rfl⟩
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (fun h : embOfCard s c = i ↦ by
          have hi_s : i ∈ s.val := by rw [← h]; exact hmem
          exact (Finset.mem_sdiff.mp hi_uc).2 hi_s)
        obtain ⟨c', hc'⟩ := (mem_embOfCard_iff s₀ r).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hmem⟩)
        exact ⟨c', by rw [hc', hr]⟩
      · rintro ⟨c', rfl⟩; exact (mem_embOfCard_iff s _).mpr
          (Finset.mem_filter.mp ((mem_embOfCard_iff s₀ _).mp ⟨c', rfl⟩)).2
    have hcols_uc : ⇑(embOfCard (unshuffleCompl s)) ∘ l.succAbove =
        i.succAbove ∘ ⇑(embOfCard (complCard s₀)) := by
      refine strictMono_eq_of_range_eq
        ((embOfCard (unshuffleCompl s)).strictMono.comp (Fin.strictMono_succAbove l))
        ((Fin.strictMono_succAbove i).comp (embOfCard (complCard s₀)).strictMono) ?_
      ext y; simp only [Set.mem_range, Function.comp_apply]; constructor
      · rintro ⟨r, rfl⟩; have hnot_s := (Finset.mem_sdiff.mp
          ((mem_embOfCard_iff (unshuffleCompl s) _).mp ⟨l.succAbove r, rfl⟩)).2
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq
          (fun h : embOfCard (unshuffleCompl s) (l.succAbove r) = i ↦
            Fin.succAbove_ne l r ((embOfCard (unshuffleCompl s)).injective h))
        obtain ⟨c', hc'⟩ := (mem_embOfCard_iff (complCard s₀) r').mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hmem ↦ hnot_s (hr' ▸ (Finset.mem_filter.mp hmem).2)⟩)
        exact ⟨c', by rw [hc', hr']⟩
      · rintro ⟨c', rfl⟩
        have hnot_s0 := (Finset.mem_sdiff.mp ((mem_embOfCard_iff (complCard s₀) _).mp ⟨c', rfl⟩)).2
        obtain ⟨r₀, hr₀⟩ := (mem_embOfCard_iff (unshuffleCompl s) _).mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hmem ↦ hnot_s0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩)
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq
          (fun h : r₀ = l ↦ Fin.succAbove_ne i _ (hr₀.symm.trans (h ▸ rfl)))
        exact ⟨r, by rw [hr, hr₀]⟩
    let c_pp : Fin ((p + 1) + p) ≃ Fin (p + p + 1) := finCongr (by omega : (p + 1) + p = p + p + 1)
    have hperm_eq : unshufflePerm s * blockPerm l.cycleRange.symm 1 =
        c_pp.symm.permCongr (i.cycleRange.symm * consOnePermOdd (permOfCard s₀)) := by
      ext z; cases z using Fin.addCases with
      | left a => cases a using Fin.cases with
        | zero =>
          have hcz : c_pp (Fin.castAdd p (0 : Fin (p + 1))) = 0 := Fin.ext rfl
          have hc0 : consOnePermOdd (permOfCard s₀) 0 = 0 := rfl
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_castAdd,
            Equiv.permCongr_apply, Equiv.symm_symm, hcz, Fin.cycleRange_symm_zero, hc0]
          rw [unshufflePerm_apply, Fin.addCases_left]; rfl
        | succ r =>
          have hcz : c_pp (Fin.castAdd p r.succ) = (Fin.castAdd p r).succ := Fin.ext rfl
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_castAdd,
            Equiv.permCongr_apply, Equiv.symm_symm, hcz, Fin.cycleRange_symm_succ]
          have hcr : consOnePermOdd (permOfCard s₀) (Fin.castAdd p r).succ =
              (permOfCard s₀ (Fin.castAdd p r)).succ := rfl
          have hp0 : permOfCard s₀ (Fin.castAdd p r) = embOfCard (complCard s₀) r :=
            Fin.ext (by rw [permOfCard_apply, Fin.addCases_left])
          rw [hcr, Fin.cycleRange_symm_succ, hp0, unshufflePerm_apply, Fin.addCases_left]
          exact congrArg Fin.val (congrFun hcols_uc r)
      | right c =>
        have hcz : c_pp (Fin.natAdd (p + 1) c) = (Fin.natAdd p c).succ :=
          Fin.ext (by simp [c_pp]; omega)
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, blockPerm_natAdd, Equiv.Perm.coe_one,
          id_eq, Equiv.permCongr_apply, Equiv.symm_symm, hcz]
        have hcc : consOnePermOdd (permOfCard s₀) (Fin.natAdd p c).succ =
            (permOfCard s₀ (Fin.natAdd p c)).succ := rfl
        have hp0 : permOfCard s₀ (Fin.natAdd p c) = embOfCard s₀ c :=
          Fin.ext (by rw [permOfCard_apply, Fin.addCases_right])
        rw [hcc, Fin.cycleRange_symm_succ, hp0, unshufflePerm_apply, Fin.addCases_right]
        exact congrArg Fin.val (congrFun hcols_s c)
    have hsign_u := congrArg Equiv.Perm.sign hperm_eq
    simp only [map_mul, sign_blockPerm, map_one, mul_one, Equiv.Perm.sign_permCongr,
      Equiv.Perm.sign_symm, Fin.sign_cycleRange, sign_consOnePermOdd] at hsign_u
    have hsign_r : (Equiv.Perm.sign (unshufflePerm s) : ℝ) * (-1 : ℝ) ^ (l : ℕ) =
        (-1 : ℝ) ^ (i : ℕ) * (Equiv.Perm.sign (permOfCard s₀) : ℝ) := by
      have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) hsign_u; push_cast at h; exact h
    have hupd_perm : (Function.update (α ∘ embOfCard (unshuffleCompl s)) l (β i)) ∘
        ⇑l.cycleRange.symm = Fin.cons (β i) (α ∘ embOfCard (unshuffleCompl s) ∘ l.succAbove) := by
      ext k; cases k using Fin.cases with
      | zero => simp only [Function.comp_apply, Fin.cycleRange_symm_zero, Function.update_self,
                  Fin.cons_zero]
      | succ r => simp only [Function.comp_apply, Fin.cycleRange_symm_succ,
                    Function.update_of_ne (Fin.succAbove_ne l r), Fin.cons_succ]
    have heval_θ : multivectorEval (p + 1) θ
          (Function.update (α ∘ embOfCard (unshuffleCompl s)) l (β i)) =
        (-1 : ℝ) ^ (l : ℕ) * multivectorEval p (interiorCovector (β i) θ)
          ((α ∘ i.succAbove) ∘ embOfCard (complCard s₀)) := by
      have h1 := multivectorEval_comp_perm (p + 1) θ
        (Function.update (α ∘ embOfCard (unshuffleCompl s)) l (β i)) l.cycleRange.symm
      rw [hupd_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
        ← multivectorEval_interiorCovector] at h1
      have h1' : ((((-1 : ℤˣ) ^ (l : ℕ) : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ (l : ℕ) := by push_cast; rfl
      have hl_sq : (-1 : ℝ) ^ (l : ℕ) * (-1 : ℝ) ^ (l : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hcomp_uc : (α ∘ embOfCard (unshuffleCompl s) ∘ l.succAbove) =
          (α ∘ i.succAbove) ∘ embOfCard (complCard s₀) := by rw [hcols_uc]; rfl
      rw [h1', hcomp_uc] at h1
      linear_combination (-1 : ℝ) ^ (l : ℕ) * h1.symm -
        multivectorEval (p + 1) θ (Function.update (α ∘ embOfCard (unshuffleCompl s)) l (β i)) *
          hl_sq
    dsimp only [F, G, unshufflePairEquivOdd]; rw [heval_θ, hcols_s, ← Function.comp_assoc]
    linear_combination hsign_r *
      multivectorEval p (interiorCovector (β i) θ) ((α ∘ i.succAbove) ∘ embOfCard (complCard s₀)) *
      multivectorEval p η ((α ∘ i.succAbove) ∘ embOfCard s₀)
  change (∑ s, ∑ l, F (s, l)) = _; rw [← Fintype.sum_prod_type F]; simp_rw [hterm]
  rw [Equiv.sum_comp (unshufflePairEquivOdd p) G, Fintype.sum_prod_type G]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [G]
  rw [← Finset.mul_sum, multivectorEval_wedge]
private lemma eq_zero_of_multivectorEval_dualBasis_eq_zero {d m : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin d) ℝ V) (Θ : ⋀[ℝ]^m V)
    (h : ∀ s : pCard d m, multivectorEval m Θ (fun r ↦ b.dualBasis (embOfCard s r)) = 0) :
    Θ = 0 := by
  rw [← (b.exteriorPower m).sum_repr Θ]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  suffices h0 : (b.exteriorPower m).repr Θ s = 0 by rw [h0, zero_smul]
  rw [← Module.Basis.dualBasis_apply (b.exteriorPower m) s Θ,
    ← exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, ← multivectorEval_def]; exact h s
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
private abbrev wedgeIntAt {p : ℕ} (𝒩 : SmoothMultivector I M (p + 1)) (x₀ : M)
    (α β : Dual ℝ (TangentSpace I x₀)) : ⋀[ℝ]^(p + p) (TangentSpace I x₀) :=
  exteriorPower.wedge ℝ (TangentSpace I x₀) p p (interiorCovector α (𝒩 x₀))
    (interiorCovector β (𝒩 x₀))
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma sum_apply_point' {α : Type*} {m : ℕ} (ι : Finset α)
    (P : α → SmoothMultivector I M m) (x : M) : (∑ u ∈ ι, P u) x = ∑ u ∈ ι, P u x := by
  classical induction ι using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add, ih]
omit [T2Space M] [BoundarylessManifold I M] in
private lemma covectorOfFunction_dualBasis_at {x₀ : M}
    (X : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (coord : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (hX : ∀ᶠ x in 𝓝 x₀, ∀ u,
      X u x = (trivializationAt E (TangentSpace I) x₀).localFrame (Module.finBasis ℝ E) u x)
    (hcoord : ∀ᶠ x in 𝓝 x₀, ∀ u (v : TangentSpace I x), covectorOfFunction (coord u) x v =
      (Module.finBasis ℝ E).coord u (mvfderiv I (extChartAt I x₀) x v)) :
    let e := trivializationAt E (TangentSpace I) x₀
    let bx₀ := (Module.finBasis ℝ E).map
      (e.linearEquivAt ℝ x₀ (mem_baseSet_trivializationAt E (TangentSpace I) x₀)).symm
    (∀ u, bx₀ u = X u x₀) ∧ (∀ u, bx₀.dualBasis u = covectorOfFunction (coord u) x₀) ∧
      (∀ γ : Dual ℝ (TangentSpace I x₀), γ = ∑ u, γ (bx₀ u) • bx₀.dualBasis u) ∧
      (∀ g : C^∞⟮I, M; ℝ⟯, covectorOfFunction g x₀ =
        ∑ u, (vectorFieldDerivation (X u) g x₀) • covectorOfFunction (coord u) x₀) := by
  let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x₀
  have hxe : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let bx₀ := b.map (e.linearEquivAt ℝ x₀ hxe).symm
  have hbx : ∀ u, bx₀ u = X u x₀ := fun u ↦ by
    change (e.linearEquivAt ℝ x₀ hxe).symm (b u) = X u x₀; rw [hX.self_of_nhds u]
    change (e.linearEquivAt ℝ x₀ hxe).symm (b u) = e.localFrame b u x₀
    simp [Bundle.Trivialization.localFrame, Bundle.Trivialization.basisAt, hxe]
  have hdual : ∀ u, bx₀.dualBasis u = covectorOfFunction (coord u) x₀ := fun u ↦ by
    ext v; have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := x₀) hxe v; have ht' := ht
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x₀)] at ht'
    have htriv : e.continuousLinearMapAt ℝ x₀ v = mvfderiv I (extChartAt I x₀) x₀ v := by
      rw [mvfderiv_apply_eq_mfderiv_apply]; exact ht.trans ht'.symm
    rw [Module.Basis.dualBasis_apply, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply, ← ht, hcoord.self_of_nhds u v,
      ← htriv]; rfl
  have hdual_exp : ∀ γ : Dual ℝ (TangentSpace I x₀), γ = ∑ u, γ (bx₀ u) • bx₀.dualBasis u :=
    fun γ ↦ by
      ext v; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      conv_lhs => rw [← bx₀.sum_repr v, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [map_smul, smul_eq_mul, mul_comm, Module.Basis.dualBasis_apply]
  refine ⟨hbx, hdual, hdual_exp, fun g ↦ ?_⟩
  rw [hdual_exp (covectorOfFunction g x₀)]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hbx u, hdual u, covectorOfFunction_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
private lemma halfSchouten_self_local_expansion {p : ℕ} (𝒩 : SmoothMultivector I M (p + 1))
    (x₀ : M) (X : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (coord : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯) (hX : ∀ᶠ x in 𝓝 x₀, ∀ u,
      X u x = (trivializationAt E (TangentSpace I) x₀).localFrame (Module.finBasis ℝ E) u x)
    (hcoord : ∀ᶠ x in 𝓝 x₀, ∀ u (v : TangentSpace I x), covectorOfFunction (coord u) x v =
      (Module.finBasis ℝ E).coord u (mvfderiv I (extChartAt I x₀) x v))
    (f : Fin (p + p + 1) → C^∞⟮I, M; ℝ⟯) : 𝒩.halfSchouten 𝒩 f x₀ =
      multivectorEval (p + (p + 1))
        ((∑ u, (𝒩.interiorFunction (coord u)).wedge (𝒩.lieDeriv (X u))) x₀)
        (fun k ↦ covectorOfFunction (f (finCongr (by omega : p + (p + 1) = p + p + 1) k)) x₀) +
      ∑ i : Fin (p + p + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ u, ∑ v,
        (vectorFieldDerivation (X v) (vectorFieldDerivation (X u) (f i)) x₀) *
          multivectorEval (p + p)
            (wedgeIntAt 𝒩 x₀ (covectorOfFunction (coord v) x₀) (covectorOfFunction (coord u) x₀))
            (fun r ↦ covectorOfFunction (f (i.succAbove r)) x₀) := by
  obtain ⟨_, _, _, hcov_exp⟩ := covectorOfFunction_dualBasis_at X coord hX hcoord
  rw [halfSchouten_def, ContMDiffMap.coe_sum, Finset.sum_apply]
  have hstep1 : ∀ s : pCard (p + p + 1) p, halfSchoutenSummand 𝒩 𝒩 f s x₀ =
      ∑ u, (((Equiv.Perm.sign (unshufflePerm s) : ℝ) •
          ((𝒩.lieDeriv (X u)).bracket (f ∘ embOfCard (unshuffleCompl s)) *
            (𝒩.interiorFunction (coord u)).bracket (f ∘ embOfCard s))) x₀ +
        ∑ l : Fin (p + 1), (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
          𝒩.bracket (Function.update (f ∘ embOfCard (unshuffleCompl s)) l
            (vectorFieldDerivation (X u) (f (embOfCard (unshuffleCompl s) l)))) x₀ *
          (𝒩.interiorFunction (coord u)).bracket (f ∘ embOfCard s) x₀) := by
    intro s; let f_uc := f ∘ embOfCard (unshuffleCompl s); let f_s := f ∘ embOfCard s
    rw [halfSchoutenSummand_def, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, bracket_apply]
    have hcons_cov : (fun k : Fin (p + 1) ↦
        covectorOfFunction ((Fin.cons (𝒩.bracket f_uc) f_s : Fin (p + 1) → C^∞⟮I, M; ℝ⟯) k) x₀) =
        Fin.cons (covectorOfFunction (𝒩.bracket f_uc) x₀)
          (fun j ↦ covectorOfFunction (f_s j) x₀) := by ext k; cases k using Fin.cases <;> rfl
    rw [hcons_cov, ← multivectorEval_interiorCovector, hcov_exp (𝒩.bracket f_uc),
      interiorCovector_sum, multivectorEval_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [interiorCovector_smul, map_smul, smul_eq_mul, ← multivectorEval_def,
      ← interiorFunction_apply, ← bracket_apply]
    have hlie := DFunLike.congr_fun (bracket_lieDeriv (X u) 𝒩 f_uc) x₀
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply] at hlie
    simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_mul, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [f_uc, Function.comp_apply] at hlie ⊢
    linear_combination (Equiv.Perm.sign (unshufflePerm s) : ℝ) * (-hlie) *
      (𝒩.interiorFunction (coord u)).bracket f_s x₀
  simp_rw [hstep1]; rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]; congr 1
  · rw [sum_apply_point', multivectorEval_def, map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_apply, ← ContMDiffMap.coe_sum, bracket_wedge_eq_unshuffle_sum,
      bracket_apply, ← multivectorEval_def]
    have hcomm_u : (((𝒩.lieDeriv (X u)).wedge (𝒩.interiorFunction (coord u))) x₀ :
        ExteriorAlgebra ℝ (TangentSpace I x₀)) =
        (((𝒩.interiorFunction (coord u)).wedge (𝒩.lieDeriv (X u))) x₀ :
          ExteriorAlgebra ℝ (TangentSpace I x₀)) := by
      rw [wedge_apply, wedge_apply, coe_wedge_comm, (Nat.even_mul_succ_self p).neg_one_pow,
        one_smul]
    have hcov_cast : (fun i : Fin ((p + 1) + p) ↦
        covectorOfFunction ((f ∘ finCongr (by omega : (p + 1) + p = p + p + 1)) i) x₀) =
        (fun k : Fin (p + (p + 1)) ↦
          covectorOfFunction (f (finCongr (by omega : p + (p + 1) = p + p + 1) k)) x₀) ∘
          finCongr (by omega : (p + 1) + p = p + (p + 1)) :=
      funext fun _ ↦ congrArg (fun z ↦ covectorOfFunction (f z) x₀) (Fin.ext rfl)
    rw [hcov_cast]
    exact multivectorEval_eq_of_coe_eq (by omega : (p + 1) + p = p + (p + 1)) hcomm_u _
  · have hA_u : ∀ u, (∑ s : pCard (p + p + 1) p, ∑ l : Fin (p + 1),
        (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
          𝒩.bracket (Function.update (f ∘ embOfCard (unshuffleCompl s)) l
            (vectorFieldDerivation (X u) (f (embOfCard (unshuffleCompl s) l)))) x₀ *
          (𝒩.interiorFunction (coord u)).bracket (f ∘ embOfCard s) x₀) =
        ∑ i : Fin (p + p + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ v,
          (vectorFieldDerivation (X v) (vectorFieldDerivation (X u) (f i)) x₀) *
            multivectorEval (p + p)
              (wedgeIntAt 𝒩 x₀ (covectorOfFunction (coord v) x₀) (covectorOfFunction (coord u) x₀))
              (fun r ↦ covectorOfFunction (f (i.succAbove r)) x₀) := fun u ↦ by
      let α (j : Fin (p + p + 1)) := covectorOfFunction (f j) x₀
      let β (j : Fin (p + p + 1)) := covectorOfFunction (vectorFieldDerivation (X u) (f j)) x₀
      have hlhs : (∑ s : pCard (p + p + 1) p, ∑ l : Fin (p + 1),
          (Equiv.Perm.sign (unshufflePerm s) : ℝ) *
            𝒩.bracket (Function.update (f ∘ embOfCard (unshuffleCompl s)) l
              (vectorFieldDerivation (X u) (f (embOfCard (unshuffleCompl s) l)))) x₀ *
            (𝒩.interiorFunction (coord u)).bracket (f ∘ embOfCard s) x₀) =
          ∑ s : pCard (p + p + 1) p, ∑ l : Fin (p + 1),
            (Equiv.Perm.sign (unshufflePerm s) : ℝ) * multivectorEval (p + 1) (𝒩 x₀)
              (Function.update (α ∘ embOfCard (unshuffleCompl s)) l
                (β (embOfCard (unshuffleCompl s) l))) *
              multivectorEval p ((𝒩.interiorFunction (coord u)) x₀) (α ∘ embOfCard s) := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [bracket_apply, bracket_apply]; congr 2
        refine congrArg (multivectorEval (p + 1) (𝒩 x₀)) (funext fun k ↦ ?_)
        by_cases hkl : k = l
        · subst hkl; simp [β]
        · simp [hkl, α]
      rw [hlhs, unshuffle_slot_sum_eq_wedge]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) ?_; dsimp only [β]
      rw [hcov_exp (vectorFieldDerivation (X u) (f i)), interiorCovector_sum,
        map_sum (exteriorPower.wedge ℝ (TangentSpace I x₀) p p), LinearMap.sum_apply,
        multivectorEval_def, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [interiorCovector_smul, map_smul (exteriorPower.wedge ℝ (TangentSpace I x₀) p p),
        LinearMap.smul_apply, map_smul, smul_eq_mul, ← multivectorEval_def,
        interiorFunction_apply]; rfl
    simp_rw [hA_u]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Odd-order criterion: for `𝒩 ∈ 𝔛^{p+1}(M)` with `Even p`, `𝒩` is generalized `(p + 1)`-Poisson
iff `𝒩` satisfies both the Plücker condition and the coordinate Lie-derivative condition. -/
theorem isGeneralizedPoisson_iff_plucker_and_coordLieDeriv {p : ℕ} (hp : Even p)
    (𝒩 : SmoothMultivector I M (p + 1)) : 𝒩.IsGeneralizedPoisson ↔
      𝒩.SatisfiesPluckerCondition ∧ 𝒩.SatisfiesCoordLieDerivCondition := by
  rw [isGeneralizedPoisson_iff_halfSchouten_self_eq_zero]; constructor
  · intro hHS; have hHalf0 : ∀ (f : Fin (p + p + 1) → C^∞⟮I, M; ℝ⟯) (x₀ : M),
        𝒩.halfSchouten 𝒩 f x₀ = 0 := fun f x₀ ↦ by simp [congrFun hHS f]
    have hLocal : ∀ x₀ : M,
        ∃ (X : Fin (Module.finrank ℝ E) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
          (coord : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯), (∀ᶠ x in 𝓝 x₀, ∀ u, X u x =
            (trivializationAt E (TangentSpace I) x₀).localFrame (Module.finBasis ℝ E) u x) ∧
          (∀ᶠ x in 𝓝 x₀, ∀ u (v : TangentSpace I x), covectorOfFunction (coord u) x v =
            (Module.finBasis ℝ E).coord u (mvfderiv I (extChartAt I x₀) x v)) ∧
          ((∑ u, (𝒩.interiorFunction (coord u)).wedge (𝒩.lieDeriv (X u))) x₀ = 0) ∧
          (∀ α β : Dual ℝ (TangentSpace I x₀), wedgeIntAt 𝒩 x₀ α β = 0) := fun x₀ ↦ by
      let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x₀
      obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
      obtain ⟨V, hV_smooth, hV_eq⟩ :=
        e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x₀)
      let X u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨V u, hV_smooth u⟩
      let coord u : C^∞⟮I, M; ℝ⟯ := ⟨(b.coord u).toContinuousLinearMap ∘ F,
        (b.coord u).toContinuousLinearMap.contMDiff.comp F.contMDiff⟩
      have hX : ∀ᶠ x in 𝓝 x₀, ∀ u, X u x = e.localFrame b u x := by
        filter_upwards [Filter.eventually_all.mpr hV_eq] with x hx u using hx u
      have hcoord : ∀ᶠ x in 𝓝 x₀, ∀ u (v : TangentSpace I x),
          covectorOfFunction (coord u) x v = b.coord u (mvfderiv I (extChartAt I x₀) x v) := by
        filter_upwards [hF.eventuallyEq_nhds] with x hx u v
        have hFd : MDiffAt F x := F.contMDiff.mdifferentiable (by simp) x
        rw [covectorOfFunction_apply, show (coord u : M → ℝ) =
          (b.coord u).toContinuousLinearMap ∘ F from rfl, ← hx.mvfderiv_eq,
          mvfderiv_comp x ((b.coord u).toContinuousLinearMap).mdifferentiableAt hFd,
          ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
          ((b.coord u).toContinuousLinearMap).fderiv, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', mvfderiv_apply_eq_mfderiv_apply,
          ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
      obtain ⟨_, hdual₀, hdual_exp, _⟩ := covectorOfFunction_dualBasis_at X coord hX hcoord
      let bx₀ :=
        b.map (e.linearEquivAt ℝ x₀ (mem_baseSet_trivializationAt E (TangentSpace I) x₀)).symm
      have hX_coord_ev (u w) : (vectorFieldDerivation (X u) (coord w) : M → ℝ) =ᶠ[𝓝 x₀]
          fun _ ↦ if w = u then (1 : ℝ) else 0 := by
        filter_upwards [hX, hcoord, extChartAt_source_mem_nhds (I := I) x₀] with x hXx hcx hx_src
        rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ← covectorOfFunction_apply,
          hcx w (X u x), hXx u, mvfderiv_apply_eq_mfderiv_apply,
          TauCeti.Manifold.mfderiv_extChartAt_localFrame_trivializationAt b x₀ hx_src u,
          b.coord_apply, b.repr_self]; simp only [Finsupp.single_apply, eq_comm]
      have hX2_coord (u v w) :
          vectorFieldDerivation (X v) (vectorFieldDerivation (X u) (coord w)) x₀ = 0 := by
        rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
          (hX_coord_ev u w).mvfderiv_eq, mvfderiv_const, zero_apply]
      have hB_zero : (∑ u, (𝒩.interiorFunction (coord u)).wedge (𝒩.lieDeriv (X u))) x₀ = 0 := by
        refine eq_zero_of_multivectorEval_dualBasis_eq_zero bx₀ _ fun t ↦ ?_
        let f : Fin (p + p + 1) → C^∞⟮I, M; ℝ⟯ :=
          fun k ↦ coord (embOfCard t (finCongr (by omega : p + p + 1 = p + (p + 1)) k))
        have hexp := halfSchouten_self_local_expansion 𝒩 x₀ X coord hX hcoord f
        rw [hHalf0 f x₀] at hexp; conv at hexp => rhs; arg 2; rw [Finset.sum_eq_zero (fun i _ ↦
          mul_eq_zero.mpr <| Or.inr <| Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
            rw [hX2_coord u v _, zero_mul])]
        rw [add_zero] at hexp
        have harg : (fun r : Fin (p + (p + 1)) ↦ bx₀.dualBasis (embOfCard t r)) =
            fun r ↦ covectorOfFunction (f (finCongr (by omega) r)) x₀ := by ext r; rw [hdual₀]; rfl
        rw [harg]; exact hexp.symm
      have hA_basis (u₀ v₀) : wedgeIntAt 𝒩 x₀ (bx₀.dualBasis u₀) (bx₀.dualBasis v₀) = 0 := by
        refine eq_zero_of_multivectorEval_dualBasis_eq_zero bx₀ _ fun t ↦ ?_
        let y_coord w : C^∞⟮I, M; ℝ⟯ := coord w - (coord w x₀) • (1 : C^∞⟮I, M; ℝ⟯)
        have hy0 (w) : y_coord w x₀ = 0 := by simp [y_coord]
        have hDy (u w) : vectorFieldDerivation (X u) (y_coord w) x₀ = if w = u then 1 else 0 := by
          rw [show y_coord w = coord w - (coord w x₀) • (1 : C^∞⟮I, M; ℝ⟯) from rfl,
            map_sub, Derivation.map_smul_of_tower, (vectorFieldDerivation (X u)).map_one_eq_zero,
            smul_zero, sub_zero]; exact (hX_coord_ev u w).self_of_nhds
        have hD2_prod (u v) : vectorFieldDerivation (X v)
            (vectorFieldDerivation (X u) (y_coord u₀ * y_coord v₀)) x₀ =
            (if v₀ = u then 1 else 0) * (if u₀ = v then 1 else 0) +
              (if u₀ = u then 1 else 0) * (if v₀ = v then 1 else 0) := by
          rw [Derivation.leibniz, map_add]; simp only [smul_eq_mul]
          rw [Derivation.leibniz, Derivation.leibniz]
          simp only [smul_eq_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply,
            Pi.mul_apply, hy0 u₀, hy0 v₀, zero_mul, zero_add, hDy]
        let f : Fin (p + p + 1) → C^∞⟮I, M; ℝ⟯ :=
          Fin.cons (y_coord u₀ * y_coord v₀) (fun r : Fin (p + p) ↦ coord (embOfCard t r))
        have hexp := halfSchouten_self_local_expansion 𝒩 x₀ X coord hX hcoord f
        rw [hHalf0 f x₀, hB_zero, multivectorEval_zero, zero_add, Fin.sum_univ_succ] at hexp
        conv at hexp => rhs; arg 2; rw [Finset.sum_eq_zero (fun j _ ↦ mul_eq_zero.mpr <| Or.inr <|
          Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
            change vectorFieldDerivation (X v) (vectorFieldDerivation (X u) (coord _)) x₀ * _ = 0
            rw [hX2_coord u v _, zero_mul])]
        rw [add_zero, Fin.val_zero, pow_zero, one_mul] at hexp
        have hf_succ : (fun r : Fin (p + p) ↦
            covectorOfFunction (f ((0 : Fin (p + p + 1)).succAbove r)) x₀) =
            fun r ↦ bx₀.dualBasis (embOfCard t r) := by ext r; rw [Fin.succAbove_zero, hdual₀]; rfl
        simp_rw [show f 0 = y_coord u₀ * y_coord v₀ from rfl, hD2_prod, hf_succ, ← hdual₀,
          add_mul, Finset.sum_add_distrib] at hexp
        rw [Finset.sum_eq_single v₀ (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu.symm])
            (fun hv ↦ absurd (Finset.mem_univ _) hv),
          Finset.sum_eq_single u₀ (fun _ _ hv ↦ by simp [hv.symm])
            (fun hu ↦ absurd (Finset.mem_univ _) hu),
          Finset.sum_eq_single u₀ (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu.symm])
            (fun hu ↦ absurd (Finset.mem_univ _) hu),
          Finset.sum_eq_single v₀ (fun _ _ hv ↦ by simp [hv.symm])
            (fun hv ↦ absurd (Finset.mem_univ _) hv)] at hexp
        simp only [↓reduceIte, mul_one, one_mul] at hexp
        dsimp only [wedgeIntAt, bx₀, b, e] at hexp ⊢
        rw [wedge_comm_of_even hp] at hexp; rw [wedge_comm_of_even hp]; linarith
      refine ⟨X, coord, hX, hcoord, hB_zero, fun α β ↦ ?_⟩; dsimp only [wedgeIntAt] at hA_basis ⊢
      rw [hdual_exp α, hdual_exp β, interiorCovector_sum, interiorCovector_sum,
        map_sum (exteriorPower.wedge ℝ (TangentSpace I x₀) p p), LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun u₀ _ ↦ ?_; rw [map_sum]; refine Finset.sum_eq_zero fun v₀ _ ↦ ?_
      rw [interiorCovector_smul, interiorCovector_smul,
        map_smul (exteriorPower.wedge ℝ (TangentSpace I x₀) p p), LinearMap.smul_apply,
        map_smul, hA_basis u₀ v₀, smul_zero, smul_zero]
    refine ⟨fun x₀ α β ↦ (hLocal x₀).choose_spec.choose_spec.2.2.2 α β, fun x₀ ↦ ?_⟩
    obtain ⟨X, coord, hX, hcoord, hB_zero, _⟩ := hLocal x₀; exact ⟨X, coord, hX, hcoord, hB_zero⟩
  · rintro ⟨hA, hB⟩; funext f; ext x₀; obtain ⟨X, coord, hX, hcoord, hB_zero⟩ := hB x₀
    rw [halfSchouten_self_local_expansion 𝒩 x₀ X coord hX hcoord f, hB_zero, multivectorEval_zero,
      zero_add, Pi.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero.mpr <| Or.inr <|
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [wedgeIntAt, hA x₀ _ _, multivectorEval_zero, mul_zero]

/-- A smooth multivector field `𝒩 ∈ 𝔛^{p+1}(M)` defines a generalized `(p + 1)`-Poisson bracket
iff either `Odd p` (even order `p + 1`) and `[𝒩, 𝒩]_S = 0`, or `Even p` (odd order `p + 1`) and
`𝒩` satisfies both the Plücker condition and the coordinate Lie-derivative condition. -/
theorem isGeneralizedPoisson_iff {p : ℕ} (𝒩 : SmoothMultivector I M (p + 1)) :
    𝒩.IsGeneralizedPoisson ↔ (Odd p ∧ 𝒩.schoutenBracket 𝒩 = 0) ∨
      (Even p ∧ 𝒩.SatisfiesPluckerCondition ∧ 𝒩.SatisfiesCoordLieDerivCondition) := by
  rcases Nat.even_or_odd p with hp | hp
  · simp only [hp, Nat.not_odd_iff_even.mpr hp, false_and, true_and, false_or]
    exact isGeneralizedPoisson_iff_plucker_and_coordLieDeriv hp 𝒩
  · simp only [hp, Nat.not_even_iff_odd.mpr hp, true_and, false_and, or_false]
    exact isGeneralizedPoisson_iff_schoutenBracket_eq_zero hp 𝒩

/-- Every decomposable smooth multivector field `𝒩 = X₀ ∧ ⋯ ∧ X_r` of order `r + 1 ≥ 3` (`r ≥ 2`)
defines a generalized `(r + 1)`-Poisson structure. -/
theorem IsGeneralizedPoisson.of_isDecomposable {r : ℕ} (hr : 2 ≤ r)
    {𝒩 : SmoothMultivector I M (r + 1)} (hdec : 𝒩.IsDecomposable) : 𝒩.IsGeneralizedPoisson := by
  rw [isGeneralizedPoisson_iff]; rcases Nat.even_or_odd r with hr_even | hr_odd
  · exact Or.inr ⟨hr_even, SatisfiesPluckerCondition.of_isDecomposable hr hdec,
      SatisfiesCoordLieDerivCondition.of_isDecomposable hr hdec⟩
  · obtain ⟨X, rfl⟩ := hdec
    exact Or.inl ⟨hr_odd, schoutenBracket_self_eq_zero_of_wedgeVectorFields (by omega) X⟩

end OddOrderCriteria
end SmoothMultivector
end
end Papers.arxiv_2510_08307
