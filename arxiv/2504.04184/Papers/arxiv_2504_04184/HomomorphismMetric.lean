module

/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_04184.PowerSetMetric

import Mathlib.GroupTheory.Finiteness

/-!
# Induced Maps on Power Sets under Group Homomorphisms

This module formalizes the remainder of Section 4.1 ("Generalities", lines 853–972) of
Tatsuhiko Yagasaki, *Note on the induced metric on power sets of groups* (`arXiv:2504.04184v1`,
`Metric_SG.tex`), establishing metric properties of direct-image (`mapSet`), quotient direct-image
(`quotMapSet`), and preimage (`comapSet`) maps on subsets of groups, together with the section and
quasi-isometry theorems for surjective group homomorphisms whose kernel is metrically bounded or
finite.

## Main declarations

- `Group.mapSet`, `Group.quotMapSet`, `Group.comapSet`: pushforward `f_*(S) = f '' S`, quotient
  pushforward `f̃_*([S]) = [f '' S]`, and pullback `f^*(S) = f ⁻¹' S`.
- `Group.wordDist_mapSet_le`, `Group.wordLen_mapSet_le`, `Group.asymHausdorff_wordDist_mapSet_le`,
  `Group.nuH_mapSet_le`, `Group.mapSet_isAsymOneLipschitz_nuH`,
  `Group.mapSet_isAsymOneLipschitz_symRho`, `Group.quotMapSet_isAsymOneLipschitz_quotRho`:
  1-Lipschitz properties of `f_*` and `f̃_*` (`\label{fact_f_ast}` (1)–(3)).
- `Group.asymHausdorff_wordDist_comapSet_eq`, `Group.nuH_comapSet_eq_of_one_mem_or_notMem`,
  `Group.comapSet_isAsymIsometric_nuH`, `Group.comapSet_isAsymIsometric_symRho`: isometric
  embedding properties of `f^*` for surjective `f` (`\label{fact_f_ast}` (4)–(5)).
- `Group.preimage_image_eq_mul_ker`, `Group.nuH_comapSet_mapSet_le`,
  `Group.nuH_comapSet_mapSet_self`, `Group.symNuH_comapSet_mapSet_le`: coarse inverse bounds for
  `f^* ∘ f_*` (`\label{prop_f^ast+f_ast}`).
- `Group.HasKerBound`, `Group.GeneratesKer`: conditions `Q_m` (`(f.ker : Set G) ⊆ T^{\le m}`) and
  `R` (`IsGenSet (Subtype.val ⁻¹' T : Set f.ker)`).
- `Group.isAsymIsometry_mapSet_of_bijective`, `Group.isMulQuasiIsometry_mapSet_kerBound`,
  `Group.isAsymQuasiIsometry_mapSet_kerBound`, `Group.isMulQuasiIsometry_mapSet_generatesKer`,
  `Group.isAsymQuasiIsometry_mapSet_generatesKer`,
  `Group.isMulQuasiIsometry_mapSet_fg_generatesKer`,
  `Group.isAsymQuasiIsometry_mapSet_fg_generatesKer`: isomorphism and quasi-isometry theorems for
  `S''_{Q_m}(G)* \ S(K)`, `S''_R(G)* \ S(K)`, and `S''_{fg, R}(G)*` under both `symNuH` and
  `symRho`.

## Source correspondence

- Notation 4.1 (lines 853–862): `Group.mapSet`, `Group.quotMapSet`, `Group.comapSet`.
- `\label{fact_f_ast}` (lines 864–895): `Group.wordDist_mapSet_le` through
  `Group.comapSet_isAsymIsometric_symRho`.
- `\label{prop_f^ast+f_ast}` (lines 897–908): `Group.preimage_image_eq_mul_ker`,
  `Group.nuH_comapSet_mapSet_le`, `Group.nuH_comapSet_mapSet_self`,
  `Group.symNuH_comapSet_mapSet_le`.
- Notation 4.2 and Corollary 4.1 (lines 910–972): `Group.HasKerBound`, `Group.GeneratesKer`,
  and the isomorphism and quasi-isometry theorems for `S''_{Q_m}(G)* \ S(K)`,
  `S''_R(G)* \ S(K)`, and `S''_{fg, R}(G)*`.
-/

@[expose] public section

open scoped Pointwise ENNReal NNReal

namespace Papers.arxiv_2504_04184

namespace Group

/-! ### Notation 4.1: Induced maps on power sets and quotients -/

section InducedMaps

variable {G H : Type*} [Group G] [Group H]

/-- Pushforward `f_*(S) = f '' S` of a subset `S ⊆ G` along a group homomorphism `f : G →* H`. -/
def mapSet (f : G →* H) (S : Set G) : Set H := f '' S
theorem mapSet_def (f : G →* H) (S : Set G) : mapSet f S = f '' S := rfl
@[simp, grind =] theorem mapSet_apply (f : G →* H) (S : Set G) : mapSet f S = f '' S := rfl

/-- Pullback `f^*(S) = f ⁻¹' S` of a subset `S ⊆ H` along a group homomorphism `f : G →* H`. -/
def comapSet (f : G →* H) (S : Set H) : Set G := f ⁻¹' S
theorem comapSet_def (f : G →* H) (S : Set H) : comapSet f S = f ⁻¹' S := rfl
@[simp, grind =] theorem comapSet_apply (f : G →* H) (S : Set H) : comapSet f S = f ⁻¹' S := rfl

lemma mapSet_congr_oneEquiv (f : G →* H) {S T : Set G}
    (h : (oneEquivSetoid G).r S T) : (oneEquivSetoid H).r (f '' S) (f '' T) := by
  have hIns : insert (1 : G) S = insert (1 : G) T := by
    ext x; by_cases hx : x = 1
    · simp [hx]
    · simpa [hx] using Set.ext_iff.mp h x
  have himg : insert (1 : H) (f '' S) = insert (1 : H) (f '' T) := by
    have h1 : f '' insert (1 : G) S = insert (1 : H) (f '' S) := by simp [Set.image_insert_eq]
    have h2 : f '' insert (1 : G) T = insert (1 : H) (f '' T) := by simp [Set.image_insert_eq]
    rw [← h1, ← h2, hIns]
  ext y; by_cases hy : y = 1
  · simp [hy]
  · simpa [hy] using Set.ext_iff.mp himg y

/-- Quotient pushforward `f̃_*([S]) = [f '' S]` on `QuotSubsets G → QuotSubsets H`. -/
def quotMapSet (f : G →* H) : QuotSubsets G → QuotSubsets H :=
  Quotient.map (mapSet f) fun _ _ h ↦ mapSet_congr_oneEquiv f h

@[simp, grind =]
theorem quotMapSet_mk (f : G →* H) (S : Set G) :
    quotMapSet f (Quotient.mk (oneEquivSetoid G) S) =
      Quotient.mk (oneEquivSetoid H) (f '' S) := rfl

/-- `f '' S` is non-trivial in `H` if and only if `S` is not contained in `f.ker`. -/
theorem isNonTrivSubset_mapSet_iff (f : G →* H) {S : Set G} :
    IsNonTrivSubset (f '' S) ↔ ¬ S ⊆ (f.ker : Set G) := by
  rw [isNonTrivSubset_iff_not_subset_singleton_one]
  refine not_congr ?_
  rw [Set.image_subset_iff]; rfl

/-- Quotient subset containment in `f.ker`: a class `[S] ∈ QuotSubsets G` lies in the kernel
quotient iff `S ⊆ f.ker` (well-defined since `1 ∈ f.ker`). -/
def IsInKerQuot (f : G →* H) (q : QuotSubsets G) : Prop :=
  Quotient.liftOn q (fun S ↦ S ⊆ (f.ker : Set G)) fun A B h ↦ propext <| by
    constructor
    · intro hA x hxB
      by_cases hx1 : x = 1
      · subst hx1; exact f.ker.one_mem
      · have hxA : x ∈ A \ {1} := h.symm ▸ ⟨hxB, hx1⟩
        exact hA hxA.1
    · intro hB x hxA
      by_cases hx1 : x = 1
      · subst hx1; exact f.ker.one_mem
      · have hxB : x ∈ B \ {1} := h ▸ ⟨hxA, hx1⟩
        exact hB hxB.1

@[simp, grind =]
theorem isInKerQuot_mk (f : G →* H) (S : Set G) :
    IsInKerQuot f (Quotient.mk (oneEquivSetoid G) S) ↔ S ⊆ (f.ker : Set G) := Iff.rfl

theorem isNonTrivQuot_quotMapSet_iff (f : G →* H) (q : QuotSubsets G) :
    IsNonTrivQuot (quotMapSet f q) ↔ ¬ IsInKerQuot f q := by
  induction q using Quotient.inductionOn with
  | h S => exact isNonTrivSubset_mapSet_iff f

end InducedMaps

/-! ### Lipschitz and isometric properties of `mapSet`, `quotMapSet`, and `comapSet` -/

section FactMapAndComap

variable {G H : Type*} [Group G] [Group H]

/-- `d_{f(S)}(f(x), f(y)) ≤ d_S(x, y)` for any group homomorphism `f : G →* H`. -/
theorem wordDist_mapSet_le (f : G →* H) (S : Set G) (x y : G) :
    wordDist (f '' S) (f x) (f y) ≤ wordDist S x y := by
  rcases wordDist_values_nat S x y with htop | ⟨n, hn⟩
  · rw [htop]; exact le_top
  · rw [hn, wordDist_le_natCast_iff_inv_mul, ← image_setPowLe]
    exact ⟨x⁻¹ * y, wordDist_le_natCast_iff_inv_mul.mp hn.le, by simp⟩

/-- `ν_{f(S)}(f(x)) ≤ ν_S(x)` for any group homomorphism `f : G →* H`. -/
theorem wordLen_mapSet_le (f : G →* H) (S : Set G) (x : G) :
    wordLen (f '' S) (f x) ≤ wordLen S x := by
  simpa [wordLen_def] using wordDist_mapSet_le f S 1 x

/-- `(d_{f(S)})_H(f(A), f(B)) ≤ (d_S)_H(A, B)` for all `A, B ⊆ G`. -/
theorem asymHausdorff_wordDist_mapSet_le (f : G →* H) (S A B : Set G) :
    Metric.asymHausdorff (wordDist (f '' S)) (f '' A) (f '' B) ≤
      Metric.asymHausdorff (wordDist S) A B := by
  rcases Metric.asymHausdorff_values_nat (wordDist_values_nat S) A B with htop | ⟨n, -, hn⟩
  · rw [htop]; exact le_top
  · rw [hn, asymHausdorff_wordDist_le_natCast_iff]
    have himg : f '' B ⊆ f '' (A * setPowLe S n) :=
      Set.image_mono (asymHausdorff_wordDist_le_natCast_iff.mp hn.le)
    rwa [Set.image_mul, image_setPowLe] at himg

/-- `ν_H(f(S), f(T)) ≤ ν_H(S, T)` for all `S, T ⊆ G`. -/
theorem nuH_mapSet_le (f : G →* H) (S T : Set G) :
    nuH (f '' S) (f '' T) ≤ nuH S T := by
  simpa [nuH_def] using asymHausdorff_wordDist_mapSet_le f S {1} T

/-- `ρ(f(S), f(T)) ≤ ρ(S, T)` for all `S, T ⊆ G`. -/
theorem rho_mapSet_le (f : G →* H) (S T : Set G) :
    rho (f '' S) (f '' T) ≤ rho S T :=
  Metric.asymLog_mono (nuH_mapSet_le f S T)

/-- `ν̂_H(f(S), f(T)) ≤ ν̂_H(S, T)` for all `S, T ⊆ G`. -/
theorem symNuH_mapSet_le (f : G →* H) (S T : Set G) :
    symNuH (f '' S) (f '' T) ≤ symNuH S T :=
  max_le ((nuH_mapSet_le f S T).trans (le_max_left _ _))
    ((nuH_mapSet_le f T S).trans (le_max_right _ _))

/-- `ρ̂(f(S), f(T)) ≤ ρ̂(S, T)` for all `S, T ⊆ G`. -/
theorem symRho_mapSet_le (f : G →* H) (S T : Set G) :
    symRho (f '' S) (f '' T) ≤ symRho S T :=
  max_le ((rho_mapSet_le f S T).trans (le_max_left _ _))
    ((rho_mapSet_le f T S).trans (le_max_right _ _))

/-- `f_* : (Set G, (d_S)_H) → (Set H, (d_{f(S)})_H)` is `1`-Lipschitz. -/
theorem mapSet_isAsymOneLipschitz_asymHausdorff (f : G →* H) (S : Set G) :
    Metric.IsAsymOneLipschitz (Metric.asymHausdorff (wordDist S))
      (Metric.asymHausdorff (wordDist (f '' S))) (mapSet f) :=
  fun A B ↦ asymHausdorff_wordDist_mapSet_le f S A B

/-- `f_* : (S(G)* \ S(K), ν_H) → (S(H)*, ν_H)` is `1`-Lipschitz. -/
theorem mapSet_isAsymOneLipschitz_nuH (f : G →* H) :
    Metric.IsAsymOneLipschitz
      (fun S T : {S : Set G // IsNonTrivSubset S ∧ ¬ S ⊆ (f.ker : Set G)} ↦ nuH S.1 T.1)
      (fun S T : {S : Set H // IsNonTrivSubset S} ↦ nuH S.1 T.1)
      (fun S ↦ ⟨f '' S.1, (isNonTrivSubset_mapSet_iff f).mpr S.2.2⟩) :=
  fun S T ↦ nuH_mapSet_le f S.1 T.1

/-- `f_* : (S(G)* \ S(K), ρ̂) → (S(H)*, ρ̂)` is `1`-Lipschitz. -/
theorem mapSet_isAsymOneLipschitz_symRho (f : G →* H) :
    Metric.IsAsymOneLipschitz
      (fun S T : {S : Set G // IsNonTrivSubset S ∧ ¬ S ⊆ (f.ker : Set G)} ↦ symRho S.1 T.1)
      (fun S T : {S : Set H // IsNonTrivSubset S} ↦ symRho S.1 T.1)
      (fun S ↦ ⟨f '' S.1, (isNonTrivSubset_mapSet_iff f).mpr S.2.2⟩) :=
  fun S T ↦ symRho_mapSet_le f S.1 T.1

/-- Unconditional `1`-Lipschitz property of `quotMapSet f` on `QuotSubsets` for `quotRho` and its
symmetrization. -/
theorem quotMapSet_isAsymOneLipschitz_quotRho (f : G →* H) :
    Metric.IsAsymOneLipschitz quotRho quotRho (quotMapSet f) ∧
      Metric.IsAsymOneLipschitz (Metric.symmetrize quotRho) (Metric.symmetrize quotRho)
        (quotMapSet f) := by
  have h1 : Metric.IsAsymOneLipschitz quotRho quotRho (quotMapSet f) := by
    intro q₁ q₂
    induction q₁ using Quotient.inductionOn with | h S =>
    induction q₂ using Quotient.inductionOn with | h T =>
    exact rho_mapSet_le f S T
  refine ⟨h1, fun q₁ q₂ ↦ ?_⟩
  exact max_le ((h1 q₁ q₂).trans (le_max_left _ _)) ((h1 q₂ q₁).trans (le_max_right _ _))

/-- Restricted to `S~(G)* \ S~(K)`, `quotMapSet f` lands in `S~(H)*` and is `1`-Lipschitz for
`Metric.symmetrize quotRho`. -/
theorem quotMapSet_nonTriv_isAsymOneLipschitz (f : G →* H) :
    Metric.IsAsymOneLipschitz
      (fun p q : {q : QuotSubsets G // IsNonTrivQuot q ∧ ¬ IsInKerQuot f q} ↦
        Metric.symmetrize quotRho p.1 q.1)
      (fun p q : {q : QuotSubsets H // IsNonTrivQuot q} ↦
        Metric.symmetrize quotRho p.1 q.1)
      (fun p ↦ ⟨quotMapSet f p.1, (isNonTrivQuot_quotMapSet_iff f p.1).mpr p.2.2⟩) :=
  fun p q ↦ (quotMapSet_isAsymOneLipschitz_quotRho f).2 p.1 q.1

private def zmod2ProjHom :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x).1
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma zmod2ProjHom_surjective : Function.Surjective zmod2ProjHom :=
  fun y ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, 0), rfl⟩

/-- Counterexample showing `quotMapSet f` does not map `S~(G)*` into `S~(H)*` when `f.ker ≠ ⊥`:
on `fst : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2)`, the non-trivial kernel
singleton `{(0, 1)}` maps to `{1}`, which is not non-trivial in `H`. -/
theorem quotMapSet_not_nonTriv_counterexample :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (f : G →* H) (q : QuotSubsets G),
      Function.Surjective f ∧ IsNonTrivQuot q ∧ ¬ IsNonTrivQuot (quotMapSet f q) := by
  let k : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hk_ne : k ≠ 1 := fun h ↦
    one_ne_zero (Prod.mk.inj (Multiplicative.ofAdd.injective h)).2
  refine ⟨_, _, inferInstance, inferInstance, zmod2ProjHom,
    Quotient.mk (oneEquivSetoid _) {k}, zmod2ProjHom_surjective, ?_, ?_⟩
  · rw [isNonTrivQuot_mk, isNonTrivSubset_iff]
    exact ⟨Set.singleton_ne_empty k, fun h ↦ hk_ne (Set.singleton_eq_singleton_iff.mp h)⟩
  · rw [isNonTrivQuot_quotMapSet_iff, isInKerQuot_mk, not_not]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    rfl

/-! #### Surjective homomorphisms and `comapSet` -/

/-- For a surjective group homomorphism `f` and `S, A, B ⊆ H`,
`(d_{f⁻¹(S)})_H(f⁻¹(A), f⁻¹(B)) = (d_S)_H(A, B)`. -/
theorem asymHausdorff_wordDist_comapSet_eq {f : G →* H} (hf : Function.Surjective f)
    (S A B : Set H) :
    Metric.asymHausdorff (wordDist (f ⁻¹' S)) (f ⁻¹' A) (f ⁻¹' B) =
      Metric.asymHausdorff (wordDist S) A B := by
  have hiff : ∀ n : ℕ,
      Metric.asymHausdorff (wordDist (f ⁻¹' S)) (f ⁻¹' A) (f ⁻¹' B) ≤ n ↔
        Metric.asymHausdorff (wordDist S) A B ≤ n := by
    intro n
    rw [asymHausdorff_wordDist_le_natCast_iff, asymHausdorff_wordDist_le_natCast_iff,
      ← preimage_mul_setPowLe_of_surjective hf A S n, hf.preimage_subset_preimage_iff]
  apply le_antisymm
  · rcases Metric.asymHausdorff_values_nat (wordDist_values_nat S) A B with htop | ⟨n, -, hn⟩
    · rw [htop]; exact le_top
    · rw [hn]; exact (hiff n).mpr hn.le
  · rcases Metric.asymHausdorff_values_nat (wordDist_values_nat (f ⁻¹' S))
      (f ⁻¹' A) (f ⁻¹' B) with htop | ⟨n, -, hn⟩
    · rw [htop]; exact le_top
    · rw [hn]; exact (hiff n).mp hn.le

/-- For a surjective homomorphism `f`, `ν_H(f⁻¹(S), f⁻¹(A)) = ν_H(S, A)` whenever `A` is
non-trivial and either `1 ∈ S` or `1 ∉ A` (or `f.ker = ⊥`). -/
theorem nuH_comapSet_eq_of_one_mem_or_notMem {f : G →* H} (hf : Function.Surjective f)
    {S A : Set H} (hA : IsNonTrivSubset A)
    (hSA : (1 : H) ∈ S ∨ (1 : H) ∉ A ∨ f.ker = ⊥) :
    nuH (f ⁻¹' S) (f ⁻¹' A) = nuH S A := by
  have hpre_nt : IsNonTrivSubset (f ⁻¹' A) := by
    rcases isNonTrivSubset_iff_diff_nonempty.mp hA with ⟨y, hyA, hy1⟩
    rcases hf y with ⟨x, rfl⟩
    refine isNonTrivSubset_iff_diff_nonempty.mpr ⟨x, hyA, ?_⟩
    rintro rfl; exact hy1 (map_one f)
  have hiff : ∀ n : ℕ, 1 ≤ n → (nuH (f ⁻¹' S) (f ⁻¹' A) ≤ n ↔ nuH S A ≤ n) := by
    intro n hn1
    rw [nuH_le_natCast_iff, nuH_le_natCast_iff, ← hf.preimage_subset_preimage_iff,
      preimage_setPowLe_of_surjective hf S n]
    rcases hSA with h1S | h1nA | hker
    · have hker_sub : (f.ker : Set G) ⊆ setPowLe (f ⁻¹' S) n := by
        intro x hx
        have hxS : x ∈ f ⁻¹' S := by
          change f x ∈ S
          have hfx : f x = 1 := hx
          rwa [hfx]
        exact pow_subset_setPowLe hn1 (by simpa using hxS)
      rw [Set.union_eq_self_of_subset_right hker_sub]
    · constructor
      · exact fun h ↦ h.trans Set.subset_union_left
      · intro h x hx
        rcases h hx with hx1 | hxker
        · exact hx1
        · exfalso
          have hfx : f x = 1 := hxker
          exact h1nA (hfx ▸ hx)
    · have hker_sub : (f.ker : Set G) ⊆ setPowLe (f ⁻¹' S) n := by
        rw [hker]
        intro x hx
        have hx1 : x = 1 := hx
        subst hx1; exact one_mem_setPowLe (f ⁻¹' S) n
      rw [Set.union_eq_self_of_subset_right hker_sub]
  apply le_antisymm
  · rcases nuH_values_nat S A with htop | ⟨n, hn⟩
    · rw [htop]; exact le_top
    · have hn1 : 1 ≤ n := by
        have : (1 : ℝ≥0∞) ≤ n := hn ▸ one_le_nuH hA
        exact_mod_cast this
      rw [hn]; exact (hiff n hn1).mpr hn.le
  · rcases nuH_values_nat (f ⁻¹' S) (f ⁻¹' A) with htop | ⟨n, hn⟩
    · rw [htop]; exact le_top
    · have hn1 : 1 ≤ n := by
        have : (1 : ℝ≥0∞) ≤ n := hn ▸ one_le_nuH hpre_nt
        exact_mod_cast this
      rw [hn]; exact (hiff n hn1).mp hn.le

/-- Counterexample to `ν_H(f⁻¹(S), f⁻¹(A)) = ν_H(S, A)` when `1 ∉ S`, `1 ∈ A`, and `f.ker ≠ ⊥`:
on `fst : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2)`, `S = {ofAdd 1}` and
`A = {1, ofAdd 1}` satisfy `IsNonTrivSubset A` and `ν_H(S, A) = 1`, whereas
`ν_H(f⁻¹(S), f⁻¹(A)) = 2`. -/
theorem nuH_comapSet_ne_counterexample :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (f : G →* H) (S A : Set H),
      Function.Surjective f ∧ IsNonTrivSubset A ∧ nuH (f ⁻¹' S) (f ⁻¹' A) ≠ nuH S A := by
  let b : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hb1 : b ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
  let S : Set (Multiplicative (ZMod 2)) := {b}
  let A : Set (Multiplicative (ZMod 2)) := {1, b}
  have hAnt : IsNonTrivSubset A :=
    isNonTrivSubset_iff_diff_nonempty.mpr ⟨b, Or.inr (Set.mem_singleton b), hb1⟩
  refine ⟨_, _, inferInstance, inferInstance, zmod2ProjHom, S, A,
    zmod2ProjHom_surjective, hAnt, ?_⟩
  have hnuH_SA : nuH S A = 1 := nuH_eq_one_iff.mpr ⟨hAnt, fun _ hx ↦ hx⟩
  have hnot_le1 : ¬ nuH (zmod2ProjHom ⁻¹' S) (zmod2ProjHom ⁻¹' A) ≤ (1 : ℕ) := by
    rw [nuH_le_natCast_iff]
    intro hsub
    let k : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    have hk_le1 := hsub (Or.inl rfl : k ∈ zmod2ProjHom ⁻¹' A)
    rw [← insert_one_pow (zmod2ProjHom ⁻¹' S) 1, pow_one, Set.mem_insert_iff] at hk_le1
    rcases hk_le1 with hk1 | hkS
    · exact one_ne_zero (Prod.mk.inj (Multiplicative.ofAdd.injective hk1)).2
    · exact hb1.symm hkS
  rw [hnuH_SA]
  exact fun heq ↦ hnot_le1 (by simpa using heq.le)

/-- For surjective `f`, `f_* ∘ f^* = id` on `Set H`, and `f^* : (Set H, (d_S)_H) →
(Set G, (d_{f⁻¹(S)})_H)` is an isometric injection. -/
theorem comapSet_isAsymIsometric_asymHausdorff {f : G →* H} (hf : Function.Surjective f)
    (S : Set H) :
    (∀ A : Set H, mapSet f (comapSet f A) = A) ∧
      Metric.IsAsymIsometric (Metric.asymHausdorff (wordDist S))
        (Metric.asymHausdorff (wordDist (f ⁻¹' S))) (comapSet f) ∧
      Function.Injective (comapSet f) :=
  ⟨fun A ↦ Set.image_preimage_eq A hf,
    fun A B ↦ asymHausdorff_wordDist_comapSet_eq hf S A B,
    Set.preimage_injective.mpr hf⟩

/-- For surjective `f`, `S ∈ S''(H)*` pulls back into `S''(G)* \ S(K)`. -/
theorem comapSet_mem_withOne_nonTriv_not_ker {f : G →* H} (hf : Function.Surjective f)
    {S : Set H} (h1 : (1 : H) ∈ S) (hnt : IsNonTrivSubset S) :
    (1 : G) ∈ f ⁻¹' S ∧ IsNonTrivSubset (f ⁻¹' S) ∧ ¬ f ⁻¹' S ⊆ (f.ker : Set G) := by
  rcases isNonTrivSubset_iff_diff_nonempty.mp hnt with ⟨y, hyS, hy1⟩
  rcases hf y with ⟨x, rfl⟩
  refine ⟨by simpa using h1, ?_, fun hsub ↦ hy1 (hsub hyS)⟩
  refine isNonTrivSubset_iff_diff_nonempty.mpr ⟨x, hyS, ?_⟩
  rintro rfl
  exact hy1 (map_one f)

/-- For surjective `f`, `f^* : (S''(H)*, ν_H) → (S''(G)*, ν_H)` is an isometric injection. -/
theorem comapSet_isAsymIsometric_nuH {f : G →* H} (hf : Function.Surjective f) :
    Metric.IsAsymIsometric
      (fun S T : {S : Set H // 1 ∈ S ∧ IsNonTrivSubset S} ↦ nuH S.1 T.1)
      (fun S T : {S : Set G // 1 ∈ S ∧ IsNonTrivSubset S} ↦ nuH S.1 T.1)
      (fun S ↦ ⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.1⟩) ∧
    Function.Injective
      (fun S : {S : Set H // 1 ∈ S ∧ IsNonTrivSubset S} ↦
        (⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).1,
          (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.1⟩ :
          {S : Set G // 1 ∈ S ∧ IsNonTrivSubset S})) := by
  refine ⟨fun S T ↦ nuH_comapSet_eq_of_one_mem_or_notMem hf T.2.2 (Or.inl S.2.1), ?_⟩
  intro S T hST
  exact Subtype.ext (Set.preimage_injective.mpr hf (congrArg Subtype.val hST))

/-- For surjective `f`, `f^* : (S''(H)*, ρ̂) → (S''(G)*, ρ̂)` is an isometric injection. -/
theorem comapSet_isAsymIsometric_symRho {f : G →* H} (hf : Function.Surjective f) :
    Metric.IsAsymIsometric
      (fun S T : {S : Set H // 1 ∈ S ∧ IsNonTrivSubset S} ↦ symRho S.1 T.1)
      (fun S T : {S : Set G // 1 ∈ S ∧ IsNonTrivSubset S} ↦ symRho S.1 T.1)
      (fun S ↦ ⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.1⟩) ∧
    Function.Injective
      (fun S : {S : Set H // 1 ∈ S ∧ IsNonTrivSubset S} ↦
        (⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).1,
          (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.1⟩ :
          {S : Set G // 1 ∈ S ∧ IsNonTrivSubset S})) := by
  refine ⟨fun S T ↦ ?_, (comapSet_isAsymIsometric_nuH hf).2⟩
  simp only [symRho_def, Metric.symmetrize_apply, rho_def,
    nuH_comapSet_eq_of_one_mem_or_notMem hf T.2.2 (Or.inl S.2.1),
    nuH_comapSet_eq_of_one_mem_or_notMem hf S.2.2 (Or.inl T.2.1)]

end FactMapAndComap

/-! ### Coarse inverse bounds between `mapSet` and `comapSet` -/

/-- Subset type `S''(H)*` of non-trivial subsets containing `1`. -/
abbrev SubsetsWithOneNonTriv (H : Type*) [Group H] : Type _ :=
  {S : Set H // (1 : H) ∈ S ∧ IsNonTrivSubset S}

/-- Carrier `S''_{fg}(H)*`. -/
abbrev FGSubsetsWithOneNonTriv (H : Type*) [Group H] : Type _ :=
  {S : Set H // (1 : H) ∈ S ∧ IsNonTrivSubset S ∧ IsFGSet S}

section EpimorphismSection

variable {G H : Type*} [Group G] [Group H]

/-- Subset type `S''(G)* \ S(K)` for a homomorphism `f : G →* H`. -/
abbrev SubsetsWithOneOutsideKer (f : G →* H) : Type _ :=
  {T : Set G // (1 : G) ∈ T ∧ IsNonTrivSubset T ∧ ¬ T ⊆ (f.ker : Set G)}

/-- Restricted pushforward `f_* : S''(G)* \ S(K) → S''(H)*`. -/
def mapSetOutsideKer (f : G →* H) (T : SubsetsWithOneOutsideKer f) :
    SubsetsWithOneNonTriv H :=
  ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, (isNonTrivSubset_mapSet_iff f).mpr T.2.2.2⟩

/-- Restricted pullback `f^* : S''(H)* → S''(G)* \ S(K)` for surjective `f`. -/
def comapSetOutsideKer {f : G →* H} (hf : Function.Surjective f)
    (S : SubsetsWithOneNonTriv H) : SubsetsWithOneOutsideKer f :=
  ⟨f ⁻¹' S.1, comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2⟩

/-- `f_* : (S''(G)* \ S(K), ν_H) → (S''(H)*, ν_H)` is `1`-Lipschitz. -/
theorem mapSetOutsideKer_isAsymOneLipschitz_nuH (f : G →* H) :
    Metric.IsAsymOneLipschitz
      (fun A B : SubsetsWithOneOutsideKer f ↦ nuH A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ nuH A.1 B.1)
      (mapSetOutsideKer f) :=
  fun A B ↦ nuH_mapSet_le f A.1 B.1

/-- For surjective `f`, `f^*` is an isometric section of `f_*` on `(S''(H)*, ν_H)`. -/
theorem comapSetOutsideKer_isSection_and_isometric {f : G →* H} (hf : Function.Surjective f) :
    (∀ S : SubsetsWithOneNonTriv H, mapSetOutsideKer f (comapSetOutsideKer hf S) = S) ∧
      Metric.IsAsymIsometric
        (fun A B : SubsetsWithOneNonTriv H ↦ nuH A.1 B.1)
        (fun A B : SubsetsWithOneOutsideKer f ↦ nuH A.1 B.1)
        (comapSetOutsideKer hf) := by
  refine ⟨fun S ↦ Subtype.ext (Set.image_preimage_eq S.1 hf), fun S T ↦ ?_⟩
  exact nuH_comapSet_eq_of_one_mem_or_notMem hf T.2.2 (Or.inl S.2.1)

/-- For any `T ⊆ G`, `T ⊆ f⁻¹(f(T))` and `f⁻¹(f(T)) = T * f.ker`. -/
theorem preimage_image_eq_mul_ker (f : G →* H) (T : Set G) :
    T ⊆ f ⁻¹' (f '' T) ∧ f ⁻¹' (f '' T) = T * (f.ker : Set G) := by
  refine ⟨Set.subset_preimage_image f T, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_mul, SetLike.mem_coe, MonoidHom.mem_ker]
  exact ⟨fun ⟨t, ht, hftx⟩ ↦
      ⟨t, ht, t⁻¹ * x, by rw [map_mul, map_inv, hftx, inv_mul_cancel], mul_inv_cancel_left t x⟩,
    fun ⟨t, ht, k, hk, htk⟩ ↦ ⟨t, ht, by rw [← htk, map_mul, hk, mul_one]⟩⟩

/-- `ν_H(T, f⁻¹(f(T))) ≤ ν_H(T, f.ker) + 1` for all `T ⊆ G`. -/
theorem nuH_comapSet_mapSet_le (f : G →* H) (T : Set G) :
    nuH T (f ⁻¹' (f '' T)) ≤ nuH T (f.ker : Set G) + 1 := by
  rcases nuH_values_nat T (f.ker : Set G) with htop | ⟨m, hm⟩
  · simp [htop]
  · rw [hm, (preimage_image_eq_mul_ker f T).2]
    have hT1 : T ⊆ setPowLe T 1 := by
      intro x hx
      exact pow_subset_setPowLe (k := 1) le_rfl (by rwa [pow_one])
    have hle : nuH T (T * (f.ker : Set G)) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by
      rw [nuH_le_natCast_iff, add_comm, ← setPowLe_mul]
      exact Set.mul_subset_mul hT1 (nuH_le_natCast_iff.mp hm.le)
    simpa [Nat.cast_add] using hle

/-- `ν_H(f⁻¹(f(T)), T) = 1` for non-trivial `T ⊆ G`. -/
theorem nuH_comapSet_mapSet_self (f : G →* H) {T : Set G} (hT : IsNonTrivSubset T) :
    nuH (f ⁻¹' (f '' T)) T = 1 :=
  nuH_eq_one_iff.mpr ⟨hT, (Set.subset_preimage_image f T).trans (Set.subset_insert 1 _)⟩

/-- `ν̂_H(T, f⁻¹(f(T))) ≤ ν_H(T, f.ker) + 1` for non-trivial `T ⊆ G`. -/
theorem symNuH_comapSet_mapSet_le (f : G →* H) {T : Set G} (hT : IsNonTrivSubset T) :
    symNuH T (f ⁻¹' (f '' T)) ≤ nuH T (f.ker : Set G) + 1 := by
  rw [symNuH_def, Metric.symmetrize_apply, nuH_comapSet_mapSet_self f hT]
  exact max_le (nuH_comapSet_mapSet_le f T) le_add_self

end EpimorphismSection

/-! ### Bounded-kernel and finite-kernel quasi-isometries -/

section BoundedAndFiniteKernel

variable {G H : Type*} [Group G] [Group H]

/-- Condition `Q_m`: the kernel `f.ker` is contained in `T^{\le m}`. -/
def HasKerBound (f : G →* H) (m : ℕ) (T : Set G) : Prop :=
  (f.ker : Set G) ⊆ setPowLe T m

theorem hasKerBound_def (f : G →* H) (m : ℕ) (T : Set G) :
    HasKerBound f m T ↔ (f.ker : Set G) ⊆ setPowLe T m := Iff.rfl

@[simp, grind =]
theorem hasKerBound_iff {f : G →* H} {m : ℕ} {T : Set G} :
    HasKerBound f m T ↔ (f.ker : Set G) ⊆ setPowLe T m := Iff.rfl

/-- Condition `R`: `T ∩ f.ker` generates `f.ker` as a submonoid (`T ∩ K ∈ S_g(K)`). -/
def GeneratesKer (f : G →* H) (T : Set G) : Prop :=
  IsGenSet ((Subtype.val : f.ker → G) ⁻¹' T)

theorem generatesKer_def (f : G →* H) (T : Set G) :
    GeneratesKer f T ↔ IsGenSet ((Subtype.val : f.ker → G) ⁻¹' T) := Iff.rfl

@[simp, grind =]
theorem generatesKer_iff {f : G →* H} {T : Set G} :
    GeneratesKer f T ↔ IsGenSet ((Subtype.val : f.ker → G) ⁻¹' T) := Iff.rfl

/-- Equivalent characterization of `GeneratesKer f T` inside `G`:
`setPowInf (T ∩ f.ker) = f.ker`. -/
theorem generatesKer_iff_ker_eq_setPowInf_inter (f : G →* H) (T : Set G) :
    GeneratesKer f T ↔ setPowInf (T ∩ (f.ker : Set G)) = (f.ker : Set G) := by
  have himg : f.ker.subtype '' ((Subtype.val : f.ker → G) ⁻¹' T) = T ∩ (f.ker : Set G) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subgroup.coe_subtype, Set.mem_inter_iff,
      SetLike.mem_coe]
    exact ⟨fun ⟨k, hkT, hkx⟩ ↦ hkx ▸ ⟨hkT, k.2⟩, fun ⟨hxT, hxk⟩ ↦ ⟨⟨x, hxk⟩, hxT, rfl⟩⟩
  rw [generatesKer_iff, isGenSet_iff, ← himg, ← image_setPowInf]
  constructor
  · intro h; rw [h, Set.image_univ]; ext x; simp
  · intro h; ext k; simp only [Set.mem_univ, iff_true]
    have hk : (k : G) ∈ f.ker.subtype '' setPowInf ((Subtype.val : f.ker → G) ⁻¹' T) := by
      rw [h]; exact k.2
    rcases hk with ⟨k', hk', hkk'⟩
    exact Subtype.ext hkk' ▸ hk'

/-- If `f : G →* H` is bijective, `f_* : S''(G)* → S''(H)*` is an isometric bijection with inverse
`f^*` for both `symNuH` and `symRho`. -/
theorem isAsymIsometry_mapSet_of_bijective {f : G →* H} (hf : Function.Bijective f) :
    Metric.IsAsymIsometry
      (fun A B : SubsetsWithOneNonTriv G ↦ symNuH A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
      (fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, by
        rw [isNonTrivSubset_mapSet_iff]; intro hsub
        rcases isNonTrivSubset_iff_diff_nonempty.mp T.2.2 with ⟨x, hxT, hx1⟩
        exact hx1 (hf.1 ((hsub hxT).trans (map_one f).symm))⟩) ∧
    Metric.IsAsymIsometry
      (fun A B : SubsetsWithOneNonTriv G ↦ symRho A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symRho A.1 B.1)
      (fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, by
        rw [isNonTrivSubset_mapSet_iff]; intro hsub
        rcases isNonTrivSubset_iff_diff_nonempty.mp T.2.2 with ⟨x, hxT, hx1⟩
        exact hx1 (hf.1 ((hsub hxT).trans (map_one f).symm))⟩) ∧
    (∀ S : SubsetsWithOneNonTriv H, f '' (f ⁻¹' S.1) = S.1) ∧
    (∀ T : SubsetsWithOneNonTriv G, f ⁻¹' (f '' T.1) = T.1) := by
  let F : SubsetsWithOneNonTriv G → SubsetsWithOneNonTriv H :=
    fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, by
      rw [isNonTrivSubset_mapSet_iff]; intro hsub
      rcases isNonTrivSubset_iff_diff_nonempty.mp T.2.2 with ⟨x, hxT, hx1⟩
      exact hx1 (hf.1 ((hsub hxT).trans (map_one f).symm))⟩
  have hbij : Function.Bijective F := by
    refine ⟨fun A B hAB ↦ Subtype.ext (Set.image_injective.mpr hf.1 (congrArg Subtype.val hAB)),
      fun S ↦ ?_⟩
    refine ⟨⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf.2 S.2.1 S.2.2).1,
      (comapSet_mem_withOne_nonTriv_not_ker hf.2 S.2.1 S.2.2).2.1⟩, ?_⟩
    exact Subtype.ext (Set.image_preimage_eq S.1 hf.2)
  have hnu_eq : ∀ A B : SubsetsWithOneNonTriv G, nuH (F A).1 (F B).1 = nuH A.1 B.1 := by
    intro A B
    have h := nuH_comapSet_eq_of_one_mem_or_notMem hf.2 (F B).2.2 (Or.inl (F A).2.1)
    rwa [Set.preimage_image_eq A.1 hf.1, Set.preimage_image_eq B.1 hf.1, eq_comm] at h
  have hisom_nu : Metric.IsAsymIsometric
      (fun A B : SubsetsWithOneNonTriv G ↦ symNuH A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F := fun A B ↦ by
    simp only [symNuH_def, Metric.symmetrize_apply, hnu_eq]
  have hisom_rho : Metric.IsAsymIsometric
      (fun A B : SubsetsWithOneNonTriv G ↦ symRho A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symRho A.1 B.1) F := fun A B ↦ by
    simp only [symRho_def, Metric.symmetrize_apply, rho_def, hnu_eq]
  exact ⟨⟨hisom_nu, hbij⟩, ⟨hisom_rho, hbij⟩,
    fun S ↦ Set.image_preimage_eq S.1 hf.2, fun T ↦ Set.preimage_image_eq T.1 hf.1⟩

/-- Carrier `S''_{Q_m}(G)* \ S(K)`. -/
abbrev KerBoundSubsets (f : G →* H) (m : ℕ) : Type _ :=
  {T : Set G // (1 : G) ∈ T ∧ IsNonTrivSubset T ∧ HasKerBound f m T ∧ ¬ T ⊆ (f.ker : Set G)}

/-- Counterexample showing `S''_{Q_0}(G)` is empty when `f.ker ≠ ⊥`: on
`fst : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2)`, `S''(H)*` is nonempty while
no subset `T ⊆ G` satisfies `HasKerBound f 0 T`. -/
theorem not_hasKerBound_zero_counterexample :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (f : G →* H),
      Nonempty (SubsetsWithOneNonTriv H) ∧
        Function.Surjective f ∧ ∀ T : Set G, ¬ HasKerBound f 0 T := by
  let b : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hb1 : b ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
  let S : SubsetsWithOneNonTriv (Multiplicative (ZMod 2)) :=
    ⟨{1, b}, Or.inl rfl, isNonTrivSubset_iff_diff_nonempty.mpr ⟨b, Or.inr rfl, hb1⟩⟩
  refine ⟨_, _, inferInstance, inferInstance, zmod2ProjHom, ⟨S⟩,
    zmod2ProjHom_surjective, fun T hT ↦ ?_⟩
  rw [hasKerBound_iff, setPowLe_zero] at hT
  let k : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hk1 : k = 1 := Set.mem_singleton_iff.mp (hT (rfl : k ∈ (zmod2ProjHom.ker : Set _)))
  exact one_ne_zero (Prod.mk.inj (Multiplicative.ofAdd.injective hk1)).2

lemma comapSet_hasKerBound {f : G →* H} {m : ℕ} (hm : 1 ≤ m ∨ f.ker = ⊥)
    {S : Set H} (h1 : (1 : H) ∈ S) : HasKerBound f m (f ⁻¹' S) := by
  rcases hm with hm1 | hbot
  · intro x hx
    have hxS : x ∈ f ⁻¹' S := by
      change f x ∈ S
      have hfx : f x = 1 := hx
      rwa [hfx]
    exact pow_subset_setPowLe hm1 (by simpa using hxS)
  · rw [hasKerBound_iff, hbot]
    intro x hx
    have hx1 : x = 1 := hx
    subst hx1; exact one_mem_setPowLe (f ⁻¹' S) m

/-- For surjective `f` and `1 ≤ m` (or `f.ker = ⊥`), `f_* : S''_{Q_m}(G)* \ S(K) → S''(H)*` is a
1-Lipschitz surjection with isometric section `f^*`, `symNuH T (f^*(f_*(T))) ≤ m + 1`, and `f_*`
is a multiplicative quasi-isometry. -/
theorem isMulQuasiIsometry_mapSet_kerBound {f : G →* H} (hf : Function.Surjective f)
    {m : ℕ} (hm : 1 ≤ m ∨ f.ker = ⊥) :
    let F : KerBoundSubsets f m → SubsetsWithOneNonTriv H :=
      fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, (isNonTrivSubset_mapSet_iff f).mpr T.2.2.2.2⟩
    let E : SubsetsWithOneNonTriv H → KerBoundSubsets f m :=
      fun S ↦ ⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.1,
        comapSet_hasKerBound hm S.2.1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.2⟩
    (∀ S, F (E S) = S) ∧
      (∀ T : KerBoundSubsets f m, symNuH T.1 (E (F T)).1 ≤ (m + 1 : ℕ)) ∧
      Metric.IsAsymOneLipschitz
        (fun A B : KerBoundSubsets f m ↦ symNuH A.1 B.1)
        (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F ∧
      Metric.IsAsymIsometric
        (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
        (fun A B : KerBoundSubsets f m ↦ symNuH A.1 B.1) E ∧
      Metric.IsMulQuasiIsometry
        (fun A B : KerBoundSubsets f m ↦ symNuH A.1 B.1)
        (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F := by
  intro F E
  have hsec : ∀ S, F (E S) = S := fun S ↦ Subtype.ext (Set.image_preimage_eq S.1 hf)
  have hbound : ∀ T : KerBoundSubsets f m, symNuH T.1 (E (F T)).1 ≤ (m + 1 : ℕ) := by
    intro T
    have hker : nuH T.1 (f.ker : Set G) ≤ (m : ℕ) := nuH_le_natCast_iff.mpr T.2.2.2.1
    calc
      symNuH T.1 (f ⁻¹' (f '' T.1)) ≤ nuH T.1 (f.ker : Set G) + 1 :=
        symNuH_comapSet_mapSet_le f T.2.2.1
      _ ≤ (m : ℝ≥0∞) + 1 := by gcongr
      _ = ((m + 1 : ℕ) : ℝ≥0∞) := by simp
  have hlip : Metric.IsAsymOneLipschitz
      (fun A B : KerBoundSubsets f m ↦ symNuH A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F :=
    fun A B ↦ symNuH_mapSet_le f A.1 B.1
  have hisom : Metric.IsAsymIsometric
      (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
      (fun A B : KerBoundSubsets f m ↦ symNuH A.1 B.1) E := fun S T ↦ by
    simp only [symNuH_def, Metric.symmetrize_apply, E]
    rw [nuH_comapSet_eq_of_one_mem_or_notMem hf T.2.2 (Or.inl S.2.1),
      nuH_comapSet_eq_of_one_mem_or_notMem hf S.2.2 (Or.inl T.2.1)]
  refine ⟨hsec, hbound, hlip, hisom, ?_⟩
  refine ⟨⟨1, 1, le_rfl, le_rfl, fun A B ↦ by simpa using hlip A B⟩,
    E, (m + 1 : ℝ≥0), by exact_mod_cast Nat.le_add_left 1 m,
    ⟨1, 1, le_rfl, le_rfl, fun A B ↦ by simpa using (hisom A B).le⟩,
    fun T ↦ ?_, fun S ↦ ?_⟩
  · simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq]
    have hsym : symNuH (E (F T)).1 T.1 = symNuH T.1 (E (F T)).1 :=
      Metric.symmetrize_comm nuH _ _
    rw [hsym, max_self]
    exact (hbound T).trans (by simp)
  · simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq, hsec S, max_self, symNuH_def]
    rw [nuH_self_of_isNonTrivSubset S.2.2]
    exact_mod_cast Nat.le_add_left 1 m

/-- Additive `symRho` version: `f_*` is an additive quasi-isometry on
`KerBoundSubsets f m → SubsetsWithOneNonTriv H` with coarse inverse `f^*`. -/
theorem isAsymQuasiIsometry_mapSet_kerBound {f : G →* H} (hf : Function.Surjective f)
    {m : ℕ} (hm : 1 ≤ m ∨ f.ker = ⊥) :
    Metric.IsAsymQuasiIsometry
      (fun A B : KerBoundSubsets f m ↦ symRho A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symRho A.1 B.1)
      (fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩,
        (isNonTrivSubset_mapSet_iff f).mpr T.2.2.2.2⟩) := by
  have hmul := (isMulQuasiIsometry_mapSet_kerBound hf hm).2.2.2.2
  have hd : ∀ A B : KerBoundSubsets f m, 1 ≤ symNuH A.1 B.1 :=
    fun A B ↦ (one_le_nuH B.2.2.1).trans (le_max_left _ _)
  have hρ : ∀ A B : SubsetsWithOneNonTriv H, 1 ≤ symNuH A.1 B.1 :=
    fun A B ↦ (one_le_nuH B.2.2).trans (le_max_left _ _)
  have hlog := (Metric.isMulQuasiIsometry_iff_asymLog hd hρ).mp hmul
  simpa only [← symRho_eq_asymLog_symNuH] using hlog

/-- In any finite group `K`, `setPowLe U (Nat.card K) = Set.univ` for every generating subset `U`
(`IsGenSet U`). -/
theorem setPowLe_card_eq_univ_of_isGenSet {K : Type*} [Group K] [Finite K]
    {U : Set K} (hU : IsGenSet U) : setPowLe U (Nat.card K) = Set.univ := by
  classical
  have hstab : ∀ k : ℕ, setPowLe U k = setPowLe U (k + 1) →
      ∀ n ≥ k, setPowLe U n = setPowLe U k := by
    intro k hk n hnk
    induction n, hnk using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      rw [← setPowLe_mul U m 1, ih, setPowLe_mul U k 1, ← hk]
  have hex : ∃ k ≤ Nat.card K, setPowLe U k = setPowLe U (k + 1) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ Nat.card K, k + 1 ≤ (setPowLe U k).ncard := by
      intro k hk
      induction k with
      | zero => simp [setPowLe_zero]
      | succ j ih =>
        have hj : j ≤ Nat.card K := Nat.le_of_succ_le hk
        have hlt : (setPowLe U j).ncard < (setPowLe U (j + 1)).ncard := by
          have hle := Set.ncard_le_ncard (setPowLe_mono_right U (Nat.le_succ j))
          refine lt_of_le_of_ne hle fun heq ↦ hno j hj ?_
          exact Set.eq_of_subset_of_ncard_le (setPowLe_mono_right U (Nat.le_succ j)) heq.ge
        omega
    have hcard := hstrict (Nat.card K) le_rfl
    have huniv : (setPowLe U (Nat.card K)).ncard ≤ Nat.card K := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (setPowLe U (Nat.card K)))
    omega
  rcases hex with ⟨k, hkN, hkstab⟩
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ setPowInf U := by rw [isGenSet_iff.mp hU]; exact Set.mem_univ x
  rcases mem_setPowInf.mp hx with ⟨n, hxn⟩
  have hxn' : x ∈ setPowLe U n := pow_subset_setPowLe le_rfl hxn
  by_cases hnk : n ≤ Nat.card K
  · exact setPowLe_mono_right U hnk hxn'
  · have hkn : k ≤ n := by omega
    rw [hstab k hkstab n hkn] at hxn'
    exact setPowLe_mono_right U hkN hxn'

/-- When `Finite f.ker`, every `T` satisfying `GeneratesKer f T` satisfies
`HasKerBound f (max 1 (Nat.card f.ker)) T`. -/
theorem hasKerBound_of_generatesKer {f : G →* H} [Finite f.ker] {T : Set G}
    (hT : GeneratesKer f T) : HasKerBound f (max 1 (Nat.card f.ker)) T := by
  have hU := setPowLe_card_eq_univ_of_isGenSet hT
  intro x hx
  have hmem : (⟨x, hx⟩ : f.ker) ∈ setPowLe ((Subtype.val : f.ker → G) ⁻¹' T) (Nat.card f.ker) := by
    rw [hU]; exact Set.mem_univ _
  have himg : x ∈ f.ker.subtype ''
      setPowLe ((Subtype.val : f.ker → G) ⁻¹' T) (Nat.card f.ker) := ⟨⟨x, hx⟩, hmem, rfl⟩
  rw [image_setPowLe] at himg
  have hsub : f.ker.subtype '' ((Subtype.val : f.ker → G) ⁻¹' T) ⊆ T := by
    rintro _ ⟨k, hk, rfl⟩; exact hk
  exact setPowLe_mono_right T (le_max_right 1 _) (setPowLe_mono_left hsub _ himg)

/-- Carrier `S''_R(G)* \ S(K)`. -/
abbrev GeneratesKerSubsets (f : G →* H) : Type _ :=
  {T : Set G // (1 : G) ∈ T ∧ IsNonTrivSubset T ∧ GeneratesKer f T ∧ ¬ T ⊆ (f.ker : Set G)}

lemma comapSet_generatesKer (f : G →* H) {S : Set H} (h1 : (1 : H) ∈ S) :
    GeneratesKer f (f ⁻¹' S) := by
  rw [generatesKer_iff, isGenSet_iff]
  have huniv : ((Subtype.val : f.ker → G) ⁻¹' (f ⁻¹' S)) = Set.univ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    have hfk : f k.1 = 1 := k.2
    rwa [hfk]
  rw [huniv]
  ext k
  exact ⟨fun _ ↦ Set.mem_univ k, fun _ ↦ mem_setPowInf.mpr ⟨1, by simp⟩⟩

/-- When `f` is surjective and `Finite f.ker`, `f_* : S''_R(G)* \ S(K) → S''(H)*` is a
1-Lipschitz surjection with isometric section `f^*` and is a multiplicative quasi-isometry. -/
theorem isMulQuasiIsometry_mapSet_generatesKer {f : G →* H} (hf : Function.Surjective f)
    [Finite f.ker] :
    let F : GeneratesKerSubsets f → SubsetsWithOneNonTriv H :=
      fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, (isNonTrivSubset_mapSet_iff f).mpr T.2.2.2.2⟩
    let E : SubsetsWithOneNonTriv H → GeneratesKerSubsets f :=
      fun S ↦ ⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.1,
        comapSet_generatesKer f S.2.1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2).2.2⟩
    (∀ S, F (E S) = S) ∧
      Metric.IsAsymOneLipschitz
        (fun A B : GeneratesKerSubsets f ↦ symNuH A.1 B.1)
        (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F ∧
      Metric.IsAsymIsometric
        (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
        (fun A B : GeneratesKerSubsets f ↦ symNuH A.1 B.1) E ∧
      Metric.IsMulQuasiIsometry
        (fun A B : GeneratesKerSubsets f ↦ symNuH A.1 B.1)
        (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F := by
  intro F E
  let m := max 1 (Nat.card f.ker)
  have hsec : ∀ S, F (E S) = S := fun S ↦ Subtype.ext (Set.image_preimage_eq S.1 hf)
  have hlip : Metric.IsAsymOneLipschitz
      (fun A B : GeneratesKerSubsets f ↦ symNuH A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F :=
    fun A B ↦ symNuH_mapSet_le f A.1 B.1
  have hisom : Metric.IsAsymIsometric
      (fun A B : SubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
      (fun A B : GeneratesKerSubsets f ↦ symNuH A.1 B.1) E := fun S T ↦ by
    simp only [symNuH_def, Metric.symmetrize_apply, E]
    rw [nuH_comapSet_eq_of_one_mem_or_notMem hf T.2.2 (Or.inl S.2.1),
      nuH_comapSet_eq_of_one_mem_or_notMem hf S.2.2 (Or.inl T.2.1)]
  refine ⟨hsec, hlip, hisom, ?_⟩
  refine ⟨⟨1, 1, le_rfl, le_rfl, fun A B ↦ by simpa using hlip A B⟩,
    E, (m + 1 : ℝ≥0), by exact_mod_cast Nat.le_add_left 1 m,
    ⟨1, 1, le_rfl, le_rfl, fun A B ↦ by simpa using (hisom A B).le⟩,
    fun T ↦ ?_, fun S ↦ ?_⟩
  · have hker : nuH T.1 (f.ker : Set G) ≤ (m : ℕ) :=
      nuH_le_natCast_iff.mpr (hasKerBound_of_generatesKer T.2.2.2.1)
    have hbound : symNuH T.1 (E (F T)).1 ≤ (m + 1 : ℕ) := by
      calc
        symNuH T.1 (f ⁻¹' (f '' T.1)) ≤ nuH T.1 (f.ker : Set G) + 1 :=
          symNuH_comapSet_mapSet_le f T.2.2.1
        _ ≤ (m : ℝ≥0∞) + 1 := by gcongr
        _ = ((m + 1 : ℕ) : ℝ≥0∞) := by simp
    simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq]
    rw [show symNuH (E (F T)).1 T.1 = symNuH T.1 (E (F T)).1 from Metric.symmetrize_comm nuH _ _,
      max_self]
    exact hbound.trans (by simp)
  · simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq, hsec S, max_self, symNuH_def]
    rw [nuH_self_of_isNonTrivSubset S.2.2]
    exact_mod_cast Nat.le_add_left 1 m

/-- Additive `symRho` version: `f_*` is an additive quasi-isometry on
`GeneratesKerSubsets f → SubsetsWithOneNonTriv H`. -/
theorem isAsymQuasiIsometry_mapSet_generatesKer {f : G →* H} (hf : Function.Surjective f)
    [Finite f.ker] :
    Metric.IsAsymQuasiIsometry
      (fun A B : GeneratesKerSubsets f ↦ symRho A.1 B.1)
      (fun A B : SubsetsWithOneNonTriv H ↦ symRho A.1 B.1)
      (fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩,
        (isNonTrivSubset_mapSet_iff f).mpr T.2.2.2.2⟩) := by
  have hmul := (isMulQuasiIsometry_mapSet_generatesKer hf).2.2.2
  have hd : ∀ A B : GeneratesKerSubsets f, 1 ≤ symNuH A.1 B.1 :=
    fun A B ↦ (one_le_nuH B.2.2.1).trans (le_max_left _ _)
  have hρ : ∀ A B : SubsetsWithOneNonTriv H, 1 ≤ symNuH A.1 B.1 :=
    fun A B ↦ (one_le_nuH B.2.2).trans (le_max_left _ _)
  simpa only [← symRho_eq_asymLog_symNuH] using
    (Metric.isMulQuasiIsometry_iff_asymLog hd hρ).mp hmul

/-- Carrier `S''_{fg, R}(G)*`. -/
abbrev FGGeneratesKerSubsets (f : G →* H) : Type _ :=
  {T : Set G // (1 : G) ∈ T ∧ IsNonTrivSubset T ∧ IsFGSet T ∧ GeneratesKer f T}

private lemma preimage_finite_of_finite_ker {f : G →* H} [Finite f.ker] {S : Set H}
    (hS : S.Finite) : (f ⁻¹' S).Finite := by
  refine hS.preimage' fun b _ ↦ ?_
  by_cases hne : (f ⁻¹' {b}).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hcoset : f ⁻¹' {b} = (fun k : f.ker ↦ x₀ * k.1) '' Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨⟨x₀⁻¹ * x, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hx₀, hx, inv_mul_cancel]⟩,
          mul_inv_cancel_left x₀ x⟩,
        fun ⟨k, hkx⟩ ↦ by rw [← hkx, map_mul, hx₀, k.2, mul_one]⟩
    rw [hcoset]
    exact Set.finite_univ.image _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- If `f : G →* H` is surjective and `Finite f.ker`, any `S ∈ S''_{fg}(H)` pulls back to an
`fg` generating set `f ⁻¹' S` of `G` with `(f ⁻¹' S)^\infty = G`. -/
theorem comapSet_isFGSet_of_surjective {f : G →* H} (hf : Function.Surjective f) [Finite f.ker]
    {S : Set H} (h1 : (1 : H) ∈ S) (hfg : IsFGSet S) : IsFGSet (f ⁻¹' S) := by
  refine ⟨?_, ?_, preimage_finite_of_finite_ker hfg.2.2⟩
  · rw [isGenSet_iff]
    have hpre := preimage_setPowInf_of_surjective hf S
    rw [isGenSet_iff.mp hfg.1, Set.preimage_univ] at hpre
    have hker_sub : (f.ker : Set G) ⊆ setPowInf (f ⁻¹' S) := by
      intro x hx
      have hxS : x ∈ f ⁻¹' S := by
        change f x ∈ S
        have hfx : f x = 1 := hx
        rwa [hfx]
      exact mem_setPowInf.mpr ⟨1, by simpa using hxS⟩
    rw [Set.union_eq_self_of_subset_right hker_sub] at hpre
    exact hpre.symm
  · rw [isSymmSet_iff, ← preimage_inv, isSymmSet_iff.mp hfg.2.1]

/-- For surjective `f : G →* H` with `Finite f.ker` and `[Nontrivial H]`,
`f_* : S''_{fg, R}(G)* → S''_{fg}(H)*` is a 1-Lipschitz surjection with isometric section `f^*`
and is a multiplicative quasi-isometry. -/
theorem isMulQuasiIsometry_mapSet_fg_generatesKer {f : G →* H} (hf : Function.Surjective f)
    [Finite f.ker] [Nontrivial H] :
    let F : FGGeneratesKerSubsets f → FGSubsetsWithOneNonTriv H :=
      fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, by
        rw [isNonTrivSubset_iff_not_subset_singleton_one]
        intro hsub
        have hgen : IsGenSet (f '' T.1) := image_isGenSet_of_surjective hf T.2.2.2.1.1
        obtain ⟨y, hy1⟩ := exists_ne (1 : H)
        have hy : y ∈ setPowInf (f '' T.1) := by rw [isGenSet_iff.mp hgen]; exact Set.mem_univ y
        rcases mem_setPowInf.mp hy with ⟨n, hyn⟩
        have hpow1 : (f '' T.1) ^ n ⊆ ({1} : Set H) := by
          have hsub1 : (f '' T.1) ^ n ⊆ ({1} : Set H) ^ n := Set.pow_subset_pow_left hsub
          simpa [Set.singleton_one] using hsub1
        exact hy1 (Set.mem_singleton_iff.mp (hpow1 hyn)),
        image_isFGSet_of_surjective hf T.2.2.2.1⟩
    let E : FGSubsetsWithOneNonTriv H → FGGeneratesKerSubsets f :=
      fun S ↦ ⟨f ⁻¹' S.1, (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2.1).1,
        (comapSet_mem_withOne_nonTriv_not_ker hf S.2.1 S.2.2.1).2.1,
        comapSet_isFGSet_of_surjective hf S.2.1 S.2.2.2,
        comapSet_generatesKer f S.2.1⟩
    (∀ S, F (E S) = S) ∧
      Metric.IsAsymOneLipschitz
        (fun A B : FGGeneratesKerSubsets f ↦ symNuH A.1 B.1)
        (fun A B : FGSubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F ∧
      Metric.IsAsymIsometric
        (fun A B : FGSubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
        (fun A B : FGGeneratesKerSubsets f ↦ symNuH A.1 B.1) E ∧
      Metric.IsMulQuasiIsometry
        (fun A B : FGGeneratesKerSubsets f ↦ symNuH A.1 B.1)
        (fun A B : FGSubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F := by
  intro F E
  let m := max 1 (Nat.card f.ker)
  have hsec : ∀ S, F (E S) = S := fun S ↦ Subtype.ext (Set.image_preimage_eq S.1 hf)
  have hlip : Metric.IsAsymOneLipschitz
      (fun A B : FGGeneratesKerSubsets f ↦ symNuH A.1 B.1)
      (fun A B : FGSubsetsWithOneNonTriv H ↦ symNuH A.1 B.1) F :=
    fun A B ↦ symNuH_mapSet_le f A.1 B.1
  have hisom : Metric.IsAsymIsometric
      (fun A B : FGSubsetsWithOneNonTriv H ↦ symNuH A.1 B.1)
      (fun A B : FGGeneratesKerSubsets f ↦ symNuH A.1 B.1) E := fun S T ↦ by
    simp only [symNuH_def, Metric.symmetrize_apply, E]
    rw [nuH_comapSet_eq_of_one_mem_or_notMem hf T.2.2.1 (Or.inl S.2.1),
      nuH_comapSet_eq_of_one_mem_or_notMem hf S.2.2.1 (Or.inl T.2.1)]
  refine ⟨hsec, hlip, hisom, ?_⟩
  refine ⟨⟨1, 1, le_rfl, le_rfl, fun A B ↦ by simpa using hlip A B⟩,
    E, (m + 1 : ℝ≥0), by exact_mod_cast Nat.le_add_left 1 m,
    ⟨1, 1, le_rfl, le_rfl, fun A B ↦ by simpa using (hisom A B).le⟩,
    fun T ↦ ?_, fun S ↦ ?_⟩
  · have hker : nuH T.1 (f.ker : Set G) ≤ (m : ℕ) :=
      nuH_le_natCast_iff.mpr (hasKerBound_of_generatesKer T.2.2.2.2)
    have hbound : symNuH T.1 (E (F T)).1 ≤ (m + 1 : ℕ) := by
      calc
        symNuH T.1 (f ⁻¹' (f '' T.1)) ≤ nuH T.1 (f.ker : Set G) + 1 :=
          symNuH_comapSet_mapSet_le f T.2.2.1
        _ ≤ (m : ℝ≥0∞) + 1 := by gcongr
        _ = ((m + 1 : ℕ) : ℝ≥0∞) := by simp
    simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq]
    rw [show symNuH (E (F T)).1 T.1 = symNuH T.1 (E (F T)).1 from Metric.symmetrize_comm nuH _ _,
      max_self]
    exact hbound.trans (by simp)
  · simp only [Metric.symmetrize_apply, Function.comp_apply, id_eq, hsec S, max_self, symNuH_def]
    rw [nuH_self_of_isNonTrivSubset S.2.2.1]
    exact_mod_cast Nat.le_add_left 1 m

/-- Additive `symRho` version: `f_*` is an additive quasi-isometry on
`FGGeneratesKerSubsets f → FGSubsetsWithOneNonTriv H`. -/
theorem isAsymQuasiIsometry_mapSet_fg_generatesKer {f : G →* H} (hf : Function.Surjective f)
    [Finite f.ker] [Nontrivial H] :
    Metric.IsAsymQuasiIsometry
      (fun A B : FGGeneratesKerSubsets f ↦ symRho A.1 B.1)
      (fun A B : FGSubsetsWithOneNonTriv H ↦ symRho A.1 B.1)
      (fun T ↦ ⟨f '' T.1, ⟨1, T.2.1, map_one f⟩, by
        rw [isNonTrivSubset_iff_not_subset_singleton_one]
        intro hsub
        have hgen : IsGenSet (f '' T.1) := image_isGenSet_of_surjective hf T.2.2.2.1.1
        obtain ⟨y, hy1⟩ := exists_ne (1 : H)
        have hy : y ∈ setPowInf (f '' T.1) := by rw [isGenSet_iff.mp hgen]; exact Set.mem_univ y
        rcases mem_setPowInf.mp hy with ⟨n, hyn⟩
        have hpow1 : (f '' T.1) ^ n ⊆ ({1} : Set H) := by
          have hsub1 : (f '' T.1) ^ n ⊆ ({1} : Set H) ^ n := Set.pow_subset_pow_left hsub
          simpa [Set.singleton_one] using hsub1
        exact hy1 (Set.mem_singleton_iff.mp (hpow1 hyn)),
        image_isFGSet_of_surjective hf T.2.2.2.1⟩) := by
  have hmul := (isMulQuasiIsometry_mapSet_fg_generatesKer hf).2.2.2
  have hd : ∀ A B : FGGeneratesKerSubsets f, 1 ≤ symNuH A.1 B.1 :=
    fun A B ↦ (one_le_nuH B.2.2.1).trans (le_max_left _ _)
  have hρ : ∀ A B : FGSubsetsWithOneNonTriv H, 1 ≤ symNuH A.1 B.1 :=
    fun A B ↦ (one_le_nuH B.2.2.1).trans (le_max_left _ _)
  simpa only [← symRho_eq_asymLog_symNuH] using
    (Metric.isMulQuasiIsometry_iff_asymLog hd hρ).mp hmul

end BoundedAndFiniteKernel

end Group

end Papers.arxiv_2504_04184
