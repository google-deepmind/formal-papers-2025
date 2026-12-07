module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21477.OspChainsAndLemma6
public import Papers.arxiv_2510_21477.Lemma4

/-!
# Construction of $\mathfrak{osp}(1|2)$-Subalgebras in $\mathfrak{gl}(m|n)$ (Lemmas 5 and 7)

Formalization of Lemma 7 (`[H, e] = e → [F, f] = 0`) and Lemma 5 in Section 4.1 of Junseo Ko,
*Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*,
`arXiv:2510.21477v2`, together with counterexamples showing that Lemma 5 requires the explicit
Proposition 2 $\mathfrak{sl}_2$-triple `(jnH, jnE, jnF)` and `jnMatrix K d ≠ 0`.

## Main declarations

- `Papers.arxiv_2510_21477.lemma4_iff_of_isSl2Triple`: `IsSl2Triple` wrapper for Lemma 4.
- `Papers.arxiv_2510_21477.jnOddF_mul_self_of_isOddBlockType`,
  `Papers.arxiv_2510_21477.lemma7_commutator`,
  `Papers.arxiv_2510_21477.lemma7`: Lemma 7 (`[H, e] = e → [F, f] = 0`).
- `Papers.arxiv_2510_21477.lemma5_iff_of_jnE_ne_zero`,
  `Papers.arxiv_2510_21477.lemma5_iff_of_jnMatrix_ne_zero`: sharp forms of Lemma 5 for the
  Proposition 2 triple `(jnH, jnE, jnF)`.
- `Papers.arxiv_2510_21477.lemma5_arbitrary_sl2Triple_counterexample`,
  `Papers.arxiv_2510_21477.lemma5_zero_counterexample`: counterexamples to unguarded readings
  of Lemma 5 (an alternate $\mathfrak{sl}_2$-triple in $\mathfrak{gl}(3|3)$, and $e = 0$).

## Source correspondence

- `main.tex` (Section 4.1, lines 905–1462).

## Formalization Notes

- Lemma 5 writes "let $\{H, E, F\}$ be an associated $\mathfrak{sl}_2$-triple for $E$", while the
  proofs of Lemmas 6 and 7 use the explicit Proposition 2 triple `(jnH, jnE, jnF)` (`eqn;eqn8`).
  In $\mathfrak{gl}(3|3)$ (`lemma5_arbitrary_sl2Triple_counterexample`), another
  $\mathfrak{sl}_2$-triple `(H', E, F')` for the same nonzero $E = e^2$ fails `[H', e] = e` and
  does not generate an $\mathfrak{osp}(1|2)$-subalgebra even though `d.IsOddBlockType` holds.
- At $e = 0$ (`t = 0, s = 0`, `lemma5_zero_counterexample`), `d.IsOddBlockType` holds vacuously,
  whereas $E = 0$ admits no `IsSl2Triple` and $\langle 0, 0, 0, 0, 0 \rangle = \{0\} \not\simeq
  \mathfrak{osp}(1|2)$. With `(jnH, jnE, jnF)` and `jnMatrix K d ≠ 0` (or `jnE K d ≠ 0`), Lemma 5
  holds unconditionally (`lemma5_iff_of_jnMatrix_ne_zero`, `lemma5_iff_of_jnE_ne_zero`).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra LieAlgebra Matrix

section Lemma4Sl2Wrapper

/-- Predicate that a Lie subsuperalgebra `S` of a graded associative algebra `(A, 𝒜)` is
isomorphic (`≃ₗₛ[K]`) to `ospOneTwoSubalgebra K`. -/
@[expose] def IsOspOneTwoSubalgebra {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (𝒜 : ZMod 2 → _root_.Submodule K A) [GradedAlgebra 𝒜]
    (S : @LieSuperalgebra.Subalgebra K A _ _ _ 𝒜 _ (ofGradedAlgebra 𝒜)) : Prop :=
  let _ := ofGradedAlgebra 𝒜
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  let _ := (ospOneTwoSubalgebra K).instDecomposition
  let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
  Nonempty (subGrading 𝒜 S.toSubmodule ≃ₗₛ[K]
    subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
      (ospOneTwoVecGrading K) (ospOneTwoVecGrading K)) (ospOneTwoSubalgebra K).toSubmodule)

/-- **Lemma 4 (`IsSl2Triple` form)**: over a characteristic-zero field `K`, given an
`IsSl2Triple` `(H, E, F)` in the even Lie algebra `↥(𝒜 0)` of a graded associative algebra
`(A, 𝒜)` and an odd element `e ∈ 𝒜 1` with `E = e * e` and `f = [F, e]`, the generated Lie
subsuperalgebra `lieSpan K 𝒜 {H, E, F, e, f}` is isomorphic to `ospOneTwoSubalgebra K` if and
only if `[H, e] = e` and `[F, f] = 0`. -/
theorem lemma4_iff_of_isSl2Triple {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (𝒜 : ZMod 2 → _root_.Submodule K A) [GradedAlgebra 𝒜]
    {H E F e : A} (hH : H ∈ 𝒜 0) (hE : E ∈ 𝒜 0) (hF : F ∈ 𝒜 0) (he : e ∈ 𝒜 1)
    (hE_eq : E = e * e)
    (ht :
      let _ := gradedAlgebraEvenLieRing 𝒜
      IsSl2Triple (⟨H, hH⟩ : ↥(𝒜 0)) ⟨E, hE⟩ ⟨F, hF⟩) :
    let _ := ofGradedAlgebra 𝒜
    let br := (ofGradedAlgebra 𝒜).bracket
    let f := br F e
    IsOspOneTwoSubalgebra 𝒜 (LieSuperalgebra.lieSpan K 𝒜 {H, E, F, e, f}) ↔
      (br H e = e ∧ br F f = 0) := by
  let _ := gradedAlgebraEvenLieRing 𝒜
  have hEF : (ofGradedAlgebra 𝒜).bracket E F = H := congrArg Subtype.val ht.lie_e_f
  have hHE : (ofGradedAlgebra 𝒜).bracket H E = (2 : K) • E := by
    have h := congrArg Subtype.val ht.lie_h_e_nsmul
    change (ofGradedAlgebra 𝒜).bracket H E = (2 : ℕ) • E at h
    rwa [← Nat.cast_smul_eq_nsmul K 2] at h
  have hHF : (ofGradedAlgebra 𝒜).bracket H F = -((2 : K) • F) := by
    have h := congrArg Subtype.val ht.lie_h_f_nsmul
    change (ofGradedAlgebra 𝒜).bracket H F = -((2 : ℕ) • F) at h
    rwa [← Nat.cast_smul_eq_nsmul K 2] at h
  have hE0 : E ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, LinearMap.zero_apply] at hEF
    exact ht.h_ne_zero (Subtype.ext hEF.symm)
  exact lemma4_iff_equiv_ospOneTwo 𝒜 hH hE hF he hE0 hE_eq hHE hHF hEF

end Lemma4Sl2Wrapper

section Lemma7

private lemma cast_fin_val_osp {a b : ℕ} (h : a = b) (x : Fin a) :
    (cast (congrArg Fin h) x).1 = x.1 := by
  subst h; rfl

private lemma sigma_fin_ext_osp {α : Type*} {f : α → ℕ} {x y : Σ a : α, Fin (f a)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩
  dsimp only at h1 h2; subst h1; exact congrArg (Sigma.mk a) (Fin.ext h2)

private lemma mulVec_single_eq_single_iff {α K : Type*} [Fintype α] [DecidableEq α] [Semiring K]
    (M : Matrix α α K) (x y : α) (c : K) :
    (∀ w : α, M w x = if w = y then c else 0) →
      M *ᵥ Pi.single x (1 : K) = c • Pi.single y (1 : K) := fun h ↦ by
  ext w
  rw [Matrix.mulVec_single_one, Matrix.col_apply, h w, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma mulVec_single_eq_zero {α K : Type*} [Fintype α] [DecidableEq α] [Semiring K]
    (M : Matrix α α K) (x : α) (h : ∀ w : α, M w x = 0) :
    M *ᵥ Pi.single x (1 : K) = 0 := by
  ext w; rw [Matrix.mulVec_single_one, Matrix.col_apply, h w, Pi.zero_apply]

private def chainFCoeff (K : Type*) [Ring K] (k t : ℕ) : K :=
  ((t / 2 : ℕ) : K) * ((k + 1 - (t + 1) / 2 : ℕ) : K)

private def chainOddFCoeff (K : Type*) [Ring K] (k t : ℕ) : K :=
  if t % 2 = 0 then -(((t / 2 : ℕ) : K)) else ((k - t / 2 : ℕ) : K)

private lemma chainFCoeff_diff (K : Type*) [CommRing K] {k t : ℕ}
    (_ht2 : 2 ≤ t) (htk : t + 1 < 2 * k + 1) :
    chainFCoeff K k (t + 1) - chainFCoeff K k t = chainOddFCoeff K k t := by
  dsimp only [chainFCoeff, chainOddFCoeff]
  by_cases hmod : t % 2 = 0
  · simp only [hmod, ↓reduceIte]
    set u := t / 2
    have h1 : (t + 1) / 2 = u := by omega
    have h2 : (t + 1 + 1) / 2 = u + 1 := by omega
    have huk : u ≤ k := by omega
    rw [h1, h2, show k + 1 - (u + 1) = k - u by omega,
      Nat.cast_sub huk, Nat.cast_sub (by omega : u ≤ k + 1)]
    push_cast; ring
  · simp only [hmod, ↓reduceIte]
    set u := t / 2
    have h1 : (t + 1) / 2 = u + 1 := by omega
    have h2 : (t + 1 + 1) / 2 = u + 1 := by omega
    have huk : u ≤ k := by omega
    rw [h1, h2, show k + 1 - (u + 1) = k - u by omega, Nat.cast_sub huk]
    push_cast; ring

private lemma chainOddFCoeff_mul_pred (K : Type*) [CommRing K] {k t : ℕ}
    (ht2 : 2 ≤ t) (htk : t < 2 * k + 1) :
    chainOddFCoeff K k t * chainOddFCoeff K k (t - 1) = -chainFCoeff K k t := by
  dsimp only [chainOddFCoeff, chainFCoeff]
  by_cases hmod : t % 2 = 0
  · have hmod1 : (t - 1) % 2 ≠ 0 := by omega
    simp only [hmod, hmod1, ↓reduceIte]
    set u := t / 2
    have h1 : (t - 1) / 2 = u - 1 := by omega
    have h2 : (t + 1) / 2 = u := by omega
    have hu1 : k - (u - 1) = k + 1 - u := by omega
    rw [h1, h2, hu1]; ring
  · have hmod1 : (t - 1) % 2 = 0 := by omega
    simp only [hmod, hmod1, ↓reduceIte]
    set u := t / 2
    have h1 : (t - 1) / 2 = u := by omega
    have h2 : (t + 1) / 2 = u + 1 := by omega
    have hu1 : k + 1 - (u + 1) = k - u := by omega
    rw [h1, h2, hu1]; ring

private lemma abstract_chain_f_sq {α K : Type*} [Fintype α] [CommRing K]
    (k : ℕ) (v : Fin (2 * k + 1) → (α → K)) (eM FM : Matrix α α K)
    (he : ∀ t : Fin (2 * k + 1),
      eM *ᵥ v t = if ht : t.1 + 1 < 2 * k + 1 then v ⟨t.1 + 1, ht⟩ else 0)
    (hF : ∀ t : Fin (2 * k + 1),
      FM *ᵥ v t = if ht : 2 ≤ t.1 then chainFCoeff K k t.1 • v ⟨t.1 - 2, by omega⟩ else 0) :
    let fM : Matrix α α K := FM * eM - eM * FM
    ∀ t : Fin (2 * k + 1), (fM * fM) *ᵥ v t = -(FM *ᵥ v t) := by
  intro fM
  have hf : ∀ t : Fin (2 * k + 1),
      fM *ᵥ v t = if ht : 1 ≤ t.1 then chainOddFCoeff K k t.1 • v ⟨t.1 - 1, by omega⟩ else 0 := by
    intro t
    dsimp only [fM]
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he t, hF t]
    by_cases ht1 : 1 ≤ t.1
    · simp only [ht1, ↓reduceDIte]
      by_cases ht2 : 2 ≤ t.1
      · simp only [ht2, ↓reduceDIte, Matrix.mulVec_smul, he ⟨t.1 - 2, by omega⟩]
        have hlt_sub : t.1 - 2 + 1 < 2 * k + 1 := by have := t.isLt; omega
        have hidx_sub : (⟨t.1 - 2 + 1, hlt_sub⟩ : Fin (2 * k + 1)) = ⟨t.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [hlt_sub, ↓reduceDIte, hidx_sub]
        by_cases htk : t.1 + 1 < 2 * k + 1
        · simp only [htk, ↓reduceDIte, hF ⟨t.1 + 1, htk⟩, show 2 ≤ t.1 + 1 by omega]
          have hidx_add : (⟨t.1 + 1 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨t.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx_add, ← sub_smul, chainFCoeff_diff K ht2 htk]
        · have ht_top : t.1 = 2 * k := by have := t.isLt; omega
          simp only [htk, ↓reduceDIte, Matrix.mulVec_zero, zero_sub]
          have htop_c : -chainFCoeff K k (2 * k) = chainOddFCoeff K k (2 * k) := by
            dsimp only [chainFCoeff, chainOddFCoeff]
            have hm : (2 * k) % 2 = 0 := by omega
            have hd1 : (2 * k) / 2 = k := by omega
            have hd2 : (2 * k + 1) / 2 = k := by omega
            simp only [hm, ↓reduceIte, hd1, hd2, show k + 1 - k = 1 by omega, Nat.cast_one,
              mul_one]
          rw [← neg_smul]
          exact congrArg (· • v ⟨t.1 - 1, _⟩) (by rw [ht_top, htop_c])
      · have ht_eq1 : t.1 = 1 := by omega
        have hk1 : 1 ≤ k := by have := t.isLt; omega
        have htk : t.1 + 1 < 2 * k + 1 := by omega
        simp only [ht2, htk, ↓reduceDIte, Matrix.mulVec_zero, sub_zero, hF ⟨t.1 + 1, htk⟩,
          show 2 ≤ t.1 + 1 by omega]
        have hidx : (⟨t.1 + 1 - 2, by omega⟩ : Fin (2 * k + 1)) = ⟨t.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hc1 : chainFCoeff K k 2 = chainOddFCoeff K k 1 := by
          dsimp only [chainFCoeff, chainOddFCoeff]
          simp [show k + 1 - 1 = k by omega]
        rw [hidx]; simp only [ht_eq1, hc1]
    · have ht0 : t.1 = 0 := by omega
      have hnt2 : ¬ 2 ≤ t.1 := by omega
      simp only [ht1, hnt2, ↓reduceDIte, Matrix.mulVec_zero, sub_zero]
      split_ifs with htk
      · rw [hF ⟨t.1 + 1, htk⟩]
        have hn2 : ¬ 2 ≤ t.1 + 1 := by omega
        simp [hn2]
      · exact Matrix.mulVec_zero FM
  intro t
  rw [← Matrix.mulVec_mulVec, hf t, hF t]
  by_cases ht2 : 2 ≤ t.1
  · have ht1 : 1 ≤ t.1 := by omega
    have ht1' : 1 ≤ (⟨t.1 - 1, by omega⟩ : Fin (2 * k + 1)).1 := by dsimp; omega
    simp only [ht1, ht2, ↓reduceDIte, Matrix.mulVec_smul, hf ⟨t.1 - 1, by omega⟩, ht1', smul_smul]
    have hidx : (⟨t.1 - 1 - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨t.1 - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, chainOddFCoeff_mul_pred K ht2 t.isLt, neg_smul]
  · simp only [ht2, ↓reduceDIte, neg_zero]
    by_cases ht1 : 1 ≤ t.1
    · have ht_eq1 : t.1 = 1 := by omega
      simp only [ht1, ↓reduceDIte, Matrix.mulVec_smul, hf ⟨t.1 - 1, by omega⟩]
      have hn1 : ¬ 1 ≤ (⟨t.1 - 1, by omega⟩ : Fin (2 * k + 1)).1 := by dsimp; omega
      simp [hn1]
    · simp [ht1]

private lemma jnF_mulVec_colChainIdx (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (p : Fin d.r₁) (hnr : ¬ d.IsRowBlock (d.colBlock p))
    (t : Fin (2 * d.k (d.colBlock p) + 1)) :
    jnF K d *ᵥ Pi.single (colChainIdx d p t) (1 : K) =
      if ht : 2 ≤ t.1 then
        chainFCoeff K (d.k (d.colBlock p)) t.1 •
          Pi.single (colChainIdx d p ⟨t.1 - 2, by omega⟩) (1 : K)
      else 0 := by
  let i := d.colBlock p
  have hnr' : ¬ ∃ q : Fin d.r₂, d.rowBlock q = i := by
    simpa [JenkinsNakanoData.isRowBlock_iff, Set.mem_range] using hnr
  have hc' : ∃ p' : Fin d.r₁, d.colBlock p' = i := ⟨p, rfl⟩
  by_cases ht0 : t.1 = 0
  · have hn2 : ¬ 2 ≤ t.1 := by omega
    simp only [hn2, ↓reduceDIte]
    simp only [colChainIdx_def, ht0, ↓reduceDIte]
    refine mulVec_single_eq_zero _ _ fun w ↦ ?_
    rcases w with w | w
    · simp [jnF_def, jnF1_apply, show ¬ d.r + p.1 < d.r by omega]
    · simp [jnF_def]
  · set u := (t.1 - 1) / 2
    let pos : Fin (d.k i) := ⟨d.k i - 1 - u, by have := t.isLt; dsimp only [i, u]; omega⟩
    let idx := d.sigmaEquiv ⟨i, pos⟩
    have hb_lt : idx.1 < d.r := idx.isLt
    have hbs : d.sigmaEquiv.symm ⟨idx.1, hb_lt⟩ = ⟨i, pos⟩ := d.sigmaEquiv.symm_apply_apply _
    by_cases hodd : t.1 % 2 = 1
    · have h_cur : colChainIdx d p t = .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩ := by
        simp [colChainIdx_def, ht0, hodd, idx, pos, u, i]
      rw [h_cur]
      by_cases ht2 : 2 ≤ t.1
      · have hu1 : 1 ≤ u := by omega
        have hpos_lt : pos.1 + 1 < d.k i := by dsimp only [pos, i, u]; omega
        let idx' := d.sigmaEquiv ⟨i, ⟨pos.1 + 1, hpos_lt⟩⟩
        have h_prv : colChainIdx d p ⟨t.1 - 2, by omega⟩ =
            .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := by
          have hne0 : t.1 - 2 ≠ 0 := by omega
          have hodd' : (t.1 - 2) % 2 = 1 := by omega
          have hdiv : (t.1 - 2 - 1) / 2 = u - 1 := by omega
          have hsub : d.k i - 1 - (u - 1) = pos.1 + 1 := by dsimp only [pos, i, u]; omega
          simp only [colChainIdx_def, hne0, ↓reduceDIte, hodd', ↓reduceIte, hdiv]
          congr 1; apply Fin.ext
          have hpair : (⟨i, ⟨d.k i - 1 - (u - 1), by dsimp only [i, u]; omega⟩⟩ :
              Σ a, Fin (d.k a)) = ⟨i, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext hsub))
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simp only [ht2, ↓reduceDIte, h_prv]
        refine mulVec_single_eq_single_iff _ _ _ (chainFCoeff K (d.k i) t.1) fun w ↦ ?_
        rcases w with w | w
        · simp [jnF_def]
        · simp only [jnF_def, Matrix.fromBlocks_apply₂₂, jnF2_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
            · simp only [hblk, ↓reduceDIte]
              rw [jnF2Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hiff : ((d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 = pos.1 + 1) ↔
                  (Sum.inr w : Fin m ⊕ Fin n) =
                    .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := by
                rw [Sum.inr.injEq]
                refine ⟨fun hstep ↦ Fin.ext ?_, fun heq ↦ ?_⟩
                · have hsig : d.sigmaEquiv.symm ⟨w.1, hw⟩ = ⟨i, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
                    sigma_fin_ext_osp hblk hstep
                  simpa [idx'] using congrArg (fun z ↦ (d.sigmaEquiv z).1) hsig
                · have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                    Fin.ext (by simpa using congrArg Fin.val heq)
                  have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) h1
                  dsimp only [idx'] at h2
                  rwa [Equiv.symm_apply_apply] at h2
              simp only [hiff]; rw [hblk]
              simp only [hnr', ↓reduceIte]
              split_ifs with heq
              · dsimp only [chainFCoeff]
                have hd1 : t.1 / 2 = u := by omega
                have hd2 : (t.1 + 1) / 2 = u + 1 := by omega
                have hc1 : pos.1 + 1 = d.k i + 1 - (u + 1) := by dsimp only [pos, i, u]; omega
                have hc2 : d.k i - 1 - pos.1 = u := by
                  have := t.isLt; dsimp only [pos, i, u]; omega
                rw [hd1, hd2, hc1, hc2, mul_comm]
              · rfl
            · simp only [hblk, ↓reduceDIte]
              have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠
                  .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := fun h ↦ by
                have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                  Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj h))
                have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) h1
                dsimp only [idx'] at h2
                rw [Equiv.symm_apply_apply] at h2; exact hblk h2
              simp [hne]
          · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠
                .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := fun h ↦ hw <| by
              have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; rw [hv]; exact idx'.isLt
            simp [hw, hne]
      · have ht1 : t.1 = 1 := by omega
        have hu0 : u = 0 := by omega
        simp only [ht2, ↓reduceDIte]
        refine mulVec_single_eq_zero _ _ fun w ↦ ?_
        rcases w with w | w
        · simp [jnF_def]
        · simp only [jnF_def, Matrix.fromBlocks_apply₂₂, jnF2_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
            · simp only [hblk, ↓reduceDIte]
              rw [jnF2Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hlt_w := (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.isLt
              have hk_eq : d.k (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = d.k i := congrArg d.k hblk
              have hne_step : (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 ≠ pos.1 + 1 := by
                have := d.hk_pos i; dsimp only [pos]; omega
              simp [hne_step]
            · simp [hblk]
          · simp [hw]
    · have heven : t.1 % 2 = 0 := by omega
      have ht2 : 2 ≤ t.1 := by omega
      have h_cur : colChainIdx d p t = .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := by
        simp [colChainIdx_def, ht0, hodd, idx, pos, u, i]
      rw [h_cur]
      simp only [ht2, ↓reduceDIte]
      by_cases ht_eq2 : t.1 = 2
      · have hu0 : u = 0 := by omega
        have h_prv : colChainIdx d p ⟨t.1 - 2, by omega⟩ = .inl ⟨d.r + p.1,
            lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩ := by
          simp [colChainIdx_def, ht_eq2]
        have hc2 : chainFCoeff K (d.k i) t.1 = (d.k i : K) := by
          rw [ht_eq2]; dsimp only [chainFCoeff]
          simp [show d.k i + 1 - 1 = d.k i by omega]
        rw [h_prv, hc2]
        refine mulVec_single_eq_single_iff _ _ _ (d.k i : K) fun w ↦ ?_
        rcases w with w | w
        · simp only [jnF_def, Matrix.fromBlocks_apply₁₁, jnF1_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · have hne : (Sum.inl w : Fin m ⊕ Fin n) ≠
                .inl ⟨d.r + p.1,
                  lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩ := fun h ↦ by
              have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv; omega
            simp only [hw, ↓reduceDIte, hne, ↓reduceIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
            · simp only [hblk, ↓reduceDIte]
              rw [jnF1Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hlt_w := (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.isLt
              have hk_eq : d.k (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = d.k i := congrArg d.k hblk
              have hne_step : (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 ≠ pos.1 + 1 := by
                have := d.hk_pos i; dsimp only [pos]; omega
              simp [hne_step]
            · simp [hblk]
          · simp only [hw, ↓reduceDIte]
            by_cases hw1 : w.1 < d.r + d.r₁
            · simp only [hw1, ↓reduceDIte]
              have hidx_ic : (⟨idx.1, hb_lt⟩ : Fin d.r) = d.iCol p := by
                apply d.sigmaEquiv.symm.injective
                rw [hbs, JenkinsNakanoData.sigmaEquiv_symm_iCol]
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only [pos, i]; omega)))
              rw [hidx_ic]
              have hiff : (d.iCol p = d.iCol ⟨w.1 - d.r, by omega⟩) ↔
                  (Sum.inl w : Fin m ⊕ Fin n) =
                    .inl ⟨d.r + p.1,
                      lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩ := by
                rw [Sum.inl.injEq]
                refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ?_⟩
                · have hp_eq := congrArg Fin.val (d.iCol_injective h)
                  dsimp at hp_eq ⊢; omega
                · congr 1; apply Fin.ext
                  have hv := congrArg Fin.val h; dsimp at hv ⊢; omega
              simp only [hiff]
              split_ifs with heq
              · have hp_eq : (⟨w.1 - d.r, by omega⟩ : Fin d.r₁) = p :=
                  Fin.ext (by have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp at hv ⊢; omega)
                rw [hp_eq]
              · rfl
            · have hne : (Sum.inl w : Fin m ⊕ Fin n) ≠
                  .inl ⟨d.r + p.1,
                    lt_of_lt_of_le (Nat.add_lt_add_left p.isLt d.r) d.r_add_r₁_le_m⟩ :=
                fun h ↦ hw1 <| by
                  have hv := congrArg Fin.val (Sum.inl.inj h); have := p.isLt; dsimp at hv; omega
              simp [hw1, hne]
        · simp [jnF_def]
      · have ht4 : 4 ≤ t.1 := by omega
        have hu1 : 1 ≤ u := by omega
        have hpos_lt : pos.1 + 1 < d.k i := by dsimp only [pos, i, u]; omega
        let idx' := d.sigmaEquiv ⟨i, ⟨pos.1 + 1, hpos_lt⟩⟩
        have h_prv : colChainIdx d p ⟨t.1 - 2, by omega⟩ =
            .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := by
          have hne0 : t.1 - 2 ≠ 0 := by omega
          have hnodd : (t.1 - 2) % 2 ≠ 1 := by omega
          have hdiv : (t.1 - 2 - 1) / 2 = u - 1 := by omega
          have hsub : d.k i - 1 - (u - 1) = pos.1 + 1 := by dsimp only [pos, i, u]; omega
          simp only [colChainIdx_def, hne0, ↓reduceDIte, hnodd, ↓reduceIte, hdiv]
          congr 1; apply Fin.ext
          have hpair : (⟨i, ⟨d.k i - 1 - (u - 1), by dsimp only [i, u]; omega⟩⟩ :
              Σ a, Fin (d.k a)) = ⟨i, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext hsub))
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        rw [h_prv]
        refine mulVec_single_eq_single_iff _ _ _ (chainFCoeff K (d.k i) t.1) fun w ↦ ?_
        rcases w with w | w
        · simp only [jnF_def, Matrix.fromBlocks_apply₁₁, jnF1_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = i
            · simp only [hblk, ↓reduceDIte]
              rw [jnF1Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hiff : ((d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 = pos.1 + 1) ↔
                  (Sum.inl w : Fin m ⊕ Fin n) =
                    .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := by
                rw [Sum.inl.injEq]
                refine ⟨fun hstep ↦ Fin.ext ?_, fun heq ↦ ?_⟩
                · have hsig : d.sigmaEquiv.symm ⟨w.1, hw⟩ = ⟨i, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
                    sigma_fin_ext_osp hblk hstep
                  simpa [idx'] using congrArg (fun z ↦ (d.sigmaEquiv z).1) hsig
                · have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                    Fin.ext (by simpa using congrArg Fin.val heq)
                  have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) h1
                  dsimp only [idx'] at h2
                  rwa [Equiv.symm_apply_apply] at h2
              simp only [hiff]; rw [hblk]
              simp only [hc', ↓reduceIte]
              split_ifs with heq
              · dsimp only [chainFCoeff]
                have hd1 : t.1 / 2 = u + 1 := by omega
                have hd2 : (t.1 + 1) / 2 = u + 1 := by omega
                have hc1 : pos.1 + 1 = d.k i + 1 - (u + 1) := by dsimp only [pos, i, u]; omega
                have hc2 : d.k i - pos.1 = u + 1 := by
                  have := t.isLt; dsimp only [pos, i, u]; omega
                rw [hd1, hd2, hc1, hc2, mul_comm]
              · rfl
            · simp only [hblk, ↓reduceDIte]
              have hne : (Sum.inl w : Fin m ⊕ Fin n) ≠
                  .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := fun h ↦ by
                have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                  Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h))
                have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) h1
                dsimp only [idx'] at h2
                rw [Equiv.symm_apply_apply] at h2; exact hblk h2
              simp [hne]
          · have hne : (Sum.inl w : Fin m ⊕ Fin n) ≠
                .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := fun h ↦ hw <| by
              have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv; rw [hv]; exact idx'.isLt
            simp only [hw, ↓reduceDIte, hne, ↓reduceIte]
            by_cases hw1 : w.1 < d.r + d.r₁
            · simp only [hw1, ↓reduceDIte]
              have hne_ic : (⟨idx.1, hb_lt⟩ : Fin d.r) ≠ d.iCol ⟨w.1 - d.r, by omega⟩ :=
                fun heq ↦ by
                  have h1 := congrArg d.sigmaEquiv.symm heq
                  rw [hbs, JenkinsNakanoData.sigmaEquiv_symm_iCol] at h1
                  have hblk := congrArg Sigma.fst h1
                  have hv : pos.1 = d.k (d.colBlock ⟨w.1 - d.r, by omega⟩) - 1 :=
                    congrArg (fun z : Σ a, Fin (d.k a) ↦ z.2.1) h1
                  dsimp at hblk
                  rw [← hblk] at hv; omega
              simp [hne_ic]
            · simp [hw1]
        · simp [jnF_def]

private lemma jnF_mulVec_rowChainIdx (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (q : Fin d.r₂) (hnc : ¬ d.IsColBlock (d.rowBlock q))
    (t : Fin (2 * d.k (d.rowBlock q) + 1)) :
    jnF K d *ᵥ Pi.single (rowChainIdx d q t) (1 : K) =
      if ht : 2 ≤ t.1 then
        chainFCoeff K (d.k (d.rowBlock q)) t.1 •
          Pi.single (rowChainIdx d q ⟨t.1 - 2, by omega⟩) (1 : K)
      else 0 := by
  let j := d.rowBlock q
  have hnc' : ¬ ∃ p : Fin d.r₁, d.colBlock p = j := by
    simpa [JenkinsNakanoData.isColBlock_iff, Set.mem_range] using hnc
  have hr' : ∃ q' : Fin d.r₂, d.rowBlock q' = j := ⟨q, rfl⟩
  by_cases ht2k : t.1 < 2 * d.k j
  · set u := t.1 / 2
    let pos : Fin (d.k j) := ⟨d.k j - 1 - u, by dsimp only [j, u] at *; omega⟩
    have hpos_val : pos.1 = d.k j - 1 - u := rfl
    let idx := d.sigmaEquiv ⟨j, pos⟩
    have hb_lt : idx.1 < d.r := idx.isLt
    have hbs : d.sigmaEquiv.symm ⟨idx.1, hb_lt⟩ = ⟨j, pos⟩ := d.sigmaEquiv.symm_apply_apply _
    by_cases heven : t.1 % 2 = 0
    · have h_cur : rowChainIdx d q t = .inr ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_n⟩ := by
        simp [rowChainIdx_def, ht2k, heven, idx, pos, u, j]
      rw [h_cur]
      by_cases ht2 : 2 ≤ t.1
      · have hu1 : 1 ≤ u := by omega
        have hpos_lt : pos.1 + 1 < d.k j := by rw [hpos_val]; omega
        let idx' := d.sigmaEquiv ⟨j, ⟨pos.1 + 1, hpos_lt⟩⟩
        have h_prv : rowChainIdx d q ⟨t.1 - 2, by omega⟩ =
            .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := by
          have hlt' : t.1 - 2 < 2 * d.k (d.rowBlock q) := by dsimp only [j] at *; omega
          have hev' : (t.1 - 2) % 2 = 0 := by omega
          have hdiv : (t.1 - 2) / 2 = u - 1 := by omega
          have hsub : d.k j - 1 - (u - 1) = pos.1 + 1 := by rw [hpos_val]; omega
          simp only [rowChainIdx_def, hlt', ↓reduceDIte, hev', ↓reduceIte, hdiv]
          congr 1; apply Fin.ext
          have hpair : (⟨j, ⟨d.k j - 1 - (u - 1), by dsimp only [j, u] at *; omega⟩⟩ :
              Σ a, Fin (d.k a)) = ⟨j, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext hsub))
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simp only [ht2, ↓reduceDIte, h_prv]
        refine mulVec_single_eq_single_iff _ _ _ (chainFCoeff K (d.k j) t.1) fun w ↦ ?_
        rcases w with w | w
        · simp [jnF_def]
        · simp only [jnF_def, Matrix.fromBlocks_apply₂₂, jnF2_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = j
            · simp only [hblk, ↓reduceDIte]
              rw [jnF2Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hiff : ((d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 = pos.1 + 1) ↔
                  (Sum.inr w : Fin m ⊕ Fin n) =
                    .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := by
                rw [Sum.inr.injEq]
                refine ⟨fun hstep ↦ Fin.ext ?_, fun heq ↦ ?_⟩
                · have hsig : d.sigmaEquiv.symm ⟨w.1, hw⟩ = ⟨j, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
                    sigma_fin_ext_osp hblk hstep
                  simpa [idx'] using congrArg (fun z ↦ (d.sigmaEquiv z).1) hsig
                · have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                    Fin.ext (by simpa using congrArg Fin.val heq)
                  have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) h1
                  dsimp only [idx'] at h2
                  rwa [Equiv.symm_apply_apply] at h2
              simp only [hiff]; rw [hblk]
              simp only [hr', ↓reduceIte]
              split_ifs with heq
              · dsimp only [chainFCoeff]
                have hd2 : (t.1 + 1) / 2 = u := by omega
                have hc1 : pos.1 + 2 = d.k j + 1 - u := by rw [hpos_val]; omega
                have hc2 : d.k j - 1 - pos.1 = u := by rw [hpos_val]; omega
                rw [hd2, hc1, hc2, mul_comm]
              · rfl
            · simp only [hblk, ↓reduceDIte]
              have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠
                  .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := fun h ↦ by
                have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                  Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj h))
                have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) h1
                dsimp only [idx'] at h2
                rw [Equiv.symm_apply_apply] at h2; exact hblk h2
              simp [hne]
          · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠
                .inr ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_n⟩ := fun h ↦ hw <| by
              have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; rw [hv]; exact idx'.isLt
            simp [hw, hne]
      · have ht0 : t.1 = 0 := by omega
        have hu0 : u = 0 := by omega
        simp only [ht2, ↓reduceDIte]
        refine mulVec_single_eq_zero _ _ fun w ↦ ?_
        rcases w with w | w
        · simp [jnF_def]
        · simp only [jnF_def, Matrix.fromBlocks_apply₂₂, jnF2_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = j
            · simp only [hblk, ↓reduceDIte]
              rw [jnF2Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hlt_w := (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.isLt
              have hk_eq : d.k (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = d.k j := congrArg d.k hblk
              have hne_step : (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 ≠ pos.1 + 1 := by
                have := d.hk_pos j; dsimp only [pos]; omega
              simp [hne_step]
            · simp [hblk]
          · simp [hw]
    · have hodd : t.1 % 2 = 1 := by omega
      have h_cur : rowChainIdx d q t = .inl ⟨idx.1, lt_of_lt_of_le idx.isLt d.r_le_m⟩ := by
        simp [rowChainIdx_def, ht2k, heven, idx, pos, u, j]
      rw [h_cur]
      by_cases ht2 : 2 ≤ t.1
      · have hu1 : 1 ≤ u := by omega
        have hpos_lt : pos.1 + 1 < d.k j := by dsimp only [pos, j, u] at *; omega
        let idx' := d.sigmaEquiv ⟨j, ⟨pos.1 + 1, hpos_lt⟩⟩
        have h_prv : rowChainIdx d q ⟨t.1 - 2, by omega⟩ =
            .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := by
          have hlt' : t.1 - 2 < 2 * d.k (d.rowBlock q) := by dsimp only [j] at *; omega
          have hnev : (t.1 - 2) % 2 ≠ 0 := by omega
          have hdiv : (t.1 - 2) / 2 = u - 1 := by omega
          have hsub : d.k j - 1 - (u - 1) = pos.1 + 1 := by dsimp only [pos, j, u] at *; omega
          simp only [rowChainIdx_def, hlt', ↓reduceDIte, hnev, ↓reduceIte, hdiv]
          congr 1; apply Fin.ext
          have hpair : (⟨j, ⟨d.k j - 1 - (u - 1), by dsimp only [j, u] at *; omega⟩⟩ :
              Σ a, Fin (d.k a)) = ⟨j, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext hsub))
          exact congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair
        simp only [ht2, ↓reduceDIte, h_prv]
        refine mulVec_single_eq_single_iff _ _ _ (chainFCoeff K (d.k j) t.1) fun w ↦ ?_
        rcases w with w | w
        · simp only [jnF_def, Matrix.fromBlocks_apply₁₁, jnF1_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = j
            · simp only [hblk, ↓reduceDIte]
              rw [jnF1Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hiff : ((d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 = pos.1 + 1) ↔
                  (Sum.inl w : Fin m ⊕ Fin n) =
                    .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := by
                rw [Sum.inl.injEq]
                refine ⟨fun hstep ↦ Fin.ext ?_, fun heq ↦ ?_⟩
                · have hsig : d.sigmaEquiv.symm ⟨w.1, hw⟩ = ⟨j, ⟨pos.1 + 1, hpos_lt⟩⟩ :=
                    sigma_fin_ext_osp hblk hstep
                  simpa [idx'] using congrArg (fun z ↦ (d.sigmaEquiv z).1) hsig
                · have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                    Fin.ext (by simpa using congrArg Fin.val heq)
                  have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).2.1) h1
                  dsimp only [idx'] at h2
                  rwa [Equiv.symm_apply_apply] at h2
              simp only [hiff]; rw [hblk]
              simp only [hnc', ↓reduceIte]
              split_ifs with heq
              · dsimp only [chainFCoeff]
                have hd2 : (t.1 + 1) / 2 = u + 1 := by omega
                have hc1 : pos.1 + 1 = d.k j + 1 - (u + 1) := by dsimp only [pos, j, u] at *; omega
                have hc2 : d.k j - 1 - pos.1 = u := by dsimp only [pos, j, u] at *; omega
                rw [hd2, hc1, hc2, mul_comm]
              · rfl
            · simp only [hblk, ↓reduceDIte]
              have hne : (Sum.inl w : Fin m ⊕ Fin n) ≠
                  .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := fun h ↦ by
                have h1 : (⟨w.1, hw⟩ : Fin d.r) = idx' :=
                  Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h))
                have h2 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) h1
                dsimp only [idx'] at h2
                rw [Equiv.symm_apply_apply] at h2; exact hblk h2
              simp [hne]
          · have hne : (Sum.inl w : Fin m ⊕ Fin n) ≠
                .inl ⟨idx'.1, lt_of_lt_of_le idx'.isLt d.r_le_m⟩ := fun h ↦ hw <| by
              have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv; rw [hv]; exact idx'.isLt
            simp only [hw, ↓reduceDIte, hne, ↓reduceIte]
            by_cases hw1 : w.1 < d.r + d.r₁
            · simp only [hw1, ↓reduceDIte]
              have hne_ic : (⟨idx.1, hb_lt⟩ : Fin d.r) ≠ d.iCol ⟨w.1 - d.r, by omega⟩ :=
                fun heq ↦ by
                  have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) heq
                  rw [hbs, JenkinsNakanoData.sigmaEquiv_symm_iCol] at h1
                  exact hnc' ⟨⟨w.1 - d.r, by omega⟩, h1.symm⟩
              simp [hne_ic]
            · simp [hw1]
        · simp [jnF_def]
      · have ht1 : t.1 = 1 := by omega
        have hu0 : u = 0 := by omega
        simp only [ht2, ↓reduceDIte]
        refine mulVec_single_eq_zero _ _ fun w ↦ ?_
        rcases w with w | w
        · simp only [jnF_def, Matrix.fromBlocks_apply₁₁, jnF1_apply, hb_lt, ↓reduceDIte]
          by_cases hw : w.1 < d.r
          · simp only [hw, ↓reduceDIte, Matrix.blockDiagonal'_apply, hbs]
            by_cases hblk : (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = j
            · simp only [hblk, ↓reduceDIte]
              rw [jnF1Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
              have hlt_w := (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.isLt
              have hk_eq : d.k (d.sigmaEquiv.symm ⟨w.1, hw⟩).1 = d.k j := congrArg d.k hblk
              have hne_step : (d.sigmaEquiv.symm ⟨w.1, hw⟩).2.1 ≠ pos.1 + 1 := by
                have := d.hk_pos j; dsimp only [pos]; omega
              simp [hne_step]
            · simp [hblk]
          · simp only [hw, ↓reduceDIte]
            by_cases hw1 : w.1 < d.r + d.r₁
            · simp only [hw1, ↓reduceDIte]
              have hne_ic : (⟨idx.1, hb_lt⟩ : Fin d.r) ≠ d.iCol ⟨w.1 - d.r, by omega⟩ :=
                fun heq ↦ by
                  have h1 := congrArg (fun z ↦ (d.sigmaEquiv.symm z).1) heq
                  rw [hbs, JenkinsNakanoData.sigmaEquiv_symm_iCol] at h1
                  exact hnc' ⟨⟨w.1 - d.r, by omega⟩, h1.symm⟩
              simp [hne_ic]
            · simp [hw1]
        · simp [jnF_def]
  · have ht_top : t.1 = 2 * d.k j := by have := t.isLt; dsimp only [j] at *; omega
    have ht2 : 2 ≤ t.1 := by have := d.hk_pos j; omega
    have ht2k' : ¬ t.1 < 2 * d.k (d.rowBlock q) := ht2k
    have h_cur : rowChainIdx d q t =
        .inr ⟨d.r + q.1, lt_of_lt_of_le (Nat.add_lt_add_left q.isLt d.r) d.r_add_r₂_le_n⟩ := by
      simp [rowChainIdx_def, ht2k']
    let idx0 := d.jRow q
    have h_prv : rowChainIdx d q ⟨t.1 - 2, by omega⟩ =
        .inr ⟨idx0.1, lt_of_lt_of_le idx0.isLt d.r_le_n⟩ := by
      have hlt' : t.1 - 2 < 2 * d.k (d.rowBlock q) := by dsimp only [j] at *; omega
      have hev' : (t.1 - 2) % 2 = 0 := by omega
      have hdiv : (t.1 - 2) / 2 = d.k j - 1 := by omega
      have hsub : d.k j - 1 - (d.k j - 1) = 0 := by omega
      simp only [rowChainIdx_def, hlt', ↓reduceDIte, hev', ↓reduceIte, hdiv]
      congr 1; apply Fin.ext
      have hpair : (⟨j, ⟨d.k j - 1 - (d.k j - 1), by dsimp only [j] at *; omega⟩⟩ :
          Σ a, Fin (d.k a)) = ⟨j, ⟨0, d.hk_pos j⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hsub))
      have hj0 : d.sigmaEquiv ⟨j, ⟨0, d.hk_pos j⟩⟩ = idx0 :=
        d.sigmaEquiv.symm.injective (by simp [idx0, j])
      exact (congrArg (fun z ↦ (d.sigmaEquiv z).1) hpair).trans (congrArg Fin.val hj0)
    have hc_top : chainFCoeff K (d.k (d.rowBlock q)) t.1 = (d.k j : K) := by
      change chainFCoeff K (d.k j) t.1 = (d.k j : K)
      rw [ht_top]; dsimp only [chainFCoeff]
      have hd1 : (2 * d.k j) / 2 = d.k j := by omega
      have hd2 : (2 * d.k j + 1) / 2 = d.k j := by omega
      rw [hd1, hd2, show d.k j + 1 - d.k j = 1 by omega, Nat.cast_one, mul_one]
    rw [h_cur]; simp only [ht2, ↓reduceDIte, h_prv, hc_top]
    refine mulVec_single_eq_single_iff _ _ _ (d.k j : K) fun w ↦ ?_
    rcases w with w | w
    · simp [jnF_def]
    · simp only [jnF_def, Matrix.fromBlocks_apply₂₂, jnF2_apply,
        show ¬ d.r + q.1 < d.r by omega, show d.r + q.1 < d.r + d.r₂ by omega, ↓reduceDIte]
      by_cases hw : w.1 < d.r
      · simp only [hw, ↓reduceDIte, Sum.inr.injEq,
          show (⟨d.r + q.1 - d.r, by omega⟩ : Fin d.r₂) = q from Fin.ext (by dsimp only; omega)]
        simp only [idx0, Fin.ext_iff]
        rfl
      · have hne : (Sum.inr w : Fin m ⊕ Fin n) ≠
            .inr ⟨idx0.1, lt_of_lt_of_le idx0.isLt d.r_le_n⟩ := fun h ↦ hw <| by
          have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; rw [hv]; exact idx0.isLt
        simp [hw, hne]

/-- Under `d.IsOddBlockType`, the odd partner `f = jnOddF K d` satisfies `f ^ 2 = -jnF K d`. -/
theorem jnOddF_mul_self_of_isOddBlockType (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hd : d.IsOddBlockType) :
    jnOddF K d * jnOddF K d = -jnF K d := by
  suffices hvec : ∀ x : Fin m ⊕ Fin n,
      (jnOddF K d * jnOddF K d) *ᵥ Pi.single x (1 : K) = (-jnF K d) *ᵥ Pi.single x (1 : K) by
    ext w x
    have h := congrArg (fun u ↦ u w) (hvec x)
    simpa [Matrix.mulVec_single_one] using h
  intro x
  rw [Matrix.neg_mulVec, jnOddF_def]
  rcases exists_chainIdx_of_isOddBlockType hd x with
      ⟨p, t, rfl⟩ | ⟨q, t, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · have hnr : ¬ d.IsRowBlock (d.colBlock p) := by
      rcases hd.1 (d.colBlock p) with ⟨_, hnr⟩ | ⟨hnc, _⟩
      · exact hnr
      · exact absurd ⟨p, rfl⟩ hnc
    exact abstract_chain_f_sq (d.k (d.colBlock p))
      (fun s ↦ Pi.single (colChainIdx d p s) (1 : K)) (jnMatrix K d) (jnF K d)
      (jnMatrix_mulVec_colChainIdx K hd.2 p hnr)
      (jnF_mulVec_colChainIdx K p hnr) t
  · have hnc : ¬ d.IsColBlock (d.rowBlock q) := by
      rcases hd.1 (d.rowBlock q) with ⟨_, hnr⟩ | ⟨hnc, _⟩
      · exact absurd ⟨q, rfl⟩ hnr
      · exact hnc
    exact abstract_chain_f_sq (d.k (d.rowBlock q))
      (fun s ↦ Pi.single (rowChainIdx d q s) (1 : K)) (jnMatrix K d) (jnF K d)
      (jnMatrix_mulVec_rowChainIdx K hd.2 q)
      (jnF_mulVec_rowChainIdx K q hnc) t
  · have he0 : jnMatrix K d *ᵥ Pi.single (.inl a) (1 : K) = 0 := by
      refine mulVec_single_eq_zero _ _ fun w ↦ ?_
      rcases w with w | w
      · simp [jnMatrix_def]
      · simp only [jnMatrix_def, Matrix.fromBlocks_apply₂₁, jnLower_apply,
          show ¬ a.1 < d.r by omega, show ¬ a.1 < d.r + d.r₁ by omega, ↓reduceDIte]
        by_cases hw : w.1 < d.r
        · simp [hw]
        · by_cases hw2 : w.1 < d.r + d.r₂
          · simp [hw, hw2]
          · have hnot : ¬ (w.1 < d.r + d.r₂ + d.s ∧ d.r + d.r₁ ≤ a.1 ∧
                a.1 < d.r + d.r₁ + d.s ∧ w.1 - (d.r + d.r₂) = a.1 - (d.r + d.r₁)) := by
              have := hd.2; omega
            simp [hw, hw2, hnot]
    have hF0 : jnF K d *ᵥ Pi.single (.inl a) (1 : K) = 0 := by
      refine mulVec_single_eq_zero _ _ fun w ↦ ?_
      rcases w with w | w
      · simp [jnF_def, jnF1_apply, show ¬ a.1 < d.r by omega]
      · simp [jnF_def]
    have hf0 : (jnF K d * jnMatrix K d - jnMatrix K d * jnF K d) *ᵥ Pi.single (.inl a) (1 : K) =
        0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he0, hF0,
        Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    rw [← Matrix.mulVec_mulVec, hf0, hF0, Matrix.mulVec_zero, neg_zero]
  · have he0 : jnMatrix K d *ᵥ Pi.single (.inr b) (1 : K) = 0 := by
      refine mulVec_single_eq_zero _ _ fun w ↦ ?_
      rcases w with w | w
      · simp only [jnMatrix_def, Matrix.fromBlocks_apply₁₂, jnUpper_apply]
        have hnot : ¬ (w.1 < d.r ∧ w.1 = b.1) := by omega
        simp [hnot]
      · simp [jnMatrix_def]
    have hF0 : jnF K d *ᵥ Pi.single (.inr b) (1 : K) = 0 := by
      refine mulVec_single_eq_zero _ _ fun w ↦ ?_
      rcases w with w | w
      · simp [jnF_def]
      · simp [jnF_def, jnF2_apply, show ¬ b.1 < d.r by omega, show ¬ b.1 < d.r + d.r₂ by omega]
    have hf0 : (jnF K d * jnMatrix K d - jnMatrix K d * jnF K d) *ᵥ Pi.single (.inr b) (1 : K) =
        0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he0, hF0,
        Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    rw [← Matrix.mulVec_mulVec, hf0, hF0, Matrix.mulVec_zero, neg_zero]

/-- Under `d.IsOddBlockType`, `jnF K d` and `jnOddF K d` commute. -/
theorem jnF_commutator_jnOddF_of_isOddBlockType (K : Type*) [CommRing K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hd : d.IsOddBlockType) :
    jnF K d * jnOddF K d - jnOddF K d * jnF K d = 0 := by
  have hF : jnF K d = -(jnOddF K d * jnOddF K d) :=
    neg_eq_iff_eq_neg.mp (jnOddF_mul_self_of_isOddBlockType K hd).symm
  conv_lhs => rw [hF]
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_self]

/-- **Lemma 7 (Commutator form)** (`main.tex`, lines 927–932):
over any nontrivial commutative ring `K`, `[jnH K d, jnMatrix K d] = jnMatrix K d` implies
`[jnF K d, jnOddF K d] = 0`. -/
theorem lemma7_commutator (K : Type*) [CommRing K] [Nontrivial K] {m n : ℕ}
    (d : JenkinsNakanoData m n)
    (hHe : jnH K d * jnMatrix K d - jnMatrix K d * jnH K d = jnMatrix K d) :
    jnF K d * jnOddF K d - jnOddF K d * jnF K d = 0 :=
  jnF_commutator_jnOddF_of_isOddBlockType K ((lemma6_commutator_iff K d).mp hHe)

/-- **Lemma 7** (`main.tex`, lines 927–932):
over any nontrivial commutative ring `K`, `[jnH K d, jnMatrix K d] = jnMatrix K d` in
$\mathfrak{gl}(m|n)$ implies `[jnF K d, jnOddF K d] = 0`. -/
theorem lemma7 (K : Type*) [CommRing K] [Nontrivial K] {m n : ℕ} (d : JenkinsNakanoData m n)
    (hHe : (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket
      (jnH K d) (jnMatrix K d) = jnMatrix K d) :
    (ofGradedAlgebra (blockMatrixGrading K (Fin m) (Fin n))).bracket
      (jnF K d) (jnOddF K d) = 0 := by
  rw [ofGradedAlgebra_bracket_apply_of_mem (blockMatrixGrading K (Fin m) (Fin n))
      (jnF_mem_even K d) (jnOddF_mem_odd K d),
    supercommutator_zero_left]
  exact jnF_commutator_jnOddF_of_isOddBlockType K ((lemma6_iff K d).mp hHe)

end Lemma7

section Lemma5AndCounterexamples

/-- **Lemma 5 (`jnE K d ≠ 0` form)** (`main.tex`, lines 907–915):
over a characteristic-zero field `K`, for any Jenkins–Nakano representative `e = jnMatrix K d`
whose square `E = jnE K d` is nonzero, using the explicit Proposition 2 $\mathfrak{sl}_2$-triple
`(jnH K d, jnE K d, jnF K d)` and `f = jnOddF K d`, the generated Lie subsuperalgebra
`lieSpan K _ {jnH K d, jnE K d, jnF K d, e, f}` is isomorphic to `ospOneTwoSubalgebra K` if and
only if `d.IsOddBlockType`. -/
theorem lemma5_iff_of_jnE_ne_zero (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (d : JenkinsNakanoData m n) (hE0 : jnE K d ≠ 0) :
    let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
    let _ := ofGradedAlgebra 𝒜
    IsOspOneTwoSubalgebra 𝒜
      (LieSuperalgebra.lieSpan K 𝒜 {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}) ↔
      d.IsOddBlockType := by
  have hL4 := lemma4_iff_equiv_ospOneTwo (blockMatrixGrading K (Fin m) (Fin n))
    (jnH_mem_even K d) (jnE_mem_even d) (jnF_mem_even K d) (jnMatrix_mem_odd d)
    hE0 (jnMatrix_mul_self K d).symm
    (prop2_superbracket_he K d) (prop2_superbracket_hf K d) (prop2_superbracket_ef K d)
  dsimp only [IsOspOneTwoSubalgebra] at hL4 ⊢
  rw [jnOddF_eq_superbracket K d] at hL4
  rw [hL4]
  exact ⟨fun ⟨hHe, _⟩ ↦ (lemma6_iff K d).mp hHe,
    fun hd ↦ ⟨(lemma6_iff K d).mpr hd, lemma7 K d ((lemma6_iff K d).mpr hd)⟩⟩

private lemma jnH_eq_zero_of_jnE_eq_zero {K : Type*} [CommRing K] [CharZero K] {m n : ℕ}
    (d : JenkinsNakanoData m n) (hE0 : jnE K d = 0) :
    jnH K d = 0 ∧ jnF K d = 0 := by
  have hnot : (∀ i : Fin d.t, d.k i = 1) ∧ d.r₁ = 0 ∧ d.r₂ = 0 := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · by_contra hk
      have hk2 : 2 ≤ d.k i := by have := d.hk_pos i; omega
      let idx0 := d.sigmaEquiv ⟨i, ⟨0, by omega⟩⟩
      let idx1 := d.sigmaEquiv ⟨i, ⟨1, by omega⟩⟩
      let a : Fin m := ⟨idx0.1, lt_of_lt_of_le idx0.isLt d.r_le_m⟩
      let b : Fin m := ⟨idx1.1, lt_of_lt_of_le idx1.isLt d.r_le_m⟩
      have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
        M (.inl a) (.inl b)) hE0
      simp only [jnE_eq_fromBlocks, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, jnE1_apply,
        show a.1 < d.r from idx0.isLt, show b.1 < d.r from idx1.isLt, ↓reduceDIte] at hval
      have hsa : d.sigmaEquiv.symm ⟨a.1, idx0.isLt⟩ = ⟨i, ⟨0, by omega⟩⟩ :=
        d.sigmaEquiv.symm_apply_apply _
      have hsb : d.sigmaEquiv.symm ⟨b.1, idx1.isLt⟩ = ⟨i, ⟨1, by omega⟩⟩ :=
        d.sigmaEquiv.symm_apply_apply _
      rw [hsa, hsb, Matrix.blockDiagonal'_apply_eq, jordanBlockMatrix_apply] at hval
      simp at hval
    · by_contra hr₁
      let p : Fin d.r₁ := ⟨0, Nat.pos_of_ne_zero hr₁⟩
      let a : Fin m := ⟨(d.iCol p).1, lt_of_lt_of_le (d.iCol p).isLt d.r_le_m⟩
      let b : Fin m := ⟨d.r, lt_of_lt_of_le (by have := p.isLt; omega) d.r_add_r₁_le_m⟩
      have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
        M (.inl a) (.inl b)) hE0
      simp only [jnE_eq_fromBlocks, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, jnE1_apply,
        show a.1 < d.r from (d.iCol p).isLt, show ¬ b.1 < d.r by simp [b],
        show b.1 < d.r + d.r₁ by have := p.isLt; simp [b]; omega, ↓reduceDIte] at hval
      have hp : (⟨b.1 - d.r, by dsimp only [b]; have := p.isLt; omega⟩ : Fin d.r₁) = p :=
        Fin.ext (by simp [b, p])
      rw [hp, show (⟨a.1, (d.iCol p).isLt⟩ : Fin d.r) = d.iCol p from Fin.ext rfl] at hval
      simp at hval
    · by_contra hr₂
      let q : Fin d.r₂ := ⟨0, Nat.pos_of_ne_zero hr₂⟩
      let a : Fin n := ⟨d.r, lt_of_lt_of_le (by have := q.isLt; omega) d.r_add_r₂_le_n⟩
      let b : Fin n := ⟨(d.jRow q).1, lt_of_lt_of_le (d.jRow q).isLt d.r_le_n⟩
      have hval := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
        M (.inr a) (.inr b)) hE0
      simp only [jnE_eq_fromBlocks, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, jnE2_apply,
        show b.1 < d.r from (d.jRow q).isLt, show ¬ a.1 < d.r by simp [a],
        show a.1 < d.r + d.r₂ by have := q.isLt; simp [a]; omega, ↓reduceDIte] at hval
      have hq : (⟨a.1 - d.r, by dsimp only [a]; have := q.isLt; omega⟩ : Fin d.r₂) = q :=
        Fin.ext (by simp [a, q])
      rw [hq, show (⟨b.1, (d.jRow q).isLt⟩ : Fin d.r) = d.jRow q from Fin.ext rfl] at hval
      simp at hval
  obtain ⟨hk1, hr₁0, hr₂0⟩ := hnot
  have hnc : ∀ i : Fin d.t, ¬ ∃ p : Fin d.r₁, d.colBlock p = i :=
    fun _ ⟨p, _⟩ ↦ Fin.elim0 (hr₁0 ▸ p)
  have hnr : ∀ i : Fin d.t, ¬ ∃ q : Fin d.r₂, d.rowBlock q = i :=
    fun _ ⟨q, _⟩ ↦ Fin.elim0 (hr₂0 ▸ q)
  refine ⟨?_, ?_⟩
  · ext (a | a) (b | b)
    · simp only [jnH_def, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, jnH1_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, jnH1DDiag_apply, jnH1IDiag_apply]
        by_cases ha : a.1 < d.r
        · have hpos0 : (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 = 0 := by
            have hlt : ((d.sigmaEquiv.symm ⟨a.1, ha⟩).2 : ℕ) <
                d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 :=
              (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt
            have hk_eq := hk1 (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
            omega
          simp [ha, hk1, hpos0, hnc]
        · simp [ha, hr₁0]
      · simp [hab]
    · simp [jnH_def]
    · simp [jnH_def]
    · simp only [jnH_def, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, jnH2_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, jnH2DDiag_apply, jnH2IDiag_apply]
        by_cases ha : a.1 < d.r
        · have hpos0 : (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 = 0 := by
            have hlt : ((d.sigmaEquiv.symm ⟨a.1, ha⟩).2 : ℕ) <
                d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 :=
              (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt
            have hk_eq := hk1 (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
            omega
          simp [ha, hk1, hpos0, hnr]
        · simp [ha, hr₂0]
      · simp [hab]
  · ext (a | a) (b | b)
    · simp only [jnF_def, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, jnF1_apply]
      by_cases hb : b.1 < d.r
      · by_cases ha : a.1 < d.r
        · simp only [hb, ha, ↓reduceDIte, Matrix.blockDiagonal'_apply]
          split_ifs with hblk
          · rw [jnF1Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
            have hlt : ((d.sigmaEquiv.symm ⟨a.1, ha⟩).2 : ℕ) <
                d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 :=
              (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt
            have hk_eq := hk1 (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
            simp [show (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 ≠
              (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1 + 1 by omega]
          · rfl
        · simp [hb, ha, hr₁0]
      · simp [hb]
    · simp [jnF_def]
    · simp [jnF_def]
    · simp only [jnF_def, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, jnF2_apply]
      by_cases ha : a.1 < d.r
      · by_cases hb : b.1 < d.r
        · simp only [ha, hb, ↓reduceDIte, Matrix.blockDiagonal'_apply]
          split_ifs with hblk
          · rw [jnF2Block_apply, cast_fin_val_osp (congrArg d.k hblk.symm)]
            have hlt : ((d.sigmaEquiv.symm ⟨a.1, ha⟩).2 : ℕ) <
                d.k (d.sigmaEquiv.symm ⟨a.1, ha⟩).1 :=
              (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.isLt
            have hk_eq := hk1 (d.sigmaEquiv.symm ⟨a.1, ha⟩).1
            simp [show (d.sigmaEquiv.symm ⟨a.1, ha⟩).2.1 ≠
              (d.sigmaEquiv.symm ⟨b.1, hb⟩).2.1 + 1 by omega]
          · rfl
        · simp [ha, hb, hr₂0]
      · simp [ha]

/-- **Lemma 5 (`jnMatrix K d ≠ 0` form)** (`main.tex`,
lines 907–915): over a characteristic-zero field `K`, for any nonzero Jenkins–Nakano
representative `e = jnMatrix K d ≠ 0`, the Lie subsuperalgebra generated by
`{jnH K d, jnE K d, jnF K d, e, jnOddF K d}` is isomorphic to `ospOneTwoSubalgebra K` if and
only if `d.IsOddBlockType`. -/
theorem lemma5_iff_of_jnMatrix_ne_zero (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (d : JenkinsNakanoData m n) (hne : jnMatrix K d ≠ 0) :
    let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
    let _ := ofGradedAlgebra 𝒜
    IsOspOneTwoSubalgebra 𝒜
      (LieSuperalgebra.lieSpan K 𝒜 {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}) ↔
      d.IsOddBlockType := by
  by_cases hE0 : jnE K d ≠ 0
  · exact lemma5_iff_of_jnE_ne_zero K d hE0
  · push Not at hE0
    have hnot_odd : ¬ d.IsOddBlockType := fun hd ↦
      (jnE_ne_zero_of_isOddBlockType_of_ne_zero K d hd hne).2 hE0
    obtain ⟨hH0, hF0⟩ := jnH_eq_zero_of_jnE_eq_zero d hE0
    have hf0 : jnOddF K d = 0 := by simp [jnOddF_def, hF0]
    let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
    let _ := ofGradedAlgebra 𝒜
    let S := LieSuperalgebra.lieSpan K 𝒜
      {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}
    let _ := S.instDecomposition
    let _ := S.toLieSuperalgebra
    let _ := (ospOneTwoSubalgebra K).instDecomposition
    let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
    refine ⟨fun ⟨φ⟩ ↦ ?_, fun hd ↦ absurd hd hnot_odd⟩
    exfalso
    have hset : ({jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d} : Set _) =
        {0, jnMatrix K d} := by
      rw [hH0, hE0, hF0, hf0]
      ext x; simp [or_comm]
    have hee0 : (ofGradedAlgebra 𝒜).bracket (jnMatrix K d) (jnMatrix K d) = 0 := by
      rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 (jnMatrix_mem_odd d) (jnMatrix_mem_odd d),
        supercommutator_one_one, jnMatrix_mul_self, hE0, add_zero]
    have hspan_sub : S.toSubmodule = _root_.Submodule.span K {jnMatrix K d} := by
      have h1 : S.toSubmodule = _root_.Submodule.span K {0, jnMatrix K d} := by
        change (LieSuperalgebra.lieSpan K 𝒜 _).toSubmodule = _
        rw [hset]
        refine LieSuperalgebra.lieSpan_eq_span_of_homogeneous ?_ ?_
        · rintro x (rfl | rfl)
          · exact ⟨0, Submodule.zero_mem _⟩
          · exact ⟨1, jnMatrix_mem_odd d⟩
        · rintro x (rfl | rfl) y (rfl | rfl)
          · simp
          · simp
          · simp
          · rw [hee0]; exact Submodule.zero_mem _
      rw [h1, _root_.Submodule.span_insert_zero]
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    have hm := ospOneTwo_generators_mem K
    let hSub : (ospOneTwoSubalgebra K).toSubmodule := ⟨ospOneTwoH K, hm.2.2.2.2.2.1⟩
    have hh_mem0 : hSub ∈
        subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
          (ospOneTwoSubalgebra K).toSubmodule 0 :=
      (Superalgebra.mem_subGrading_iff).mpr hm.1
    let x := φ.symm hSub
    have hx_mem0 : (x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) ∈ 𝒜 0 :=
      (Superalgebra.mem_subGrading_iff).mp (φ.symm.map_mem hh_mem0)
    have hx_span : (x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) ∈
        _root_.Submodule.span K {jnMatrix K d} := hspan_sub ▸ x.2
    obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp hx_span
    have hx_mem1 : (x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) ∈ 𝒜 1 := by
      rw [← hc]; exact Submodule.smul_mem _ _ (jnMatrix_mem_odd d)
    have hx0 : x = 0 := Subtype.ext
      (Superalgebra.eq_zero_of_mem_of_mem_add_one 𝒜 hx_mem0 (by simpa using hx_mem1))
    have hh0 : hSub = 0 := by simpa [x] using congrArg φ hx0
    have hh0' : ospOneTwoH K = 0 := congrArg Subtype.val hh0
    have hli := Fintype.linearIndependent_iff.mp (ospOneTwo_linearIndependent K)
      ![1, 0, 0, 0, 0] (by simpa [Fin.sum_univ_five] using hh0') 0
    exact one_ne_zero hli

/-- Jenkins–Nakano data in $\mathfrak{gl}(3|3)$ witnessing that Lemma 5 requires Proposition 2's
explicit $\mathfrak{sl}_2$-triple rather than an arbitrary $\mathfrak{sl}_2$-triple for $E$. -/
@[expose] def jnGl33CounterexampleData : JenkinsNakanoData 3 3 where
  t := 2
  k := ![1, 1]
  hk_pos i := by fin_cases i <;> decide
  hk_anti i j _ := by fin_cases i <;> fin_cases j <;> decide
  r₁ := 1
  r₂ := 1
  s := 0
  colBlock := ⟨![0], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  rowBlock := ⟨![1], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  hm := by decide
  hn := by decide

/-- Alternate semisimple partner `H'_1` in $\mathfrak{sl}_3(K)$ for `jnGl33CounterexampleData`. -/
@[expose] def jnGl33AltH1 (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => -1 | 2, 2 => -1 | _, _ => 0

/-- Alternate nilnegative partner `F'_1` in $\mathfrak{sl}_3(K)$ for `jnGl33CounterexampleData`. -/
@[expose] def jnGl33AltF1 (K : Type*) [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match i, j with | 2, 0 => 1 | 2, 1 => -1 | _, _ => 0

private lemma fin3_mul_eq {K : Type*} [Ring K] (A B : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

private lemma jnGl33_E1_eq (K : Type*) [CommRing K] :
    jnE1 K jnGl33CounterexampleData =
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then 1 else 0 := by
  let d := jnGl33CounterexampleData
  have hr : d.r = 2 := by decide
  have hr₁ : d.r₁ = 1 := rfl
  let p₀ : Fin d.r₁ := ⟨0, by decide⟩
  have hi0 : (d.iCol p₀).1 = 0 := by
    have h := congrArg (fun z ↦ (d.sigmaEquiv z).1) (d.sigmaEquiv_symm_iCol p₀)
    rw [Equiv.apply_symm_apply, JenkinsNakanoData.sigmaEquiv_apply_val] at h
    exact h.trans (by decide)
  have hiCol : ∀ p : Fin d.r₁, (d.iCol p).1 = 0 := fun p ↦ by
    have hp : p = p₀ := Fin.ext (by have := p.isLt; dsimp only [p₀]; omega)
    rw [hp]; exact hi0
  have hbd : ∀ x y : Σ u : Fin d.t, Fin (d.k u),
      Matrix.blockDiagonal' (fun u ↦ jordanBlockMatrix K (d.k u)) x y = 0 := by
    rintro ⟨u, r⟩ ⟨v, c⟩
    simp only [Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h
      have hc : c.1 < 1 := by
        have hlt := c.isLt
        have hk1 : d.k u = 1 := by fin_cases u <;> rfl
        omega
      rw [jordanBlockMatrix_apply]; simp [show r.1 + 1 ≠ c.1 by omega]
    · rfl
  ext i j
  change jnE1 K d i j = _
  rw [jnE1_apply, Matrix.of_apply]
  simp only [hbd, Fin.ext_iff, hiCol]
  fin_cases i <;> fin_cases j <;> simp [hr, hr₁]

/-- **Counterexample to Lemma 5 for arbitrary $\mathfrak{sl}_2$-triples**: in $\mathfrak{gl}(3|3)$
over any characteristic-zero field `K`, `d = jnGl33CounterexampleData` satisfies `d.IsOddBlockType`
and `E = jnE K d ≠ 0`, yet there exists an `IsSl2Triple` `(H', E, F')` in
$\mathfrak{gl}(3|3)_{\bar{0}}$ (with blocks in $\mathfrak{sl}_3 \times \mathfrak{sl}_3$) such that
`[H', e] ≠ e` and `lieSpan K _ {H', E, F', e, [F', e]}` is not isomorphic to
`ospOneTwoSubalgebra K`. -/
theorem lemma5_arbitrary_sl2Triple_counterexample (K : Type*) [Field K] [CharZero K] :
    let d := jnGl33CounterexampleData
    let 𝒜 := blockMatrixGrading K (Fin 3) (Fin 3)
    let _ := ofGradedAlgebra 𝒜
    let _ := gradedAlgebraEvenLieRing 𝒜
    let H' : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K :=
      Matrix.fromBlocks (jnGl33AltH1 K) 0 0 (jnH2 K d)
    let F' : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K :=
      Matrix.fromBlocks (jnGl33AltF1 K) 0 0 (jnF2 K d)
    let e := jnMatrix K d
    let E := jnE K d
    let f' := (ofGradedAlgebra 𝒜).bracket F' e
    let S := LieSuperalgebra.lieSpan K 𝒜 {H', E, F', e, f'}
    let _ := S.instDecomposition
    let _ := S.toLieSuperalgebra
    let _ := (ospOneTwoSubalgebra K).instDecomposition
    let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
    d.IsOddBlockType ∧ E ≠ 0 ∧
      (∃ (hH' : H' ∈ 𝒜 0) (hF' : F' ∈ 𝒜 0),
        IsSl2Triple (⟨H', hH'⟩ : ↥(𝒜 0)) ⟨E, jnE_mem_even d⟩ ⟨F', hF'⟩) ∧
      (ofGradedAlgebra 𝒜).bracket H' e ≠ e ∧
      ¬ Nonempty (subGrading 𝒜 S.toSubmodule ≃ₗₛ[K]
        subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
          (ospOneTwoSubalgebra K).toSubmodule) := by
  let d := jnGl33CounterexampleData
  let 𝒜 := blockMatrixGrading K (Fin 3) (Fin 3)
  let _ := ofGradedAlgebra 𝒜
  let _ := gradedAlgebraEvenLieRing 𝒜
  let H' : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K :=
    Matrix.fromBlocks (jnGl33AltH1 K) 0 0 (jnH2 K d)
  let F' : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K :=
    Matrix.fromBlocks (jnGl33AltF1 K) 0 0 (jnF2 K d)
  let e := jnMatrix K d
  let E := jnE K d
  have hd : d.IsOddBlockType := by
    rw [d.isOddBlockType_iff]
    refine ⟨fun i ↦ ?_, rfl⟩
    fin_cases i
    · exact Or.inl ⟨⟨⟨0, by decide⟩, rfl⟩,
        fun ⟨q, hq⟩ ↦ by fin_cases q; exact absurd hq (by decide)⟩
    · exact Or.inr ⟨fun ⟨p, hp⟩ ↦ by fin_cases p; exact absurd hp (by decide),
        ⟨⟨0, by decide⟩, rfl⟩⟩
  have hE0 : E ≠ 0 := by
    intro h0
    have hv := congrArg (fun M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K ↦
      M (.inl 0) (.inl 2)) h0
    simp only [E, d, jnE_eq_fromBlocks, Matrix.fromBlocks_apply₁₁, jnGl33_E1_eq, Matrix.of_apply,
      Matrix.zero_apply] at hv
    simp at hv
  have hH'_even : H' ∈ 𝒜 0 := by
    rw [mem_blockMatrixGrading_fromBlocks_zero_iff]; exact ⟨rfl, rfl⟩
  have hF'_even : F' ∈ 𝒜 0 := by
    rw [mem_blockMatrixGrading_fromBlocks_zero_iff]; exact ⟨rfl, rfl⟩
  have hH'0 : H' ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K ↦
      M (.inl 0) (.inl 0)) h0
    simp [H', jnGl33AltH1] at hv
  have h1_ef : jnE1 K d * jnGl33AltF1 K - jnGl33AltF1 K * jnE1 K d = jnGl33AltH1 K := by
    ext i j
    rw [jnGl33_E1_eq, Matrix.sub_apply, fin3_mul_eq, fin3_mul_eq]
    fin_cases i <;> fin_cases j <;> simp [jnGl33AltF1, jnGl33AltH1]
  have h1_he : jnGl33AltH1 K * jnE1 K d - jnE1 K d * jnGl33AltH1 K = (2 : K) • jnE1 K d := by
    ext i j
    rw [jnGl33_E1_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, fin3_mul_eq, fin3_mul_eq]
    fin_cases i <;> fin_cases j <;> simp [jnGl33AltH1]
    ring
  have h1_hf :
      jnGl33AltH1 K * jnGl33AltF1 K - jnGl33AltF1 K * jnGl33AltH1 K =
        -((2 : K) • jnGl33AltF1 K) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, fin3_mul_eq,
      fin3_mul_eq]
    fin_cases i <;> fin_cases j <;> simp [jnGl33AltH1, jnGl33AltF1]
    all_goals ring
  have hfromBlocks_sub : ∀ {α β : Type}
      (A₁ : Matrix α α K) (B₁ : Matrix α β K) (C₁ : Matrix β α K) (D₁ : Matrix β β K)
      (A₂ : Matrix α α K) (B₂ : Matrix α β K) (C₂ : Matrix β α K) (D₂ : Matrix β β K),
      Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
        Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
    intro _ _ _ _ _ _ _ _ _ _; ext (i | i) (j | j) <;> rfl
  have hbr_ef : (ofGradedAlgebra 𝒜).bracket E F' = H' := by
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 (jnE_mem_even d) hF'_even, supercommutator_zero_left]
    simp only [F', H', jnE_eq_fromBlocks, Matrix.fromBlocks_multiply, hfromBlocks_sub,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero, h1_ef, lemma3_bracket_ef]
  have hbr_he : (ofGradedAlgebra 𝒜).bracket H' E = (2 : K) • E := by
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hH'_even (jnE_mem_even d), supercommutator_zero_left]
    simp only [E, H', jnE_eq_fromBlocks, Matrix.fromBlocks_multiply, hfromBlocks_sub,
      Matrix.fromBlocks_smul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero,
      smul_zero, h1_he, lemma3_bracket_he]
  have hbr_hf : (ofGradedAlgebra 𝒜).bracket H' F' = -((2 : K) • F') := by
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hH'_even hF'_even, supercommutator_zero_left]
    simp only [F', H', Matrix.fromBlocks_multiply, hfromBlocks_sub,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, sub_zero, smul_zero, neg_zero, h1_hf, lemma3_bracket_hf]
  have ht' : IsSl2Triple (⟨H', hH'_even⟩ : ↥(𝒜 0)) ⟨E, jnE_mem_even d⟩ ⟨F', hF'_even⟩ :=
    { h_ne_zero := fun h ↦ hH'0 (congrArg Subtype.val h)
      lie_e_f := Subtype.ext hbr_ef
      lie_h_e_nsmul := Subtype.ext <| by
        change (ofGradedAlgebra 𝒜).bracket H' E = (2 : ℕ) • E
        rw [hbr_he, ← Nat.cast_smul_eq_nsmul K 2]; rfl
      lie_h_f_nsmul := Subtype.ext <| by
        change (ofGradedAlgebra 𝒜).bracket H' F' = -((2 : ℕ) • F')
        rw [hbr_hf, ← Nat.cast_smul_eq_nsmul K 2]; rfl }
  have hHe_ne : (ofGradedAlgebra 𝒜).bracket H' e ≠ e := by
    intro hHe
    rw [ofGradedAlgebra_bracket_apply_of_mem 𝒜 hH'_even (jnMatrix_mem_odd d),
      supercommutator_zero_left] at hHe
    have hv := congrArg (fun M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K ↦
      M (.inl 0) (.inr 1)) hHe
    have hr : d.r = 2 := by decide
    simp only [H', e, jnMatrix_def, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.fromBlocks_apply₁₂,
      Matrix.sub_apply] at hv
    rw [fin3_mul_eq, fin3_mul_eq] at hv
    have h01 : jnH2 K d 0 1 = 0 := by simp [jnH2_apply]
    have hu00 : jnUpper K d 0 0 = 1 := by simp [jnUpper_apply, hr]
    have hu01 : jnUpper K d 0 1 = 0 := by simp [jnUpper_apply, hr]
    have hu02 : jnUpper K d 0 2 = 0 := by simp [jnUpper_apply, hr]
    have hu11 : jnUpper K d 1 1 = 1 := by simp [jnUpper_apply, hr]
    have hu21 : jnUpper K d 2 1 = 0 := by simp [jnUpper_apply, hr]
    rw [hu00, hu01, hu02, hu11, hu21, h01] at hv
    simp [jnGl33AltH1] at hv
  have hnot_osp :
      let f' := (ofGradedAlgebra 𝒜).bracket F' e
      let S := LieSuperalgebra.lieSpan K 𝒜 {H', E, F', e, f'}
      let _ := S.instDecomposition
      let _ := S.toLieSuperalgebra
      let _ := (ospOneTwoSubalgebra K).instDecomposition
      let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
      ¬ Nonempty (subGrading 𝒜 S.toSubmodule ≃ₗₛ[K]
        subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
          (ospOneTwoSubalgebra K).toSubmodule) := by
    dsimp only
    intro hiso
    have hiff := (lemma4_iff_of_isSl2Triple 𝒜 hH'_even (jnE_mem_even d) hF'_even
      (jnMatrix_mem_odd d) (jnMatrix_mul_self K d).symm ht').mp hiso
    exact hHe_ne hiff.1
  exact ⟨hd, hE0, ⟨hH'_even, hF'_even, ht'⟩, hHe_ne, hnot_osp⟩

/-- Trivial Jenkins–Nakano parameter tuple (`t = 0, r₁ = 0, r₂ = 0, s = 0`)
representing `e = 0`. -/
@[expose] def jnZeroData (m n : ℕ) : JenkinsNakanoData m n where
  t := 0
  k := Fin.elim0
  hk_pos i := Fin.elim0 i
  hk_anti i := Fin.elim0 i
  r₁ := 0
  r₂ := 0
  s := 0
  colBlock := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  rowBlock := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  hm := by simp
  hn := by simp

/-- **Counterexample at $e = 0$ for Lemma 5**: for any `m, n : ℕ` over a characteristic-zero
field `K`, `d = jnZeroData m n` satisfies `d.IsOddBlockType`, yet `jnMatrix K d = 0` and
`lieSpan K _ {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}` is not isomorphic to
`ospOneTwoSubalgebra K`. -/
theorem lemma5_zero_counterexample (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    let d := jnZeroData m n
    let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
    let _ := ofGradedAlgebra 𝒜
    let S := LieSuperalgebra.lieSpan K 𝒜
      {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}
    let _ := S.instDecomposition
    let _ := S.toLieSuperalgebra
    let _ := (ospOneTwoSubalgebra K).instDecomposition
    let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
    d.IsOddBlockType ∧ jnMatrix K d = 0 ∧
      ¬ Nonempty (subGrading 𝒜 S.toSubmodule ≃ₗₛ[K]
        subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
          (ospOneTwoSubalgebra K).toSubmodule) := by
  let d := jnZeroData m n
  have hd : d.IsOddBlockType := ⟨fun i ↦ Fin.elim0 i, rfl⟩
  have he0 : jnMatrix K d = 0 := jnMatrix_eq_zero_of_t_zero_of_s_zero K d rfl rfl
  have hE0 : jnE K d = 0 := by rw [← jnMatrix_mul_self, he0, zero_mul]
  obtain ⟨hH0, hF0⟩ := jnH_eq_zero_of_jnE_eq_zero d hE0
  have hf0 : jnOddF K d = 0 := by simp [jnOddF_def, hF0]
  refine ⟨hd, he0, fun ⟨φ⟩ ↦ ?_⟩
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hm := ospOneTwo_generators_mem K
  let hSub : (ospOneTwoSubalgebra K).toSubmodule := ⟨ospOneTwoH K, hm.2.2.2.2.2.1⟩
  let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
  let _ := ofGradedAlgebra 𝒜
  let S := LieSuperalgebra.lieSpan K 𝒜
    {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  let _ := (ospOneTwoSubalgebra K).instDecomposition
  let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
  have hle : S ≤ ⊥ := LieSuperalgebra.lieSpan_le (by
    rintro y (rfl | rfl | rfl | rfl | rfl)
    · rw [hH0]; exact LieSuperalgebra.Subalgebra.zero_mem _
    · rw [hE0]; exact LieSuperalgebra.Subalgebra.zero_mem _
    · rw [hF0]; exact LieSuperalgebra.Subalgebra.zero_mem _
    · rw [he0]; exact LieSuperalgebra.Subalgebra.zero_mem _
    · rw [hf0]; exact LieSuperalgebra.Subalgebra.zero_mem _)
  have hx0 : φ.symm hSub = 0 := by
    apply Subtype.ext
    exact (LieSuperalgebra.Subalgebra.mem_bot_iff).mp (hle (φ.symm hSub).2)
  have hh0 : hSub = 0 := by simpa using congrArg φ hx0
  have hh0' : ospOneTwoH K = 0 := congrArg Subtype.val hh0
  have hli := Fintype.linearIndependent_iff.mp (ospOneTwo_linearIndependent K)
    ![1, 0, 0, 0, 0] (by simpa [Fin.sum_univ_five] using hh0') 0
  exact one_ne_zero hli

end Lemma5AndCounterexamples

end Papers.arxiv_2510_21477
