module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifen Ma, Yanjing Sun, Xiaofei Qi,
   "Several kinds of Gaussian quantum channels related to Einstein-Podolsky-Rosen steering",
   arXiv:2511.05003 (v2), https://arxiv.org/abs/2511.05003. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05003.UnsteerableInfimum

/-!
# Gaussian Unsteerable and Maximal Unsteerable Superchannels (Section IV)

Formalization of Section IV of Ruifen Ma, Yanjing Sun, and Xiaofei Qi, *"Several kinds of
Gaussian quantum channels related to Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2`
(*Phys. Rev. A* 113, 042422 (2026)):

- **Theorem 8 (`\label{TH300}`)**: Sufficient quadratic-form condition Eq. `\eqref{N51}` for
  $A \to B$ maximal Gaussian unsteerable channels (`theorem_8_sufficient`), exact `max`
  characterization (`theorem_8_iff_repaired`), and exact `m = 0` equivalence
  (`theorem_8_iff_zero_left`).
- **Theorem 9 (`\label{TH501}`)**: Sufficient composition and matrix conditions for maximal
  Gaussian unsteerable superchannels (`theorem_9_mus_of_comp`, `theorem_9_mus_of_matrix`) and
  Gaussian unsteerable superchannels (`theorem_9_us_of_comp`, `theorem_9_us_of_matrix`), bundled
  in `theorem_9`.
- **Converse-failure remark**: Any superchannel with $A \to B$ steering-annihilating
  post-processing lies in $\mathcal{GSC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$
  (`postChannel_steeringAnnihilatingAB_imp_maxUnsteerableSuperchannel`), illustrated by
  `theorem_9_converse_counterexample`.
- **Separation example**: `section4ExampleSuperchannel` witnesses
  `maxUnsteerableABSuperchannels_ne_unsteerableABSuperchannels`.
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

/-! ### Section IV: Theorem 8 (Maximal Unsteerable Channel Characterizations) -/

private lemma channel_apply_cov_re {μ : Type*} [Fintype μ] [DecidableEq μ]
    (φ : GaussianChannel μ) (ρ : GaussianState μ) (w : μ × Fin 2 → ℂ) :
    (star w ⬝ᵥ (φ.apply ρ).cov.map Complex.ofReal *ᵥ w).re =
      (star (φ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ
        (φ.linᵀ.map Complex.ofReal *ᵥ w)).re +
      (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re := by
  have hmap : (φ.apply ρ).cov.map Complex.ofReal =
      (φ.lin * ρ.cov * φ.linᵀ).map Complex.ofReal + φ.noise.map Complex.ofReal := by
    ext p q; simp [GaussianChannel.apply_cov]
  rw [hmap, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    quadForm_mul_transpose φ.lin ρ.cov w]

/-- Exact necessary and sufficient characterization of `IsMaxUnsteerableChannelAB` on `μ ⊕ ν`
using the exact infimum `sInf_quadForm_unsteerableAB`. -/
theorem isMaxUnsteerableChannelAB_iff_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν)) :
    IsMaxUnsteerableChannelAB φ ↔
      ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            max ‖star w ⬝ᵥ (φ.lin * sympForm (μ ⊕ ν) * φ.linᵀ).map Complex.ofReal *ᵥ w‖
                ‖star w ⬝ᵥ (φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
  rw [isMaxUnsteerableChannelAB_def]
  refine ⟨fun hφ w ↦ ?_, fun hq ρ hρ ↦ ?_⟩
  · set u : (μ ⊕ ν) × Fin 2 → ℂ := φ.linᵀ.map Complex.ofReal *ᵥ w
    have hlb : ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ -
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re ≤
        sInf { r : ℝ | ∃ ρ : GaussianState (μ ⊕ ν), IsUnsteerableAB ρ ∧
          r = (star u ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ u).re } := by
      refine le_csInf ⟨_, ⟨(GaussianState.vacuum μ).prod (GaussianState.vacuum ν),
        prod_isUnsteerableAB _ _, rfl⟩⟩ ?_
      rintro r ⟨ρ, hρ, rfl⟩
      have hout := (isUnsteerableAB_iff_quadForm (φ.apply ρ)).mp (hφ ρ hρ) w
      rw [channel_apply_cov_re φ ρ w] at hout; linarith
    rw [sInf_quadForm_unsteerableAB μ ν u, ← quadForm_mul_transpose φ.lin (sympForm (μ ⊕ ν)) w,
      ← quadForm_mul_transpose φ.lin (partSympAB μ ν) w] at hlb
    linarith
  · rw [isUnsteerableAB_iff_quadForm]; intro w
    have hρ_max := le_max_quadForm_of_unsteerableAB hρ (φ.linᵀ.map Complex.ofReal *ᵥ w)
    rw [← quadForm_mul_transpose φ.lin (sympForm (μ ⊕ ν)) w,
      ← quadForm_mul_transpose φ.lin (partSympAB μ ν) w] at hρ_max
    rw [channel_apply_cov_re φ ρ w]; linarith [hq w]

/-- Sufficient quadratic-form criterion (Section IV, Eq. `\eqref{N51}`, `\label{TH300}`) on
arbitrary finite bipartite mode spaces `μ ⊕ ν`. -/
theorem isMaxUnsteerableChannelAB_of_quadForm {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (φ : GaussianChannel (μ ⊕ ν))
    (hφ : ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
          ‖star w ⬝ᵥ (φ.lin * partSympAB μ ν * φ.linᵀ).map Complex.ofReal *ᵥ w‖) :
    IsMaxUnsteerableChannelAB φ :=
  (isMaxUnsteerableChannelAB_iff_quadForm φ).mpr fun w ↦
    le_trans (hφ w) (add_le_add_right (le_max_right _ _) _)

/-- **Theorem 8 (`\label{TH300}`, sufficiency)**: Eq. `\eqref{N51}` implies
$\phi \in \mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$. -/
theorem theorem_8_sufficient (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n))
    (hφ : ∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
          ‖star w ⬝ᵥ
            (φ.lin * partSympAB (Fin m) (Fin n) * φ.linᵀ).map Complex.ofReal *ᵥ w‖) :
    φ ∈ maxUnsteerableABChannels m n :=
  (mem_maxUnsteerableABChannels_iff m n φ).mpr (isMaxUnsteerableChannelAB_of_quadForm φ hφ)

/-- **Theorem 8 (`\label{TH300}`, sharp characterization)**: exact necessary and sufficient
quadratic-form characterization of $\mathcal{GC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$. -/
theorem theorem_8_iff_repaired (m n : ℕ) (φ : GaussianChannel (Fin m ⊕ Fin n)) :
    φ ∈ maxUnsteerableABChannels m n ↔
      ∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            max ‖star w ⬝ᵥ
                  (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal *ᵥ w‖
                ‖star w ⬝ᵥ
                  (φ.lin * partSympAB (Fin m) (Fin n) * φ.linᵀ).map Complex.ofReal *ᵥ w‖ :=
  (mem_maxUnsteerableABChannels_iff m n φ).trans (isMaxUnsteerableChannelAB_iff_quadForm φ)

/-- When $m = 0$, `partSympAB (Fin 0) (Fin n) = sympForm (Fin 0 ⊕ Fin n)`, so Eq. `\eqref{N51}`
of Theorem 8 is an exact `iff`. -/
theorem theorem_8_iff_zero_left (n : ℕ) (φ : GaussianChannel (Fin 0 ⊕ Fin n)) :
    φ ∈ maxUnsteerableABChannels 0 n ↔
      ∀ w : (Fin 0 ⊕ Fin n) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (partSympAB (Fin 0) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
          (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re +
            ‖star w ⬝ᵥ
              (φ.lin * partSympAB (Fin 0) (Fin n) * φ.linᵀ).map Complex.ofReal *ᵥ w‖ := by
  have hpart : partSympAB (Fin 0) (Fin n) = sympForm (Fin 0 ⊕ Fin n) := by
    ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> first | exact Fin.elim0 i | exact Fin.elim0 k | simp
  rw [theorem_8_iff_repaired]; simp only [hpart, max_self]

/-! ### Section IV: Theorem 9 (Sufficient Conditions for Unsteerable & MUS Superchannels) -/

/-- Composition preserves $A \to B$ Gaussian unsteerable channels (telescoping identity). -/
theorem IsUnsteerableChannelAB.comp {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    {ψ φ : GaussianChannel (μ ⊕ ν)}
    (hψ : IsUnsteerableChannelAB ψ) (hφ : IsUnsteerableChannelAB φ) :
    IsUnsteerableChannelAB (ψ.comp φ) := by
  rw [isUnsteerableChannelAB_def] at hψ hφ ⊢
  rw [posSemidef_ofReal_add_I_smul_iff (ψ.comp φ).isSymm
    (skew_sub_conj (partSympAB_transpose μ ν) (ψ.comp φ).lin)]
  have hψ_q := (posSemidef_ofReal_add_I_smul_iff ψ.isSymm
    (skew_sub_conj (partSympAB_transpose μ ν) ψ.lin)).mp hψ
  have hφ_q := (posSemidef_ofReal_add_I_smul_iff φ.isSymm
    (skew_sub_conj (partSympAB_transpose μ ν) φ.lin)).mp hφ
  intro w; set J := partSympAB μ ν
  have hmap_symp : (J - (ψ.comp φ).lin * J * (ψ.comp φ).linᵀ).map Complex.ofReal =
      (J - ψ.lin * J * ψ.linᵀ).map Complex.ofReal +
        (ψ.lin * (J - φ.lin * J * φ.linᵀ) * ψ.linᵀ).map Complex.ofReal := by
    have hs : J - (ψ.comp φ).lin * J * (ψ.comp φ).linᵀ =
        (J - ψ.lin * J * ψ.linᵀ) + ψ.lin * (J - φ.lin * J * φ.linᵀ) * ψ.linᵀ := by
      rw [GaussianChannel.comp_lin, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]; abel
    rw [hs]; ext p q; simp
  have hmap_noise : (ψ.comp φ).noise.map Complex.ofReal =
      (ψ.lin * φ.noise * ψ.linᵀ).map Complex.ofReal + ψ.noise.map Complex.ofReal := by
    ext p q; simp [GaussianChannel.comp_noise]
  have hnorm_le : ‖star w ⬝ᵥ (J - (ψ.comp φ).lin * J * (ψ.comp φ).linᵀ).map Complex.ofReal *ᵥ
        w‖ ≤ ‖star w ⬝ᵥ (J - ψ.lin * J * ψ.linᵀ).map Complex.ofReal *ᵥ w‖ +
      ‖star (ψ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
        (J - φ.lin * J * φ.linᵀ).map Complex.ofReal *ᵥ (ψ.linᵀ.map Complex.ofReal *ᵥ w)‖ := by
    rw [hmap_symp, Matrix.add_mulVec, dotProduct_add,
      ← quadForm_mul_transpose ψ.lin (J - φ.lin * J * φ.linᵀ) w]; exact norm_add_le _ _
  have hre_noise : (star w ⬝ᵥ (ψ.comp φ).noise.map Complex.ofReal *ᵥ w).re =
      (star (ψ.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ
        (ψ.linᵀ.map Complex.ofReal *ᵥ w)).re +
      (star w ⬝ᵥ ψ.noise.map Complex.ofReal *ᵥ w).re := by
    rw [hmap_noise, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
      quadForm_mul_transpose ψ.lin φ.noise w]
  linarith [hψ_q w, hφ_q (ψ.linᵀ.map Complex.ofReal *ᵥ w)]

/-- Polymorphic Theorem 9(1): sequential factorization through $A \to B$ maximal unsteerable
channels implies `IsMaxUnsteerableSuperchannelAB`. -/
theorem isMaxUnsteerableSuperchannelAB_of_comp {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν))
    (hcomp : ∃ χ₁ : GaussianChannel (μ ⊕ ν), IsMaxUnsteerableChannelAB χ₁ ∧
      ∃ χ₂ : GaussianChannel (μ ⊕ ν), IsMaxUnsteerableChannelAB χ₂ ∧
        ∀ φ : GaussianChannel (μ ⊕ ν), Φ.apply φ = χ₂.comp (φ.comp χ₁)) :
    IsMaxUnsteerableSuperchannelAB Φ := by
  rw [isMaxUnsteerableSuperchannelAB_def]
  rcases hcomp with ⟨χ₁, hχ₁, χ₂, hχ₂, hΦ⟩
  intro φ hφ; rw [hΦ φ]; exact hχ₂.comp (hφ.comp hχ₁)

/-- **Theorem 9(1) (`\label{TH501}`)**: sequential factorization through maximal $A \to B$
Gaussian unsteerable channels implies $\Phi \in \mathcal{GSC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$.
-/
theorem theorem_9_mus_of_comp (m n : ℕ) (Φ : GaussianSuperchannel (Fin m ⊕ Fin n))
    (hcomp : ∃ χ₁ ∈ maxUnsteerableABChannels m n, ∃ χ₂ ∈ maxUnsteerableABChannels m n,
      ∀ φ : GaussianChannel (Fin m ⊕ Fin n), Φ.apply φ = χ₂.comp (φ.comp χ₁)) :
    Φ ∈ maxUnsteerableABSuperchannels m n := by
  rcases hcomp with ⟨χ₁, hχ₁, χ₂, hχ₂, hΦ⟩
  exact (mem_maxUnsteerableABSuperchannels_iff m n Φ).mpr
    (isMaxUnsteerableSuperchannelAB_of_comp Φ
      ⟨χ₁, (mem_maxUnsteerableABChannels_iff m n χ₁).mp hχ₁,
        χ₂, (mem_maxUnsteerableABChannels_iff m n χ₂).mp hχ₂, hΦ⟩)

/-- Polymorphic Theorem 9(2): matrix quadratic-form conditions on `(matA, matE, matY)` imply
`IsMaxUnsteerableSuperchannelAB`. -/
theorem isMaxUnsteerableSuperchannelAB_of_matrix {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν))
    (h1 : ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ Φ.matY.map Complex.ofReal *ᵥ w).re +
          ‖star w ⬝ᵥ (Φ.matA * partSympAB μ ν * Φ.matAᵀ).map Complex.ofReal *ᵥ w‖)
    (h2 : ∀ w : (μ ⊕ ν) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
        ‖star w ⬝ᵥ (timeRev (μ ⊕ ν) * Φ.matEᵀ * timeRev (μ ⊕ ν) *
          partSympAB μ ν * timeRev (μ ⊕ ν) * Φ.matE * timeRev (μ ⊕ ν)).map Complex.ofReal *ᵥ w‖) :
    IsMaxUnsteerableSuperchannelAB Φ := by
  refine isMaxUnsteerableSuperchannelAB_of_comp Φ ⟨Φ.preChannel, ?_, Φ.postChannel, ?_,
    fun φ ↦ Φ.apply_eq_comp φ⟩
  · refine isMaxUnsteerableChannelAB_of_quadForm Φ.preChannel fun w ↦ ?_
    have hn : (star w ⬝ᵥ Φ.preChannel.noise.map Complex.ofReal *ᵥ w).re = 0 := by
      rw [GaussianSuperchannel.preChannel_noise, re_dotProduct_mulVec_ofReal]; simp
    have htr : Φ.preChannel.linᵀ = timeRev (μ ⊕ ν) * Φ.matE * timeRev (μ ⊕ ν) := by
      rw [GaussianSuperchannel.preChannel_lin, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, timeRev_transpose, Matrix.mul_assoc]
    rw [hn, zero_add, htr, GaussianSuperchannel.preChannel_lin]
    simpa only [Matrix.mul_assoc] using h2 w
  · refine isMaxUnsteerableChannelAB_of_quadForm Φ.postChannel fun w ↦ ?_
    simpa [GaussianSuperchannel.postChannel_lin, GaussianSuperchannel.postChannel_noise] using h1 w

/-- **Theorem 9(2) (`\label{TH501}`)**: matrix quadratic-form conditions on `(A, E, Y)` imply
$\Phi \in \mathcal{GSC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$. -/
theorem theorem_9_mus_of_matrix (m n : ℕ) (Φ : GaussianSuperchannel (Fin m ⊕ Fin n))
    (h1 : ∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
        (star w ⬝ᵥ Φ.matY.map Complex.ofReal *ᵥ w).re +
          ‖star w ⬝ᵥ
            (Φ.matA * partSympAB (Fin m) (Fin n) * Φ.matAᵀ).map Complex.ofReal *ᵥ w‖)
    (h2 : ∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
      ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
        ‖star w ⬝ᵥ (timeRev (Fin m ⊕ Fin n) * Φ.matEᵀ * timeRev (Fin m ⊕ Fin n) *
          partSympAB (Fin m) (Fin n) * timeRev (Fin m ⊕ Fin n) * Φ.matE *
          timeRev (Fin m ⊕ Fin n)).map Complex.ofReal *ᵥ w‖) :
    Φ ∈ maxUnsteerableABSuperchannels m n :=
  (mem_maxUnsteerableABSuperchannels_iff m n Φ).mpr
    (isMaxUnsteerableSuperchannelAB_of_matrix Φ h1 h2)

/-- Polymorphic Theorem 9(3): sequential factorization through $A \to B$ Gaussian unsteerable
channels implies `IsUnsteerableSuperchannelAB`. -/
theorem isUnsteerableSuperchannelAB_of_comp {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν))
    (hcomp : ∃ χ₁ : GaussianChannel (μ ⊕ ν), IsUnsteerableChannelAB χ₁ ∧
      ∃ χ₂ : GaussianChannel (μ ⊕ ν), IsUnsteerableChannelAB χ₂ ∧
        ∀ φ : GaussianChannel (μ ⊕ ν), Φ.apply φ = χ₂.comp (φ.comp χ₁)) :
    IsUnsteerableSuperchannelAB Φ := by
  rw [isUnsteerableSuperchannelAB_def]
  rcases hcomp with ⟨χ₁, hχ₁, χ₂, hχ₂, hΦ⟩
  intro φ hφ; rw [hΦ φ]; exact hχ₂.comp (hφ.comp hχ₁)

/-- **Theorem 9(3) (`\label{TH501}`)**: sequential factorization through $A \to B$ Gaussian
unsteerable channels implies $\Phi \in \mathcal{GSC}^{(m,n)}_{\mathcal{US}(A \to B)}$. -/
theorem theorem_9_us_of_comp (m n : ℕ) (Φ : GaussianSuperchannel (Fin m ⊕ Fin n))
    (hcomp : ∃ χ₁ ∈ unsteerableABChannels m n, ∃ χ₂ ∈ unsteerableABChannels m n,
      ∀ φ : GaussianChannel (Fin m ⊕ Fin n), Φ.apply φ = χ₂.comp (φ.comp χ₁)) :
    Φ ∈ unsteerableABSuperchannels m n := by
  rcases hcomp with ⟨χ₁, hχ₁, χ₂, hχ₂, hΦ⟩
  exact (mem_unsteerableABSuperchannels_iff m n Φ).mpr
    (isUnsteerableSuperchannelAB_of_comp Φ
      ⟨χ₁, (mem_unsteerableABChannels_iff m n χ₁).mp hχ₁,
        χ₂, (mem_unsteerableABChannels_iff m n χ₂).mp hχ₂, hΦ⟩)

/-- Polymorphic Theorem 9(4): matrix LMI conditions on `(matA, matE, matY)` imply
`IsUnsteerableSuperchannelAB`. -/
theorem isUnsteerableSuperchannelAB_of_matrix {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν))
    (hA : (Φ.matY.map Complex.ofReal + Complex.I •
      (partSympAB μ ν - Φ.matA * partSympAB μ ν * Φ.matAᵀ).map Complex.ofReal).PosSemidef)
    (hE : (Complex.I •
      (partSympAB μ ν - Φ.matE * partSympAB μ ν * Φ.matEᵀ).map Complex.ofReal).PosSemidef) :
    IsUnsteerableSuperchannelAB Φ := by
  have hE_eq : Φ.matE * partSympAB μ ν * Φ.matEᵀ = partSympAB μ ν :=
    (sub_eq_zero.mp (eq_zero_of_I_smul_posSemidef
      (skew_sub_conj (partSympAB_transpose μ ν) Φ.matE) hE)).symm
  have hEt_eq : Φ.matEᵀ * partSympAB μ ν * Φ.matE = partSympAB μ ν := by
    calc Φ.matEᵀ * partSympAB μ ν * Φ.matE
        = Φ.matEᵀ * (Φ.matE * partSympAB μ ν * Φ.matEᵀ) * Φ.matE := by rw [hE_eq]
      _ = (Φ.matEᵀ * Φ.matE) * partSympAB μ ν * (Φ.matEᵀ * Φ.matE) := by
          simp only [Matrix.mul_assoc]
      _ = partSympAB μ ν := by rw [Φ.matE_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hpre_symp : Φ.preChannel.lin * partSympAB μ ν * Φ.preChannel.linᵀ = partSympAB μ ν := by
    have htr : Φ.preChannel.linᵀ = timeRev (μ ⊕ ν) * Φ.matE * timeRev (μ ⊕ ν) := by
      rw [GaussianSuperchannel.preChannel_lin, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, timeRev_transpose, Matrix.mul_assoc]
    rw [htr, GaussianSuperchannel.preChannel_lin]
    calc (timeRev (μ ⊕ ν) * Φ.matEᵀ * timeRev (μ ⊕ ν)) * partSympAB μ ν *
          (timeRev (μ ⊕ ν) * Φ.matE * timeRev (μ ⊕ ν))
        = timeRev (μ ⊕ ν) * (Φ.matEᵀ * (timeRev (μ ⊕ ν) * partSympAB μ ν * timeRev (μ ⊕ ν)) *
            Φ.matE) * timeRev (μ ⊕ ν) := by simp only [Matrix.mul_assoc]
      _ = -(timeRev (μ ⊕ ν) * (Φ.matEᵀ * partSympAB μ ν * Φ.matE) * timeRev (μ ⊕ ν)) := by
          rw [timeRev_mul_partSympAB_mul_timeRev]; simp [Matrix.mul_assoc]
      _ = partSympAB μ ν := by rw [hEt_eq, timeRev_mul_partSympAB_mul_timeRev, neg_neg]
  refine isUnsteerableSuperchannelAB_of_comp Φ ⟨Φ.preChannel, ?_, Φ.postChannel, ?_,
    fun φ ↦ Φ.apply_eq_comp φ⟩
  · rw [isUnsteerableChannelAB_def, GaussianSuperchannel.preChannel_noise, hpre_symp, sub_self]
    convert Matrix.PosSemidef.zero; ext i j; simp
  · rw [isUnsteerableChannelAB_def, GaussianSuperchannel.postChannel_lin,
      GaussianSuperchannel.postChannel_noise]
    exact hA

/-- **Theorem 9(4) (`\label{TH501}`)**: matrix LMI conditions on `(A, E, Y)` imply
$\Phi \in \mathcal{GSC}^{(m,n)}_{\mathcal{US}(A \to B)}$. -/
theorem theorem_9_us_of_matrix (m n : ℕ) (Φ : GaussianSuperchannel (Fin m ⊕ Fin n))
    (hA : (Φ.matY.map Complex.ofReal + Complex.I •
      (partSympAB (Fin m) (Fin n) - Φ.matA * partSympAB (Fin m) (Fin n) * Φ.matAᵀ).map
        Complex.ofReal).PosSemidef)
    (hE : (Complex.I • (partSympAB (Fin m) (Fin n) -
      Φ.matE * partSympAB (Fin m) (Fin n) * Φ.matEᵀ).map Complex.ofReal).PosSemidef) :
    Φ ∈ unsteerableABSuperchannels m n :=
  (mem_unsteerableABSuperchannels_iff m n Φ).mpr (isUnsteerableSuperchannelAB_of_matrix Φ hA hE)

/-- **Combined Theorem 9 (`\label{TH501}`)**: sufficient composition and matrix criteria for
$\mathcal{GSC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ (parts 1–2) and
$\mathcal{GSC}^{(m,n)}_{\mathcal{US}(A \to B)}$ (parts 3–4). -/
theorem theorem_9 (m n : ℕ) (Φ : GaussianSuperchannel (Fin m ⊕ Fin n)) :
    (((∃ χ₁ ∈ maxUnsteerableABChannels m n, ∃ χ₂ ∈ maxUnsteerableABChannels m n,
          ∀ φ, Φ.apply φ = χ₂.comp (φ.comp χ₁)) ∨
        ((∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
            ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
              (star w ⬝ᵥ Φ.matY.map Complex.ofReal *ᵥ w).re +
                ‖star w ⬝ᵥ (Φ.matA * partSympAB (Fin m) (Fin n) * Φ.matAᵀ).map
                  Complex.ofReal *ᵥ w‖) ∧
          (∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
            ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ ≤
              ‖star w ⬝ᵥ (timeRev (Fin m ⊕ Fin n) * Φ.matEᵀ * timeRev (Fin m ⊕ Fin n) *
                partSympAB (Fin m) (Fin n) * timeRev (Fin m ⊕ Fin n) * Φ.matE *
                timeRev (Fin m ⊕ Fin n)).map Complex.ofReal *ᵥ w‖))) →
        Φ ∈ maxUnsteerableABSuperchannels m n) ∧
    (((∃ χ₁ ∈ unsteerableABChannels m n, ∃ χ₂ ∈ unsteerableABChannels m n,
          ∀ φ, Φ.apply φ = χ₂.comp (φ.comp χ₁)) ∨
        ((Φ.matY.map Complex.ofReal + Complex.I •
            (partSympAB (Fin m) (Fin n) -
              Φ.matA * partSympAB (Fin m) (Fin n) * Φ.matAᵀ).map Complex.ofReal).PosSemidef ∧
          (Complex.I • (partSympAB (Fin m) (Fin n) -
            Φ.matE * partSympAB (Fin m) (Fin n) * Φ.matEᵀ).map Complex.ofReal).PosSemidef)) →
        Φ ∈ unsteerableABSuperchannels m n) :=
  ⟨fun h ↦ h.elim (theorem_9_mus_of_comp m n Φ) fun ⟨h1, h2⟩ ↦
      theorem_9_mus_of_matrix m n Φ h1 h2,
   fun h ↦ h.elim (theorem_9_us_of_comp m n Φ) fun ⟨hA, hE⟩ ↦
      theorem_9_us_of_matrix m n Φ hA hE⟩

/-! ### Section IV: Converse-Failure Remark (`L724–726`) -/

/-- If `Φ.postChannel` is $A \to B$ steering-annihilating, then `Φ` is a maximal $A \to B$
Gaussian unsteerable superchannel regardless of `Φ.preChannel`. -/
theorem isMaxUnsteerableSuperchannelAB_of_post_steeringAnnihilatingAB {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (Φ : GaussianSuperchannel (μ ⊕ ν)) (hpost : IsSteeringAnnihilatingAB Φ.postChannel) :
    IsMaxUnsteerableSuperchannelAB Φ := by
  rw [isSteeringAnnihilatingAB_def] at hpost; rw [isMaxUnsteerableSuperchannelAB_def]
  intro φ _; rw [isMaxUnsteerableChannelAB_def]; intro ρ _
  rw [Φ.apply_eq_comp φ, GaussianChannel.comp_apply]; exact hpost _

/-- **Section IV converse-failure remark**: if $\phi_{\mathrm{post}} \in
\mathcal{GC}^{(m,n)}_{\mathcal{SA}(A \to B)}$, then
$\Phi \in \mathcal{GSC}^{(m,n)}_{\mathcal{MUS}(A \to B)}$ regardless of $\phi_{\mathrm{pre}}$. -/
theorem postChannel_steeringAnnihilatingAB_imp_maxUnsteerableSuperchannel (m n : ℕ)
    (Φ : GaussianSuperchannel (Fin m ⊕ Fin n))
    (hpost : Φ.postChannel ∈ steeringAnnihilatingABChannels m n) :
    Φ ∈ maxUnsteerableABSuperchannels m n :=
  (mem_maxUnsteerableABSuperchannels_iff m n Φ).mpr
    (isMaxUnsteerableSuperchannelAB_of_post_steeringAnnihilatingAB Φ
      ((mem_steeringAnnihilatingABChannels_iff m n Φ.postChannel).mp hpost))

private def swapPhaseEquiv : (Fin 1 ⊕ Fin 1) × Fin 2 ≃ (Fin 1 ⊕ Fin 1) × Fin 2 :=
  Equiv.prodCongr (Equiv.sumComm (Fin 1) (Fin 1)) (.refl (Fin 2))

private noncomputable def swapPhaseMat :
    Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if swapPhaseEquiv p = q then 1 else 0

private lemma swapPhaseMat_symm : swapPhaseMat.IsSymm := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv]

/-- Explicit $(1+1)$-mode Gaussian superchannel with `matA = 0`, `matY = 1`, `disp = 0`, and
`matE` equal to the $A \leftrightarrow B$ mode swap, demonstrating that the converse of Theorem
9(2) fails. -/
noncomputable def converseCounterexampleSuperchannel : GaussianSuperchannel (Fin 1 ⊕ Fin 1) where
  matA := 0
  matE := swapPhaseMat
  matY := 1
  disp := 0
  isSymmY := Matrix.isSymm_one
  orthogE := by
    rw [swapPhaseMat_symm.eq]
    ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
      fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_sum_type]
  condA := by
    convert (GaussianState.vacuum (Fin 1 ⊕ Fin 1)).uncertainty using 2
    · rw [GaussianState.vacuum_cov]
    · simp
  condE := by
    have hsymp : swapPhaseMat * sympForm (Fin 1 ⊕ Fin 1) * swapPhaseMatᵀ =
        sympForm (Fin 1 ⊕ Fin 1) := by
      rw [swapPhaseMat_symm.eq]
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
        fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv, Matrix.mul_apply,
          Fintype.sum_prod_type, Fintype.sum_sum_type, omegaBlock_apply]
    rw [hsymp, sub_self]; convert Matrix.PosSemidef.zero; ext i j; simp

/-- **Converse counterexample to Theorem 9(2)**: `converseCounterexampleSuperchannel` belongs to
$\mathcal{GSC}^{(1,1)}_{\mathcal{MUS}(A \to B)}$ (since its post-processing channel prepares the
vacuum state), yet violates the second inequality of Theorem 9(2) at `w = (0, 0, 1, i)ᵀ`. -/
theorem theorem_9_converse_counterexample :
    converseCounterexampleSuperchannel ∈ maxUnsteerableABSuperchannels 1 1 ∧
      ∃ w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (timeRev (Fin 1 ⊕ Fin 1) * converseCounterexampleSuperchannel.matEᵀ *
          timeRev (Fin 1 ⊕ Fin 1) * partSympAB (Fin 1) (Fin 1) *
          timeRev (Fin 1 ⊕ Fin 1) * converseCounterexampleSuperchannel.matE *
          timeRev (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w‖ <
        ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ := by
  refine ⟨?_, ?_⟩
  · apply postChannel_steeringAnnihilatingAB_imp_maxUnsteerableSuperchannel
    rw [mem_steeringAnnihilatingABChannels_iff, isSteeringAnnihilatingAB_def]
    intro ρ
    have hcov : (converseCounterexampleSuperchannel.postChannel.apply ρ).cov =
        ((GaussianState.vacuum (Fin 1)).prod (GaussianState.vacuum (Fin 1))).cov := by
      rw [GaussianChannel.apply_cov, GaussianSuperchannel.postChannel_lin,
        GaussianSuperchannel.postChannel_noise]
      change 0 * ρ.cov * 0ᵀ + 1 = _; rw [Matrix.zero_mul, Matrix.zero_mul, zero_add]
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
        fin_cases b <;> simp
    rw [isUnsteerableAB_def, hcov, ← isUnsteerableAB_def]
    exact prod_isUnsteerableAB (GaussianState.vacuum (Fin 1)) (GaussianState.vacuum (Fin 1))
  · let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun
      | (Sum.inr _, 0) => 1 | (Sum.inr _, 1) => Complex.I | _ => 0
    refine ⟨w, ?_⟩
    have hconj : timeRev (Fin 1 ⊕ Fin 1) * converseCounterexampleSuperchannel.matEᵀ *
        timeRev (Fin 1 ⊕ Fin 1) * partSympAB (Fin 1) (Fin 1) * timeRev (Fin 1 ⊕ Fin 1) *
        converseCounterexampleSuperchannel.matE * timeRev (Fin 1 ⊕ Fin 1) =
        partSympBA (Fin 1) (Fin 1) := by
      change timeRev (Fin 1 ⊕ Fin 1) * swapPhaseMatᵀ * timeRev (Fin 1 ⊕ Fin 1) *
          partSympAB (Fin 1) (Fin 1) * timeRev (Fin 1 ⊕ Fin 1) * swapPhaseMat *
          timeRev (Fin 1 ⊕ Fin 1) = partSympBA (Fin 1) (Fin 1)
      rw [swapPhaseMat_symm.eq]
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
        fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv, Matrix.mul_apply,
          Fintype.sum_prod_type, Fintype.sum_sum_type, timeRev_apply, sigmaBlock_apply,
          omegaBlock_apply]
    have hL : star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w = 0 := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, w]
    have hR : star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w =
        (2 : ℂ) * Complex.I := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        omegaBlock_apply, w]; ring
    rw [hconj, hL, hR, norm_zero, norm_mul, Complex.norm_I, mul_one]; norm_num

/-! ### Section IV: Explicit $(1+1)$-Mode Separation Example (`L731–756`) -/

private def phase4Equiv : Fin 4 ≃ (Fin 1 ⊕ Fin 1) × Fin 2 where
  toFun
    | ⟨0, _⟩ => (Sum.inl 0, 0) | ⟨1, _⟩ => (Sum.inl 0, 1)
    | ⟨2, _⟩ => (Sum.inr 0, 0) | ⟨3, _⟩ => (Sum.inr 0, 1)
  invFun
    | (Sum.inl _, 0) => 0 | (Sum.inl _, 1) => 1
    | (Sum.inr _, 0) => 2 | (Sum.inr _, 1) => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by rcases p with ⟨i | i, a⟩ <;> fin_cases i <;> fin_cases a <;> rfl

private def fin8SumEquiv : Fin 8 ≃ Fin 4 ⊕ Fin 4 where
  toFun k := if h : k.val < 4 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 4, by omega⟩
  invFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr i => ⟨i.val + 4, by omega⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private def intBlockResidual (Y S : Matrix (Fin 4) (Fin 4) ℤ)
    (G : Matrix (Fin 8) (Fin 8) ℤ) (g : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  (Matrix.fromBlocks Y (-S) S Y).submatrix fin8SumEquiv fin8SumEquiv - g • (G * Gᵀ)

private lemma dotProduct_submatrix_equiv {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (e : κ ≃ ι) (M : Matrix ι ι R) (u v : ι → R) :
    (u ∘ e) ⬝ᵥ (M.submatrix e e) *ᵥ (v ∘ e) = u ⬝ᵥ M *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  refine (Equiv.sum_comp e fun i ↦ u i * ∑ x : κ, M i (e x) * v (e x)).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; exact Equiv.sum_comp e fun j ↦ M i j * v j

private lemma quad_nonneg_of_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : Matrix ι ι ℝ} (hSymm : Δ.IsSymm)
    (hDD : ∀ i : ι, (∑ j : ι, if i = j then 0 else |Δ i j|) ≤ Δ i i) (z : ι → ℝ) :
    0 ≤ z ⬝ᵥ Δ *ᵥ z := by
  let f : ι → ι → ℝ := fun i j ↦ if i = j then 0 else |Δ i j|
  have hf_symm : ∀ i j, f i j = f j i := fun i j ↦ by
    by_cases h : i = j <;> simp [f, h, ne_comm, hSymm.apply i j]
  have hsum : 0 ≤ ∑ i, ∑ j, (f i j * (z i ^ 2 + z j ^ 2) +
      (if i = j then 0 else 2 * (Δ i j * (z i * z j)))) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases h : i = j
    · simp [f, h]
    · simp only [f, h, ↓reduceIte]
      have h2 : 2 * |z i * z j| ≤ z i ^ 2 + z j ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
      nlinarith [abs_nonneg (Δ i j), neg_le_abs (Δ i j * (z i * z j)),
        show |Δ i j * (z i * z j)| = |Δ i j| * |z i * z j| from abs_mul _ _]
  have h1 : (∑ i, ∑ j, f i j * z i ^ 2) = ∑ i, (∑ j, f i j) * z i ^ 2 := by
    simp_rw [Finset.sum_mul]
  have h2 : (∑ i, ∑ j, f i j * z j ^ 2) = ∑ j, (∑ i, f j i) * z j ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, hf_symm]
  have h3 : (∑ i, ∑ j, (if i = j then (0 : ℝ) else 2 * (Δ i j * (z i * z j)))) =
      2 * (z ⬝ᵥ Δ *ᵥ z) - 2 * ∑ i, Δ i i * z i ^ 2 := by
    have hi : ∀ i j : ι, (if i = j then (0 : ℝ) else 2 * (Δ i j * (z i * z j))) =
        2 * (z i * (Δ i j * z j)) - if i = j then 2 * (Δ i i * z i ^ 2) else 0 := by
      intro i j; by_cases h : i = j <;> simp [h] <;> ring
    have hite : ∀ i : ι, (∑ j : ι, if i = j then 2 * (Δ i i * z i ^ 2) else 0) =
        2 * (Δ i i * z i ^ 2) := fun i ↦ by simp
    simp_rw [hi, Finset.sum_sub_distrib, hite, ← Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec]
  have hsplit : (∑ i, ∑ j, (f i j * (z i ^ 2 + z j ^ 2) +
      (if i = j then 0 else 2 * (Δ i j * (z i * z j))))) =
      (∑ i, ∑ j, f i j * z i ^ 2) + (∑ i, ∑ j, f i j * z j ^ 2) +
      (∑ i, ∑ j, (if i = j then 0 else 2 * (Δ i j * (z i * z j)))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3] at hsum
  have hdd : ∑ i, (∑ j, f i j) * z i ^ 2 ≤ ∑ i, Δ i i * z i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hDD i) (sq_nonneg (z i))
  linarith

private lemma posSemidef_smul_submatrix {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) {c : ℝ} (hc : 0 ≤ c) {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    (((c : ℂ) • H).submatrix e.symm e.symm).PosSemidef := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hH ⊢
  refine ⟨?_, fun w ↦ ?_⟩
  · ext p q
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Complex.conj_ofReal]
      using congrArg ((c : ℂ) * ·) (hH.1.apply (e.symm p) (e.symm q))
  · have hsub := dotProduct_submatrix_equiv e.symm ((c : ℂ) • H) (star (w ∘ e)) (w ∘ e)
    have hs : star (w ∘ e) ∘ e.symm = star w := by ext p; simp
    have hw' : (w ∘ e) ∘ e.symm = w := by ext p; simp
    rw [hs, hw', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hsub
    rw [hsub]; exact mul_nonneg (Complex.zero_le_real.mpr hc) (hH.2 (w ∘ e))

private lemma posSemidef_of_int_cholesky_diagDom
    {Y_Z S_Z : Matrix (Fin 4) (Fin 4) ℤ} {G_Z : Matrix (Fin 8) (Fin 8) ℤ}
    {gScale : ℤ} (hg : 0 ≤ gScale) (hY_symm : Y_Z.IsSymm) (hS_skew : S_Zᵀ = -S_Z)
    (hΔ_symm : (intBlockResidual Y_Z S_Z G_Z gScale).IsSymm)
    (hΔ_dd : ∀ i : Fin 8, (∑ j : Fin 8, if i = j then 0 else
      |intBlockResidual Y_Z S_Z G_Z gScale i j|) ≤ intBlockResidual Y_Z S_Z G_Z gScale i i) :
    ((Y_Z.map (Int.cast : ℤ → ℝ)).map Complex.ofReal +
      Complex.I • (S_Z.map (Int.cast : ℤ → ℝ)).map Complex.ofReal).PosSemidef := by
  let Yr : Matrix (Fin 4) (Fin 4) ℝ := Y_Z.map (Int.cast : ℤ → ℝ)
  let Sr : Matrix (Fin 4) (Fin 4) ℝ := S_Z.map (Int.cast : ℤ → ℝ)
  let Gr : Matrix (Fin 8) (Fin 8) ℝ := G_Z.map (Int.cast : ℤ → ℝ)
  let Rr : Matrix (Fin 8) (Fin 8) ℝ :=
    ((Matrix.fromBlocks Y_Z (-S_Z) S_Z Y_Z).submatrix fin8SumEquiv fin8SumEquiv).map
      (Int.cast : ℤ → ℝ)
  let Δr : Matrix (Fin 8) (Fin 8) ℝ := (intBlockResidual Y_Z S_Z G_Z gScale).map (Int.cast : ℤ → ℝ)
  have hYr_symm : Yr.IsSymm := by ext i j; simp [Yr, hY_symm.apply i j]
  have hSr_skew : Srᵀ = -Sr := by
    ext i j; simp only [Sr, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply]
    have hij : S_Z j i = -S_Z i j := congr_fun₂ hS_skew i j; rw [hij, Int.cast_neg]
  have hΔr_symm : Δr.IsSymm := by
    ext i j; simp only [Δr, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg Int.cast (hΔ_symm.apply i j)
  have hΔr_dd : ∀ i : Fin 8, (∑ j : Fin 8, if i = j then 0 else |Δr i j|) ≤ Δr i i := by
    intro i
    simpa only [Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_abs, Δr, Matrix.map_apply]
      using (Int.cast_le.mpr (hΔ_dd i) :
        ((∑ j : Fin 8, if i = j then 0 else |intBlockResidual Y_Z S_Z G_Z gScale i j| : ℤ) : ℝ) ≤
          (intBlockResidual Y_Z S_Z G_Z gScale i i : ℝ))
  have hR_nonneg : ∀ z : Fin 8 → ℝ, 0 ≤ z ⬝ᵥ Rr *ᵥ z := by
    intro z
    have hR_split : Rr = (gScale : ℝ) • (Gr * Grᵀ) + Δr := by
      ext i j
      simp only [Rr, Gr, Δr, intBlockResidual, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sub,
        Int.cast_mul, Int.cast_sum]
      ring
    rw [hR_split, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact add_nonneg (mul_nonneg (Int.cast_nonneg hg) (Finset.sum_nonneg fun i _ ↦
      mul_self_nonneg _)) (quad_nonneg_of_diagDom hΔr_symm hΔr_dd z)
  rw [posSemidef_ofReal_add_I_smul_iff hYr_symm hSr_skew]
  intro w
  let x : Fin 4 → ℝ := fun i ↦ (w i).re; let y : Fin 4 → ℝ := fun i ↦ (w i).im
  rw [re_dotProduct_mulVec_ofReal Yr w, dotProduct_mulVec_skew_complex hSr_skew w, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
  have hyx : y ⬝ᵥ Sr *ᵥ x = -(x ⬝ᵥ Sr *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSr_skew, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have hRr_eq : Rr = (Matrix.fromBlocks Yr (-Sr) Sr Yr).submatrix fin8SumEquiv fin8SumEquiv := by
    ext i j
    rcases hi : fin8SumEquiv i with a | a <;> rcases hj : fin8SumEquiv j with b | b <;>
      simp [Rr, Matrix.map_apply, Matrix.submatrix_apply, hi, hj, Yr, Sr]
  have hquad : ∀ t : ℝ, t = 1 ∨ t = -1 →
      (Sum.elim x (t • y) ∘ fin8SumEquiv) ⬝ᵥ Rr *ᵥ (Sum.elim x (t • y) ∘ fin8SumEquiv) =
        x ⬝ᵥ Yr *ᵥ x + y ⬝ᵥ Yr *ᵥ y - 2 * t * (x ⬝ᵥ Sr *ᵥ y) := by
    intro t ht
    have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> ring
    have helim : ∀ u₁ v₁ u₂ v₂ : Fin 4 → ℝ,
        Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := fun u₁ v₁ u₂ v₂ ↦ by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hRr_eq, dotProduct_submatrix_equiv fin8SumEquiv, Matrix.fromBlocks_mulVec, helim]
    change x ⬝ᵥ (Yr *ᵥ x + (-Sr) *ᵥ (t • y)) + (t • y) ⬝ᵥ (Sr *ᵥ x + Yr *ᵥ (t • y)) = _
    simp only [dotProduct_add, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hyx]
    linear_combination (y ⬝ᵥ Yr *ᵥ y) * ht2
  rcases abs_choice (x ⬝ᵥ Sr *ᵥ y) with ha | ha <;> rw [ha]
  · have h := hR_nonneg (Sum.elim x ((1 : ℝ) • y) ∘ fin8SumEquiv)
    rw [hquad 1 (Or.inl rfl)] at h; linarith
  · have h := hR_nonneg (Sum.elim x ((-1 : ℝ) • y) ∘ fin8SumEquiv)
    rw [hquad (-1) (Or.inr rfl)] at h; linarith

private def exAZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![170929, -942009, -609808, -108889; 1301268, 599464, 666952, -800351;
     -151061, -241749, 938864, 1130728; 441668, 1125889, -1767416, 418528]

private def exYZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5890063, -1845370, 2502275, -1763982; -1845370, 5297160, -2573896, -2759869;
     2502275, -2573896, 4270381, 944184; -1763982, -2759869, 944184, 3732230]

private def exOm2Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private def exOmBZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private def exG1Z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![240, 0, 0, 0, 0, 0, 0, 0; -77, 213, 0, 0, 0, 0, 0, 0;
     104, -83, 153, 0, 0, 0, 0, 0; -74, -156, 27, 73, 0, 0, 0, 0;
     0, -42, 28, -121, 200, 0, 0, 0; 37, 13, -102, 95, -17, 174, 0, 0;
     -32, 48, 48, -129, 50, -41, 121, 0; 7, 5, 85, -14, -107, -114, 35, 51]

private def exG2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  !![241, 0, 0, 0, 0, 0, 0, 0; -77, 215, 0, 0, 0, 0, 0, 0;
     104, -83, 155, 0, 0, 0, 0, 0; -73, -155, 27, 79, 0, 0, 0, 0;
     0, 0, 0, 0, 241, 0, 0, 0; 0, 0, 0, 0, -77, 215, 0, 0;
     0, 0, 0, 127, 104, -83, 90, 0; 0, 0, -64, 22, -73, -155, 16, 46]

/-- Post-processing linear matrix $A$ of the Section IV $(1+1)$-mode separation example
(L732–737). -/
noncomputable def section4ExampleA :
    Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  ((10 ^ 6 : ℝ)⁻¹) • (exAZ.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm

/-- Additive noise matrix $Y$ of the Section IV $(1+1)$-mode separation example (L738–743). -/
noncomputable def section4ExampleY :
    Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
  ((10 ^ 6 : ℝ)⁻¹) • (exYZ.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm

private lemma section4ExampleY_isSymm : section4ExampleY.IsSymm := by
  have h : exYZ.IsSymm := by decide
  ext p q; simp [section4ExampleY, h.apply (phase4Equiv.symm p) (phase4Equiv.symm q)]

private lemma sympForm_submatrix_phase4 :
    sympForm (Fin 1 ⊕ Fin 1) =
      (exOm2Z.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    fin_cases b <;> norm_num [phase4Equiv, exOm2Z, omegaBlock_apply]

private lemma partSympAB_submatrix_phase4 :
    partSympAB (Fin 1) (Fin 1) =
      (exOmBZ.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    fin_cases b <;> norm_num [phase4Equiv, exOmBZ, omegaBlock_apply]

private lemma submatrix_equiv_mul_submatrix {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] (e : ι ≃ κ) (M N : Matrix ι ι R) :
    (M.submatrix e.symm e.symm) * (N.submatrix e.symm e.symm) =
      (M * N).submatrix e.symm e.symm := by
  ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm fun i ↦ M (e.symm p) i * N i (e.symm q)

private lemma sub_conj_section4ExampleA (J_Z : Matrix (Fin 4) (Fin 4) ℤ) :
    (J_Z.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm -
      section4ExampleA *
        ((J_Z.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm) *
        section4ExampleAᵀ =
      ((10 ^ 12 : ℝ)⁻¹) •
        ((((10 ^ 12 : ℤ) • J_Z - exAZ * J_Z * exAZᵀ).map (Int.cast : ℤ → ℝ)).submatrix
          phase4Equiv.symm phase4Equiv.symm) := by
  have htr : ((exAZ.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm)ᵀ =
      (exAZᵀ.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm := by
    ext p q; simp
  rw [section4ExampleA, Matrix.transpose_smul, htr, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, submatrix_equiv_mul_submatrix phase4Equiv,
    submatrix_equiv_mul_submatrix phase4Equiv, smul_smul]
  ext p q
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sub, Int.cast_mul,
    Int.cast_sum]
  norm_num; ring

private lemma section4Example_condA :
    (section4ExampleY.map Complex.ofReal + Complex.I •
      (sympForm (Fin 1 ⊕ Fin 1) -
        section4ExampleA * sympForm (Fin 1 ⊕ Fin 1) * section4ExampleAᵀ).map
        Complex.ofReal).PosSemidef := by
  let Y1Z : Matrix (Fin 4) (Fin 4) ℤ := (10 ^ 6 : ℤ) • exYZ
  let S1Z : Matrix (Fin 4) (Fin 4) ℤ := (10 ^ 12 : ℤ) • exOm2Z - exAZ * exOm2Z * exAZᵀ
  have hpsd := posSemidef_of_int_cholesky_diagDom (by decide : (0 : ℤ) ≤ 10 ^ 8)
    (by decide : Y1Z.IsSymm) (by decide : S1Zᵀ = -S1Z)
    (by decide : (intBlockResidual Y1Z S1Z exG1Z (10 ^ 8)).IsSymm)
    (by decide : ∀ i : Fin 8, (∑ j : Fin 8, if i = j then 0 else
      |intBlockResidual Y1Z S1Z exG1Z (10 ^ 8) i j|) ≤ intBlockResidual Y1Z S1Z exG1Z (10 ^ 8) i i)
  convert posSemidef_smul_submatrix phase4Equiv (by norm_num : (0 : ℝ) ≤ (10 ^ 12 : ℝ)⁻¹) hpsd
    using 1
  rw [sympForm_submatrix_phase4, sub_conj_section4ExampleA, section4ExampleY]
  ext p q
  simp only [Y1Z, S1Z, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Complex.ofReal_mul]
  push_cast; norm_num; ring

private lemma section4Example_Y_add_I_partSympAB :
    (section4ExampleY.map Complex.ofReal +
      Complex.I • (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal).PosSemidef := by
  let S2Z : Matrix (Fin 4) (Fin 4) ℤ := (10 ^ 6 : ℤ) • exOmBZ
  have hpsd := posSemidef_of_int_cholesky_diagDom (by decide : (0 : ℤ) ≤ 10 ^ 2)
    (by decide : exYZ.IsSymm) (by decide : S2Zᵀ = -S2Z)
    (by decide : (intBlockResidual exYZ S2Z exG2Z (10 ^ 2)).IsSymm)
    (by decide : ∀ i : Fin 8, (∑ j : Fin 8, if i = j then 0 else
      |intBlockResidual exYZ S2Z exG2Z (10 ^ 2) i j|) ≤
        intBlockResidual exYZ S2Z exG2Z (10 ^ 2) i i)
  convert posSemidef_smul_submatrix phase4Equiv (by norm_num : (0 : ℝ) ≤ (10 ^ 6 : ℝ)⁻¹) hpsd
    using 1
  rw [partSympAB_submatrix_phase4, section4ExampleY]
  ext p q
  simp only [S2Z, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.map_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Complex.ofReal_mul]
  push_cast; ring

/-- Explicit $(1+1)$-mode Gaussian superchannel $\Phi(A, E, Y, \boldsymbol{\nu})$ from Section IV
(L731–749), with `matA = section4ExampleA`, `matE = 1`, `matY = section4ExampleY`, and
arbitrary displacement `ν`. -/
noncomputable def section4ExampleSuperchannel (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    GaussianSuperchannel (Fin 1 ⊕ Fin 1) where
  matA := section4ExampleA
  matE := 1
  matY := section4ExampleY
  disp := ν
  isSymmY := section4ExampleY_isSymm
  orthogE := by simp
  condA := section4Example_condA
  condE := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
    convert Matrix.PosSemidef.zero; ext i j; simp

@[simp] theorem section4ExampleSuperchannel_matA (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (section4ExampleSuperchannel ν).matA = section4ExampleA := by rfl

@[simp] theorem section4ExampleSuperchannel_matE (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (section4ExampleSuperchannel ν).matE = 1 := by rfl

@[simp] theorem section4ExampleSuperchannel_matY (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (section4ExampleSuperchannel ν).matY = section4ExampleY := by rfl

@[simp] theorem section4ExampleSuperchannel_disp (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    (section4ExampleSuperchannel ν).disp = ν := by rfl

/-- The Section IV superchannel belongs to $\mathcal{GSC}^{(1,1)}_{\mathcal{MUS}(A \to B)}$
(L750–755). -/
theorem section4Example_in_maxUnsteerableABSuperchannels (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    section4ExampleSuperchannel ν ∈ maxUnsteerableABSuperchannels 1 1 := by
  apply theorem_9_mus_of_matrix
  · have hquad := (posSemidef_ofReal_add_I_smul_iff section4ExampleY_isSymm
      (partSympAB_transpose (Fin 1) (Fin 1))).mp section4Example_Y_add_I_partSympAB
    intro w
    have hw := hquad w
    have hnn : 0 ≤ ‖star w ⬝ᵥ (section4ExampleA * partSympAB (Fin 1) (Fin 1) *
        section4ExampleAᵀ).map Complex.ofReal *ᵥ w‖ := norm_nonneg _
    simp only [section4ExampleSuperchannel_matY, section4ExampleSuperchannel_matA]; linarith
  · intro w
    have hid : timeRev (Fin 1 ⊕ Fin 1) * (section4ExampleSuperchannel ν).matEᵀ *
        timeRev (Fin 1 ⊕ Fin 1) * partSympAB (Fin 1) (Fin 1) * timeRev (Fin 1 ⊕ Fin 1) *
        (section4ExampleSuperchannel ν).matE * timeRev (Fin 1 ⊕ Fin 1) =
        partSympAB (Fin 1) (Fin 1) := by
      simp only [section4ExampleSuperchannel_matE, Matrix.transpose_one, Matrix.mul_one]
      calc timeRev (Fin 1 ⊕ Fin 1) * timeRev (Fin 1 ⊕ Fin 1) * partSympAB (Fin 1) (Fin 1) *
            timeRev (Fin 1 ⊕ Fin 1) * timeRev (Fin 1 ⊕ Fin 1)
          = (timeRev (Fin 1 ⊕ Fin 1) * timeRev (Fin 1 ⊕ Fin 1)) * partSympAB (Fin 1) (Fin 1) *
              (timeRev (Fin 1 ⊕ Fin 1) * timeRev (Fin 1 ⊕ Fin 1)) := by
            simp only [Matrix.mul_assoc]
        _ = partSympAB (Fin 1) (Fin 1) := by rw [timeRev_mul_self, Matrix.one_mul, Matrix.mul_one]
    rw [hid]

/-- The Section IV superchannel does not belong to $\mathcal{GSC}^{(1,1)}_{\mathcal{US}(A \to B)}$
(L753–755), witnessed on `GaussianChannel.id` at `w = (486, 397 - 221i, -315 - 21i, 662 + 138i)ᵀ`.
-/
theorem section4Example_not_in_unsteerableABSuperchannels (ν : (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ) :
    section4ExampleSuperchannel ν ∉ unsteerableABSuperchannels 1 1 := by
  intro hmem
  rw [mem_unsteerableABSuperchannels_iff, isUnsteerableSuperchannelAB_def] at hmem
  have hid_out := hmem (GaussianChannel.id (Fin 1 ⊕ Fin 1))
    (id_isUnsteerableChannelAB (Fin 1) (Fin 1))
  rw [isUnsteerableChannelAB_def] at hid_out
  have hlin : ((section4ExampleSuperchannel ν).apply (GaussianChannel.id (Fin 1 ⊕ Fin 1))).lin =
      section4ExampleA := by simp [GaussianChannel.id_lin, Matrix.mul_assoc]
  have hnoise : ((section4ExampleSuperchannel ν).apply (GaussianChannel.id (Fin 1 ⊕ Fin 1))).noise =
      section4ExampleY := by simp [GaussianChannel.id_noise]
  rw [hlin, hnoise] at hid_out
  have hq := (posSemidef_ofReal_add_I_smul_iff section4ExampleY_isSymm
    (skew_sub_conj (partSympAB_transpose (Fin 1) (Fin 1)) section4ExampleA)).mp hid_out
  let wreZ : Fin 4 → ℤ := ![486, 397, -315, 662]
  let wimZ : Fin 4 → ℤ := ![0, -221, -21, 138]
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun p ↦
    ((wreZ (phase4Equiv.symm p) : ℝ) : ℂ) + ((wimZ (phase4Equiv.symm p) : ℝ) : ℂ) * Complex.I
  have hw := hq w
  have hx : (fun p ↦ (w p).re) = (fun i ↦ (wreZ i : ℝ)) ∘ phase4Equiv.symm := by ext p; simp [w]
  have hy : (fun p ↦ (w p).im) = (fun i ↦ (wimZ i : ℝ)) ∘ phase4Equiv.symm := by ext p; simp [w]
  have hdp : ∀ (M : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → ℤ),
      ((fun i ↦ (u i : ℝ)) ∘ phase4Equiv.symm) ⬝ᵥ
        ((M.map (Int.cast : ℤ → ℝ)).submatrix phase4Equiv.symm phase4Equiv.symm) *ᵥ
        ((fun i ↦ (v i : ℝ)) ∘ phase4Equiv.symm) = ((u ⬝ᵥ M *ᵥ v : ℤ) : ℝ) := by
    intro M u v; rw [dotProduct_submatrix_equiv phase4Equiv.symm (M.map (Int.cast : ℤ → ℝ))]
    simp [dotProduct, Matrix.mulVec]
  have hre : (star w ⬝ᵥ section4ExampleY.map Complex.ofReal *ᵥ w).re =
      (10 ^ 12 : ℝ)⁻¹ * (((10 ^ 6 : ℤ) * (wreZ ⬝ᵥ exYZ *ᵥ wreZ + wimZ ⬝ᵥ exYZ *ᵥ wimZ) : ℤ) :
        ℝ) := by
    rw [re_dotProduct_mulVec_ofReal, hx, hy, section4ExampleY, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, hdp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdp]
    push_cast; norm_num; ring
  let SZ : Matrix (Fin 4) (Fin 4) ℤ := (10 ^ 12 : ℤ) • exOmBZ - exAZ * exOmBZ * exAZᵀ
  have hnorm : ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1) -
      section4ExampleA * partSympAB (Fin 1) (Fin 1) * section4ExampleAᵀ).map
        Complex.ofReal *ᵥ w‖ = (10 ^ 12 : ℝ)⁻¹ * ((2 * |wreZ ⬝ᵥ SZ *ᵥ wimZ| : ℤ) : ℝ) := by
    rw [dotProduct_mulVec_skew_complex
      (skew_sub_conj (partSympAB_transpose (Fin 1) (Fin 1)) section4ExampleA),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      Nat.abs_ofNat, partSympAB_submatrix_phase4, sub_conj_section4ExampleA, hx, hy,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdp, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (10 ^ 12 : ℝ)⁻¹), Int.cast_mul, Int.cast_abs]
    simp only [Int.cast_ofNat]; ring
  rw [hre, hnorm] at hw
  have hltR : (((10 ^ 6 : ℤ) * (wreZ ⬝ᵥ exYZ *ᵥ wreZ + wimZ ⬝ᵥ exYZ *ᵥ wimZ) : ℤ) : ℝ) <
      ((2 * |wreZ ⬝ᵥ SZ *ᵥ wimZ| : ℤ) : ℝ) :=
    Int.cast_lt.mpr (by decide : (10 ^ 6 : ℤ) * (wreZ ⬝ᵥ exYZ *ᵥ wreZ + wimZ ⬝ᵥ exYZ *ᵥ wimZ) <
      2 * |wreZ ⬝ᵥ SZ *ᵥ wimZ|)
  linarith [mul_lt_mul_of_pos_left hltR (by norm_num : (0 : ℝ) < (10 ^ 12 : ℝ)⁻¹)]

/-- **Section IV separation theorem (L729–756)**: there exists a $(1+1)$-mode maximal Gaussian
unsteerable superchannel that is not a Gaussian unsteerable superchannel. -/
theorem theorem_section4_separation :
    ∃ Φ ∈ maxUnsteerableABSuperchannels 1 1, Φ ∉ unsteerableABSuperchannels 1 1 :=
  ⟨section4ExampleSuperchannel 0,
    section4Example_in_maxUnsteerableABSuperchannels 0,
    section4Example_not_in_unsteerableABSuperchannels 0⟩

/-- **Section IV set inequality (L756)**:
$\mathcal{GSC}^{(1,1)}_{\mathcal{MUS}(A \to B)} \ne \mathcal{GSC}^{(1,1)}_{\mathcal{US}(A \to B)}$.
-/
theorem maxUnsteerableABSuperchannels_ne_unsteerableABSuperchannels :
    maxUnsteerableABSuperchannels 1 1 ≠ unsteerableABSuperchannels 1 1 := by
  intro heq
  exact section4Example_not_in_unsteerableABSuperchannels 0
    (heq ▸ section4Example_in_maxUnsteerableABSuperchannels 0)

/-! ### Section IV: Full Converse Counterexample and Non-Trivial Theorem 9(4) Witness -/

private lemma norm_quadForm_sympForm_le_re_one {μ : Type*} [Fintype μ] [DecidableEq μ]
    (w : μ × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖ ≤
      (star w ⬝ᵥ (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ).map Complex.ofReal *ᵥ w).re := by
  have hvac := (GaussianState.vacuum μ).uncertainty
  rw [GaussianState.vacuum_cov] at hvac
  exact (posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_one (sympForm_transpose μ)).mp hvac w

private lemma norm_quadForm_partSympAB_le_re_one {μ ν : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (w : (μ ⊕ ν) × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (partSympAB μ ν).map Complex.ofReal *ᵥ w‖ ≤
      (star w ⬝ᵥ (1 : Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ).map Complex.ofReal *ᵥ
        w).re := by
  have hprod := (isUnsteerableAB_iff_quadForm
    ((GaussianState.vacuum μ).prod (GaussianState.vacuum ν))).mp
    (prod_isUnsteerableAB (GaussianState.vacuum μ) (GaussianState.vacuum ν)) w
  have hcov : ((GaussianState.vacuum μ).prod (GaussianState.vacuum ν)).cov = 1 := by
    ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [Matrix.one_apply]
  rwa [hcov] at hprod

private lemma map_ofReal_smul {ι : Type*} (c : ℝ) (M : Matrix ι ι ℝ) :
    (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by
  ext p q; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

private lemma sub_half_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M - ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) * M * ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))ᵀ =
      (3 / 4 : ℝ) • M := by
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma re_quadForm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (w : ι → ℂ) :
    (star w ⬝ᵥ (c • (1 : Matrix ι ι ℝ)).map Complex.ofReal *ᵥ w).re =
      c * (star w ⬝ᵥ (1 : Matrix ι ι ℝ).map Complex.ofReal *ᵥ w).re := by
  rw [map_ofReal_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma re_quadForm_one_eq_sum_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℂ) :
    (star w ⬝ᵥ (1 : Matrix ι ι ℝ).map Complex.ofReal *ᵥ w).re = ∑ p : ι, ‖w p‖ ^ 2 := by
  rw [re_dotProduct_mulVec_ofReal, Matrix.one_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

private lemma posSemidef_smul_one_add_I_smul_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (C : ℝ)
    (hC : ∑ p : ι, ∑ q : ι, |B p q| ≤ C) :
    ((C • (1 : Matrix ι ι ℝ)).map Complex.ofReal +
      Complex.I • B.map Complex.ofReal).PosSemidef := by
  have hsymm : (C • (1 : Matrix ι ι ℝ)).IsSymm := by
    ext p q; simp [Matrix.one_apply, eq_comm]
  rw [posSemidef_ofReal_add_I_smul_iff hsymm hB]
  intro w
  rw [re_quadForm_smul_one, re_quadForm_one_eq_sum_norm_sq]
  set S : ℝ := ∑ r : ι, ‖w r‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hle1 : ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ ≤
      ∑ p : ι, ∑ q : ι, |B p q| * (‖w p‖ * ‖w q‖) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hle2 : ∑ p : ι, ∑ q : ι, |B p q| * (‖w p‖ * ‖w q‖) ≤
      (∑ p : ι, ∑ q : ι, |B p q|) * S := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hp : ‖w p‖ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun r ↦ ‖w r‖ ^ 2) (fun r _ ↦ sq_nonneg _) (Finset.mem_univ p)
    have hq : ‖w q‖ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun r ↦ ‖w r‖ ^ 2) (fun r _ ↦ sq_nonneg _) (Finset.mem_univ q)
    nlinarith [sq_nonneg (‖w p‖ - ‖w q‖)]
  exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right hC hS))

private noncomputable def mkScalarNoiseChannel
    (K : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ) :
    GaussianChannel (Fin 1 ⊕ Fin 1) where
  lin := K
  noise := (∑ p, ∑ q, |(sympForm (Fin 1 ⊕ Fin 1) -
    K * sympForm (Fin 1 ⊕ Fin 1) * Kᵀ) p q|) • (1 : Matrix _ _ ℝ)
  disp := 0
  isSymm := by ext p q; simp [Matrix.one_apply, eq_comm]
  completePos := posSemidef_smul_one_add_I_smul_of_bound
    (skew_sub_conj (sympForm_transpose (Fin 1 ⊕ Fin 1)) K) _ le_rfl

private noncomputable def mkZeroLinChannel (c : ℝ) (hc : 1 ≤ c) :
    GaussianChannel (Fin 1 ⊕ Fin 1) where
  lin := 0
  noise := c • 1
  disp := 0
  isSymm := by ext p q; simp [Matrix.one_apply, eq_comm]
  completePos := by
    rw [Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      posSemidef_ofReal_add_I_smul_iff (by ext p q; simp [Matrix.one_apply, eq_comm])
        (sympForm_transpose (Fin 1 ⊕ Fin 1))]
    intro w
    rw [re_quadForm_smul_one]
    have h1 := norm_quadForm_sympForm_le_re_one w
    have hnn : 0 ≤ (star w ⬝ᵥ (1 : Matrix _ _ ℝ).map Complex.ofReal *ᵥ w).re :=
      (norm_nonneg _).trans h1
    nlinarith

private noncomputable def mkIdLinChannel (c : ℝ) (hc : 0 ≤ c) :
    GaussianChannel (Fin 1 ⊕ Fin 1) where
  lin := 1
  noise := c • 1
  disp := 0
  isSymm := by ext p q; simp [Matrix.one_apply, eq_comm]
  completePos := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self,
      posSemidef_ofReal_add_I_smul_iff (by ext p q; simp [Matrix.one_apply, eq_comm])
        (by rw [Matrix.transpose_zero, neg_zero])]
    intro w
    rw [re_quadForm_smul_one, re_quadForm_one_eq_sum_norm_sq]
    have hz : (0 : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ).map
        Complex.ofReal = 0 := by ext p q; simp
    rw [hz, Matrix.zero_mulVec, dotProduct_zero, norm_zero]
    exact mul_nonneg hc (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)

private lemma timeRev_mul_swapPhaseMat_mul_timeRev :
    timeRev (Fin 1 ⊕ Fin 1) * swapPhaseMatᵀ * timeRev (Fin 1 ⊕ Fin 1) = swapPhaseMat := by
  rw [swapPhaseMat_symm.eq]
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, timeRev_apply, sigmaBlock_apply]

private lemma swapPhaseMat_mul_sympForm :
    swapPhaseMat * sympForm (Fin 1 ⊕ Fin 1) * swapPhaseMatᵀ = sympForm (Fin 1 ⊕ Fin 1) := by
  rw [swapPhaseMat_symm.eq]
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, omegaBlock_apply]

private lemma swapPhaseMat_mul_partSympAB :
    swapPhaseMat * partSympAB (Fin 1) (Fin 1) * swapPhaseMatᵀ = partSympBA (Fin 1) (Fin 1) := by
  rw [swapPhaseMat_symm.eq]
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases a <;>
    fin_cases b <;> simp [swapPhaseMat, swapPhaseEquiv, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, omegaBlock_apply]

private lemma mul_single_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (a b i j : ι) :
    (A * Matrix.single a b (1 : ℝ) * B) i j = A i a * B b j := by
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  have hinner : ∀ x : ι, (∑ k : ι, if a = k ∧ b = x then A i k else 0) =
      if b = x then A i a else 0 := by
    intro x
    by_cases hbx : b = x
    · subst hbx; simp
    · simp [hbx]
  simp_rw [hinner]
  simp

/-- Explicit $(1+1)$-mode Gaussian superchannel with `matA = (1 / 2) • 1`, `matE = swapPhaseMat`,
`matY = 2 • 1`, and `disp = 0`, simultaneously refuting the converses of both Theorem 9(1) and
Theorem 9(2). -/
noncomputable def converseCounterexampleFull : GaussianSuperchannel (Fin 1 ⊕ Fin 1) where
  matA := (1 / 2 : ℝ) • 1
  matE := swapPhaseMat
  matY := (2 : ℝ) • 1
  disp := 0
  isSymmY := by ext p q; simp [Matrix.one_apply, eq_comm]
  orthogE := converseCounterexampleSuperchannel.orthogE
  condA := by
    rw [sub_half_conj, posSemidef_ofReal_add_I_smul_iff (by ext p q; simp [Matrix.one_apply,
      eq_comm])
      (by rw [Matrix.transpose_smul, sympForm_transpose, smul_neg])]
    intro w
    rw [map_ofReal_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      re_quadForm_smul_one]
    have h1 := norm_quadForm_sympForm_le_re_one w
    have hnn : 0 ≤ (star w ⬝ᵥ (1 : Matrix _ _ ℝ).map Complex.ofReal *ᵥ w).re :=
      (norm_nonneg _).trans h1
    linarith
  condE := converseCounterexampleSuperchannel.condE

@[simp] theorem converseCounterexampleFull_matA :
    converseCounterexampleFull.matA = (1 / 2 : ℝ) • 1 := by rfl

@[simp] theorem converseCounterexampleFull_matY :
    converseCounterexampleFull.matY = (2 : ℝ) • 1 := by rfl

@[simp] theorem converseCounterexampleFull_disp :
    converseCounterexampleFull.disp = 0 := by rfl

private lemma converseCounterexampleFull_matE_eq :
    converseCounterexampleFull.matE = swapPhaseMat := by rfl

/-- **Full converse counterexample to Theorem 9(1) and Theorem 9(2)**:
`converseCounterexampleFull` lies in $\mathcal{GSC}^{(1,1)}_{\mathcal{MUS}(A \to B)}$, yet admits
no factorization $\chi_2 \circ (\cdot) \circ \chi_1$ with $\chi_1, \chi_2 \in
\mathcal{GC}^{(1,1)}_{\mathcal{MUS}(A \to B)}$ and violates the second matrix inequality of
Theorem 9(2). -/
theorem theorem_9_converse_both_false :
    converseCounterexampleFull ∈ maxUnsteerableABSuperchannels 1 1 ∧
      ¬ (∃ χ₁ ∈ maxUnsteerableABChannels 1 1, ∃ χ₂ ∈ maxUnsteerableABChannels 1 1,
        ∀ φ : GaussianChannel (Fin 1 ⊕ Fin 1),
          converseCounterexampleFull.apply φ = χ₂.comp (φ.comp χ₁)) ∧
      ∃ w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ,
        ‖star w ⬝ᵥ (timeRev (Fin 1 ⊕ Fin 1) * converseCounterexampleFull.matEᵀ *
          timeRev (Fin 1 ⊕ Fin 1) * partSympAB (Fin 1) (Fin 1) *
          timeRev (Fin 1 ⊕ Fin 1) * converseCounterexampleFull.matE *
          timeRev (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w‖ <
        ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w‖ := by
  refine ⟨?_, ?_, theorem_9_converse_counterexample.2⟩
  · apply postChannel_steeringAnnihilatingAB_imp_maxUnsteerableSuperchannel
    rw [mem_steeringAnnihilatingABChannels_iff, isSteeringAnnihilatingAB_def]
    intro ρ
    rw [isUnsteerableAB_iff_quadForm]
    intro w
    rw [channel_apply_cov_re, GaussianSuperchannel.postChannel_noise,
      converseCounterexampleFull_matY, re_quadForm_smul_one]
    have hρ_nn : 0 ≤ (star (converseCounterexampleFull.postChannel.linᵀ.map Complex.ofReal *ᵥ w) ⬝ᵥ
        ρ.cov.map Complex.ofReal *ᵥ
        (converseCounterexampleFull.postChannel.linᵀ.map Complex.ofReal *ᵥ w)).re := by
      rw [re_dotProduct_mulVec_ofReal]
      exact add_nonneg (ρ.cov_posSemidef.dotProduct_mulVec_nonneg _)
        (ρ.cov_posSemidef.dotProduct_mulVec_nonneg _)
    have h1 := norm_quadForm_partSympAB_le_re_one w
    have hnn : 0 ≤ (star w ⬝ᵥ (1 : Matrix _ _ ℝ).map Complex.ofReal *ᵥ w).re :=
      (norm_nonneg _).trans h1
    linarith
  · rintro ⟨χ₁, hχ₁, χ₂, _, hΦ⟩
    have hlin : ∀ K : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ,
        (1 / 2 : ℝ) • (K * swapPhaseMat) = χ₂.lin * K * χ₁.lin := by
      intro K
      have h := congrArg GaussianChannel.lin (hΦ (mkScalarNoiseChannel K))
      simp only [GaussianSuperchannel.apply_lin, converseCounterexampleFull_matA,
        converseCounterexampleFull_matE_eq, GaussianChannel.comp_lin, mkScalarNoiseChannel,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc] at h
      rw [← Matrix.mul_assoc (timeRev (Fin 1 ⊕ Fin 1)),
        timeRev_mul_swapPhaseMat_mul_timeRev, ← Matrix.mul_assoc] at h
      exact h
    have hentry : ∀ a b i j : (Fin 1 ⊕ Fin 1) × Fin 2,
        (1 / 2 : ℝ) * ((1 : Matrix _ _ ℝ) i a * swapPhaseMat b j) = χ₂.lin i a * χ₁.lin b j := by
      intro a b i j
      have h := congr_fun₂ (hlin (Matrix.single a b 1)) i j
      have hL : ((1 / 2 : ℝ) • (Matrix.single a b (1 : ℝ) * swapPhaseMat)) i j =
          (1 / 2 : ℝ) * ((1 : Matrix _ _ ℝ) i a * swapPhaseMat b j) := by
        rw [Matrix.smul_apply, smul_eq_mul, ← Matrix.one_mul (Matrix.single a b (1 : ℝ)),
          mul_single_mul_apply]
      rw [hL, mul_single_mul_apply] at h
      exact h
    let b₀ : (Fin 1 ⊕ Fin 1) × Fin 2 := (Sum.inl 0, 0)
    let j₀ : (Fin 1 ⊕ Fin 1) × Fin 2 := (Sum.inr 0, 0)
    have hP0 : swapPhaseMat b₀ j₀ = 1 := by simp [swapPhaseMat, swapPhaseEquiv, b₀, j₀]
    have hdiag0 : χ₂.lin b₀ b₀ * χ₁.lin b₀ j₀ = 1 / 2 := by
      have h := hentry b₀ b₀ b₀ j₀
      rw [hP0, Matrix.one_apply_eq, mul_one, mul_one] at h
      exact h.symm
    have hχ₁0 : χ₁.lin b₀ j₀ ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hdiag0; norm_num at hdiag0
    set c : ℝ := (1 / 2 : ℝ) / χ₁.lin b₀ j₀
    have hc_ne : c ≠ 0 := div_ne_zero (by norm_num) hχ₁0
    have hχ₂_eq : χ₂.lin = c • 1 := by
      ext i a
      have h := hentry a b₀ i j₀
      rw [hP0, mul_one] at h
      by_cases hia : i = a
      · subst hia
        rw [Matrix.one_apply_eq, mul_one] at h
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact eq_div_of_mul_eq hχ₁0 h.symm
      · rw [Matrix.one_apply_ne hia, mul_zero] at h
        rw [Matrix.smul_apply, Matrix.one_apply_ne hia, smul_eq_mul, mul_zero]
        exact (mul_eq_zero.mp h.symm).resolve_right hχ₁0
    have hχ₁_eq : χ₁.lin = (1 / (2 * c)) • swapPhaseMat := by
      ext b j
      have h := hentry b₀ b b₀ j
      rw [hχ₂_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul] at h
      rw [Matrix.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hc_ne
      calc c * χ₁.lin b j = (1 / 2 : ℝ) * swapPhaseMat b j := h.symm
        _ = c * (1 / (2 * c) * swapPhaseMat b j) := by field_simp [hc_ne]
    have hnoise_eq : ∀ φ : GaussianChannel (Fin 1 ⊕ Fin 1),
        (1 / 4 : ℝ) • φ.noise + (2 : ℝ) • 1 =
          c ^ 2 • (φ.lin * χ₁.noise * φ.linᵀ + φ.noise) + χ₂.noise := by
      intro φ
      have h := congrArg GaussianChannel.noise (hΦ φ)
      simp only [GaussianSuperchannel.apply_noise, converseCounterexampleFull_matA,
        converseCounterexampleFull_matY, GaussianChannel.comp_noise, hχ₂_eq,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul] at h
      have h14 : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [h14, ← sq] at h
      exact h
    have hφ0 := hnoise_eq (mkZeroLinChannel 2 (by norm_num))
    have hφ1 := hnoise_eq (mkIdLinChannel 2 (by norm_num))
    have hφ2 := hnoise_eq (mkZeroLinChannel 3 (by norm_num))
    simp only [mkZeroLinChannel, mkIdLinChannel, Matrix.zero_mul, zero_add,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hφ0 hφ1 hφ2
    have hχ₁_noise : χ₁.noise = 0 := by
      have hsub : c ^ 2 • χ₁.noise = 0 := by
        have heq := hφ0.symm.trans hφ1
        rw [smul_add] at heq
        ext p q
        have hij := congr_fun₂ heq p q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        linarith
      ext p q
      have hij := congr_fun₂ hsub p q
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      exact (mul_eq_zero.mp hij).resolve_left (pow_ne_zero 2 hc_ne)
    have hc_sq : c ^ 2 = 1 / 4 := by
      have h0 := congr_fun₂ hφ0 b₀ b₀
      have h2 := congr_fun₂ hφ2 b₀ b₀
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h0 h2
      linarith
    have hscale : (1 / (2 * c)) ^ 2 = 1 := by
      rw [div_pow, one_pow, mul_pow, hc_sq]; norm_num
    have hsymp1 : χ₁.lin * sympForm (Fin 1 ⊕ Fin 1) * χ₁.linᵀ = sympForm (Fin 1 ⊕ Fin 1) := by
      rw [hχ₁_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, ← sq, hscale, one_smul, swapPhaseMat_mul_sympForm]
    have hpart1 : χ₁.lin * partSympAB (Fin 1) (Fin 1) * χ₁.linᵀ = partSympBA (Fin 1) (Fin 1) := by
      rw [hχ₁_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, ← sq, hscale, one_smul, swapPhaseMat_mul_partSympAB]
    let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun
      | (Sum.inl _, 0) => 1
      | (Sum.inl _, 1) => -Complex.I
      | (Sum.inr _, 0) => 2
      | (Sum.inr _, 1) => 2 * Complex.I
    have hq := (theorem_8_iff_repaired 1 1 χ₁).mp hχ₁ w
    rw [hχ₁_noise, hsymp1, hpart1] at hq
    have hAB : star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w =
        (8 : ℂ) * Complex.I := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        omegaBlock_apply, map_ofNat, w]; ring
    have hBA : star w ⬝ᵥ (partSympBA (Fin 1) (Fin 1)).map Complex.ofReal *ᵥ w =
        -(2 : ℂ) * Complex.I := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        omegaBlock_apply, map_ofNat, w]; ring
    have hΩ : star w ⬝ᵥ (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal *ᵥ w =
        (6 : ℂ) * Complex.I := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        omegaBlock_apply, map_ofNat, w]; ring
    have h0 : (star w ⬝ᵥ (0 : Matrix _ _ ℝ).map Complex.ofReal *ᵥ w).re = 0 := by simp
    rw [hAB, hBA, hΩ, h0, zero_add] at hq
    have hn8 : ‖(8 : ℂ) * Complex.I‖ = 8 := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
    have hn6 : ‖(6 : ℂ) * Complex.I‖ = 6 := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
    have hn2 : ‖-(2 : ℂ) * Complex.I‖ = 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg]; norm_num
    rw [hn8, hn6, hn2] at hq
    norm_num at hq

/-- **Non-trivial witness for Theorem 9(4) and Theorem 9(3)**: the $(1+1)$-mode Gaussian
superchannel with `matA = (1 / 2) • 1`, `matE = 1`, `matY = (3 / 4) • 1`, and `disp = 0` is not
the identity superchannel, satisfies both LMI hypotheses of `theorem_9_us_of_matrix`, and belongs
to $\mathcal{GSC}^{(1,1)}_{\mathcal{US}(A \to B)}$. -/
theorem theorem_9_us_nontrivial_witness :
    ∃ Φ : GaussianSuperchannel (Fin 1 ⊕ Fin 1),
      Φ ≠ GaussianSuperchannel.id (Fin 1 ⊕ Fin 1) ∧
      (Φ.matY.map Complex.ofReal + Complex.I •
        (partSympAB (Fin 1) (Fin 1) -
          Φ.matA * partSympAB (Fin 1) (Fin 1) * Φ.matAᵀ).map Complex.ofReal).PosSemidef ∧
      (Complex.I • (partSympAB (Fin 1) (Fin 1) -
        Φ.matE * partSympAB (Fin 1) (Fin 1) * Φ.matEᵀ).map Complex.ofReal).PosSemidef ∧
      Φ ∈ unsteerableABSuperchannels 1 1 := by
  let Φ : GaussianSuperchannel (Fin 1 ⊕ Fin 1) :=
    { matA := (1 / 2 : ℝ) • 1
      matE := 1
      matY := (3 / 4 : ℝ) • 1
      disp := 0
      isSymmY := by ext p q; simp [Matrix.one_apply, eq_comm]
      orthogE := by simp
      condA := by
        rw [sub_half_conj, posSemidef_ofReal_add_I_smul_iff
          (by ext p q; simp [Matrix.one_apply, eq_comm])
          (by rw [Matrix.transpose_smul, sympForm_transpose, smul_neg])]
        intro w
        rw [map_ofReal_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
          re_quadForm_smul_one]
        linarith [norm_quadForm_sympForm_le_re_one w]
      condE := by
        rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
        convert Matrix.PosSemidef.zero; ext i j; simp }
  have hne : Φ ≠ GaussianSuperchannel.id (Fin 1 ⊕ Fin 1) := by
    intro h
    have hA := congrArg (fun Ψ ↦ Ψ.matA (Sum.inl 0, 0) (Sum.inl 0, 0)) h
    simp [Φ] at hA
  have hA : (Φ.matY.map Complex.ofReal + Complex.I •
      (partSympAB (Fin 1) (Fin 1) -
        Φ.matA * partSympAB (Fin 1) (Fin 1) * Φ.matAᵀ).map Complex.ofReal).PosSemidef := by
    change (((3 / 4 : ℝ) • (1 : Matrix _ _ ℝ)).map Complex.ofReal + Complex.I •
      (partSympAB (Fin 1) (Fin 1) - ((1 / 2 : ℝ) • (1 : Matrix _ _ ℝ)) *
        partSympAB (Fin 1) (Fin 1) * ((1 / 2 : ℝ) • (1 : Matrix _ _ ℝ))ᵀ).map
        Complex.ofReal).PosSemidef
    rw [sub_half_conj, posSemidef_ofReal_add_I_smul_iff
      (by ext p q; simp [Matrix.one_apply, eq_comm])
      (by rw [Matrix.transpose_smul, partSympAB_transpose, smul_neg])]
    intro w
    rw [map_ofReal_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      re_quadForm_smul_one]
    linarith [norm_quadForm_partSympAB_le_re_one w]
  have hE : (Complex.I • (partSympAB (Fin 1) (Fin 1) -
      Φ.matE * partSympAB (Fin 1) (Fin 1) * Φ.matEᵀ).map Complex.ofReal).PosSemidef := by
    change (Complex.I • (partSympAB (Fin 1) (Fin 1) -
      (1 : Matrix _ _ ℝ) * partSympAB (Fin 1) (Fin 1) * (1 : Matrix _ _ ℝ)ᵀ).map
      Complex.ofReal).PosSemidef
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, sub_self]
    convert Matrix.PosSemidef.zero; ext i j; simp
  exact ⟨Φ, hne, hA, hE, theorem_9_us_of_matrix 1 1 Φ hA hE⟩

end

end Papers.arxiv_2511_05003
