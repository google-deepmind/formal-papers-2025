module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.ConfluentVandermondeExt
public import PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Appendix Polynomials, Fourier Cosine Sums, and Circular Shift `4`-Vectors

Formalizes the centered Laurent coefficient polynomials from Subsection 4.2.1
(`\label{sec:pair-cor}`, lines 1050–1082) together with the pair-correlation polynomials,
multinomial denominators, Fourier cosine expansions, and circular shift `4`-vectors `\epsilon^j`
and `\gamma(y)` for `\beta = 16` and `M \in \{4, 5, 6\}` from the Appendix (Cases I–III, lines
1417–1565) of Christopher D. Sinclair and Jonathan M. Wells, *Hyperpfaffian Correlations for
Beta-Ensembles: Beta an Even Square Integer* (`arXiv:2509.05487v2`). The exact degree-`4`
hyperpfaffian evaluations `(M - 2)! \cdot \mathrm{PF}(\gamma(y)) = r(y)` are proved in
`Papers.arxiv-2509.05487.AppendixHyperpfaffian`.

## Main declarations

* `Papers.«arxiv-2509.05487».pairLaurentCoeffPoly`, `Papers.«arxiv-2509.05487».pairLaurentCoeff`,
  `Papers.«arxiv-2509.05487».pairLaurentCoeffPoly_neg`,
  `Papers.«arxiv-2509.05487».pairLaurentCoeffPoly_eq_zero_of_lt`,
  `Papers.«arxiv-2509.05487».laurent_sub_pow_eq_sum_pairLaurentCoeffPoly`: centered Laurent
  coefficient polynomials `b_j(y)` of `(x + x^{-1} - y)^\beta`, symmetries, and Laurent expansion.
* `Papers.«arxiv-2509.05487».multinomial_fin_four_eight`,
  `Papers.«arxiv-2509.05487».multinomial_fin_five_eight`,
  `Papers.«arxiv-2509.05487».multinomial_fin_six_eight`: multinomial denominators for `M = 4,5,6`.
* `Papers.«arxiv-2509.05487».appendixPolyM4`, `Papers.«arxiv-2509.05487».appendixPolyM5`,
  `Papers.«arxiv-2509.05487».appendixPolyM6`, `Papers.«arxiv-2509.05487».appendixFourierM4`,
  `Papers.«arxiv-2509.05487».appendixFourierM5`, `Papers.«arxiv-2509.05487».appendixFourierM6`,
  `Papers.«arxiv-2509.05487».appendixPolyM4_two_cos`,
  `Papers.«arxiv-2509.05487».appendixPolyM5_two_cos`,
  `Papers.«arxiv-2509.05487».appendixPolyM6_two_cos`: polynomials `r(y)` (degrees `32, 48, 64`) and
  exact Fourier cosine expansions `r(2 \cos \theta)`.
* `Papers.«arxiv-2509.05487».circularShiftFourVec`,
  `Papers.«arxiv-2509.05487».appendixGammaFourVec`: shift `4`-vectors `\epsilon^j` and
  `\gamma(y) = \sum_j b_j(y) \epsilon^j`.

## Source correspondence & errata

* Subsec. 4.2–4.2.1 (lines 1018–1078) and Appendix Cases I–III (lines 1437–1564) of
  `arXiv:2509.05487v2`. No source discrepancies for the formulas formalized in this module.
-/

namespace Papers.arxiv_2509_05487

private def factPure : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factPure n

private theorem factPure_eq_factorial : ∀ n : ℕ, factPure n = n.factorial
  | 0 => rfl
  | n + 1 => by rw [factPure, Nat.factorial_succ, factPure_eq_factorial n]

private def polyAddList : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAddList xs ys

private def polyScaleList (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (s * x) :: polyScaleList s xs

private def chebCList : ℕ → List ℤ
  | 0 => [2]
  | 1 => [0, 1]
  | n + 2 => polyAddList (0 :: chebCList (n + 1)) (polyScaleList (-1) (chebCList n))

private def fourierBuildAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, h :: hs => polyAddList (polyScaleList h (chebCList (2 * k))) (fourierBuildAux (k + 1) hs)

private def fourierPolyList (c0 : ℤ) (hs : List ℤ) : List ℤ :=
  polyAddList [c0] (fourierBuildAux 1 hs)

private def interleaveZero : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: cs => c :: 0 :: interleaveZero cs

private def m4EvenCoeffs : List ℤ :=
  [4465830320120, -18426562452480, 35720422982400, -43095224972800, 36816650270400,
   -21738014538240, 12661736447360, -2292869779200, 2436174140400, 254763308800, 215207952960,
   23874264960, 5071284400, 268195200, 22994400, 320320, 12870]

private def m4HalfFourier : List ℤ :=
  [106883301744460800, 79240605384096000, 48032744183424000, 23740162508462400,
   9527590608307200, 3088052288006400, 802400556672000, 165657529323000, 26841081646080,
   3365544349440, 319448263680, 22499547200, 1115212800, 38987520, 732160, 12870]

private def m5EvenCoeffs : List ℤ :=
  [17725775603742191700, 1003927326173995766400, 4575147589326263320800, -5002967022288185396160,
   -10152703343080717178760, 17996708682478726200000, -5679307289719178715600,
   -8019052421829687295200, 9104214857906943776430, -3557317781523015544320, -116898029205563548800,
   742339143220330656000, -347152302588287196000, 72058305100576354560, 1140384068909616960,
   -4467019703704272000, 1380760795798827300, -150541961420822400, 8316664938822240,
   3582382328965440, -309243642107400, 47238601924800, 1017078519600, -26726150880, 9465511770]

private def m5HalfFourier : List ℤ :=
  [232863685210262377896768000, 196142646688117454259792000, 147295625115999702019392000,
   98560383048046480691988000, 58715768609616029491008000, 31108203350335858192617600,
   14637741118485905435558400, 6107133253994208329364900, 2254734917105901491289600,
   734906522838953873865600, 210886546721109509352960, 53101552875350945977440,
   11689152509446917373440, 2239335320044430424960, 371272600290337574400, 52966303744632169320,
   6450515521745518080, 663126891854993280, 57201787549969920, 4073030228124000, 228043982200320,
   10464772855680, 427618414080, 9465511770]

private def m6EvenCoeffs : List ℤ :=
  [108656639093091455882121691800, -1088464869074174319545545728000,
   5318174506889516654964627302400, -16767860222869455568077756518400,
   39413141819233148796281980070400, -68665200143241567896813963980800,
   103281272904656629583781486105600, -125007449747844157477063579699200,
   124447163190041591180410092163200, -111345609884277417307472304691200,
   88617988648727371296927130867200, -59443896348939732246057042201600,
   34248319980119855364931166390400, -18187118515733318049926150323200,
   9037773641518524206215550496000, -3958521784145569339542873469440,
   1468477085601996344193043055760, -479337485462335081099964160000,
   149519236121248085045619494400, -45133280783262574039660723200, 12088358584235274923179678080,
   -2661618272154068193895019520, 489690642781322769058272000, -85719567550218211588492800,
   15868045721917816108624800, -2750986150525240158136320, 370237231600199029946880,
   -34769352212608261248000, 2570110185308835312000, -233037842068173542400,
   29234092041020655360, -2293887570057008640, 99561092450391000]

private def m6HalfFourier : List ℤ :=
  [1341568249964298954118573239630643200, 1198427663139012638369358480327168000,
   992866233238505204667197447669760000, 762726656719612359043382581046092800,
   543166830308220313370300384259686400, 358456975303824126456980693937868800,
   219127691565006647434903027648512000, 124020588959712512311693828419612000,
   64948414139130454158570057037209600, 31450033306671605179750333265356800,
   14070324138693191580180627967795200, 5810636138375306528108642756275200,
   2212759630203715432718111672524800, 776115390757148649042980733388800,
   250393409241354852094432440115200, 74196757817930802177153980492400,
   20159729131472888459499638784000, 5012720261334440940357895680000,
   1138167321599781200722760663040, 235434319876396904112795179520,
   44240163616961036652476989440, 7524121921657681252675276800, 1153966328214912619322572800,
   159123910730287431780165600, 19614568164136852272537600, 2136391645306097309644800,
   203806927472386076467200, 17302159035164895091200, 1331379641268353064960,
   87728225077474375680, 4078022346768015360, 99561092450391000]

private theorem fourier_eq_m4 :
    fourierPolyList 118075131722187900 m4HalfFourier = interleaveZero m4EvenCoeffs := by
  decide +kernel
private theorem fourier_eq_m5 :
    fourierPolyList 246563699858183708375661000 m5HalfFourier = interleaveZero m5EvenCoeffs := by
  decide +kernel
private theorem fourier_eq_m6 :
    fourierPolyList 1392968344952515316713424670628254600 m6HalfFourier =
      interleaveZero m6EvenCoeffs := by decide +kernel
private theorem mult4_check : factPure 8 ^ 4 * 99561092450391000 = factPure 32 := by decide +kernel
private theorem mult5_check :
    factPure 8 ^ 5 * 7656714453153197981835000 = factPure 40 := by decide +kernel
private theorem mult6_check :
    factPure 8 ^ 6 * 2889253496242619386328267523990000 = factPure 48 := by decide +kernel

public section

open Polynomial Real

/-! ### 1. Centered Laurent Coefficient Polynomials -/

/-- The centered Laurent coefficient polynomial `b_j(y) \in \mathbb{Z}[y]` giving the `x^j`
coefficient of `(x + x^{-1} - y)^\beta` for `\beta : \mathbb{N}` and `j : \mathbb{Z}`. -/
noncomputable def pairLaurentCoeffPoly (β : ℕ) (j : ℤ) : Polynomial ℤ :=
  ∑ ℓ ∈ Finset.Icc j.natAbs β,
    if Even (ℓ + j.natAbs) then
      Polynomial.monomial (β - ℓ)
        ((β.choose ℓ : ℤ) * (ℓ.choose ((ℓ + j.natAbs) / 2) : ℤ) * (-1) ^ (β - ℓ))
    else 0

/-- Definitional expansion of `pairLaurentCoeffPoly`. -/
theorem pairLaurentCoeffPoly_def (β : ℕ) (j : ℤ) :
    pairLaurentCoeffPoly β j =
      ∑ ℓ ∈ Finset.Icc j.natAbs β,
        if Even (ℓ + j.natAbs) then
          Polynomial.monomial (β - ℓ)
            ((β.choose ℓ : ℤ) * (ℓ.choose ((ℓ + j.natAbs) / 2) : ℤ) * (-1) ^ (β - ℓ))
        else 0 := by rfl

/-- Evaluation `b_j(\theta)` of `pairLaurentCoeffPoly \beta j` at `y = 2 \cos \theta`. -/
noncomputable def pairLaurentCoeff (β : ℕ) (j : ℤ) (θ : ℝ) : ℝ :=
  (pairLaurentCoeffPoly β j).eval₂ (Int.castRingHom ℝ) (2 * Real.cos θ)

/-- Definitional expansion of `pairLaurentCoeff`. -/
theorem pairLaurentCoeff_def (β : ℕ) (j : ℤ) (θ : ℝ) :
    pairLaurentCoeff β j θ =
      (pairLaurentCoeffPoly β j).eval₂ (Int.castRingHom ℝ) (2 * Real.cos θ) := by rfl

/-- Negating the Laurent index `j` leaves `pairLaurentCoeffPoly \beta j` unchanged. -/
@[simp] theorem pairLaurentCoeffPoly_neg (β : ℕ) (j : ℤ) :
    pairLaurentCoeffPoly β (-j) = pairLaurentCoeffPoly β j := by simp [pairLaurentCoeffPoly]

/-- Negating the Laurent index `j` leaves `pairLaurentCoeff \beta j \theta` unchanged. -/
@[simp] theorem pairLaurentCoeff_neg (β : ℕ) (j : ℤ) (θ : ℝ) :
    pairLaurentCoeff β (-j) θ = pairLaurentCoeff β j θ := by
  rw [pairLaurentCoeff_def, pairLaurentCoeff_def, pairLaurentCoeffPoly_neg]

/-- For `|j| > \beta`, `pairLaurentCoeffPoly \beta j` vanishes identically. -/
theorem pairLaurentCoeffPoly_eq_zero_of_lt {β : ℕ} {j : ℤ} (hj : β < j.natAbs) :
    pairLaurentCoeffPoly β j = 0 := by
  rw [pairLaurentCoeffPoly_def, Finset.Icc_eq_empty_of_lt hj, Finset.sum_empty]

/-- For `|j| > \beta`, `pairLaurentCoeff \beta j \theta = 0`. -/
theorem pairLaurentCoeff_eq_zero_of_lt {β : ℕ} {j : ℤ} (hj : β < j.natAbs) (θ : ℝ) :
    pairLaurentCoeff β j θ = 0 := by
  rw [pairLaurentCoeff_def, pairLaurentCoeffPoly_eq_zero_of_lt hj, Polynomial.eval₂_zero]

private theorem unit_add_inv_pow {R : Type*} [CommRing R] (x : Rˣ) (ℓ : ℕ) :
    ((x : R) + ↑x⁻¹) ^ ℓ =
      ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : R) * ↑(x ^ (2 * (k : ℤ) - (ℓ : ℤ))) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (x : R) ^ k * (↑x⁻¹ : R) ^ (ℓ - k) = ↑(x ^ (2 * (k : ℤ) - (ℓ : ℤ))) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      ← zpow_natCast x k, ← zpow_natCast x (ℓ - k), ← zpow_neg, ← zpow_add]
    congr 2; omega
  rw [hpow, mul_comm]

/-- **Centered Laurent expansion of `(x + x^{-1} - y)^\beta`.** Over any commutative ring `R`, for
every unit `x : Rˣ` and element `y : R`, the `\beta`-th power of `(x + x^{-1} - y)` expands over
`j \in [-\beta, \beta]` with coefficients `(pairLaurentCoeffPoly \beta j).eval₂ _ y`. -/
theorem laurent_sub_pow_eq_sum_pairLaurentCoeffPoly {R : Type*} [CommRing R]
    (β : ℕ) (x : Rˣ) (y : R) :
    ((x : R) + ↑x⁻¹ - y) ^ β =
      ∑ j ∈ Finset.Icc (-(β : ℤ)) β,
        ((pairLaurentCoeffPoly β j).eval₂ (Int.castRingHom R) y) * ↑(x ^ j) := by
  have hrhs :
      ∑ j ∈ Finset.Icc (-(β : ℤ)) β,
          ((pairLaurentCoeffPoly β j).eval₂ (Int.castRingHom R) y) * ↑(x ^ j) =
        ∑ ℓ ∈ Finset.range (β + 1),
          (β.choose ℓ : R) * (-y) ^ (β - ℓ) *
            ∑ j ∈ Finset.Icc (-(β : ℤ)) β,
              if j.natAbs ≤ ℓ ∧ Even (ℓ + j.natAbs) then
                (ℓ.choose ((ℓ + j.natAbs) / 2) : R) * ↑(x ^ j) else 0 := by
    trans ∑ j ∈ Finset.Icc (-(β : ℤ)) β, ∑ ℓ ∈ Finset.range (β + 1),
        if j.natAbs ≤ ℓ ∧ Even (ℓ + j.natAbs) then
          (β.choose ℓ : R) * (-y) ^ (β - ℓ) * ((ℓ.choose ((ℓ + j.natAbs) / 2) : R) * ↑(x ^ j))
        else 0
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pairLaurentCoeffPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum, Finset.sum_mul]
      have hj_le : j.natAbs ≤ β := by rw [Finset.mem_Icc] at hj; omega
      have hsub : Finset.Icc j.natAbs β ⊆ Finset.range (β + 1) := fun ℓ hℓ ↦ by
        rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Finset.mem_Icc] at hℓ
        by_cases hev : Even (ℓ + j.natAbs)
        · simp only [hev, hℓ.1, true_and, ↓reduceIte, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_monomial, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast,
            Int.cast_pow, Int.cast_neg, Int.cast_one]
          rw [neg_eq_neg_one_mul y, mul_pow]; ring
        · simp [hev]
      · intro ℓ hℓ hnot; rw [Finset.mem_range] at hℓ
        have hlt : ¬ j.natAbs ≤ ℓ := fun hge ↦ hnot (Finset.mem_Icc.mpr ⟨hge, by omega⟩)
        simp [hlt]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  rw [hrhs, sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [unit_add_inv_pow x ℓ]
  have hinner :
      ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : R) * ↑(x ^ (2 * (k : ℤ) - (ℓ : ℤ))) =
        ∑ j ∈ Finset.Icc (-(β : ℤ)) β, if j.natAbs ≤ ℓ ∧ Even (ℓ + j.natAbs) then
          (ℓ.choose ((ℓ + j.natAbs) / 2) : R) * ↑(x ^ j) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (k : ℕ) _ ↦ 2 * (k : ℤ) - (ℓ : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
      by_cases h2k : 2 * k ≥ ℓ
      · exact ⟨k, by omega⟩
      · exact ⟨ℓ - k, by omega⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro j hj; obtain ⟨_, hna, ⟨m, hm⟩⟩ := Finset.mem_filter.mp hj
      by_cases hj0 : 0 ≤ j
      · exact ⟨m, Finset.mem_range.mpr (by omega), by omega⟩
      · exact ⟨ℓ - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_range] at hk; congr 2
      by_cases h2k : 2 * k ≥ ℓ
      · rw [show (ℓ + (2 * (k : ℤ) - (ℓ : ℤ)).natAbs) / 2 = k by omega]
      · rw [show (ℓ + (2 * (k : ℤ) - (ℓ : ℤ)).natAbs) / 2 = ℓ - k by omega,
          Nat.choose_symm (by omega)]
  rw [hinner]; ring

/-! ### 2. Exact Multinomial Partition Denominators -/

private theorem multinomial_const_eight (M : ℕ) (v : ℕ)
    (hv : factPure 8 ^ M * v = factPure (8 * M)) :
    Nat.multinomial Finset.univ (fun _ : Fin M ↦ 8) = v := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin M)) (fun _ ↦ 8)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← factPure_eq_factorial, Nat.mul_comm M 8] at hspec
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < factPure 8)) (hspec.trans hv.symm)

/-- Exact evaluation `\binom{32}{8, 8, 8, 8} = 99561092450391000` for `\beta = 16, M = 4`. -/
theorem multinomial_fin_four_eight :
    Nat.multinomial Finset.univ (fun _ : Fin 4 ↦ 8) = 99561092450391000 :=
  multinomial_const_eight 4 _ mult4_check

/-- Exact evaluation `\binom{40}{8, 8, 8, 8, 8} = 7656714453153197981835000` for
`\beta = 16, M = 5`. -/
theorem multinomial_fin_five_eight :
    Nat.multinomial Finset.univ (fun _ : Fin 5 ↦ 8) = 7656714453153197981835000 :=
  multinomial_const_eight 5 _ mult5_check

/-- Exact evaluation `\binom{48}{8, 8, 8, 8, 8, 8} = 2889253496242619386328267523990000` for
`\beta = 16, M = 6`. -/
theorem multinomial_fin_six_eight :
    Nat.multinomial Finset.univ (fun _ : Fin 6 ↦ 8) = 2889253496242619386328267523990000 :=
  multinomial_const_eight 6 _ mult6_check

/-! ### 3. Explicit Appendix Polynomials `r(y)` and Fourier Cosine Sums `r(2 \cos \theta)` -/

/-- Explicit degree-`32` pair-correlation polynomial `r(y) \in \mathbb{Z}[y]` for
`\beta = 16, M = 4` (Appendix Case I). -/
noncomputable def appendixPolyM4 : Polynomial ℤ :=
  12870 * X ^ 32 + 320320 * X ^ 30 + 22994400 * X ^ 28 + 268195200 * X ^ 26 +
    5071284400 * X ^ 24 + 23874264960 * X ^ 22 + 215207952960 * X ^ 20 + 254763308800 * X ^ 18 +
    2436174140400 * X ^ 16 - 2292869779200 * X ^ 14 + 12661736447360 * X ^ 12 -
    21738014538240 * X ^ 10 + 36816650270400 * X ^ 8 - 43095224972800 * X ^ 6 +
    35720422982400 * X ^ 4 - 18426562452480 * X ^ 2 + 4465830320120

/-- Definitional expansion of `appendixPolyM4`. -/
theorem appendixPolyM4_def : appendixPolyM4 =
    12870 * X ^ 32 + 320320 * X ^ 30 + 22994400 * X ^ 28 + 268195200 * X ^ 26 +
      5071284400 * X ^ 24 + 23874264960 * X ^ 22 + 215207952960 * X ^ 20 +
      254763308800 * X ^ 18 + 2436174140400 * X ^ 16 - 2292869779200 * X ^ 14 +
      12661736447360 * X ^ 12 - 21738014538240 * X ^ 10 + 36816650270400 * X ^ 8 -
      43095224972800 * X ^ 6 + 35720422982400 * X ^ 4 - 18426562452480 * X ^ 2 +
      4465830320120 := by rfl

/-- Explicit degree-`48` pair-correlation polynomial `r(y) \in \mathbb{Z}[y]` for
`\beta = 16, M = 5` (Appendix Case II). -/
noncomputable def appendixPolyM5 : Polynomial ℤ :=
  9465511770 * X ^ 48 - 26726150880 * X ^ 46 + 1017078519600 * X ^ 44 + 47238601924800 * X ^ 42 -
    309243642107400 * X ^ 40 + 3582382328965440 * X ^ 38 + 8316664938822240 * X ^ 36 -
    150541961420822400 * X ^ 34 + 1380760795798827300 * X ^ 32 - 4467019703704272000 * X ^ 30 +
    1140384068909616960 * X ^ 28 + 72058305100576354560 * X ^ 26 -
    347152302588287196000 * X ^ 24 + 742339143220330656000 * X ^ 22 -
    116898029205563548800 * X ^ 20 - 3557317781523015544320 * X ^ 18 +
    9104214857906943776430 * X ^ 16 - 8019052421829687295200 * X ^ 14 -
    5679307289719178715600 * X ^ 12 + 17996708682478726200000 * X ^ 10 -
    10152703343080717178760 * X ^ 8 - 5002967022288185396160 * X ^ 6 +
    4575147589326263320800 * X ^ 4 + 1003927326173995766400 * X ^ 2 + 17725775603742191700

/-- Definitional expansion of `appendixPolyM5`. -/
theorem appendixPolyM5_def : appendixPolyM5 =
    9465511770 * X ^ 48 - 26726150880 * X ^ 46 + 1017078519600 * X ^ 44 +
      47238601924800 * X ^ 42 - 309243642107400 * X ^ 40 + 3582382328965440 * X ^ 38 +
      8316664938822240 * X ^ 36 - 150541961420822400 * X ^ 34 + 1380760795798827300 * X ^ 32 -
      4467019703704272000 * X ^ 30 + 1140384068909616960 * X ^ 28 + 72058305100576354560 * X ^ 26 -
      347152302588287196000 * X ^ 24 + 742339143220330656000 * X ^ 22 -
      116898029205563548800 * X ^ 20 - 3557317781523015544320 * X ^ 18 +
      9104214857906943776430 * X ^ 16 - 8019052421829687295200 * X ^ 14 -
      5679307289719178715600 * X ^ 12 + 17996708682478726200000 * X ^ 10 -
      10152703343080717178760 * X ^ 8 - 5002967022288185396160 * X ^ 6 +
      4575147589326263320800 * X ^ 4 + 1003927326173995766400 * X ^ 2 +
      17725775603742191700 := by rfl

/-- Explicit degree-`64` pair-correlation polynomial `r(y) \in \mathbb{Z}[y]` for
`\beta = 16, M = 6` (Appendix Case III). -/
noncomputable def appendixPolyM6 : Polynomial ℤ :=
  99561092450391000 * X ^ 64 - 2293887570057008640 * X ^ 62 + 29234092041020655360 * X ^ 60 -
    233037842068173542400 * X ^ 58 + 2570110185308835312000 * X ^ 56 -
    34769352212608261248000 * X ^ 54 + 370237231600199029946880 * X ^ 52 -
    2750986150525240158136320 * X ^ 50 + 15868045721917816108624800 * X ^ 48 -
    85719567550218211588492800 * X ^ 46 + 489690642781322769058272000 * X ^ 44 -
    2661618272154068193895019520 * X ^ 42 + 12088358584235274923179678080 * X ^ 40 -
    45133280783262574039660723200 * X ^ 38 + 149519236121248085045619494400 * X ^ 36 -
    479337485462335081099964160000 * X ^ 34 + 1468477085601996344193043055760 * X ^ 32 -
    3958521784145569339542873469440 * X ^ 30 + 9037773641518524206215550496000 * X ^ 28 -
    18187118515733318049926150323200 * X ^ 26 + 34248319980119855364931166390400 * X ^ 24 -
    59443896348939732246057042201600 * X ^ 22 + 88617988648727371296927130867200 * X ^ 20 -
    111345609884277417307472304691200 * X ^ 18 + 124447163190041591180410092163200 * X ^ 16 -
    125007449747844157477063579699200 * X ^ 14 + 103281272904656629583781486105600 * X ^ 12 -
    68665200143241567896813963980800 * X ^ 10 + 39413141819233148796281980070400 * X ^ 8 -
    16767860222869455568077756518400 * X ^ 6 + 5318174506889516654964627302400 * X ^ 4 -
    1088464869074174319545545728000 * X ^ 2 + 108656639093091455882121691800

/-- Definitional expansion of `appendixPolyM6`. -/
theorem appendixPolyM6_def : appendixPolyM6 =
    99561092450391000 * X ^ 64 - 2293887570057008640 * X ^ 62 + 29234092041020655360 * X ^ 60 -
      233037842068173542400 * X ^ 58 + 2570110185308835312000 * X ^ 56 -
      34769352212608261248000 * X ^ 54 + 370237231600199029946880 * X ^ 52 -
      2750986150525240158136320 * X ^ 50 + 15868045721917816108624800 * X ^ 48 -
      85719567550218211588492800 * X ^ 46 + 489690642781322769058272000 * X ^ 44 -
      2661618272154068193895019520 * X ^ 42 + 12088358584235274923179678080 * X ^ 40 -
      45133280783262574039660723200 * X ^ 38 + 149519236121248085045619494400 * X ^ 36 -
      479337485462335081099964160000 * X ^ 34 + 1468477085601996344193043055760 * X ^ 32 -
      3958521784145569339542873469440 * X ^ 30 + 9037773641518524206215550496000 * X ^ 28 -
      18187118515733318049926150323200 * X ^ 26 + 34248319980119855364931166390400 * X ^ 24 -
      59443896348939732246057042201600 * X ^ 22 + 88617988648727371296927130867200 * X ^ 20 -
      111345609884277417307472304691200 * X ^ 18 + 124447163190041591180410092163200 * X ^ 16 -
      125007449747844157477063579699200 * X ^ 14 + 103281272904656629583781486105600 * X ^ 12 -
      68665200143241567896813963980800 * X ^ 10 + 39413141819233148796281980070400 * X ^ 8 -
      16767860222869455568077756518400 * X ^ 6 + 5318174506889516654964627302400 * X ^ 4 -
      1088464869074174319545545728000 * X ^ 2 + 108656639093091455882121691800 := by rfl

/-- Explicit Fourier cosine expansion of `r(2 \cos \theta)` for `\beta = 16, M = 4`
(Appendix Case I). -/
noncomputable def appendixFourierM4 (θ : ℝ) : ℝ :=
  118075131722187900 + 213766603488921600 * cos (2 * θ) + 158481210768192000 * cos (4 * θ) +
    96065488366848000 * cos (6 * θ) + 47480325016924800 * cos (8 * θ) +
    19055181216614400 * cos (10 * θ) + 6176104576012800 * cos (12 * θ) +
    1604801113344000 * cos (14 * θ) + 331315058646000 * cos (16 * θ) +
    53682163292160 * cos (18 * θ) + 6731088698880 * cos (20 * θ) + 638896527360 * cos (22 * θ) +
    44999094400 * cos (24 * θ) + 2230425600 * cos (26 * θ) + 77975040 * cos (28 * θ) +
    1464320 * cos (30 * θ) + 25740 * cos (32 * θ)

/-- Definitional expansion of `appendixFourierM4`. -/
theorem appendixFourierM4_def (θ : ℝ) : appendixFourierM4 θ =
    118075131722187900 + 213766603488921600 * cos (2 * θ) + 158481210768192000 * cos (4 * θ) +
      96065488366848000 * cos (6 * θ) + 47480325016924800 * cos (8 * θ) +
      19055181216614400 * cos (10 * θ) + 6176104576012800 * cos (12 * θ) +
      1604801113344000 * cos (14 * θ) + 331315058646000 * cos (16 * θ) +
      53682163292160 * cos (18 * θ) + 6731088698880 * cos (20 * θ) + 638896527360 * cos (22 * θ) +
      44999094400 * cos (24 * θ) + 2230425600 * cos (26 * θ) + 77975040 * cos (28 * θ) +
      1464320 * cos (30 * θ) + 25740 * cos (32 * θ) := by rfl

/-- Explicit Fourier cosine expansion of `r(2 \cos \theta)` for `\beta = 16, M = 5`
(Appendix Case II). -/
noncomputable def appendixFourierM5 (θ : ℝ) : ℝ :=
  246563699858183708375661000 + 465727370420524755793536000 * cos (2 * θ) +
    392285293376234908519584000 * cos (4 * θ) + 294591250231999404038784000 * cos (6 * θ) +
    197120766096092961383976000 * cos (8 * θ) + 117431537219232058982016000 * cos (10 * θ) +
    62216406700671716385235200 * cos (12 * θ) + 29275482236971810871116800 * cos (14 * θ) +
    12214266507988416658729800 * cos (16 * θ) + 4509469834211802982579200 * cos (18 * θ) +
    1469813045677907747731200 * cos (20 * θ) + 421773093442219018705920 * cos (22 * θ) +
    106203105750701891954880 * cos (24 * θ) + 23378305018893834746880 * cos (26 * θ) +
    4478670640088860849920 * cos (28 * θ) + 742545200580675148800 * cos (30 * θ) +
    105932607489264338640 * cos (32 * θ) + 12901031043491036160 * cos (34 * θ) +
    1326253783709986560 * cos (36 * θ) + 114403575099939840 * cos (38 * θ) +
    8146060456248000 * cos (40 * θ) + 456087964400640 * cos (42 * θ) +
    20929545711360 * cos (44 * θ) + 855236828160 * cos (46 * θ) + 18931023540 * cos (48 * θ)

/-- Definitional expansion of `appendixFourierM5`. -/
theorem appendixFourierM5_def (θ : ℝ) : appendixFourierM5 θ =
    246563699858183708375661000 + 465727370420524755793536000 * cos (2 * θ) +
      392285293376234908519584000 * cos (4 * θ) + 294591250231999404038784000 * cos (6 * θ) +
      197120766096092961383976000 * cos (8 * θ) + 117431537219232058982016000 * cos (10 * θ) +
      62216406700671716385235200 * cos (12 * θ) + 29275482236971810871116800 * cos (14 * θ) +
      12214266507988416658729800 * cos (16 * θ) + 4509469834211802982579200 * cos (18 * θ) +
      1469813045677907747731200 * cos (20 * θ) + 421773093442219018705920 * cos (22 * θ) +
      106203105750701891954880 * cos (24 * θ) + 23378305018893834746880 * cos (26 * θ) +
      4478670640088860849920 * cos (28 * θ) + 742545200580675148800 * cos (30 * θ) +
      105932607489264338640 * cos (32 * θ) + 12901031043491036160 * cos (34 * θ) +
      1326253783709986560 * cos (36 * θ) + 114403575099939840 * cos (38 * θ) +
      8146060456248000 * cos (40 * θ) + 456087964400640 * cos (42 * θ) +
      20929545711360 * cos (44 * θ) + 855236828160 * cos (46 * θ) + 18931023540 * cos (48 * θ) := by
  rfl

/-- Explicit Fourier cosine expansion of `r(2 \cos \theta)` for `\beta = 16, M = 6`
(Appendix Case III). -/
noncomputable def appendixFourierM6 (θ : ℝ) : ℝ :=
  1392968344952515316713424670628254600 + 2683136499928597908237146479261286400 * cos (2 * θ) +
    2396855326278025276738716960654336000 * cos (4 * θ) +
    1985732466477010409334394895339520000 * cos (6 * θ) +
    1525453313439224718086765162092185600 * cos (8 * θ) +
    1086333660616440626740600768519372800 * cos (10 * θ) +
    716913950607648252913961387875737600 * cos (12 * θ) +
    438255383130013294869806055297024000 * cos (14 * θ) +
    248041177919425024623387656839224000 * cos (16 * θ) +
    129896828278260908317140114074419200 * cos (18 * θ) +
    62900066613343210359500666530713600 * cos (20 * θ) +
    28140648277386383160361255935590400 * cos (22 * θ) +
    11621272276750613056217285512550400 * cos (24 * θ) +
    4425519260407430865436223345049600 * cos (26 * θ) +
    1552230781514297298085961466777600 * cos (28 * θ) +
    500786818482709704188864880230400 * cos (30 * θ) +
    148393515635861604354307960984800 * cos (32 * θ) +
    40319458262945776918999277568000 * cos (34 * θ) +
    10025440522668881880715791360000 * cos (36 * θ) +
    2276334643199562401445521326080 * cos (38 * θ) +
    470868639752793808225590359040 * cos (40 * θ) +
    88480327233922073304953978880 * cos (42 * θ) +
    15048243843315362505350553600 * cos (44 * θ) + 2307932656429825238645145600 * cos (46 * θ) +
    318247821460574863560331200 * cos (48 * θ) + 39229136328273704545075200 * cos (50 * θ) +
    4272783290612194619289600 * cos (52 * θ) + 407613854944772152934400 * cos (54 * θ) +
    34604318070329790182400 * cos (56 * θ) + 2662759282536706129920 * cos (58 * θ) +
    175456450154948751360 * cos (60 * θ) + 8156044693536030720 * cos (62 * θ) +
    199122184900782000 * cos (64 * θ)

/-- Definitional expansion of `appendixFourierM6`. -/
theorem appendixFourierM6_def (θ : ℝ) : appendixFourierM6 θ =
    1392968344952515316713424670628254600 +
      2683136499928597908237146479261286400 * cos (2 * θ) +
      2396855326278025276738716960654336000 * cos (4 * θ) +
      1985732466477010409334394895339520000 * cos (6 * θ) +
      1525453313439224718086765162092185600 * cos (8 * θ) +
      1086333660616440626740600768519372800 * cos (10 * θ) +
      716913950607648252913961387875737600 * cos (12 * θ) +
      438255383130013294869806055297024000 * cos (14 * θ) +
      248041177919425024623387656839224000 * cos (16 * θ) +
      129896828278260908317140114074419200 * cos (18 * θ) +
      62900066613343210359500666530713600 * cos (20 * θ) +
      28140648277386383160361255935590400 * cos (22 * θ) +
      11621272276750613056217285512550400 * cos (24 * θ) +
      4425519260407430865436223345049600 * cos (26 * θ) +
      1552230781514297298085961466777600 * cos (28 * θ) +
      500786818482709704188864880230400 * cos (30 * θ) +
      148393515635861604354307960984800 * cos (32 * θ) +
      40319458262945776918999277568000 * cos (34 * θ) +
      10025440522668881880715791360000 * cos (36 * θ) +
      2276334643199562401445521326080 * cos (38 * θ) +
      470868639752793808225590359040 * cos (40 * θ) +
      88480327233922073304953978880 * cos (42 * θ) +
      15048243843315362505350553600 * cos (44 * θ) +
      2307932656429825238645145600 * cos (46 * θ) +
      318247821460574863560331200 * cos (48 * θ) + 39229136328273704545075200 * cos (50 * θ) +
      4272783290612194619289600 * cos (52 * θ) + 407613854944772152934400 * cos (54 * θ) +
      34604318070329790182400 * cos (56 * θ) + 2662759282536706129920 * cos (58 * θ) +
      175456450154948751360 * cos (60 * θ) + 8156044693536030720 * cos (62 * θ) +
      199122184900782000 * cos (64 * θ) := by rfl

private def evalListReal (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * evalListReal x cs

private theorem evalListReal_add (x : ℝ) :
    ∀ xs ys : List ℤ, evalListReal x (polyAddList xs ys) = evalListReal x xs + evalListReal x ys
  | [], ys => by simp [polyAddList, evalListReal]
  | xs, [] => by cases xs <;> simp [polyAddList, evalListReal]
  | c :: cs, d :: ds => by
    simp only [polyAddList, evalListReal, Int.cast_add, evalListReal_add x cs ds]; ring

private theorem evalListReal_scale (x : ℝ) (s : ℤ) :
    ∀ xs : List ℤ, evalListReal x (polyScaleList s xs) = (s : ℝ) * evalListReal x xs
  | [] => by simp [polyScaleList, evalListReal]
  | c :: cs => by
    simp only [polyScaleList, evalListReal, Int.cast_mul, evalListReal_scale x s cs]; ring

private theorem evalListReal_chebCList (θ : ℝ) :
    ∀ n : ℕ, evalListReal (2 * Real.cos θ) (chebCList n) = 2 * Real.cos ((n : ℝ) * θ)
  | 0 => by simp [chebCList, evalListReal]
  | 1 => by simp [chebCList, evalListReal]
  | n + 2 => by
    simp only [chebCList, evalListReal_add, evalListReal_scale, evalListReal, Int.cast_zero,
      zero_add, Int.cast_neg, Int.cast_one, evalListReal_chebCList θ (n + 1),
      evalListReal_chebCList θ n]
    have hadd := Real.cos_add (((n + 1 : ℕ) : ℝ) * θ) θ
    have hsub := Real.cos_sub (((n + 1 : ℕ) : ℝ) * θ) θ
    rw [show ((n + 1 : ℕ) : ℝ) * θ + θ = ((n + 2 : ℕ) : ℝ) * θ by push_cast; ring] at hadd
    rw [show ((n + 1 : ℕ) : ℝ) * θ - θ = (n : ℝ) * θ by push_cast; ring] at hsub
    linarith

private noncomputable def evalFourierAux (θ : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, h :: hs => ((2 * h : ℤ) : ℝ) * cos (((2 * k : ℕ) : ℝ) * θ) + evalFourierAux θ (k + 1) hs

private theorem evalListReal_fourierBuildAux (θ : ℝ) :
    ∀ (k : ℕ) (hs : List ℤ),
      evalListReal (2 * Real.cos θ) (fourierBuildAux k hs) = evalFourierAux θ k hs
  | _, [] => by simp [fourierBuildAux, evalListReal, evalFourierAux]
  | k, h :: hs => by
    rw [fourierBuildAux, evalListReal_add, evalListReal_scale, evalListReal_chebCList,
      evalListReal_fourierBuildAux θ (k + 1) hs, evalFourierAux]; push_cast; ring

private theorem evalListReal_fourierPolyList (θ : ℝ) (c0 : ℤ) (hs : List ℤ) :
    evalListReal (2 * Real.cos θ) (fourierPolyList c0 hs) = (c0 : ℝ) + evalFourierAux θ 1 hs := by
  rw [fourierPolyList, evalListReal_add, evalListReal_fourierBuildAux]; simp [evalListReal]

private theorem evalListReal_interleaveZero (x : ℝ) :
    ∀ cs : List ℤ, evalListReal x (interleaveZero cs) = evalListReal (x ^ 2) cs
  | [] => by simp [interleaveZero, evalListReal]
  | [c] => by simp [interleaveZero, evalListReal]
  | c :: d :: cs => by
    have ih := evalListReal_interleaveZero x (d :: cs)
    simp only [interleaveZero, evalListReal, Int.cast_zero, zero_add] at ih ⊢; rw [ih]; ring

private noncomputable def polyOfEvenList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X ^ 2 * polyOfEvenList cs

private theorem eval_map_polyOfEvenList (y : ℝ) :
    ∀ cs : List ℤ, ((polyOfEvenList cs).map (Int.castRingHom ℝ)).eval y = evalListReal (y ^ 2) cs
  | [] => by simp [polyOfEvenList, evalListReal]
  | c :: cs => by
    simp only [polyOfEvenList, evalListReal, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, eval_map_polyOfEvenList y cs]

private theorem appendixPolyM4_eq_polyOfEvenList :
    appendixPolyM4 = polyOfEvenList m4EvenCoeffs := by
  simp only [appendixPolyM4_def, m4EvenCoeffs, polyOfEvenList, map_neg, map_ofNat]; ring

private theorem appendixPolyM5_eq_polyOfEvenList :
    appendixPolyM5 = polyOfEvenList m5EvenCoeffs := by
  simp only [appendixPolyM5_def, m5EvenCoeffs, polyOfEvenList, map_neg, map_ofNat]; ring

private theorem appendixPolyM6_eq_polyOfEvenList :
    appendixPolyM6 = polyOfEvenList m6EvenCoeffs := by
  simp only [appendixPolyM6_def, m6EvenCoeffs, polyOfEvenList, map_neg, map_ofNat]; ring

/-- **Trigonometric Fourier cosine expansion for `\beta = 16, M = 4` (Appendix Case I).** -/
theorem appendixPolyM4_two_cos (θ : ℝ) :
    (appendixPolyM4.map (Int.castRingHom ℝ)).eval (2 * cos θ) = appendixFourierM4 θ := by
  rw [appendixPolyM4_eq_polyOfEvenList, eval_map_polyOfEvenList, ← evalListReal_interleaveZero,
    ← fourier_eq_m4, evalListReal_fourierPolyList, appendixFourierM4_def]
  simp only [m4HalfFourier, evalFourierAux]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat]; ring

/-- **Trigonometric Fourier cosine expansion for `\beta = 16, M = 5` (Appendix Case II).** -/
theorem appendixPolyM5_two_cos (θ : ℝ) :
    (appendixPolyM5.map (Int.castRingHom ℝ)).eval (2 * cos θ) = appendixFourierM5 θ := by
  rw [appendixPolyM5_eq_polyOfEvenList, eval_map_polyOfEvenList, ← evalListReal_interleaveZero,
    ← fourier_eq_m5, evalListReal_fourierPolyList, appendixFourierM5_def]
  simp only [m5HalfFourier, evalFourierAux]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat]; ring

/-- **Trigonometric Fourier cosine expansion for `\beta = 16, M = 6` (Appendix Case III).** -/
theorem appendixPolyM6_two_cos (θ : ℝ) :
    (appendixPolyM6.map (Int.castRingHom ℝ)).eval (2 * cos θ) = appendixFourierM6 θ := by
  rw [appendixPolyM6_eq_polyOfEvenList, eval_map_polyOfEvenList, ← evalListReal_interleaveZero,
    ← fourier_eq_m6, evalListReal_fourierPolyList, appendixFourierM6_def]
  simp only [m6HalfFourier, evalFourierAux]; norm_num only [Nat.cast_ofNat, Int.cast_ofNat]; ring

/-! ### 4. Circular Shift `4`-Vectors and Parameterized Pair-Correlation `4`-Vector -/

/-- The circular shift `4`-vector `\epsilon^j \in \bigwedge^4 R^{4M'}` summing the monomial
Wronskian blades `\tilde{\Delta}\mathbf{u} \, \mathbf{e}_{\mathbf{u}}` over `4`-subsets
`\mathbf{u} \subseteq \{0, \ldots, 4M' - 1\}` with centered index sum `\delta\mathbf{u} = j`. -/
noncomputable def circularShiftFourVec (R : Type*) [CommRing R] (M' : ℕ) (j : ℤ) :
    ⋀[R]^4 (Fin (4 * M') → R) :=
  ∑ u : Set.powersetCard (Fin (4 * M')) 4,
    if (∑ k : Fin 4, (Set.powersetCard.ofFinEmbEquiv.symm u k : ℤ)) - 2 * (4 * (M' : ℤ) - 1) = j
    then
      (monomialWronskianCoeff
          (fun k : Fin 4 ↦ (Set.powersetCard.ofFinEmbEquiv.symm u k : ℕ)) : R) •
        (Pi.basisFun R (Fin (4 * M'))).exteriorPower 4 u
    else 0

/-- Definitional expansion of `circularShiftFourVec`. -/
theorem circularShiftFourVec_def (R : Type*) [CommRing R] (M' : ℕ) (j : ℤ) :
    circularShiftFourVec R M' j =
      ∑ u : Set.powersetCard (Fin (4 * M')) 4,
        if (∑ k : Fin 4, (Set.powersetCard.ofFinEmbEquiv.symm u k : ℤ)) -
            2 * (4 * (M' : ℤ) - 1) = j then
          (monomialWronskianCoeff
              (fun k : Fin 4 ↦ (Set.powersetCard.ofFinEmbEquiv.symm u k : ℕ)) : R) •
            (Pi.basisFun R (Fin (4 * M'))).exteriorPower 4 u
        else 0 := by rfl

/-- The parameterized pair-correlation `4`-vector
`\gamma(y) = \sum_{j = -16}^{16} b_j(y) \epsilon^j \in \bigwedge^4 R^{4M'}` for `\beta = 16`. -/
noncomputable def appendixGammaFourVec (R : Type*) [CommRing R] (M' : ℕ) (y : R) :
    ⋀[R]^4 (Fin (4 * M') → R) :=
  ∑ j ∈ Finset.Icc (-16 : ℤ) 16,
    ((pairLaurentCoeffPoly 16 j).eval₂ (Int.castRingHom R) y) • circularShiftFourVec R M' j

/-- Definitional expansion of `appendixGammaFourVec`. -/
theorem appendixGammaFourVec_def (R : Type*) [CommRing R] (M' : ℕ) (y : R) :
    appendixGammaFourVec R M' y =
      ∑ j ∈ Finset.Icc (-16 : ℤ) 16,
        ((pairLaurentCoeffPoly 16 j).eval₂ (Int.castRingHom R) y) •
          circularShiftFourVec R M' j := by rfl


end

end Papers.arxiv_2509_05487
