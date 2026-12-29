-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Linear Algebra, Symmetric Pseudoinverse, Loewner Antitonicity, and Legendre–Fenchel Duality

All linear-algebraic and convex-analytic foundations for Theorems 1–5 are proved directly
from Mathlib in this file (no external axioms):
- Symmetric positive-definite inverse ellipticity (`IsSymmElliptic.inv`) and Loewner antitonicity.
- Spectral Moore–Penrose pseudoinverse `symmPinv` for symmetric PSD matrices: symmetry, PSD,
  kernel/range identities when `ker C = span{1}` and `ran C = V_0`, quadratic Cauchy–Schwarz.
- Legendre–Fenchel duality on `V_0`, `ℝ^d`, and `ℝ`: order reversal, scaling `(c f)*`,
  quadratic SCGF lower/upper bounds, and Hessian covariance bounds `Σ ⪰ 2 C` and `Σ ⪯ 2 σ_max C_A`.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Matrix
open scoped BigOperators Matrix

/-! ## 1. Basic Vector and Quadratic Form Identities -/

lemma vecDot_comm {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma vecDot_add_left {d : ℕ} (u₁ u₂ v : Fin d → ℝ) :
    vecDot (fun i => u₁ i + u₂ i) v = vecDot u₁ v + vecDot u₂ v := by
  unfold vecDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma vecDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (fun i => c * u i) v = c * vecDot u v := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma vecNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNormSq v := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma vecNormSq_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : vecNormSq v = 0 ↔ v = 0 := by
  unfold vecNormSq vecDot
  constructor
  · intro h
    funext i
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), v j * v j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp h
    exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  · intro h
    subst h
    simp

lemma matInner_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    matInner M u v = dotProduct u (M.mulVec v) := by
  simp only [matInner, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma matNormSq_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    matNormSq M v = dotProduct v (M.mulVec v) :=
  matInner_eq_dotProduct M v v

lemma matInner_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j : Fin d, M i j = M j i) (u v : Fin d → ℝ) :
    matInner M u v = matInner M v u := by
  unfold matInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hM j i]
  ring

lemma matInner_add_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u₁ u₂ v : Fin d → ℝ) :
    matInner M (fun i => u₁ i + u₂ i) v = matInner M u₁ v + matInner M u₂ v := by
  unfold matInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma matInner_smul_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    matInner M (fun i => c * u i) v = c * matInner M u v := by
  unfold matInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma matInner_smul_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    matInner M u (fun i => c * v i) = c * matInner M u v := by
  unfold matInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma matInner_cauchy_schwarz {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hSym : ∀ i j : Fin d, M i j = M j i)
    (hPos : ∀ v : Fin d → ℝ, 0 ≤ matNormSq M v)
    (u v : Fin d → ℝ) :
    (matInner M u v) ^ 2 ≤ matNormSq M u * matNormSq M v := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * matNormSq M u + 2 * t * matInner M u v + matNormSq M v := by
    intro t
    have h := hPos (fun i => t * u i + v i)
    have hexp : matNormSq M (fun i => t * u i + v i) =
        t ^ 2 * matNormSq M u + 2 * t * matInner M u v + matNormSq M v := by
      unfold matNormSq
      have h1 := matInner_add_left M (fun i => t * u i) v (fun i => t * u i + v i)
      rw [h1]
      rw [matInner_symm hSym (fun i => t * u i) (fun i => t * u i + v i)]
      rw [matInner_symm hSym v (fun i => t * u i + v i)]
      rw [matInner_add_left M (fun i => t * u i) v (fun i => t * u i)]
      rw [matInner_add_left M (fun i => t * u i) v v]
      rw [matInner_smul_left, matInner_smul_right, matInner_smul_right, matInner_smul_left]
      rw [matInner_symm hSym v u]
      ring
    linarith
  by_cases hu : matNormSq M u = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * matInner M u v + matNormSq M v := by
      intro t
      have := hquad t
      rw [hu] at this
      linarith
    have hzero : matInner M u v = 0 := by
      by_contra hne
      have h1 := hlin (-(matNormSq M v + 1) / (2 * matInner M u v))
      have h2 : 2 * (-(matNormSq M v + 1) / (2 * matInner M u v)) * matInner M u v =
          -(matNormSq M v + 1) := by
        field_simp [hne]
      linarith
    rw [hzero, hu]
    norm_num
  · have hupos : 0 < matNormSq M u := lt_of_le_of_ne (hPos u) (Ne.symm hu)
    have hmin := hquad (-(matInner M u v) / matNormSq M u)
    have hcalc : (-(matInner M u v) / matNormSq M u) ^ 2 * matNormSq M u +
        2 * (-(matInner M u v) / matNormSq M u) * matInner M u v + matNormSq M v =
        (matNormSq M u * matNormSq M v - (matInner M u v) ^ 2) / matNormSq M u := by
      field_simp [hupos.ne']
      ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ matNormSq M u * matNormSq M v - (matInner M u v) ^ 2 := by
      exact (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hupos))
    linarith

/-! ## 2. Symmetric Elliptic Matrices, Inversion, and Loewner Antitonicity -/

lemma isHermitian_of_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hSym : ∀ i j : Fin d, M i j = M j i) : M.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hSym j i]

lemma IsSymmElliptic.posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) : M.PosDef := by
  rcases hM with ⟨hmin, _, hSym, hBnd⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm hSym) ?_
  intro x hx
  have h1 := (hBnd x).1
  rw [matNormSq_eq_dotProduct] at h1
  have hpos : 0 < vecNormSq x := by
    refine lt_of_le_of_ne (vecNormSq_nonneg x) ?_
    intro h0
    exact hx ((vecNormSq_eq_zero_iff x).mp h0.symm)
  have : 0 < lamMin * vecNormSq x := mul_pos hmin hpos
  simpa using lt_of_lt_of_le this h1

lemma IsSymmElliptic.isUnit_det {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) : IsUnit M.det :=
  hM.posDef.det_pos.ne'.isUnit

lemma IsSymmElliptic.mul_inv_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M hM.isUnit_det

lemma IsSymmElliptic.inv_mul_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M hM.isUnit_det

lemma IsSymmElliptic.inv_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) : ∀ i j : Fin d, M⁻¹ i j = M⁻¹ j i := by
  have hH : M⁻¹.IsHermitian := hM.posDef.inv.isHermitian
  intro i j
  have := congr_fun (congr_fun hH i) j
  simpa [Matrix.conjTranspose_apply] using this.symm

lemma matMulVec_eq_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    matMulVec M v = M.mulVec v := by
  funext i
  rfl

lemma IsSymmElliptic.inv_elliptic {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) :
    IsSymmElliptic M⁻¹ lamMax⁻¹ lamMin⁻¹ := by
  rcases hM with ⟨hmin, hle, hSym, hBnd⟩
  have hmax : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hMfull : IsSymmElliptic M lamMin lamMax := ⟨hmin, hle, hSym, hBnd⟩
  refine ⟨inv_pos.mpr hmax, inv_anti₀ hmin hle, hMfull.inv_symm, ?_⟩
  intro ξ
  set y : Fin d → ℝ := M⁻¹.mulVec ξ
  have hMy : M.mulVec y = ξ := by
    simp [y, Matrix.mulVec_mulVec, hMfull.mul_inv_self]
  have hpair : matNormSq M⁻¹ ξ = matNormSq M y := by
    rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct, hMy]
    change dotProduct ξ y = dotProduct y ξ
    rw [dotProduct_comm]
  have hcs1 : vecNormSq ξ ≤ matNormSq M y * lamMax := by
    have hcs := matInner_cauchy_schwarz hSym
      (fun v => le_trans (mul_nonneg hmin.le (vecNormSq_nonneg v)) (hBnd v).1) y ξ
    have hinner : matInner M y ξ = vecNormSq ξ := by
      rw [matInner_symm hSym, matInner_eq_dotProduct, hMy]
      rfl
    have hupper := (hBnd ξ).2
    have h1 : (vecNormSq ξ) ^ 2 ≤ matNormSq M y * (lamMax * vecNormSq ξ) := by
      rw [hinner] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left hupper
        (le_trans (mul_nonneg hmin.le (vecNormSq_nonneg y)) (hBnd y).1))
    by_cases hξ0 : vecNormSq ξ = 0
    · rw [hξ0]
      exact mul_nonneg (le_trans (mul_nonneg hmin.le (vecNormSq_nonneg y)) (hBnd y).1) hmax.le
    · have hξpos : 0 < vecNormSq ξ := lt_of_le_of_ne (vecNormSq_nonneg ξ) (Ne.symm hξ0)
      nlinarith
  have hcs2 : matNormSq M y ≤ lamMin⁻¹ * vecNormSq ξ := by
    have hlow := (hBnd y).1
    have hdot : matNormSq M y = dotProduct y ξ := by
      rw [matNormSq_eq_dotProduct, hMy]
    have hstd : (dotProduct y ξ) ^ 2 ≤ vecNormSq y * vecNormSq ξ := by
      have hI : ∀ i j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j = (1 : Matrix (Fin d) (Fin d) ℝ) j i := by
        intro i j; simp [Matrix.one_apply, eq_comm]
      have hIpos : ∀ v : Fin d → ℝ, 0 ≤ matNormSq (1 : Matrix (Fin d) (Fin d) ℝ) v := by
        intro v
        rw [matNormSq_eq_dotProduct, Matrix.one_mulVec]
        exact vecNormSq_nonneg v
      have := matInner_cauchy_schwarz hI hIpos y ξ
      simpa [matInner_eq_dotProduct, matNormSq_eq_dotProduct, Matrix.one_mulVec, vecNormSq, vecDot,
        dotProduct] using this
    rw [← hdot] at hstd
    have h1 : lamMin * (matNormSq M y) ^ 2 ≤ matNormSq M y * vecNormSq ξ := by
      calc lamMin * (matNormSq M y) ^ 2
          ≤ lamMin * (vecNormSq y * vecNormSq ξ) := mul_le_mul_of_nonneg_left hstd hmin.le
        _ = (lamMin * vecNormSq y) * vecNormSq ξ := by ring
        _ ≤ matNormSq M y * vecNormSq ξ :=
            mul_le_mul_of_nonneg_right hlow (vecNormSq_nonneg ξ)
    have hMy_nn : 0 ≤ matNormSq M y := le_trans (mul_nonneg hmin.le (vecNormSq_nonneg y)) hlow
    by_cases hMy0 : matNormSq M y = 0
    · rw [hMy0]
      exact mul_nonneg (inv_nonneg.mpr hmin.le) (vecNormSq_nonneg ξ)
    · have hMy_pos : 0 < matNormSq M y := lt_of_le_of_ne hMy_nn (Ne.symm hMy0)
      have h2 : lamMin * matNormSq M y ≤ vecNormSq ξ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' hmin]
      exact h2
  rw [hpair]
  constructor
  · rw [inv_mul_eq_div, div_le_iff₀ hmax]
    linarith
  · exact hcs2

/-- Loewner order antitonicity for symmetric positive-definite matrices:
if `A ⪯ B` (both symmetric positive definite), then `B⁻¹ ⪯ A⁻¹`. -/
lemma loewner_inv_antitone {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    {aMin aMax bMin bMax : ℝ}
    (hA : IsSymmElliptic A aMin aMax) (hB : IsSymmElliptic B bMin bMax)
    (hle : LoewnerLe A B) :
    LoewnerLe B⁻¹ A⁻¹ := by
  intro ξ
  set x : Fin d → ℝ := B⁻¹.mulVec ξ
  set y : Fin d → ℝ := A⁻¹.mulVec ξ
  have hBx : B.mulVec x = ξ := by simp [x, Matrix.mulVec_mulVec, hB.mul_inv_self]
  have hAy : A.mulVec y = ξ := by simp [y, Matrix.mulVec_mulVec, hA.mul_inv_self]
  have h1 : matNormSq B⁻¹ ξ = matNormSq B x := by
    rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct, hBx, dotProduct_comm]
  have h2 : matNormSq A⁻¹ ξ = matNormSq A y := by
    rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct, hAy, dotProduct_comm]
  have hcs := matInner_cauchy_schwarz hA.2.2.1
    (fun v => le_trans (mul_nonneg hA.1.le (vecNormSq_nonneg v)) (hA.2.2.2 v).1) x y
  have hinner : matInner A x y = matNormSq B x := by
    rw [matInner_eq_dotProduct, hAy, ← hBx, matNormSq_eq_dotProduct]
  have hAx_le : matNormSq A x ≤ matNormSq B x := hle x
  have hBx_nn : 0 ≤ matNormSq B x :=
    le_trans (mul_nonneg hB.1.le (vecNormSq_nonneg x)) (hB.2.2.2 x).1
  have hAy_nn : 0 ≤ matNormSq A y :=
    le_trans (mul_nonneg hA.1.le (vecNormSq_nonneg y)) (hA.2.2.2 y).1
  rw [hinner] at hcs
  have hsq : (matNormSq B x) ^ 2 ≤ matNormSq B x * matNormSq A y :=
    le_trans hcs (mul_le_mul_of_nonneg_right hAx_le hAy_nn)
  rw [h1, h2]
  by_cases h0 : matNormSq B x = 0
  · rw [h0]; exact hAy_nn
  · have hpos : 0 < matNormSq B x := lt_of_le_of_ne hBx_nn (Ne.symm h0)
    nlinarith

/-- Pointwise Cauchy–Schwarz in `M` and `M⁻¹`: `|u · v|^2 ≤ (uᵀ M u)(vᵀ M⁻¹ v)`. -/
lemma dot_sq_le_matNormSq_mul_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax) (u v : Fin d → ℝ) :
    (vecDot u v) ^ 2 ≤ matNormSq M u * matNormSq M⁻¹ v := by
  set y : Fin d → ℝ := M⁻¹.mulVec v
  have hMy : M.mulVec y = v := by simp [y, Matrix.mulVec_mulVec, hM.mul_inv_self]
  have hinner : matInner M u y = vecDot u v := by
    rw [matInner_eq_dotProduct, hMy]; rfl
  have hnorm : matNormSq M y = matNormSq M⁻¹ v := by
    rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct, hMy, dotProduct_comm]
  have hcs := matInner_cauchy_schwarz hM.2.2.1
    (fun w => le_trans (mul_nonneg hM.1.le (vecNormSq_nonneg w)) (hM.2.2.2 w).1) u y
  rw [hinner, hnorm] at hcs
  exact hcs

/-! ## 3. Spectral Moore–Penrose Pseudoinverse for Symmetric PSD Matrices -/

lemma symmPinv_isHermitian {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian) :
    (symmPinv C).IsHermitian := by
  simp only [symmPinv, hC, ↓reduceDIte]
  set U : Matrix (Fin M) (Fin M) ℝ := (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  set d : Fin M → ℝ := fun i => if hC.eigenvalues i = 0 then (0 : ℝ) else (hC.eigenvalues i)⁻¹
  change (U * Matrix.diagonal d * star U)ᴴ = U * Matrix.diagonal d * star U
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  have hd : star d = d := by funext i; simp
  rw [hd, Matrix.mul_assoc]

lemma symmPinv_symm {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian) :
    ∀ i j : Fin M, symmPinv C i j = symmPinv C j i := by
  have hH := symmPinv_isHermitian hC
  intro i j
  have := congr_fun (congr_fun hH i) j
  simpa [Matrix.conjTranspose_apply] using this.symm

lemma mul_symmPinv_mul {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian) :
    C * symmPinv C * C = C := by
  simp only [symmPinv, hC, ↓reduceDIte]
  set U : Matrix (Fin M) (Fin M) ℝ := (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  set d : Fin M → ℝ := fun i => if hC.eigenvalues i = 0 then (0 : ℝ) else (hC.eigenvalues i)⁻¹
  have hspec : C = U * Matrix.diagonal hC.eigenvalues * star U := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hC.spectral_theorem
  have hUstarU : star U * U = 1 := by
    have := Unitary.coe_star_mul_self hC.eigenvectorUnitary
    simp [U]
  conv_lhs => rw [hspec]
  have hmid :
      U * Matrix.diagonal hC.eigenvalues * star U * (U * Matrix.diagonal d * star U) *
        (U * Matrix.diagonal hC.eigenvalues * star U) =
      U * (Matrix.diagonal hC.eigenvalues * Matrix.diagonal d * Matrix.diagonal hC.eigenvalues) *
        star U := by
    calc U * Matrix.diagonal hC.eigenvalues * star U * (U * Matrix.diagonal d * star U) *
            (U * Matrix.diagonal hC.eigenvalues * star U)
        = U * Matrix.diagonal hC.eigenvalues * (star U * U) * Matrix.diagonal d *
            (star U * U) * Matrix.diagonal hC.eigenvalues * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hC.eigenvalues * Matrix.diagonal d * Matrix.diagonal hC.eigenvalues) *
            star U := by
          rw [hUstarU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmid]
  have hdiag : Matrix.diagonal hC.eigenvalues * Matrix.diagonal d * Matrix.diagonal hC.eigenvalues =
      Matrix.diagonal hC.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h0 : hC.eigenvalues i = 0
    · simp [d, h0]
    · simp [d, h0]
  rw [hdiag]
  exact hspec.symm

lemma symmPinv_mul_symmPinv {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian) :
    symmPinv C * C * symmPinv C = symmPinv C := by
  simp only [symmPinv, hC, ↓reduceDIte]
  set U : Matrix (Fin M) (Fin M) ℝ := (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  set d : Fin M → ℝ := fun i => if hC.eigenvalues i = 0 then (0 : ℝ) else (hC.eigenvalues i)⁻¹
  have hspec : C = U * Matrix.diagonal hC.eigenvalues * star U := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hC.spectral_theorem
  have hUstarU : star U * U = 1 := by
    have := Unitary.coe_star_mul_self hC.eigenvectorUnitary
    simp [U]
  have hmid :
      U * Matrix.diagonal d * star U * (U * Matrix.diagonal hC.eigenvalues * star U) *
        (U * Matrix.diagonal d * star U) =
      U * (Matrix.diagonal d * Matrix.diagonal hC.eigenvalues * Matrix.diagonal d) * star U := by
    calc U * Matrix.diagonal d * star U * (U * Matrix.diagonal hC.eigenvalues * star U) *
            (U * Matrix.diagonal d * star U)
        = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal hC.eigenvalues *
            (star U * U) * Matrix.diagonal d * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal hC.eigenvalues * Matrix.diagonal d) * star U := by
          rw [hUstarU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  conv_lhs => rw [hspec]
  rw [hmid]
  have hdiag : Matrix.diagonal d * Matrix.diagonal hC.eigenvalues * Matrix.diagonal d =
      Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h0 : hC.eigenvalues i = 0
    · simp [d, h0]
    · simp [d, h0]
  rw [hdiag]

lemma mul_symmPinv_comm {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian) :
    C * symmPinv C = symmPinv C * C := by
  simp only [symmPinv, hC, ↓reduceDIte]
  set U : Matrix (Fin M) (Fin M) ℝ := (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  set d : Fin M → ℝ := fun i => if hC.eigenvalues i = 0 then (0 : ℝ) else (hC.eigenvalues i)⁻¹
  have hspec : C = U * Matrix.diagonal hC.eigenvalues * star U := by
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hC.spectral_theorem
  have hUstarU : star U * U = 1 := by
    have := Unitary.coe_star_mul_self hC.eigenvectorUnitary
    simp [U]
  conv_lhs => rw [hspec]
  conv_rhs => rw [hspec]
  calc U * Matrix.diagonal hC.eigenvalues * star U * (U * Matrix.diagonal d * star U)
      = U * (Matrix.diagonal hC.eigenvalues * Matrix.diagonal d) * star U := by
        calc U * Matrix.diagonal hC.eigenvalues * star U * (U * Matrix.diagonal d * star U)
            = U * Matrix.diagonal hC.eigenvalues * (star U * U) * Matrix.diagonal d * star U := by
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal hC.eigenvalues * Matrix.diagonal d) * star U := by
              rw [hUstarU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal hC.eigenvalues) * star U := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 3; funext i; ring
    _ = U * Matrix.diagonal d * star U * (U * Matrix.diagonal hC.eigenvalues * star U) := by
        calc U * (Matrix.diagonal d * Matrix.diagonal hC.eigenvalues) * star U
            = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal hC.eigenvalues * star U := by
              rw [hUstarU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = U * Matrix.diagonal d * star U * (U * Matrix.diagonal hC.eigenvalues * star U) := by
              simp only [Matrix.mul_assoc]

lemma symmPinv_mulVec_of_range {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian)
    {q : Fin M → ℝ} (hq : ∃ α : Fin M → ℝ, C.mulVec α = q) :
    C.mulVec ((symmPinv C).mulVec q) = q := by
  rcases hq with ⟨α, rfl⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_symmPinv_mul hC]

lemma matNormSq_symmPinv_eq {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} (hC : C.IsHermitian)
    (q : Fin M → ℝ) :
    matNormSq (symmPinv C) q = matNormSq C ((symmPinv C).mulVec q) := by
  rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
  have h1 : (symmPinv C).mulVec q =
      (symmPinv C).mulVec (C.mulVec ((symmPinv C).mulVec q)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, symmPinv_mul_symmPinv hC]
  conv_lhs => rw [h1]
  have htr : (symmPinv C)ᵀ = symmPinv C := by
    ext i j; exact symmPinv_symm hC j i
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]

lemma matNormSq_symmPinv_nonneg {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hC : C.IsHermitian) (hPos : ∀ v : Fin M → ℝ, 0 ≤ matNormSq C v) (q : Fin M → ℝ) :
    0 ≤ matNormSq (symmPinv C) q := by
  rw [matNormSq_symmPinv_eq hC q]
  exact hPos ((symmPinv C).mulVec q)

lemma ker_eq_span_ones_range_eq_V0 {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ}
    (hSym : ∀ i j : Fin M, C i j = C j i)
    (hPos : ∀ v : Fin M → ℝ, 0 ≤ matNormSq C v)
    (hKer : ∀ v : Fin M → ℝ, matNormSq C v = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, v a = c) :
    (∀ v : Fin M → ℝ, C.mulVec v = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, v a = c) ∧
    (∀ q : Fin M → ℝ, (∃ α : Fin M → ℝ, C.mulVec α = q) ↔ IsZeroSum q) := by
  have hH : C.IsHermitian := isHermitian_of_symm hSym
  have hKerLin : ∀ v : Fin M → ℝ, C.mulVec v = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, v a = c := by
    intro v
    constructor
    · intro hv
      apply (hKer v).mp
      rw [matNormSq_eq_dotProduct, hv, dotProduct_zero]
    · intro hc
      have h0 : matNormSq C v = 0 := (hKer v).mpr hc
      funext i
      have hcs := matInner_cauchy_schwarz hSym hPos (stdBasis i) v
      rw [h0, mul_zero] at hcs
      have hinner : matInner C (stdBasis i) v = C.mulVec v i := by
        rw [matInner_eq_dotProduct]
        unfold dotProduct stdBasis
        simp
      rw [hinner] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  refine ⟨hKerLin, ?_⟩
  intro q
  constructor
  · rintro ⟨α, rfl⟩
    have h1 : C.mulVec (onesVec M) = 0 := (hKerLin (onesVec M)).mpr ⟨1, fun _ => rfl⟩
    unfold IsZeroSum
    have hdot : dotProduct (onesVec M) (C.mulVec α) = dotProduct (C.mulVec (onesVec M)) α := by
      rw [Matrix.dotProduct_mulVec]
      have htr : Cᵀ = C := by ext i j; exact hSym j i
      rw [← Matrix.mulVec_transpose, htr]
    have hsum : (∑ a : Fin M, C.mulVec α a) = dotProduct (onesVec M) (C.mulVec α) := by
      unfold dotProduct onesVec; simp
    rw [hsum, hdot, h1, zero_dotProduct]
  · intro hq
    -- Project q onto (ker C)ᗮ = V_0: show C * symmPinv C * q = q
    -- Because q - C * symmPinv C * q ∈ ker C = span{1} and is in V_0!
    set r : Fin M → ℝ := fun a => q a - C.mulVec ((symmPinv C).mulVec q) a
    have hr_ker : C.mulVec r = 0 := by
      have hr_eq : r = q - C.mulVec ((symmPinv C).mulVec q) := rfl
      rw [hr_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, mul_symmPinv_comm hH, ← Matrix.mul_assoc, mul_symmPinv_mul hH, sub_self]
    rcases (hKerLin r).mp hr_ker with ⟨c, hc⟩
    have hsum_r : (∑ a : Fin M, r a) = 0 := by
      have hsum_q : (∑ a : Fin M, q a) = 0 := hq
      have hsum_Cv : (∑ a : Fin M, C.mulVec ((symmPinv C).mulVec q) a) = 0 := by
        have h1 : C.mulVec (onesVec M) = 0 := (hKerLin (onesVec M)).mpr ⟨1, fun _ => rfl⟩
        have hdot : dotProduct (onesVec M) (C.mulVec ((symmPinv C).mulVec q)) =
            dotProduct (C.mulVec (onesVec M)) ((symmPinv C).mulVec q) := by
          rw [Matrix.dotProduct_mulVec]
          have htr : Cᵀ = C := by ext i j; exact hSym j i
          rw [← Matrix.mulVec_transpose, htr]
        have hsum : (∑ a : Fin M, C.mulVec ((symmPinv C).mulVec q) a) =
            dotProduct (onesVec M) (C.mulVec ((symmPinv C).mulVec q)) := by
          unfold dotProduct onesVec; simp
        rw [hsum, hdot, h1, zero_dotProduct]
      calc (∑ a : Fin M, r a)
          = (∑ a : Fin M, q a) - (∑ a : Fin M, C.mulVec ((symmPinv C).mulVec q) a) := by
            simp [r, Finset.sum_sub_distrib]
        _ = 0 - 0 := by rw [hsum_q, hsum_Cv]
        _ = 0 := sub_self 0
    by_cases hM : M = 0
    · subst hM
      exact ⟨0, by funext a; exact Fin.elim0 a⟩
    · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      have hc0 : c = 0 := by
        have hsum_c : (∑ a : Fin M, r a) = (M : ℝ) * c := by
          simp [hc]
        rw [hsum_r] at hsum_c
        exact (mul_eq_zero.mp hsum_c.symm).resolve_left hMpos.ne'
      refine ⟨(symmPinv C).mulVec q, ?_⟩
      funext a
      have ha : q a - C.mulVec ((symmPinv C).mulVec q) a = 0 := by
        have := hc a
        rw [hc0] at this
        exact this
      linarith

lemma symmPinv_mulVec_cancel_affine {M : ℕ} (_hM : 0 < M) {C : Matrix (Fin M) (Fin M) ℝ}
    (hSym : ∀ i j : Fin M, C i j = C j i)
    (hPos : ∀ v : Fin M → ℝ, 0 ≤ matNormSq C v)
    (hKer : ∀ v : Fin M → ℝ, matNormSq C v = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, v a = c)
    (α : Fin M → ℝ) :
    ∃ c : ℝ, ∀ a : Fin M, (symmPinv C).mulVec (C.mulVec α) a = α a - c := by
  have hH := isHermitian_of_symm hSym
  have hKerLin := (ker_eq_span_ones_range_eq_V0 hSym hPos hKer).1
  set diff : Fin M → ℝ := fun a => α a - (symmPinv C).mulVec (C.mulVec α) a
  have hdiff : C.mulVec diff = 0 := by
    have hdiff_eq : diff = α - (symmPinv C).mulVec (C.mulVec α) := rfl
    rw [hdiff_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_symmPinv_mul hH, sub_self]
  rcases (hKerLin diff).mp hdiff with ⟨c, hc⟩
  exact ⟨c, fun a => by have := hc a; dsimp [diff] at this; linarith⟩

/-! ## 4. Legendre–Fenchel Duality (in `EReal`) and Hessian Covariance Floor (Proved Directly) -/

/-- Quadratic SCGF lower bound on `V_0` (in `EReal`, requiring NO global finiteness assumption):
if `Φ(q) ≤ (1/4) (q - qbar)ᵀ C⁺ (q - qbar)` for all `q ∈ V_0`, where `C` is symmetric PSD with
`ran C = V_0`, then `((λ · qbar + λᵀ C λ : ℝ) : EReal) ≤ scgfV0 Φ λ`. -/
lemma scgfV0_ge_quadratic {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {Φ : (Fin M → ℝ) → ℝ}
    {qbar : Fin M → ℝ}
    (hSym : ∀ i j : Fin M, C i j = C j i)
    (hPos : ∀ v : Fin M → ℝ, 0 ≤ matNormSq C v)
    (hKer : ∀ v : Fin M → ℝ, matNormSq C v = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, v a = c)
    (hqbar : IsZeroSum qbar)
    (hΦ : ∀ q : Fin M → ℝ, IsZeroSum q →
      Φ q ≤ (1 / 4) * matNormSq (symmPinv C) (fun a => q a - qbar a))
    (lam : Fin M → ℝ) :
    ((vecDot lam qbar + matNormSq C lam : ℝ) : EReal) ≤ scgfV0 Φ lam := by
  have hH := isHermitian_of_symm hSym
  have hRan := (ker_eq_span_ones_range_eq_V0 hSym hPos hKer).2
  set δq : Fin M → ℝ := fun a => 2 * C.mulVec lam a
  have hδq_ran : ∃ α : Fin M → ℝ, C.mulVec α = δq := ⟨fun a => 2 * lam a, by
    funext i; simp [δq, Matrix.mulVec, dotProduct, Finset.mul_sum]; congr 1; funext j; ring⟩
  have hδq : IsZeroSum δq := (hRan δq).mp hδq_ran
  set q : Fin M → ℝ := fun a => qbar a + δq a
  have hq : IsZeroSum q := by
    unfold IsZeroSum at hqbar hδq ⊢
    simp [q, Finset.sum_add_distrib, hqbar, hδq]
  have hle_sup : ((vecDot lam q - Φ q : ℝ) : EReal) ≤ scgfV0 Φ lam :=
    le_iSup₂_of_le q hq le_rfl
  have hΦq : Φ q ≤ (1 / 4) * matNormSq (symmPinv C) δq := by
    have hdiff : (fun a => q a - qbar a) = δq := by funext a; simp [q]
    rw [← hdiff]
    exact hΦ q hq
  have hnorm_δq : (1 / 4) * matNormSq (symmPinv C) δq = matNormSq C lam := by
    have h1 : matNormSq (symmPinv C) δq = 4 * matNormSq (symmPinv C) (C.mulVec lam) := by
      unfold matNormSq
      have : δq = fun a => 2 * C.mulVec lam a := rfl
      rw [this, matInner_smul_left, matInner_smul_right]
      ring
    have h2 : matNormSq (symmPinv C) (C.mulVec lam) = matNormSq C lam := by
      rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
      have htr : Cᵀ = C := by ext i j; exact hSym j i
      calc dotProduct (C.mulVec lam) ((symmPinv C).mulVec (C.mulVec lam))
          = dotProduct ((symmPinv C).mulVec (C.mulVec lam)) (C.mulVec lam) := dotProduct_comm _ _
        _ = dotProduct (Cᵀ.mulVec ((symmPinv C).mulVec (C.mulVec lam))) lam := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct lam (Cᵀ.mulVec ((symmPinv C).mulVec (C.mulVec lam))) := dotProduct_comm _ _
        _ = dotProduct lam ((C * symmPinv C * C).mulVec lam) := by
            rw [htr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct lam (C.mulVec lam) := by
            rw [mul_symmPinv_mul hH]
    rw [h1, h2]; ring
  have hdot_q : vecDot lam q = vecDot lam qbar + 2 * matNormSq C lam := by
    have : vecDot lam q = vecDot lam qbar + vecDot lam δq := by
      unfold vecDot; simp [q, mul_add, Finset.sum_add_distrib]
    rw [this]
    have hdot_δ : vecDot lam δq = 2 * matNormSq C lam := by
      rw [matNormSq_eq_dotProduct]
      unfold vecDot dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [δq]; ring
    rw [hdot_δ]
  have hreal : vecDot lam qbar + matNormSq C lam ≤ vecDot lam q - Φ q := by linarith
  exact le_trans (EReal.coe_le_coe_iff.mpr hreal) hle_sup

/-- Quadratic SCGF upper bound on `V_0` (in `EReal`): if `Φ(q) ≥ (1/(4 σmax)) (q - qbar)ᵀ C⁺ (q - qbar)`
for all `q ∈ V_0`, then `scgfV0 Φ λ ≤ ((λ · qbar + σmax λᵀ C λ : ℝ) : EReal)`. -/
lemma scgfV0_le_quadratic {M : ℕ} {C : Matrix (Fin M) (Fin M) ℝ} {Φ : (Fin M → ℝ) → ℝ}
    {qbar : Fin M → ℝ} {σmax : ℝ}
    (hσ : 0 < σmax)
    (hSym : ∀ i j : Fin M, C i j = C j i)
    (hPos : ∀ v : Fin M → ℝ, 0 ≤ matNormSq C v)
    (hKer : ∀ v : Fin M → ℝ, matNormSq C v = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, v a = c)
    (hqbar : IsZeroSum qbar)
    (hΦ : ∀ q : Fin M → ℝ, IsZeroSum q →
      (1 / (4 * σmax)) * matNormSq (symmPinv C) (fun a => q a - qbar a) ≤ Φ q)
    (lam : Fin M → ℝ) :
    scgfV0 Φ lam ≤ ((vecDot lam qbar + σmax * matNormSq C lam : ℝ) : EReal) := by
  have hH := isHermitian_of_symm hSym
  have hRan := (ker_eq_span_ones_range_eq_V0 hSym hPos hKer).2
  refine iSup₂_le ?_
  intro q hq
  apply EReal.coe_le_coe_iff.mpr
  set δq : Fin M → ℝ := fun a => q a - qbar a
  have hδq : IsZeroSum δq := by
    unfold IsZeroSum at hq hqbar ⊢
    simp [δq, Finset.sum_sub_distrib, hq, hqbar]
  have hδq_ran : ∃ α : Fin M → ℝ, C.mulVec α = δq := (hRan δq).mpr hδq
  set α : Fin M → ℝ := (symmPinv C).mulVec δq
  have hCα : C.mulVec α = δq := symmPinv_mulVec_of_range hH hδq_ran
  have hnorm_δ : matNormSq (symmPinv C) δq = matNormSq C α := matNormSq_symmPinv_eq hH δq
  have hdot_δ : vecDot lam δq = matInner C lam α := by
    rw [matInner_eq_dotProduct, hCα]; rfl
  have hsq_nn : 0 ≤ matNormSq C (fun a => (1 / (2 * Real.sqrt σmax)) * α a - Real.sqrt σmax * lam a) :=
    hPos _
  have hexp :
      matNormSq C (fun a => (1 / (2 * Real.sqrt σmax)) * α a - Real.sqrt σmax * lam a) =
      (1 / (4 * σmax)) * matNormSq C α - matInner C lam α + σmax * matNormSq C lam := by
    set c₁ : ℝ := 1 / (2 * Real.sqrt σmax)
    set c₂ : ℝ := -Real.sqrt σmax
    have hfun : (fun a => (1 / (2 * Real.sqrt σmax)) * α a - Real.sqrt σmax * lam a) =
        (fun a => c₁ * α a + c₂ * lam a) := by
      funext a; simp [c₁, c₂, sub_eq_add_neg]
    rw [hfun]
    unfold matNormSq
    rw [matInner_add_left, matInner_symm hSym (fun a => c₁ * α a),
      matInner_symm hSym (fun a => c₂ * lam a), matInner_add_left, matInner_add_left,
      matInner_smul_left, matInner_smul_right, matInner_smul_left, matInner_smul_right,
      matInner_smul_left, matInner_smul_right, matInner_smul_left, matInner_smul_right,
      matInner_symm hSym α lam]
    have hsq_r : Real.sqrt σmax ^ 2 = σmax := Real.sq_sqrt hσ.le
    have hsqrt_ne : Real.sqrt σmax ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    have hc1 : c₁ * c₁ = 1 / (4 * σmax) := by
      dsimp [c₁]
      field_simp [hsqrt_ne]
      linarith [hsq_r]
    have hc2 : c₂ * c₂ = σmax := by
      dsimp [c₂]; nlinarith [hsq_r]
    have hc12 : c₁ * c₂ = -(1 / 2) := by
      dsimp [c₁, c₂]
      field_simp [hsqrt_ne]
    have hrew :
        c₁ * (c₁ * matInner C α α) + c₂ * (c₁ * matInner C lam α) +
          (c₁ * (c₂ * matInner C lam α) + c₂ * (c₂ * matInner C lam lam)) =
        (c₁ * c₁) * matInner C α α + 2 * (c₁ * c₂) * matInner C lam α +
          (c₂ * c₂) * matInner C lam lam := by ring
    rw [hrew, hc1, hc2, hc12]
    ring
  have hq_eq : vecDot lam q = vecDot lam qbar + vecDot lam δq := by
    unfold vecDot; simp [δq, mul_sub, Finset.sum_sub_distrib]
  have hΦq := hΦ q hq
  rw [hnorm_δ] at hΦq
  linarith [hsq_nn, hexp, hdot_δ, hq_eq, hΦq]

/-- Second-order Hessian comparison at `0`: if `μ` has gradient `g` and Hessian `Cov` at `0`,
and `λ · g + λᵀ C λ ≤ μ(λ)` for all `λ` near `0`, then `2 C ⪯ Cov`. -/
lemma hessian_ge_two_mul_of_scgf_lower {d : ℕ} {μ : (Fin d → ℝ) → ℝ} {g : Fin d → ℝ}
    {Cov C : Matrix (Fin d) (Fin d) ℝ}
    (hHess : HasHessianAtZero μ g Cov)
    (hLower : ∀ᶠ lam : Fin d → ℝ in 𝓝 (0 : Fin d → ℝ), vecDot lam g + matNormSq C lam ≤ μ lam) :
    LoewnerLe ((2 : ℝ) • C) Cov := by
  intro v
  have hlim := hHess.2.1 v
  have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), vecDot (t • v) g + matNormSq C (t • v) ≤ μ (t • v) := by
    have h0 : (0 : ℝ) • v = 0 := zero_smul ℝ v
    exact (hcont.tendsto 0).eventually (by simpa [h0] using hLower)
  have hEv : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), matNormSq C v ≤ (μ (t • v) - t * vecDot v g) / t ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with t h1 ht
    have hdot : vecDot (t • v) g = t * vecDot v g := vecDot_smul_left t v g
    have hquad : matNormSq C (t • v) = t ^ 2 * matNormSq C v := by
      unfold matNormSq
      have : (t • v) = fun i => t * v i := rfl
      rw [this, matInner_smul_left, matInner_smul_right]; ring
    rw [hdot, hquad] at h1
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    rw [le_div_iff₀ ht2]
    linarith
  have hle : matNormSq C v ≤ (1 / 2) * matNormSq Cov v :=
    ge_of_tendsto hlim hEv
  have htwo : matNormSq ((2 : ℝ) • C) v = 2 * matNormSq C v := by
    unfold matNormSq matInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Matrix.smul_apply]; ring
  rw [htwo]
  linarith

/-- Second-order Hessian upper bound at `0`: if `μ` has gradient `g` and Hessian `Cov` at `0`,
and `μ(λ) ≤ λ · g + c λᵀ C λ` for all `λ` near `0`, then `Cov ⪯ 2 c C`. -/
lemma hessian_le_two_mul_of_scgf_upper {d : ℕ} {μ : (Fin d → ℝ) → ℝ} {g : Fin d → ℝ}
    {Cov C : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hHess : HasHessianAtZero μ g Cov)
    (hUpper : ∀ᶠ lam : Fin d → ℝ in 𝓝 (0 : Fin d → ℝ), μ lam ≤ vecDot lam g + c * matNormSq C lam) :
    LoewnerLe Cov ((2 * c) • C) := by
  intro v
  have hlim := hHess.2.1 v
  have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), μ (t • v) ≤ vecDot (t • v) g + c * matNormSq C (t • v) := by
    have h0 : (0 : ℝ) • v = 0 := zero_smul ℝ v
    exact (hcont.tendsto 0).eventually (by simpa [h0] using hUpper)
  have hEv : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (μ (t • v) - t * vecDot v g) / t ^ 2 ≤ c * matNormSq C v := by
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with t h1 ht
    have hdot : vecDot (t • v) g = t * vecDot v g := vecDot_smul_left t v g
    have hquad : matNormSq C (t • v) = t ^ 2 * matNormSq C v := by
      unfold matNormSq
      have : (t • v) = fun i => t * v i := rfl
      rw [this, matInner_smul_left, matInner_smul_right]; ring
    rw [hdot, hquad] at h1
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    rw [div_le_iff₀ ht2]
    linarith
  have hle : (1 / 2) * matNormSq Cov v ≤ c * matNormSq C v :=
    le_of_tendsto hlim hEv
  have htwo : matNormSq ((2 * c) • C) v = (2 * c) * matNormSq C v := by
    unfold matNormSq matInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Matrix.smul_apply]; ring
  rw [htwo]
  linarith

/-- Quadratic SCGF lower bound on `ℝ^d` (in `EReal`, no global finiteness needed) for symmetric
positive definite `M`: if `Φ(m) ≤ (1/4) (m - mbar)ᵀ M⁻¹ (m - mbar)` for all `m`, then
`((h · mbar + hᵀ M h : ℝ) : EReal) ≤ scgfVec Φ h`. -/
lemma scgfVec_ge_quadratic {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {Φ : (Fin d → ℝ) → ℝ}
    {mbar : Fin d → ℝ} {lamMin lamMax : ℝ}
    (hM : IsSymmElliptic M lamMin lamMax)
    (hΦ : ∀ m : Fin d → ℝ, Φ m ≤ (1 / 4) * matNormSq M⁻¹ (fun k => m k - mbar k))
    (h : Fin d → ℝ) :
    ((vecDot h mbar + matNormSq M h : ℝ) : EReal) ≤ scgfVec Φ h := by
  set δm : Fin d → ℝ := fun k => 2 * M.mulVec h k
  set m : Fin d → ℝ := fun k => mbar k + δm k
  have hle_sup : ((vecDot h m - Φ m : ℝ) : EReal) ≤ scgfVec Φ h :=
    le_iSup (fun m' : Fin d → ℝ => ((vecDot h m' - Φ m' : ℝ) : EReal)) m
  have hΦm : Φ m ≤ (1 / 4) * matNormSq M⁻¹ δm := by
    have : (fun k => m k - mbar k) = δm := by funext k; simp [m]
    rw [← this]; exact hΦ m
  have hnorm_δm : (1 / 4) * matNormSq M⁻¹ δm = matNormSq M h := by
    have h1 : matNormSq M⁻¹ δm = 4 * matNormSq M⁻¹ (M.mulVec h) := by
      unfold matNormSq
      have : δm = fun k => 2 * M.mulVec h k := rfl
      rw [this, matInner_smul_left, matInner_smul_right]; ring
    have h2 : matNormSq M⁻¹ (M.mulVec h) = matNormSq M h := by
      rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
      rw [Matrix.mulVec_mulVec, hM.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
    rw [h1, h2]; ring
  have hdot_m : vecDot h m = vecDot h mbar + 2 * matNormSq M h := by
    have : vecDot h m = vecDot h mbar + vecDot h δm := by
      unfold vecDot; simp [m, mul_add, Finset.sum_add_distrib]
    rw [this]
    have hdot_δ : vecDot h δm = 2 * matNormSq M h := by
      rw [matNormSq_eq_dotProduct]
      unfold vecDot dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [δm]; ring
    rw [hdot_δ]
  have hreal : vecDot h mbar + matNormSq M h ≤ vecDot h m - Φ m := by linarith
  exact le_trans (EReal.coe_le_coe_iff.mpr hreal) hle_sup

private lemma ereal_mul_le_mul_of_pos_left {a : ℝ} (ha : 0 < a) {x y : EReal} (hxy : x ≤ y) :
    (a : EReal) * x ≤ (a : EReal) * y := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr ha)]
    exact bot_le
  | top =>
    have hy : y = ⊤ := top_le_iff.mp hxy
    subst hy; exact le_rfl
  | coe rx =>
    induction y using EReal.rec with
    | bot => exact absurd hxy (not_le.mpr (EReal.bot_lt_coe rx))
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)]
      exact le_top
    | coe ry =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) ha.le

/-- Scalar Legendre–Fenchel positive scaling (in `EReal`, valid even when unbounded!):
`scgfScalar (fun q => c⁻¹ * Φ₀ q) λ = ((c⁻¹ : ℝ) : EReal) * scgfScalar Φ₀ (c * λ)` for `c > 0`. -/
lemma scgfScalar_scaling {Φ₀ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    scgfScalar (fun q => c⁻¹ * Φ₀ q) lam = ((c⁻¹ : ℝ) : EReal) * scgfScalar Φ₀ (c * lam) := by
  unfold scgfScalar
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hinv_mul : (((c⁻¹ : ℝ) : EReal) * (c : EReal)) = 1 := by
    rw [← EReal.coe_mul, inv_mul_cancel₀ hc.ne']; rfl
  apply le_antisymm
  · refine iSup_le ?_
    intro q
    have h1 : ((lam * q - c⁻¹ * Φ₀ q : ℝ) : EReal) =
        ((c⁻¹ : ℝ) : EReal) * (((c * lam) * q - Φ₀ q : ℝ) : EReal) := by
      rw [← EReal.coe_mul]
      congr 1
      field_simp [hc.ne']
    rw [h1]
    exact ereal_mul_le_mul_of_pos_left hcinv_pos
      (le_iSup (fun q' : ℝ => (((c * lam) * q' - Φ₀ q' : ℝ) : EReal)) q)
  · have hbound : (⨆ q : ℝ, (((c * lam) * q - Φ₀ q : ℝ) : EReal)) ≤
        (c : EReal) * (⨆ q : ℝ, ((lam * q - c⁻¹ * Φ₀ q : ℝ) : EReal)) := by
      refine iSup_le ?_
      intro q
      have h1 : (((c * lam) * q - Φ₀ q : ℝ) : EReal) =
          (c : EReal) * ((lam * q - c⁻¹ * Φ₀ q : ℝ) : EReal) := by
        rw [← EReal.coe_mul]
        congr 1
        field_simp [hc.ne']
      rw [h1]
      exact ereal_mul_le_mul_of_pos_left hc
        (le_iSup (fun q' : ℝ => ((lam * q' - c⁻¹ * Φ₀ q' : ℝ) : EReal)) q)
    calc ((c⁻¹ : ℝ) : EReal) * (⨆ q : ℝ, (((c * lam) * q - Φ₀ q : ℝ) : EReal))
        ≤ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * (⨆ q : ℝ, ((lam * q - c⁻¹ * Φ₀ q : ℝ) : EReal))) :=
          ereal_mul_le_mul_of_pos_left hcinv_pos hbound
      _ = (((c⁻¹ : ℝ) : EReal) * (c : EReal)) * (⨆ q : ℝ, ((lam * q - c⁻¹ * Φ₀ q : ℝ) : EReal)) := by
          rw [mul_assoc]
      _ = ⨆ q : ℝ, ((lam * q - c⁻¹ * Φ₀ q : ℝ) : EReal) := by
          rw [hinv_mul, one_mul]

/-- Scalar Legendre–Fenchel order reversal (in `EReal`, valid even when unbounded!). -/
lemma scgfScalar_antitone {Φ₁ Φ₂ : ℝ → ℝ} (hle : ∀ q : ℝ, Φ₁ q ≤ Φ₂ q) (lam : ℝ) :
    scgfScalar Φ₂ lam ≤ scgfScalar Φ₁ lam := by
  unfold scgfScalar
  refine iSup_le ?_
  intro q
  have h1 : lam * q - Φ₂ q ≤ lam * q - Φ₁ q := by linarith [hle q]
  exact le_trans (EReal.coe_le_coe_iff.mpr h1)
    (le_iSup (fun q' : ℝ => ((lam * q' - Φ₁ q' : ℝ) : EReal)) q)

end MFT3DLaws

end
