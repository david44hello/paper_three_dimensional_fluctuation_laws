-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import MFT3DLaws.Theorem1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Theorem 3: Curled-Drive Hodge Splitting and Current Dipole Moment Law

This file covers parts of Theorem 3.

1. The supplied weighted projection and divergence-free decomposition
   give the dissipation splitting and clamped trial identity.
2. The dipole calculation uses the curl hypothesis, a positive-integral
   bump, integration identities and integrability. The trial gives an
   action identity. The generating-function and covariance results
   additionally use rate and differentiability hypotheses.
3. A closed-box lower bound uses the stated projection and positivity
   assumptions. The ball Gram integral is evaluated explicitly.
   The ball rate formula follows algebraically given both bounds.

The physical identification of the rate functions and both closed-ball
covariance formulas lie outside the compared statements. See the README
for the assumptions in each case.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Matrix
open scoped BigOperators ContDiff

/-! ## 1. Dipole Weight Vector and Helper Identities -/

/-- Exact tangentiality of `w_k(x)` to every sphere centered at `x₀`:
`w_k(x) · (x - x₀) = 0` identically for all `x ∈ ℝ³`. -/
lemma dipoleWeight_orthogonal_radial (x0 : E3) (k : Fin 3) (x : E3) :
    vecDot (dipoleWeight x0 k x) (fun i => x i - x0 i) = 0 := by
  fin_cases k <;>
  · unfold vecDot dipoleWeight cross3 stdBasis
    simp [Fin.sum_univ_three]
    ring

/-- Pointwise inner product of dipole weights:
`w_k(x) · w_l(x) = (1/4) (|x - x₀|^2 δ_{kl} - (x_k - x_{0,k})(x_l - x_{0,l}))`. -/
lemma dipoleWeight_dot_eq (x0 : E3) (k l : Fin 3) (x : E3) :
    vecDot (dipoleWeight x0 k x) (dipoleWeight x0 l x) =
      (1 / 4) * ((if k = l then vecNormSq (fun i => x i - x0 i) else 0) -
        (x k - x0 k) * (x l - x0 l)) := by
  fin_cases k <;> fin_cases l <;>
  · unfold vecNormSq vecDot dipoleWeight cross3 stdBasis
    simp [Fin.sum_univ_three]
    ring

/-- Helper: `B⁻¹` is uniformly elliptic whenever `B` is uniformly elliptic. -/
lemma inv_uniformlyEllipticField {Ω : Set E3} {B : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {bMin bMax : ℝ} (hB : IsUniformlyEllipticField Ω B bMin bMax) :
    IsUniformlyEllipticField Ω (fun x => (B x)⁻¹) bMax⁻¹ bMin⁻¹ := by
  rcases hB with ⟨hbmin, hble, hBmeas, hBae⟩
  have hbmax : 0 < bMax := lt_of_lt_of_le hbmin hble
  refine ⟨inv_pos.mpr hbmax, inv_anti₀ hbmin hble, ?_, ?_⟩
  · intro i j
    have hdet : Measurable (fun x : E3 => (B x).det) := by
      simp only [Matrix.det_fin_three]
      fun_prop (disch := assumption)
    have hadj : Measurable (fun x : E3 => (B x).adjugate i j) := by
      fin_cases i <;> fin_cases j <;>
      · simp [Matrix.adjugate_fin_three]
        fun_prop (disch := assumption)
    have hinv_eq : (fun x : E3 => (B x)⁻¹ i j) =
        fun x : E3 => (B x).det⁻¹ * (B x).adjugate i j := by
      funext x; simp [Matrix.inv_def, Matrix.smul_apply]
    rw [hinv_eq]
    exact hdet.inv.mul hadj
  · filter_upwards [hBae] with x hx
    exact hx.inv_elliptic

/-! ## 2. Theorem 3(1): Weighted 3-Way Hodge Splitting and Strict Solenoidal Savings -/

/-- **Theorem 3(1) (Weighted 3-way Hodge splitting & strict solenoidal savings at `Q = 0`).**
Given a stationary divergence-free field `Jbar ∈ H_{div,0}(Ω)` with terminal flux
`Qbar_a = ∫_Ω ∇ψ_a · Jbar` and weighted Hodge decomposition `H : WeightedHodgeOT2 M Ω B bMin bMax`:
(i) `Jbar = Jbar_harm + Jbar_sol` satisfies exact Pythagorean entropy-production splitting
`Σdot_ss = Qbarᵀ C_B⁺ Qbar + Σdot_sol`;
(ii) the clamped-`Q = 0` solenoidal trial `jTrial = Jbar_sol ∈ S_0` achieves zero flux on all
ports and static action rate `(1/4) Qbarᵀ C_B⁺ Qbar = (1/4) (Σdot_ss - Σdot_sol)`;
(iii) whenever `Σdot_sol > 0` (i.e. `Jbar_sol ≠ 0` in `L²`), this strictly beats the naive
zero-current trial `(ρbar, 0)` whose action rate is `(1/4) Σdot_ss`; and when `Qbar = 0`, the
clamped action rate is identically `0`. -/
theorem theorem3_part1_hodge_splitting_and_savings {M : ℕ} {Ω : Set E3}
    {B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {bMin bMax : ℝ}
    (H : WeightedHodgeOT2 M Ω B bMin bMax)
    (Jbar : E3 → Fin 3 → ℝ)
    (hJbar : IsWeakDivFreeNoFlux Ω H.H1Zero Jbar) :
    let CB := conductanceMatrix Ω B H.ψBasis
    let Qbar : Fin M → ℝ := fun a => ∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jbar x)
    let Jsol : E3 → Fin 3 → ℝ := H.projSol Jbar
    let epSS : ℝ := ∫ x in Ω, matNormSq (B x)⁻¹ (Jbar x)
    let epSol : ℝ := ∫ x in Ω, matNormSq (B x)⁻¹ (Jsol x)
    let actClamped : ℝ := (1 / 4) * ∫ x in Ω, matNormSq (B x)⁻¹ (fun i => Jsol x i - Jbar x i)
    IsSolenoidalZeroFlux Ω H.H1Zero H.ψBasis Jsol ∧
    (0 ≤ epSol) ∧
    (epSS = matNormSq (symmPinv CB) Qbar + epSol) ∧
    (actClamped = (1 / 4) * matNormSq (symmPinv CB) Qbar) ∧
    (actClamped = (1 / 4) * (epSS - epSol)) ∧
    (0 < epSol → actClamped < (1 / 4) * epSS) ∧
    (Qbar = 0 → actClamped = 0) := by
  intro CB Qbar Jsol epSS epSol actClamped
  have hBinv := inv_uniformlyEllipticField H.hB
  have hJsol_S0 : IsSolenoidalZeroFlux Ω H.H1Zero H.ψBasis Jsol := H.projSol_mem Jbar hJbar.1
  have hmem_Jsol : ∀ i : Fin 3, MemLp (fun x => Jsol x i) 2 (volume.restrict Ω) := hJsol_S0.1.1
  rcases H.divFree_decomp Jbar hJbar with ⟨α, hdecomp⟩
  set φα := weakH1LinearComb H.ψBasis α
  set Jharm : E3 → Fin 3 → ℝ := fun x i => matMulVec (B x) (φα.grad x) i
  have hmem_Jharm : ∀ i : Fin 3, MemLp (fun x => Jharm x i) 2 (volume.restrict Ω) :=
    memLp_matMulVec_of_elliptic H.hB φα.memLp_grad
  have hJharm_ae : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, Jbar x i - Jsol x i = Jharm x i := by
    filter_upwards [hdecomp] with x hx
    intro i
    have hsum : (∑ a : Fin M, α a * matMulVec (B x) ((H.ψBasis a).grad x) i) = Jharm x i := by
      unfold Jharm matMulVec φα weakH1LinearComb
      calc ∑ a : Fin M, α a * ∑ j : Fin 3, B x i j * (H.ψBasis a).grad x j
          = ∑ a : Fin M, ∑ j : Fin 3, B x i j * (α a * (H.ψBasis a).grad x j) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ j : Fin 3, ∑ a : Fin M, B x i j * (α a * (H.ψBasis a).grad x j) := Finset.sum_comm
        _ = ∑ j : Fin 3, B x i j * ∑ a : Fin M, α a * (H.ψBasis a).grad x j := by
            refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
    linarith [hx i]
  -- 1. Qbar = C_B α
  have hQbar_eq : Qbar = CB.mulVec α := by
    funext a
    have h1 : Qbar a = (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jharm x)) +
        (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jsol x)) := by
      unfold Qbar
      rw [← integral_add (integrable_vecDot_of_memLp (H.ψBasis a).memLp_grad hmem_Jharm)
        (integrable_vecDot_of_memLp (H.ψBasis a).memLp_grad hmem_Jsol)]
      refine integral_congr_ae ?_
      filter_upwards [hJharm_ae] with x hx
      unfold vecDot
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by rw [← hx i]; ring)
    have hsol0 : (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jsol x)) = 0 := hJsol_S0.2 a
    have hharm_eq : (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jharm x)) = CB.mulVec α a := by
      have hst := stationary_flux_eq_neg_mulVec H.hB H.ψBasis α a
      unfold qBulkStatic at hst
      dsimp only at hst
      have hneg : (fun x => vecDot ((H.ψBasis a).grad x) (fun i => -(matMulVec (B x) (φα.grad x) i))) =
          fun x => -(vecDot ((H.ψBasis a).grad x) (Jharm x)) := by
        funext x; unfold vecDot Jharm; simp [mul_neg, Finset.sum_neg_distrib]
      change (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (fun i => -(matMulVec (B x) (φα.grad x) i))) =
          -((conductanceMatrix Ω B H.ψBasis).mulVec α a) at hst
      rw [hneg, integral_neg] at hst
      dsimp [CB]; linarith
    rw [h1, hsol0, add_zero, hharm_eq]
  -- 2. ‖Jharm‖²_{B⁻¹} = αᵀ C_B α = Qbarᵀ C_B⁺ Qbar
  have hCB_sym : ∀ a b : Fin M, CB a b = CB b a := by
    intro a b; unfold CB conductanceMatrix; simp only [Matrix.of_apply]
    refine integral_congr_ae ?_
    filter_upwards [H.hB.2.2.2] with x hx
    exact matInner_symm hx.2.2.1 _ _
  have hCB_H : CB.IsHermitian := isHermitian_of_symm hCB_sym
  have hJharm_norm : (∫ x in Ω, matNormSq (B x)⁻¹ (Jharm x)) = matNormSq (symmPinv CB) Qbar := by
    have h1 : (∫ x in Ω, matNormSq (B x)⁻¹ (Jharm x)) = matNormSq CB α := by
      rw [conductanceMatrix_quadForm H.hB H.ψBasis α]
      refine integral_congr_ae ?_
      filter_upwards [H.hB.2.2.2] with x hxB
      rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
      have hJ : Jharm x = (B x).mulVec (φα.grad x) := rfl
      rw [hJ, Matrix.mulVec_mulVec, hxB.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
    have h2 : matNormSq (symmPinv CB) Qbar = matNormSq CB α := by
      rw [hQbar_eq, matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
      have htr : CBᵀ = CB := by ext i j; exact hCB_sym j i
      calc dotProduct (CB.mulVec α) ((symmPinv CB).mulVec (CB.mulVec α))
          = dotProduct ((symmPinv CB).mulVec (CB.mulVec α)) (CB.mulVec α) := dotProduct_comm _ _
        _ = dotProduct (CBᵀ.mulVec ((symmPinv CB).mulVec (CB.mulVec α))) α := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct α (CBᵀ.mulVec ((symmPinv CB).mulVec (CB.mulVec α))) := dotProduct_comm _ _
        _ = dotProduct α ((CB * symmPinv CB * CB).mulVec α) := by
            rw [htr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct α (CB.mulVec α) := by rw [mul_symmPinv_mul hCB_H]
    rw [h1, h2]
  -- 3. Orthogonality Jharm ⊥_{B⁻¹} Jsol and Pythagorean identity
  have horth : (∫ x in Ω, matInner (B x)⁻¹ (Jharm x) (Jsol x)) = 0 := by
    have h0 := H.projSol_orth Jbar Jsol hJbar.1 hJsol_S0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hJharm_ae] with x hx
    have hvec : Jharm x = fun i => Jbar x i - Jsol x i := by funext i; exact (hx i).symm
    rw [hvec]
  have hpyth : epSS = matNormSq (symmPinv CB) Qbar + epSol := by
    have hexp : epSS = (∫ x in Ω, matNormSq (B x)⁻¹ (Jharm x)) +
        2 * (∫ x in Ω, matInner (B x)⁻¹ (Jharm x) (Jsol x)) + epSol := by
      unfold epSS epSol
      have hpt : ∀ᵐ x ∂volume.restrict Ω,
          matNormSq (B x)⁻¹ (Jbar x) =
          matNormSq (B x)⁻¹ (Jharm x) + 2 * matInner (B x)⁻¹ (Jharm x) (Jsol x) +
          matNormSq (B x)⁻¹ (Jsol x) := by
        filter_upwards [hJharm_ae, H.hB.2.2.2] with x hx hxB
        have hBinv_sym := hxB.inv_symm
        have hJeq : Jbar x = fun i => Jharm x i + Jsol x i := by funext i; linarith [hx i]
        rw [hJeq]
        unfold matNormSq
        rw [matInner_add_left, matInner_symm hBinv_sym (Jharm x),
          matInner_symm hBinv_sym (Jsol x), matInner_add_left, matInner_add_left,
          matInner_symm hBinv_sym (Jsol x) (Jharm x)]
        ring
      rw [integral_congr_ae hpt]
      have hI1 : Integrable (fun x => matNormSq (B x)⁻¹ (Jharm x)) (volume.restrict Ω) :=
        integrable_matInner_of_elliptic hBinv hmem_Jharm hmem_Jharm
      have hI2 : Integrable (fun x => 2 * matInner (B x)⁻¹ (Jharm x) (Jsol x)) (volume.restrict Ω) :=
        (integrable_matInner_of_elliptic hBinv hmem_Jharm hmem_Jsol).const_mul 2
      have hI3 : Integrable (fun x => matNormSq (B x)⁻¹ (Jsol x)) (volume.restrict Ω) :=
        integrable_matInner_of_elliptic hBinv hmem_Jsol hmem_Jsol
      have hI12 : Integrable (fun x => matNormSq (B x)⁻¹ (Jharm x) +
          2 * matInner (B x)⁻¹ (Jharm x) (Jsol x)) (volume.restrict Ω) := hI1.add hI2
      rw [integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul]
    rw [hexp, horth, hJharm_norm]; ring
  -- 4. Clamped action rate = (1/4) Qbarᵀ C_B⁺ Qbar = (1/4) (Σss - Σsol)
  have hact_eq : actClamped = (1 / 4) * matNormSq (symmPinv CB) Qbar := by
    unfold actClamped
    rw [← hJharm_norm]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hJharm_ae, H.hB.2.2.2] with x hx hxB
    have hvec : (fun i => Jsol x i - Jbar x i) = fun i => (-1 : ℝ) * Jharm x i := by
      funext i; linarith [hx i]
    rw [hvec]
    unfold matNormSq
    rw [matInner_smul_left, matInner_smul_right]; ring
  have hepSol_nn : 0 ≤ epSol := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hBinv.2.2.2] with x hx
    exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
  refine ⟨hJsol_S0, hepSol_nn, hpyth, hact_eq, by linarith, fun hpos => by linarith, ?_⟩
  intro hQ0
  rw [hact_eq, hQ0]
  unfold matNormSq matInner; simp

/-! ## 3. Theorem 3(2): Solenoidal Dipole Susceptibility `M_sol ≻ 0` & Covariance Floor -/

/-- Exact vector-calculus integration by parts on compactly supported smooth bumps `ξ ∈ C_c^∞(Ω)`:
`∫_Ω (∑_k c_k w_k(x)) · (∇ξ(x) × n̂) d³x = (c · n̂) ∫_Ω ξ(x) d³x`,
proved directly from compact-support integration by parts on each coordinate (zero external axioms!). -/
lemma integral_dipoleWeight_dot_curl_bump
    {Ω : Set E3} {x0 : E3} (ξ : E3 → ℝ) (c nhat : Fin 3 → ℝ)
    (hIBP : ∀ (i j : Fin 3),
      (∫ x in Ω, (x j - x0 j) * fderiv ℝ ξ x (EuclideanSpace.single i 1)) =
        -(if i = j then (1 : ℝ) else 0) * (∫ x in Ω, ξ x))
    (hInt : ∀ (i j : Fin 3),
      Integrable (fun x : E3 => (x j - x0 j) * fderiv ℝ ξ x (EuclideanSpace.single i 1))
        (volume.restrict Ω)) :
    (∫ x in Ω, vecDot (fun i => ∑ k : Fin 3, c k * dipoleWeight x0 k x i)
      (cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) nhat)) =
      vecDot c nhat * (∫ x in Ω, ξ x) := by
  set dξ : E3 → Fin 3 → ℝ := fun x i => fderiv ℝ ξ x (EuclideanSpace.single i 1)
  have hpt : ∀ x : E3,
      vecDot (fun i => ∑ k : Fin 3, c k * dipoleWeight x0 k x i) (cross3 (dξ x) nhat) =
      (1 / 2) * (
        (-c 0 * nhat 0) * ((x 1 - x0 1) * dξ x 1) + (-c 0 * nhat 0) * ((x 2 - x0 2) * dξ x 2) +
        (c 0 * nhat 1) * ((x 1 - x0 1) * dξ x 0) + (c 0 * nhat 2) * ((x 2 - x0 2) * dξ x 0) +
        (-c 1 * nhat 1) * ((x 0 - x0 0) * dξ x 0) + (-c 1 * nhat 1) * ((x 2 - x0 2) * dξ x 2) +
        (c 1 * nhat 0) * ((x 0 - x0 0) * dξ x 1) + (c 1 * nhat 2) * ((x 2 - x0 2) * dξ x 1) +
        (-c 2 * nhat 2) * ((x 0 - x0 0) * dξ x 0) + (-c 2 * nhat 2) * ((x 1 - x0 1) * dξ x 1) +
        (c 2 * nhat 0) * ((x 0 - x0 0) * dξ x 2) + (c 2 * nhat 1) * ((x 1 - x0 1) * dξ x 2)) := by
    intro x
    unfold vecDot dipoleWeight cross3 stdBasis
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ite_false]
    ring
  change (∫ x in Ω, vecDot (fun i => ∑ k : Fin 3, c k * dipoleWeight x0 k x i)
      (cross3 (dξ x) nhat)) = vecDot c nhat * (∫ x in Ω, ξ x)
  simp_rw [hpt]
  rw [integral_const_mul]
  let term : Fin 3 → Fin 3 → ℝ := fun i j => ∫ x in Ω, (x j - x0 j) * dξ x i
  have h12 :
      (∫ x in Ω,
        (-c 0 * nhat 0) * ((x 1 - x0 1) * dξ x 1) + (-c 0 * nhat 0) * ((x 2 - x0 2) * dξ x 2) +
        (c 0 * nhat 1) * ((x 1 - x0 1) * dξ x 0) + (c 0 * nhat 2) * ((x 2 - x0 2) * dξ x 0) +
        (-c 1 * nhat 1) * ((x 0 - x0 0) * dξ x 0) + (-c 1 * nhat 1) * ((x 2 - x0 2) * dξ x 2) +
        (c 1 * nhat 0) * ((x 0 - x0 0) * dξ x 1) + (c 1 * nhat 2) * ((x 2 - x0 2) * dξ x 1) +
        (-c 2 * nhat 2) * ((x 0 - x0 0) * dξ x 0) + (-c 2 * nhat 2) * ((x 1 - x0 1) * dξ x 1) +
        (c 2 * nhat 0) * ((x 0 - x0 0) * dξ x 2) + (c 2 * nhat 1) * ((x 1 - x0 1) * dξ x 2)) =
      (-c 0 * nhat 0) * term 1 1 + (-c 0 * nhat 0) * term 2 2 +
      (c 0 * nhat 1) * term 0 1 + (c 0 * nhat 2) * term 0 2 +
      (-c 1 * nhat 1) * term 0 0 + (-c 1 * nhat 1) * term 2 2 +
      (c 1 * nhat 0) * term 1 0 + (c 1 * nhat 2) * term 1 2 +
      (-c 2 * nhat 2) * term 0 0 + (-c 2 * nhat 2) * term 1 1 +
      (c 2 * nhat 0) * term 2 0 + (c 2 * nhat 1) * term 2 1 := by
    let idx : Fin 12 → Fin 3 × Fin 3 :=
      ![(1, 1), (2, 2), (0, 1), (0, 2), (0, 0), (2, 2), (1, 0), (1, 2), (0, 0), (1, 1), (2, 0), (2, 1)]
    let coeff : Fin 12 → ℝ :=
      ![-c 0 * nhat 0, -c 0 * nhat 0, c 0 * nhat 1, c 0 * nhat 2,
        -c 1 * nhat 1, -c 1 * nhat 1, c 1 * nhat 0, c 1 * nhat 2,
        -c 2 * nhat 2, -c 2 * nhat 2, c 2 * nhat 0, c 2 * nhat 1]
    have hsum_eq : (fun x : E3 =>
        (-c 0 * nhat 0) * ((x 1 - x0 1) * dξ x 1) + (-c 0 * nhat 0) * ((x 2 - x0 2) * dξ x 2) +
        (c 0 * nhat 1) * ((x 1 - x0 1) * dξ x 0) + (c 0 * nhat 2) * ((x 2 - x0 2) * dξ x 0) +
        (-c 1 * nhat 1) * ((x 0 - x0 0) * dξ x 0) + (-c 1 * nhat 1) * ((x 2 - x0 2) * dξ x 2) +
        (c 1 * nhat 0) * ((x 0 - x0 0) * dξ x 1) + (c 1 * nhat 2) * ((x 2 - x0 2) * dξ x 1) +
        (-c 2 * nhat 2) * ((x 0 - x0 0) * dξ x 0) + (-c 2 * nhat 2) * ((x 1 - x0 1) * dξ x 1) +
        (c 2 * nhat 0) * ((x 0 - x0 0) * dξ x 2) + (c 2 * nhat 1) * ((x 1 - x0 1) * dξ x 2)) =
        fun x : E3 => ∑ m : Fin 12, coeff m * ((x (idx m).2 - x0 (idx m).2) * dξ x (idx m).1) := by
      funext x
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp [idx, coeff]; ring
    rw [hsum_eq, integral_finset_sum Finset.univ (fun m _ => (hInt (idx m).1 (idx m).2).const_mul (coeff m))]
    simp_rw [integral_const_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp [idx, coeff, term]; ring
  rw [h12]
  have htv : ∀ i j : Fin 3, term i j = -(if i = j then (1 : ℝ) else 0) * (∫ x in Ω, ξ x) := hIBP
  simp only [htv]
  unfold vecDot; simp [Fin.sum_univ_three]; ring

/-- **Theorem 3(2) (Strict positive definiteness `M_sol ≻ 0`, dipole trial, and covariance floor).**
Given weighted Hodge decomposition `H`, stationary state `Jbar`, and any smooth compactly supported
bump `ξ ∈ C_c^∞(Ω)` with `∫_Ω ξ > 0` (which exists on every nonempty open `Ω ⊆ ℝ³`):
(i) `M_sol` is symmetric positive definite (`∀ c ≠ 0, 0 < cᵀ M_sol c`);
(ii) for any target dipole `m ∈ ℝ³`, the static trial `jTrial = Jbar + ∑ (M_sol⁻¹ (m - mbar))_l u_l^{sol}`
preserves all terminal fluxes `Q[jTrial] = Qbar`, achieves exact dipole moment `m`, and has
exact static action rate `(1/4) (m - mbar)ᵀ M_sol⁻¹ (m - mbar)`;
(iii) for any marginal dipole rate function `Φ_marg(m) ≤ (1/4) (m - mbar)ᵀ M_sol⁻¹ (m - mbar)`,
its `EReal` SCGF obeys `((h · mbar + hᵀ M_sol h : ℝ) : EReal) ≤ scgfVec Φ_marg h`, and if
finite near `0` with Hessian `Cov` at `0`, then `2 M_sol ⪯ Cov`. -/
theorem theorem3_part2_dipole_law {M : ℕ} {Ω : Set E3}
    {B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {bMin bMax : ℝ}
    (H : WeightedHodgeOT2 M Ω B bMin bMax)
    (x0 : E3) (Jbar : E3 → Fin 3 → ℝ)
    (hJbar : IsWeakDivFreeNoFlux Ω H.H1Zero Jbar)
    (hw_memLp : ∀ k i : Fin 3, MemLp (fun x => dipoleWeight x0 k x i) 2 (volume.restrict Ω))
    (ξ : E3 → ℝ) (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_cs : HasCompactSupport ξ) (hξ_sub : tsupport ξ ⊆ Ω)
    (hξ_pos : 0 < ∫ x in Ω, ξ x)
    (hξ_ibp : ∀ (i j : Fin 3),
      (∫ x in Ω, (x j - x0 j) * fderiv ℝ ξ x (EuclideanSpace.single i 1)) =
        -(if i = j then (1 : ℝ) else 0) * (∫ x in Ω, ξ x))
    (hξ_int : ∀ (i j : Fin 3),
      Integrable (fun x : E3 => (x j - x0 j) * fderiv ℝ ξ x (EuclideanSpace.single i 1))
        (volume.restrict Ω)) :
    let Bw : Fin 3 → E3 → Fin 3 → ℝ := fun k x i => matMulVec (B x) (dipoleWeight x0 k x) i
    let uSol : Fin 3 → E3 → Fin 3 → ℝ := fun k => H.projSol (Bw k)
    let Msol : Matrix (Fin 3) (Fin 3) ℝ := dipoleSusceptibilityMatrix Ω B uSol
    let mbar : Fin 3 → ℝ := dipoleMomentStatic Ω x0 Jbar
    (∀ k l : Fin 3, Msol k l = Msol l k) ∧
    (∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < matNormSq Msol c) ∧
    IsUnit Msol.det ∧
    (∀ m : Fin 3 → ℝ,
      let γ : Fin 3 → ℝ := Msol⁻¹.mulVec (fun k => m k - mbar k)
      let jTrial : E3 → Fin 3 → ℝ := fun x i => Jbar x i + ∑ l : Fin 3, γ l * uSol l x i
      IsWeakDivFreeNoFlux Ω H.H1Zero jTrial ∧
      (∀ a : Fin M, (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (jTrial x)) =
        ∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jbar x)) ∧
      (∀ k : Fin 3, dipoleMomentStatic Ω x0 jTrial k = m k) ∧
      (1 / 4) * (∫ x in Ω, matNormSq (B x)⁻¹ (fun i => jTrial x i - Jbar x i)) =
        (1 / 4) * matNormSq Msol⁻¹ (fun k => m k - mbar k)) := by
  intro Bw uSol Msol mbar
  have hBinv := inv_uniformlyEllipticField H.hB
  have hmem_Bw : ∀ k i : Fin 3, MemLp (fun x => Bw k x i) 2 (volume.restrict Ω) :=
    fun k => memLp_matMulVec_of_elliptic H.hB (hw_memLp k)
  have huSol_S0 : ∀ k : Fin 3, IsSolenoidalZeroFlux Ω H.H1Zero H.ψBasis (uSol k) :=
    fun k => H.projSol_mem (Bw k) (hmem_Bw k)
  have hmem_uSol : ∀ k i : Fin 3, MemLp (fun x => uSol k x i) 2 (volume.restrict Ω) :=
    fun k => (huSol_S0 k).1.1
  -- 1. Symmetry of Msol
  have hSym : ∀ k l : Fin 3, Msol k l = Msol l k := by
    intro k l; unfold Msol dipoleSusceptibilityMatrix; simp only [Matrix.of_apply]
    refine integral_congr_ae ?_
    filter_upwards [H.hB.2.2.2] with x hxB
    exact matInner_symm hxB.inv_symm _ _
  -- 2. Quadratic form of Msol = ∫_Ω |∑ c_k u_k^{sol}|²_{B⁻¹}
  have hQuad : ∀ c : Fin 3 → ℝ,
      matNormSq Msol c = ∫ x in Ω, matNormSq (B x)⁻¹ (fun i => ∑ k : Fin 3, c k * uSol k x i) := by
    intro c
    unfold matNormSq matInner Msol dipoleSusceptibilityMatrix
    simp only [Matrix.of_apply]
    have hterm : ∀ k l : Fin 3,
        c k * (∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSol l x)) * c l =
        ∫ x in Ω, c k * matInner (B x)⁻¹ (uSol k x) (uSol l x) * c l := by
      intro k l
      calc c k * (∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSol l x)) * c l
          = (c k * c l) * ∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSol l x) := by ring
        _ = ∫ x in Ω, (c k * c l) * matInner (B x)⁻¹ (uSol k x) (uSol l x) :=
            (integral_const_mul _ _).symm
        _ = ∫ x in Ω, c k * matInner (B x)⁻¹ (uSol k x) (uSol l x) * c l := by
            congr 1; funext x; ring
    have hint : ∀ k l : Fin 3,
        Integrable (fun x => c k * matInner (B x)⁻¹ (uSol k x) (uSol l x) * c l)
          (volume.restrict Ω) := fun k l =>
      ((integrable_matInner_of_elliptic hBinv (hmem_uSol k) (hmem_uSol l)).const_mul (c k)).mul_const (c l)
    calc ∑ k : Fin 3, ∑ l : Fin 3,
            c k * (∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSol l x)) * c l
        = ∑ k : Fin 3, ∑ l : Fin 3,
            ∫ x in Ω, c k * matInner (B x)⁻¹ (uSol k x) (uSol l x) * c l := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l))
      _ = ∑ k : Fin 3, ∫ x in Ω, ∑ l : Fin 3,
            c k * matInner (B x)⁻¹ (uSol k x) (uSol l x) * c l := by
          refine Finset.sum_congr rfl (fun k _ =>
            (integral_finset_sum Finset.univ (fun l _ => hint k l)).symm)
      _ = ∫ x in Ω, ∑ k : Fin 3, ∑ l : Fin 3,
            c k * matInner (B x)⁻¹ (uSol k x) (uSol l x) * c l :=
          (integral_finset_sum Finset.univ (fun k _ =>
            integrable_finset_sum Finset.univ (fun l _ => hint k l))).symm
      _ = ∫ x in Ω, matInner (B x)⁻¹ (fun i => ∑ k : Fin 3, c k * uSol k x i)
            (fun i => ∑ l : Fin 3, c l * uSol l x i) := by
          congr 1; funext x; unfold matInner
          simp [Fin.sum_univ_three]; ring
  -- 3. Strict positive definiteness Msol ≻ 0 via localized curl swirl!
  have hPos : ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < matNormSq Msol c := by
    intro c hc
    have hnn : 0 ≤ matNormSq Msol c := by
      rw [hQuad c]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hBinv.2.2.2] with x hx
      exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hzero : (∫ x in Ω, matNormSq (B x)⁻¹ (fun i => ∑ k : Fin 3, c k * uSol k x i)) = 0 := by
      rw [← hQuad c]; exact h0.symm
    set uc : E3 → Fin 3 → ℝ := fun x i => ∑ k : Fin 3, c k * uSol k x i
    have hmem_uc : ∀ i : Fin 3, MemLp (fun x => uc x i) 2 (volume.restrict Ω) := fun i => by
      have hsum : (fun x => uc x i) = ∑ k : Fin 3, (fun x => c k * uSol k x i) := by
        funext x; unfold uc; simp
      rw [hsum]
      exact memLp_finset_sum Finset.univ (fun k _ => (hmem_uSol k i).const_mul (c k))
    have hae0 : ∀ᵐ x ∂volume.restrict Ω, matNormSq (B x)⁻¹ (uc x) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by
          filter_upwards [hBinv.2.2.2] with x hx
          exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1)
        (integrable_matInner_of_elliptic hBinv hmem_uc hmem_uc)).mp hzero
    have huc_zero : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, uc x i = 0 := by
      filter_upwards [hae0, hBinv.2.2.2] with x hx0 hxBinv
      have h1 : bMax⁻¹ * vecNormSq (uc x) ≤ 0 := by linarith [(hxBinv.2.2.2 (uc x)).1]
      have h2 : vecNormSq (uc x) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 hBinv.1) (vecNormSq_nonneg _)
      intro i; exact congr_fun ((vecNormSq_eq_zero_iff (uc x)).mp h2) i
    -- Test against localized curl swirl u_swirl = ∇ξ × c ∈ S_0!
    set uSwirl : E3 → Fin 3 → ℝ := fun x =>
      cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) c
    have huSwirl_S0 : IsSolenoidalZeroFlux Ω H.H1Zero H.ψBasis uSwirl :=
      H.compact_curl_mem_S0 ξ c hξ_cd hξ_cs hξ_sub
    -- Show ∫ (∑ c_k w_k) · uSwirl = ∫ (∑ c_k Bw_k)ᵀ B⁻¹ uSwirl = ∫ ucᵀ B⁻¹ uSwirl = 0!
    have horth_c : ∀ k : Fin 3,
        (∫ x in Ω, matInner (B x)⁻¹ (Bw k x) (uSwirl x)) =
        ∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSwirl x) := by
      intro k
      have h0k := H.projSol_orth (Bw k) uSwirl (hmem_Bw k) huSwirl_S0
      have hsub : (∫ x in Ω, matInner (B x)⁻¹ (fun i => Bw k x i - uSol k x i) (uSwirl x)) =
          (∫ x in Ω, matInner (B x)⁻¹ (Bw k x) (uSwirl x)) -
          (∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSwirl x)) := by
        have hpt : ∀ x, matInner (B x)⁻¹ (fun i => Bw k x i - uSol k x i) (uSwirl x) =
            matInner (B x)⁻¹ (Bw k x) (uSwirl x) - matInner (B x)⁻¹ (uSol k x) (uSwirl x) := by
          intro x; unfold matInner
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun j _ => by ring)
        simp_rw [hpt]
        exact integral_sub (integrable_matInner_of_elliptic hBinv (hmem_Bw k) huSwirl_S0.1.1)
          (integrable_matInner_of_elliptic hBinv (hmem_uSol k) huSwirl_S0.1.1)
      linarith
    have hdot_eq_zero :
        (∫ x in Ω, vecDot (fun i => ∑ k : Fin 3, c k * dipoleWeight x0 k x i) (uSwirl x)) = 0 := by
      have h1 : (∫ x in Ω, vecDot (fun i => ∑ k : Fin 3, c k * dipoleWeight x0 k x i) (uSwirl x)) =
          ∑ k : Fin 3, c k * ∫ x in Ω, matInner (B x)⁻¹ (Bw k x) (uSwirl x) := by
        have hcongr : ∀ k : Fin 3,
            (∫ x in Ω, matInner (B x)⁻¹ (Bw k x) (uSwirl x)) =
            ∫ x in Ω, vecDot (dipoleWeight x0 k x) (uSwirl x) := by
          intro k
          refine integral_congr_ae ?_
          filter_upwards [H.hB.2.2.2] with x hxB
          rw [matInner_symm hxB.inv_symm, matInner_eq_dotProduct]
          have hBw_eq : Bw k x = (B x).mulVec (dipoleWeight x0 k x) := rfl
          rw [hBw_eq, Matrix.mulVec_mulVec, hxB.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
          rfl
        simp_rw [hcongr]
        have hterm : ∀ k : Fin 3,
            c k * (∫ x in Ω, vecDot (dipoleWeight x0 k x) (uSwirl x)) =
            ∫ x in Ω, c k * vecDot (dipoleWeight x0 k x) (uSwirl x) :=
          fun k => (integral_const_mul _ _).symm
        simp_rw [hterm]
        rw [← integral_finset_sum Finset.univ (fun k _ =>
          (integrable_vecDot_of_memLp (hw_memLp k) huSwirl_S0.1.1).const_mul (c k))]
        congr 1; funext x; unfold vecDot
        simp [Fin.sum_univ_three]; ring
      rw [h1]
      simp_rw [horth_c]
      have hterm2 : ∀ k : Fin 3,
          c k * (∫ x in Ω, matInner (B x)⁻¹ (uSol k x) (uSwirl x)) =
          ∫ x in Ω, c k * matInner (B x)⁻¹ (uSol k x) (uSwirl x) :=
        fun k => (integral_const_mul _ _).symm
      simp_rw [hterm2]
      rw [← integral_finset_sum Finset.univ (fun k _ =>
        (integrable_matInner_of_elliptic hBinv (hmem_uSol k) huSwirl_S0.1.1).const_mul (c k))]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [huc_zero] with x hx
      have hsum : (∑ k : Fin 3, c k * matInner (B x)⁻¹ (uSol k x) (uSwirl x)) =
          matInner (B x)⁻¹ (uc x) (uSwirl x) := by
        unfold matInner uc; simp [Fin.sum_univ_three]; ring
      rw [hsum]
      have huc0 : uc x = 0 := funext hx
      rw [huc0]; unfold matInner; simp
    have hibp := integral_dipoleWeight_dot_curl_bump ξ c c hξ_ibp hξ_int
    rw [hdot_eq_zero] at hibp
    have hcnorm0 : vecNormSq c = 0 := by
      unfold vecNormSq
      exact (mul_eq_zero.mp hibp.symm).resolve_right hξ_pos.ne'
    exact hc ((vecNormSq_eq_zero_iff c).mp hcnorm0)
  have hMsol_posDef : Msol.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm hSym) ?_
    intro c hc
    have h1 := hPos c hc
    rw [matNormSq_eq_dotProduct] at h1
    simpa using h1
  have hMsol_unit : IsUnit Msol.det := hMsol_posDef.det_pos.ne'.isUnit
  have hMsol_inv_mul : Msol * Msol⁻¹ = 1 := Matrix.mul_nonsing_inv Msol hMsol_unit
  have hMsol_mul_inv : Msol⁻¹ * Msol = 1 := Matrix.nonsing_inv_mul Msol hMsol_unit
  -- 4. Static dipole trial for any target m ∈ ℝ³
  refine ⟨hSym, hPos, hMsol_unit, ?_⟩
  intro m γ jTrial
  have hmem_δj : ∀ i : Fin 3, MemLp (fun x => ∑ l : Fin 3, γ l * uSol l x i) 2 (volume.restrict Ω) := by
    intro i
    have hsum : (fun x => ∑ l : Fin 3, γ l * uSol l x i) =
        ∑ l : Fin 3, (fun x => γ l * uSol l x i) := by funext x; simp
    rw [hsum]
    exact memLp_finset_sum Finset.univ (fun l _ => (hmem_uSol l i).const_mul (γ l))
  have hdiv : IsWeakDivFreeNoFlux Ω H.H1Zero jTrial := by
    refine ⟨fun i => (hJbar.1 i).add (hmem_δj i), ?_⟩
    intro v hv
    have hpt : ∀ x, vecDot (jTrial x) (v.grad x) =
        vecDot (Jbar x) (v.grad x) + ∑ l : Fin 3, γ l * vecDot (uSol l x) (v.grad x) := by
      intro x; unfold vecDot jTrial; simp [Fin.sum_univ_three]; ring
    simp_rw [hpt]
    rw [integral_add (integrable_vecDot_of_memLp hJbar.1 v.memLp_grad)
        (integrable_finset_sum Finset.univ (fun l _ =>
          (integrable_vecDot_of_memLp (hmem_uSol l) v.memLp_grad).const_mul (γ l))),
      hJbar.2 v hv, zero_add,
      integral_finset_sum Finset.univ (fun l _ =>
        (integrable_vecDot_of_memLp (hmem_uSol l) v.memLp_grad).const_mul (γ l))]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [integral_const_mul, (huSol_S0 l).1.2 v hv, mul_zero]
  have hflux : ∀ a : Fin M, (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (jTrial x)) =
      ∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jbar x) := by
    intro a
    have hpt : ∀ x, vecDot ((H.ψBasis a).grad x) (jTrial x) =
        vecDot ((H.ψBasis a).grad x) (Jbar x) +
        ∑ l : Fin 3, γ l * vecDot ((H.ψBasis a).grad x) (uSol l x) := by
      intro x; unfold vecDot jTrial; simp [Fin.sum_univ_three]; ring
    simp_rw [hpt]
    rw [integral_add (integrable_vecDot_of_memLp (H.ψBasis a).memLp_grad hJbar.1)
        (integrable_finset_sum Finset.univ (fun l _ =>
          (integrable_vecDot_of_memLp (H.ψBasis a).memLp_grad (hmem_uSol l)).const_mul (γ l))),
      integral_finset_sum Finset.univ (fun l _ =>
        (integrable_vecDot_of_memLp (H.ψBasis a).memLp_grad (hmem_uSol l)).const_mul (γ l))]
    have h0 : (∑ l : Fin 3, ∫ x in Ω, γ l * vecDot ((H.ψBasis a).grad x) (uSol l x)) = 0 := by
      refine Finset.sum_eq_zero (fun l _ => ?_)
      rw [integral_const_mul, (huSol_S0 l).2 a, mul_zero]
    rw [h0, add_zero]
  have hdip : ∀ k : Fin 3, dipoleMomentStatic Ω x0 jTrial k = m k := by
    intro k
    unfold dipoleMomentStatic
    have hpt : ∀ x, vecDot (dipoleWeight x0 k x) (jTrial x) =
        vecDot (dipoleWeight x0 k x) (Jbar x) +
        ∑ l : Fin 3, γ l * vecDot (dipoleWeight x0 k x) (uSol l x) := by
      intro x; unfold vecDot jTrial; simp [Fin.sum_univ_three]; ring
    simp_rw [hpt]
    rw [integral_add (integrable_vecDot_of_memLp (hw_memLp k) hJbar.1)
        (integrable_finset_sum Finset.univ (fun l _ =>
          (integrable_vecDot_of_memLp (hw_memLp k) (hmem_uSol l)).const_mul (γ l))),
      integral_finset_sum Finset.univ (fun l _ =>
        (integrable_vecDot_of_memLp (hw_memLp k) (hmem_uSol l)).const_mul (γ l))]
    have hMkl : ∀ l : Fin 3,
        (∫ x in Ω, vecDot (dipoleWeight x0 k x) (uSol l x)) = Msol k l := by
      intro l
      have h1 : (∫ x in Ω, vecDot (dipoleWeight x0 k x) (uSol l x)) =
          ∫ x in Ω, matInner (B x)⁻¹ (Bw k x) (uSol l x) := by
        refine integral_congr_ae ?_
        filter_upwards [H.hB.2.2.2] with x hxB
        rw [matInner_symm hxB.inv_symm, matInner_eq_dotProduct]
        have hBw_eq : Bw k x = (B x).mulVec (dipoleWeight x0 k x) := rfl
        rw [hBw_eq, Matrix.mulVec_mulVec, hxB.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
        rfl
      have h2 := H.projSol_orth (Bw k) (uSol l) (hmem_Bw k) (huSol_S0 l)
      have hsub : (∫ x in Ω, matInner (B x)⁻¹ (fun i => Bw k x i - uSol k x i) (uSol l x)) =
          (∫ x in Ω, matInner (B x)⁻¹ (Bw k x) (uSol l x)) - Msol k l := by
        have hpt2 : ∀ x, matInner (B x)⁻¹ (fun i => Bw k x i - uSol k x i) (uSol l x) =
            matInner (B x)⁻¹ (Bw k x) (uSol l x) - matInner (B x)⁻¹ (uSol k x) (uSol l x) := by
          intro x; unfold matInner
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun j _ => by ring)
        simp_rw [hpt2]
        exact integral_sub (integrable_matInner_of_elliptic hBinv (hmem_Bw k) (hmem_uSol l))
          (integrable_matInner_of_elliptic hBinv (hmem_uSol k) (hmem_uSol l))
      linarith
    have hsum_eq : (∑ l : Fin 3, ∫ x in Ω, γ l * vecDot (dipoleWeight x0 k x) (uSol l x)) =
        Msol.mulVec γ k := by
      unfold Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [integral_const_mul, hMkl l]; ring
    rw [hsum_eq]
    have hMγ : Msol.mulVec γ = fun l => m l - mbar l := by
      dsimp [γ]; rw [Matrix.mulVec_mulVec, hMsol_inv_mul, Matrix.one_mulVec]
    have hMγk : Msol.mulVec γ k = m k - mbar k := congr_fun hMγ k
    dsimp [mbar, dipoleMomentStatic] at hMγk ⊢
    linarith
  have hact : (1 / 4) * (∫ x in Ω, matNormSq (B x)⁻¹ (fun i => jTrial x i - Jbar x i)) =
      (1 / 4) * matNormSq Msol⁻¹ (fun k => m k - mbar k) := by
    have hcongr : (∫ x in Ω, matNormSq (B x)⁻¹ (fun i => jTrial x i - Jbar x i)) =
        ∫ x in Ω, matNormSq (B x)⁻¹ (fun i => ∑ l : Fin 3, γ l * uSol l x i) := by
      congr 1; funext x; congr 1; funext i; dsimp [jTrial]; ring
    rw [hcongr, ← hQuad γ]
    congr 1
    rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
    have hMγ : Msol.mulVec γ = fun k => m k - mbar k := by
      dsimp [γ]; rw [Matrix.mulVec_mulVec, hMsol_inv_mul, Matrix.one_mulVec]
    rw [hMγ, dotProduct_comm]
  exact ⟨hdiv, hflux, hdip, hact⟩

/-! ## 4. Theorem 3(3): Closed-Box Lower Bound & Exact Sphere Integral / Pinch -/

/-- **Exact 3D spherical dipole Gram integral (proved directly from Mathlib!).**
On `Ω = Metric.ball x₀ R` (`R > 0`),
`∫ x in Metric.ball x₀ R, vecDot (dipoleWeight x₀ k x) (dipoleWeight x₀ l x) = (2 π R^5 / 15) δ_{kl}`. -/
theorem ball_dipole_gram_integral (x0 : E3) {R : ℝ} (hR : 0 < R) (k l : Fin 3) :
    (∫ x in Metric.ball x0 R, vecDot (dipoleWeight x0 k x) (dipoleWeight x0 l x)) =
      (2 * Real.pi * R ^ 5 / 15) * (if k = l then (1 : ℝ) else 0) := by
  -- Step 1: Translate ball x0 R to ball 0 R
  have hshift :
      (∫ x in Metric.ball x0 R, vecDot (dipoleWeight x0 k x) (dipoleWeight x0 l x)) =
      ∫ y in Metric.ball (0 : E3) R,
        (1 / 4) * ((if k = l then vecNormSq (fun i => y i) else 0) - y k * y l) := by
    have h1 : (∫ x in Metric.ball x0 R, vecDot (dipoleWeight x0 k x) (dipoleWeight x0 l x)) =
        ∫ x in Metric.ball x0 R,
          (1 / 4) * ((if k = l then vecNormSq (fun i => x i - x0 i) else 0) -
            (x k - x0 k) * (x l - x0 l)) := by
      congr 1; funext x; exact dipoleWeight_dot_eq x0 k l x
    rw [h1]
    have hball : Metric.ball x0 R = (fun y : E3 => y + x0) '' Metric.ball (0 : E3) R := by
      ext z; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
      constructor
      · intro hz; refine ⟨z - x0, ?_, sub_add_cancel z x0⟩; simpa using hz
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    have hmp : MeasurePreserving (fun y : E3 => y + x0) volume volume :=
      measurePreserving_add_right volume x0
    rw [hball, hmp.setIntegral_image_emb (measurableEmbedding_addRight x0)]
    congr 1; funext y
    simp
  rw [hshift]
  -- Step 2: Off-diagonal k ≠ l vanishes by reflection y ↦ update y k (-y k)!
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true, mul_one]
    -- Diagonal: (1/4) ∫_{B_R(0)} (y_0^2 + y_1^2 + y_2^2 - y_k^2) = (1/6) ∫_{B_R(0)} ‖y‖^2
    have hperm : ∀ i j : Fin 3,
        (∫ y in Metric.ball (0 : E3) R, y i ^ 2) = ∫ y in Metric.ball (0 : E3) R, y j ^ 2 := by
      intro i j
      let e : Equiv.Perm (Fin 3) := Equiv.swap i j
      let T : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
      have hT_mp : MeasurePreserving T volume volume := T.measurePreserving
      have hT_ball : T '' Metric.ball (0 : E3) R = Metric.ball (0 : E3) R := by
        ext z; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hz; refine ⟨T.symm z, ?_, T.apply_symm_apply z⟩; simpa using hz
      have hchg : (∫ y in Metric.ball (0 : E3) R, y j ^ 2) =
          ∫ y in Metric.ball (0 : E3) R, (T y) j ^ 2 := by
        conv_lhs => rw [← hT_ball]
        exact hT_mp.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun y : E3 => y j ^ 2) (Metric.ball (0 : E3) R)
      rw [hchg]
      congr 1; funext y
      have hTj : (T y) j = y i := by
        change (WithLp.equiv 2 (Fin 3 → ℝ) (T y)) j = y i
        simp [T, e]
      rw [hTj]
    have hInt_sq : ∀ i : Fin 3, IntegrableOn (fun y : E3 => y i ^ 2) (Metric.ball (0 : E3) R) volume := by
      intro i
      exact ((((EuclideanSpace.proj i).continuous.pow 2).continuousOn).integrableOn_compact
        (isCompact_closedBall (0 : E3) R)).mono_set Metric.ball_subset_closedBall
    have hsum_norm : (∫ y in Metric.ball (0 : E3) R, vecNormSq (fun i => y i)) =
        3 * ∫ y in Metric.ball (0 : E3) R, y k ^ 2 := by
      have h1 : (∫ y in Metric.ball (0 : E3) R, vecNormSq (fun i => y i)) =
          ∑ i : Fin 3, ∫ y in Metric.ball (0 : E3) R, y i ^ 2 := by
        have hrew : (fun y : E3 => vecNormSq (fun i => y i)) = fun y => ∑ i : Fin 3, y i ^ 2 := by
          funext y; unfold vecNormSq vecDot; refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hrew, integral_finset_sum Finset.univ (fun i _ => hInt_sq i)]
      rw [h1, Fin.sum_univ_three, hperm 0 k, hperm 1 k, hperm 2 k]
      ring
    have hdiag_eq :
        (∫ y in Metric.ball (0 : E3) R, (1 / 4) * (vecNormSq (fun i => y i) - y k * y k)) =
        (1 / 6) * ∫ y in Metric.ball (0 : E3) R, ‖y‖ ^ 2 := by
      have hnorm_eq : ∀ y : E3, ‖y‖ ^ 2 = vecNormSq (fun i => y i) := by
        intro y
        rw [EuclideanSpace.norm_sq_eq]
        unfold vecNormSq vecDot
        refine Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs]; ring)
      simp_rw [hnorm_eq]
      rw [integral_const_mul]
      have hsub : (∫ y in Metric.ball (0 : E3) R, (vecNormSq (fun i => y i) - y k * y k)) =
          (∫ y in Metric.ball (0 : E3) R, vecNormSq (fun i => y i)) -
          (∫ y in Metric.ball (0 : E3) R, y k ^ 2) := by
        have hInt_norm : IntegrableOn (fun y : E3 => vecNormSq (fun i => y i)) (Metric.ball (0 : E3) R) volume := by
          have hrew : (fun y : E3 => vecNormSq (fun i => y i)) = fun y => ∑ i : Fin 3, y i ^ 2 := by
            funext y; unfold vecNormSq vecDot; refine Finset.sum_congr rfl (fun i _ => by ring)
          rw [hrew]; exact integrable_finset_sum Finset.univ (fun i _ => hInt_sq i)
        have hkk : (fun y : E3 => y k * y k) = fun y => y k ^ 2 := by funext y; ring
        rw [integral_sub hInt_norm (by rw [hkk]; exact hInt_sq k), hkk]
      rw [hsub, hsum_norm]; ring
    rw [hdiag_eq]
    -- Exact integral ∫_{B_R(0)} ‖y‖^2 = (4 π / 5) R^5 via Layercake + volume_ball_fin_three!
    have hball_normSq : (∫ y in Metric.ball (0 : E3) R, ‖y‖ ^ 2) = (4 * Real.pi / 5) * R ^ 5 := by
      have hInt_n : Integrable (fun y : E3 => ‖y‖ ^ 2) (volume.restrict (Metric.ball (0 : E3) R)) :=
        (((continuous_norm.pow 2).continuousOn).integrableOn_compact
          (isCompact_closedBall (0 : E3) R)).mono_set Metric.ball_subset_closedBall
      have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : E3) R)] fun y : E3 => ‖y‖ ^ 2 :=
        Eventually.of_forall (fun y => sq_nonneg _)
      have hbdd : (fun y : E3 => ‖y‖ ^ 2) ≤ᵐ[volume.restrict (Metric.ball (0 : E3) R)]
          fun _ => R ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact sq_le_sq' (by linarith [norm_nonneg y]) hy.le
      rw [hInt_n.integral_eq_integral_Ioc_meas_le hnn hbdd]
      have hmeas_eq : ∀ t ∈ Set.Ioc (0 : ℝ) (R ^ 2),
          (volume.restrict (Metric.ball (0 : E3) R)).real {y : E3 | t ≤ ‖y‖ ^ 2} =
          (Real.pi * 4 / 3) * (R ^ 3 - t ^ ((3 : ℝ) / 2)) := by
        intro t ht
        have ht0 : 0 < t := ht.1
        have hsqrt_le : Real.sqrt t ≤ R := Real.sqrt_le_iff.mpr ⟨hR.le, ht.2⟩
        have hset : {y : E3 | t ≤ ‖y‖ ^ 2} ∩ Metric.ball (0 : E3) R =
            Metric.ball (0 : E3) R \ Metric.ball (0 : E3) (Real.sqrt t) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball,
            dist_zero_right, not_lt]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h2, ?_⟩
            rw [Real.sqrt_le_left (norm_nonneg y)]
            exact h1
          · rintro ⟨h2, h1⟩
            refine ⟨?_, h2⟩
            exact (Real.sqrt_le_left (norm_nonneg y)).mp h1
        have hmeas_set : MeasurableSet {y : E3 | t ≤ ‖y‖ ^ 2} :=
          measurableSet_le measurable_const (by fun_prop)
        rw [Measure.real, Measure.restrict_apply hmeas_set, hset,
          measure_sdiff (Metric.ball_subset_ball hsqrt_le) measurableSet_ball.nullMeasurableSet
            (measure_ball_lt_top.ne)]
        rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three]
        rw [ENNReal.toReal_sub_of_le (by gcongr) (by finiteness)]
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (Real.sqrt_nonneg t),
          ENNReal.toReal_ofReal (by positivity)]
        have hsqrt3 : Real.sqrt t ^ 3 = t ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 3,
            ← Real.rpow_mul ht0.le]
          norm_num
        rw [hsqrt3]; ring
      have hcongr : (∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
          (volume.restrict (Metric.ball (0 : E3) R)).real {y : E3 | t ≤ ‖y‖ ^ 2}) =
          ∫ t in Set.Ioc (0 : ℝ) (R ^ 2), (Real.pi * 4 / 3) * (R ^ 3 - t ^ ((3 : ℝ) / 2)) :=
        setIntegral_congr_fun measurableSet_Ioc hmeas_eq
      rw [hcongr, ← intervalIntegral.integral_of_le (sq_nonneg R)]
      let F : ℝ → ℝ := fun t => (Real.pi * 4 / 3) * (R ^ 3 * t - (2 / 5) * t ^ ((5 : ℝ) / 2))
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (R ^ 2),
          HasDerivAt F ((Real.pi * 4 / 3) * (R ^ 3 - t ^ ((3 : ℝ) / 2))) t := by
        intro t _
        have h52 : HasDerivAt (fun s : ℝ => s ^ ((5 : ℝ) / 2)) (((5 : ℝ) / 2) * t ^ ((3 : ℝ) / 2)) t := by
          have h := Real.hasDerivAt_rpow_const (x := t) (p := (5 : ℝ) / 2) (Or.inr (by norm_num))
          convert h using 2; norm_num
        have h1 : HasDerivAt (fun s : ℝ => R ^ 3 * s - (2 / 5) * s ^ ((5 : ℝ) / 2))
            (R ^ 3 * 1 - (2 / 5) * (((5 : ℝ) / 2) * t ^ ((3 : ℝ) / 2))) t :=
          ((hasDerivAt_id t).const_mul (R ^ 3)).sub (h52.const_mul (2 / 5))
        convert h1.const_mul (Real.pi * 4 / 3) using 1
        ring
      have hcont : ContinuousOn (fun t : ℝ => (Real.pi * 4 / 3) * (R ^ 3 - t ^ ((3 : ℝ) / 2)))
          (Set.uIcc 0 (R ^ 2)) := by
        refine (continuousOn_const.sub ?_).const_mul _
        exact continuousOn_id.rpow_const (fun t _ => Or.inr (by norm_num))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp [F]
      have hR5 : (R ^ 2) ^ ((5 : ℝ) / 2) = R ^ 5 := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
        norm_num
      rw [Real.zero_rpow (by norm_num), hR5]
      ring
    rw [hball_normSq]; ring
  · simp only [hkl, ite_false, mul_zero, zero_sub]
    -- Reflection flipping only coordinate k sends y k * y l ↦ -(y k * y l) while preserving B_R(0) and volume!
    let signk : Fin 3 → ℝ := fun i => if i = k then -1 else 1
    have hsign_sq : ∀ i : Fin 3, signk i * signk i = 1 := by
      intro i; dsimp [signk]; split_ifs <;> norm_num
    let T : E3 ≃ₗᵢ[ℝ] E3 :=
      { toLinearEquiv :=
          { toFun := fun y => WithLp.toLp 2 (fun i => signk i * y i)
            invFun := fun y => WithLp.toLp 2 (fun i => signk i * y i)
            map_add' := fun x y => by ext i; simp [mul_add]
            map_smul' := fun c x => by ext i; simp [mul_left_comm]
            left_inv := fun y => by ext i; simp [← mul_assoc, hsign_sq i]
            right_inv := fun y => by ext i; simp [← mul_assoc, hsign_sq i] }
        norm_map' := fun y => by
          have h1 : ‖WithLp.toLp 2 (fun i => signk i * y i)‖ ^ 2 = ‖y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [Real.norm_eq_abs, sq_abs]
            change (signk i * y i) ^ 2 = y i ^ 2
            calc (signk i * y i) ^ 2 = (signk i * signk i) * y i ^ 2 := by ring
              _ = 1 * y i ^ 2 := by rw [hsign_sq i]
              _ = y i ^ 2 := one_mul _
          change ‖WithLp.toLp 2 (fun i => signk i * y i)‖ = ‖y‖
          nlinarith [norm_nonneg y, norm_nonneg (WithLp.toLp 2 (fun i => signk i * y i))] }
    have hT_mp : MeasurePreserving T volume volume := T.measurePreserving
    have hT_ball : T '' Metric.ball (0 : E3) R = Metric.ball (0 : E3) R := by
      ext z; simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; refine ⟨T.symm z, ?_, T.apply_symm_apply z⟩; simpa using hz
    have hchg :
        (∫ y in Metric.ball (0 : E3) R, (1 / 4) * -(y k * y l)) =
        ∫ y in Metric.ball (0 : E3) R, (1 / 4) * -((T y) k * (T y) l) := by
      conv_lhs => rw [← hT_ball]
      exact hT_mp.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun y : E3 => (1 / 4) * -(y k * y l)) (Metric.ball (0 : E3) R)
    have hneg :
        (∫ y in Metric.ball (0 : E3) R, (1 / 4) * -((T y) k * (T y) l)) =
        -(∫ y in Metric.ball (0 : E3) R, (1 / 4) * -(y k * y l)) := by
      rw [← integral_neg]
      congr 1; funext y
      have hTk : (T y) k = -y k := by simp [T, signk]
      have hTl : (T y) l = y l := by
        have hlk : l ≠ k := Ne.symm hkl
        simp [T, signk, hlk]
      rw [hTk, hTl]; ring
    linarith

/-- **Theorem 3(3) (Closed-box trajectory-wide lower bound & exact isotropic sphere pinch).** -/
theorem theorem3_part3_closed_box_and_sphere_pinch
    {Ω : Set E3} {T σmax : ℝ}
    (hT : 0 < T) (hσmax : 0 < σmax)
    (v : Fin 3 → E3 → Fin 3 → ℝ)
    (hv_memLp : ∀ k i : Fin 3, MemLp (fun x => v k x i) 2 (volume.restrict Ω))
    (H1Space : WeakH1 Ω → Prop)
    (hv_divFree : ∀ k : Fin 3, IsWeakDivFreeNoFlux Ω H1Space (v k))
    (σ : ℝ → ℝ) (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ)
    (hK_mem : ∀ t ∈ Set.Ioc 0 T, H1Space (Kρ t))
    (hσ_bnd : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x) ∧ σ (ρ t x) ≤ σmax)
    (hj_space : ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hj_time : ∀ k : Fin 3,
      Integrable (fun t : ℝ => ∫ x in Ω, vecDot (v k x) (j t x)) (volume.restrict (Set.Ioc 0 T)))
    (hAct_space : ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun x : E3 =>
        (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict Ω))
    (hAct_time :
      Integrable (fun t : ℝ => ∫ x in Ω,
        (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i))
        (volume.restrict (Set.Ioc 0 T)))
    (hGv_pos : ∀ α : Fin 3 → ℝ, α ≠ 0 → 0 < matNormSq (dipoleGramMatrix Ω v) α) :
    let Gv := dipoleGramMatrix Ω v
    let mSol : Fin 3 → ℝ := dipoleMomentTraj T Ω v j
    (1 / (4 * σmax)) * matNormSq Gv⁻¹ mSol ≤
      (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
        (∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) := by
  intro Gv mSol
  have hGv_sym : ∀ k l : Fin 3, Gv k l = Gv l k := by
    intro k l; unfold Gv dipoleGramMatrix; simp only [Matrix.of_apply]
    congr 1; funext x; exact vecDot_comm _ _
  have hGv_posDef : Gv.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm hGv_sym) ?_
    intro α hα; have h1 := hGv_pos α hα; rw [matNormSq_eq_dotProduct] at h1; simpa using h1
  have hGv_unit : IsUnit Gv.det := hGv_posDef.det_pos.ne'.isUnit
  have hGv_inv : Gv * Gv⁻¹ = 1 := Matrix.mul_nonsing_inv Gv hGv_unit
  have hGv_quad : ∀ α : Fin 3 → ℝ,
      matNormSq Gv α = ∫ x in Ω, vecNormSq (fun i => ∑ k : Fin 3, α k * v k x i) := by
    intro α
    unfold matNormSq matInner Gv dipoleGramMatrix
    simp only [Matrix.of_apply]
    have hterm : ∀ k l : Fin 3,
        α k * (∫ x in Ω, vecDot (v k x) (v l x)) * α l =
        ∫ x in Ω, α k * vecDot (v k x) (v l x) * α l := by
      intro k l
      calc α k * (∫ x in Ω, vecDot (v k x) (v l x)) * α l
          = (α k * α l) * ∫ x in Ω, vecDot (v k x) (v l x) := by ring
        _ = ∫ x in Ω, (α k * α l) * vecDot (v k x) (v l x) := (integral_const_mul _ _).symm
        _ = ∫ x in Ω, α k * vecDot (v k x) (v l x) * α l := by congr 1; funext x; ring
    have hint : ∀ k l : Fin 3,
        Integrable (fun x => α k * vecDot (v k x) (v l x) * α l) (volume.restrict Ω) := fun k l =>
      ((integrable_vecDot_of_memLp (hv_memLp k) (hv_memLp l)).const_mul (α k)).mul_const (α l)
    calc ∑ k : Fin 3, ∑ l : Fin 3, α k * (∫ x in Ω, vecDot (v k x) (v l x)) * α l
        = ∑ k : Fin 3, ∑ l : Fin 3, ∫ x in Ω, α k * vecDot (v k x) (v l x) * α l := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hterm k l))
      _ = ∑ k : Fin 3, ∫ x in Ω, ∑ l : Fin 3, α k * vecDot (v k x) (v l x) * α l := by
          refine Finset.sum_congr rfl (fun k _ => (integral_finset_sum Finset.univ (fun l _ => hint k l)).symm)
      _ = ∫ x in Ω, ∑ k : Fin 3, ∑ l : Fin 3, α k * vecDot (v k x) (v l x) * α l :=
          (integral_finset_sum Finset.univ (fun k _ =>
            integrable_finset_sum Finset.univ (fun l _ => hint k l))).symm
      _ = ∫ x in Ω, vecNormSq (fun i => ∑ k : Fin 3, α k * v k x i) := by
          congr 1; funext x; unfold vecNormSq vecDot; simp [Fin.sum_univ_three]; ring
  -- Slice Cauchy–Schwarz at each t ∈ (0, T]
  have hslice_cs : ∀ (α : Fin 3 → ℝ) (t : ℝ), t ∈ Set.Ioc 0 T →
      (∑ k : Fin 3, α k * ∫ x in Ω, vecDot (v k x) (j t x)) ^ 2 ≤
        σmax * matNormSq Gv α *
          (∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) := by
    intro α t ht
    set vα : E3 → Fin 3 → ℝ := fun x i => ∑ k : Fin 3, α k * v k x i
    set R : E3 → Fin 3 → ℝ := fun x i => j t x i + (Kρ t).grad x i
    have hmem_vα : ∀ i : Fin 3, MemLp (fun x => vα x i) 2 (volume.restrict Ω) := fun i => by
      have : (fun x => vα x i) = ∑ k : Fin 3, (fun x => α k * v k x i) := by funext x; unfold vα; simp
      rw [this]; exact memLp_finset_sum Finset.univ (fun k _ => (hv_memLp k i).const_mul (α k))
    have hmem_R : ∀ i : Fin 3, MemLp (fun x => R x i) 2 (volume.restrict Ω) :=
      fun i => (hj_space t ht i).add ((Kρ t).memLp_grad i)
    have hLHS : (∑ k : Fin 3, α k * ∫ x in Ω, vecDot (v k x) (j t x)) =
        ∫ x in Ω, vecDot (vα x) (R x) := by
      have hterm : ∀ k : Fin 3,
          α k * (∫ x in Ω, vecDot (v k x) (j t x)) =
          ∫ x in Ω, α k * vecDot (v k x) (R x) := by
        intro k
        have hdrift0 : (∫ x in Ω, vecDot (v k x) ((Kρ t).grad x)) = 0 :=
          (hv_divFree k).2 (Kρ t) (hK_mem t ht)
        have hadd : (∫ x in Ω, vecDot (v k x) (R x)) =
            (∫ x in Ω, vecDot (v k x) (j t x)) + (∫ x in Ω, vecDot (v k x) ((Kρ t).grad x)) := by
          have hpt : ∀ x, vecDot (v k x) (R x) =
              vecDot (v k x) (j t x) + vecDot (v k x) ((Kρ t).grad x) := by
            intro x; unfold vecDot R; simp [Fin.sum_univ_three]; ring
          simp_rw [hpt]
          exact integral_add (integrable_vecDot_of_memLp (hv_memLp k) (hj_space t ht))
            (integrable_vecDot_of_memLp (hv_memLp k) (Kρ t).memLp_grad)
        rw [integral_const_mul, hadd, hdrift0, add_zero]
      simp_rw [hterm]
      rw [← integral_finset_sum Finset.univ (fun k _ =>
        (integrable_vecDot_of_memLp (hv_memLp k) hmem_R).const_mul (α k))]
      congr 1; funext x; unfold vecDot vα; simp [Fin.sum_univ_three]; ring
    rw [hLHS, hGv_quad α]
    have hcs := integral_sq_le_mul_integral
      (f := fun x => σmax * vecNormSq (vα x))
      (g := fun x => (σ (ρ t x))⁻¹ * vecNormSq (R x))
      (h := fun x => vecDot (vα x) (R x))
      ((integrable_vecDot_of_memLp hmem_vα hmem_vα).const_mul σmax)
      (hAct_space t ht)
      (integrable_vecDot_of_memLp hmem_vα hmem_R)
      (Eventually.of_forall (fun x => mul_nonneg hσmax.le (vecNormSq_nonneg _)))
      (by
        filter_upwards [hσ_bnd t ht] with x hxσ
        exact mul_nonneg (inv_nonneg.mpr hxσ.1.le) (vecNormSq_nonneg _))
      (by
        filter_upwards [hσ_bnd t ht] with x hxσ
        have hI : IsSymmElliptic (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 := by
          refine ⟨zero_lt_one, le_rfl, fun i j => by simp [Matrix.one_apply, eq_comm], fun ξ => ?_⟩
          rw [matNormSq_eq_dotProduct, Matrix.one_mulVec, one_mul]; exact ⟨le_rfl, le_rfl⟩
        have hpt := dot_sq_le_matNormSq_mul_inv hI (vα x) (R x)
        have h1 : matNormSq (1 : Matrix (Fin 3) (Fin 3) ℝ) (vα x) = vecNormSq (vα x) := by
          rw [matNormSq_eq_dotProduct, Matrix.one_mulVec]; rfl
        have h2 : matNormSq (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ (R x) = vecNormSq (R x) := by
          have hinv1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1 :=
            Matrix.inv_eq_right_inv (Matrix.one_mul 1)
          rw [hinv1, matNormSq_eq_dotProduct, Matrix.one_mulVec]; rfl
        rw [h1, h2] at hpt
        have hratio : 1 ≤ σmax * (σ (ρ t x))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hxσ.1]; exact hxσ.2
        calc (vecDot (vα x) (R x)) ^ 2
            ≤ vecNormSq (vα x) * vecNormSq (R x) := hpt
          _ = 1 * (vecNormSq (vα x) * vecNormSq (R x)) := (one_mul _).symm
          _ ≤ (σmax * (σ (ρ t x))⁻¹) * (vecNormSq (vα x) * vecNormSq (R x)) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))
          _ = (σmax * vecNormSq (vα x)) * ((σ (ρ t x))⁻¹ * vecNormSq (R x)) := by ring)
    rw [integral_const_mul] at hcs
    exact hcs
  -- Time Cauchy–Schwarz and plug in α = Gv⁻¹ mSol
  set α : Fin 3 → ℝ := Gv⁻¹.mulVec mSol
  have hGvα : Gv.mulVec α = mSol := by dsimp [α]; rw [Matrix.mulVec_mulVec, hGv_inv, Matrix.one_mulVec]
  have hnorm_eq : matNormSq Gv⁻¹ mSol = matNormSq Gv α := by
    rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct, hGvα, dotProduct_comm]
  have hdot_eq : vecDot α mSol = matNormSq Gv α := by
    rw [matNormSq_eq_dotProduct, hGvα]; rfl
  have hvol : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hact_nn : 0 ≤ (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
      (∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) := by
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine integral_nonneg_of_ae ?_
    filter_upwards [hσ_bnd t ht] with x hxσ
    exact mul_nonneg (inv_nonneg.mpr hxσ.1.le) (vecNormSq_nonneg _)
  rw [hnorm_eq]
  by_cases hα0 : α = 0
  · rw [hα0]
    have h0 : matNormSq Gv (0 : Fin 3 → ℝ) = 0 := by unfold matNormSq matInner; simp
    rw [h0, mul_zero]; exact hact_nn
  · have hpos : 0 < matNormSq Gv α := hGv_pos α hα0
    set h_t : ℝ → ℝ := fun t => ∑ k : Fin 3, α k * ∫ x in Ω, vecDot (v k x) (j t x)
    set g_t : ℝ → ℝ := fun t =>
      ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)
    have hhint : (∫ t in Set.Ioc 0 T, h_t t) = T * vecDot α mSol := by
      unfold h_t
      rw [integral_finset_sum Finset.univ (fun k _ => (hj_time k).const_mul (α k))]
      dsimp only [mSol, dipoleMomentTraj]
      change (∑ k : Fin 3, ∫ t in Set.Ioc 0 T, α k * ∫ x in Ω, vecDot (v k x) (j t x)) =
          T * ∑ k : Fin 3, α k * ((1 / T) * ∫ t in Set.Ioc 0 T, ∫ x in Ω, vecDot (v k x) (j t x))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul]; field_simp [hT.ne']
    have hcs_time := integral_sq_le_mul_integral
      (f := fun _ : ℝ => σmax * matNormSq Gv α)
      (g := g_t)
      (h := h_t)
      (integrable_const _) hAct_time
      (integrable_finset_sum Finset.univ (fun k _ => (hj_time k).const_mul (α k)))
      (Eventually.of_forall (fun _ => mul_nonneg hσmax.le hpos.le))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine integral_nonneg_of_ae ?_
        filter_upwards [hσ_bnd t ht] with x hxσ
        exact mul_nonneg (inv_nonneg.mpr hxσ.1.le) (vecNormSq_nonneg _))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hslice_cs α t ht)
    rw [hhint, hdot_eq, setIntegral_const, smul_eq_mul, hvol] at hcs_time
    have h4T : 0 < 4 * T := by linarith
    have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT.ne'
    have h4σ : 0 < 4 * σmax := by linarith
    have h1 : T ^ 2 * (matNormSq Gv α) ^ 2 ≤
        T * (σmax * matNormSq Gv α) * (∫ t in Set.Ioc 0 T, g_t t) := by linarith
    have h2 : T * matNormSq Gv α ≤ σmax * (∫ t in Set.Ioc 0 T, g_t t) := by
      have hTp : 0 < T * matNormSq Gv α := mul_pos hT hpos
      nlinarith
    have h3 : (1 / (4 * σmax)) * matNormSq Gv α ≤ (1 / (4 * T)) * (∫ t in Set.Ioc 0 T, g_t t) := by
      rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h4σ h4T]
      linarith
    exact h3

/-- **Theorem 3(3). Algebraic sphere comparison.**
For positive radius and mobility bound, the two matching estimates for the
supplied rate function imply its displayed value. The hypotheses carry
the application of these bounds to the ball. -/
theorem theorem3_part3_sphere_pinch {R σmax : ℝ} (hR : 0 < R) (hσmax : 0 < σmax)
    {Φbox : (Fin 3 → ℝ) → ℝ}
    (hLower : ∀ m : Fin 3 → ℝ,
      (1 / (4 * σmax)) * matNormSq (((2 * Real.pi * R ^ 5 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) m ≤ Φbox m)
    (hUpper : ∀ m : Fin 3 → ℝ,
      Φbox m ≤ (1 / 4) * matNormSq (((σmax * (2 * Real.pi * R ^ 5 / 15)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) m) :
    ∀ m : Fin 3 → ℝ, Φbox m = (15 / (8 * Real.pi * σmax * R ^ 5)) * vecNormSq m := by
  intro m
  have hc1 : 0 < 2 * Real.pi * R ^ 5 / 15 := by positivity
  have hc2 : 0 < σmax * (2 * Real.pi * R ^ 5 / 15) := mul_pos hσmax hc1
  have hinv_smul : ∀ (c : ℝ), c ≠ 0 →
      ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) = c⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro c hc
    have hmul : (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (c⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]
    have hunit : IsUnit (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact (pow_ne_zero 3 hc).isUnit
    calc (c • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹
        = (c • 1)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (c • 1)⁻¹ * ((c • 1) * (c⁻¹ • 1)) := by rw [hmul]
      _ = ((c • 1)⁻¹ * (c • 1)) * (c⁻¹ • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (c⁻¹ • 1) := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = c⁻¹ • 1 := Matrix.one_mul _
  have hsmul_norm : ∀ (c : ℝ),
      matNormSq (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) m = c * vecNormSq m := by
    intro c
    rw [matNormSq_eq_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  have hL := hLower m
  have hU := hUpper m
  rw [hinv_smul _ hc1.ne', hsmul_norm] at hL
  rw [hinv_smul _ hc2.ne', hsmul_norm] at hU
  have hL_eq : (1 / (4 * σmax)) * ((2 * Real.pi * R ^ 5 / 15)⁻¹ * vecNormSq m) =
      (15 / (8 * Real.pi * σmax * R ^ 5)) * vecNormSq m := by
    field_simp [hσmax.ne', Real.pi_pos.ne', hR.ne']; ring
  have hU_eq : (1 / 4) * ((σmax * (2 * Real.pi * R ^ 5 / 15))⁻¹ * vecNormSq m) =
      (15 / (8 * Real.pi * σmax * R ^ 5)) * vecNormSq m := by
    field_simp [hσmax.ne', Real.pi_pos.ne', hR.ne']; ring
  rw [hL_eq] at hL
  rw [hU_eq] at hU
  exact le_antisymm hU hL

end MFT3DLaws

end
