-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import MFT3DLaws.Theorem1
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Theorem 4: Anisotropic Non-Proportional Breakdown and Primal–Dual Enclosures

This file covers parts of Theorem 4.

1. The action enclosure applies to individual fields. The dual enclosure
   assumes the primal rate inequalities. The lift and coarea calculations
   take the specified weak tests, chain rules and disintegration data.
   The interior blend gives a conditional limiting comparison.
   The abstract infimum result assumes comparisons of the cost sets.
2. The Thomson equality criterion uses the mixed pairing. The slab
   identities and numerical examples are algebraic.

The README lists the remaining steps for the physical application.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Matrix
open scoped BigOperators

/-! ## 1. Theorem 4(1a): Primal–Dual Loewner Enclosures -/

/-- **Theorem 4(1a) (Action-level Loewner enclosure for non-proportional anisotropic tensors).**
If `γ_- A_D ⪯ A_σ ⪯ γ_+ A_D` a.e. on `Ω` (`0 < γ_- ≤ γ_+`), then for every static field `(ρ, Kρ, j)`,
`γ_+⁻¹ I^{(A_D,A_D)}[ρ, j] ≤ I^{(A_D,A_σ)}[ρ, j] ≤ γ_-⁻¹ I^{(A_D,A_D)}[ρ, j]`. -/
theorem theorem4_part1_action_enclosure
    {Ω : Set E3} {A_D A_σ : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {dMin dMax sMin sMax γMinus γPlus : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (hAσ : IsUniformlyEllipticField Ω A_σ sMin sMax)
    (hγm : 0 < γMinus) (hγle : γMinus ≤ γPlus)
    (hLoewner : ∀ᵐ x ∂volume.restrict Ω,
      LoewnerLe (γMinus • A_D x) (A_σ x) ∧ LoewnerLe (A_σ x) (γPlus • A_D x))
    (σ : ℝ → ℝ) (ρ : E3 → ℝ) (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ)
    (hσ_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ x))
    (hInt_prop : Integrable (fun x : E3 =>
      (σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i))
      (volume.restrict Ω))
    (hInt_aniso : Integrable (fun x : E3 =>
      (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i))
      (volume.restrict Ω)) :
    γPlus⁻¹ * mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j ≤
      mftActionAnisoStatic Ω σ A_D A_σ ρ Kρ j ∧
    mftActionAnisoStatic Ω σ A_D A_σ ρ Kρ j ≤
      γMinus⁻¹ * mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j := by
  have hγp : 0 < γPlus := lt_of_lt_of_le hγm hγle
  have hscale_ell : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (c l1 l2 : ℝ),
      0 < c → IsSymmElliptic M l1 l2 → IsSymmElliptic (c • M) (c * l1) (c * l2) := by
    intro M c l1 l2 hc hM
    rcases hM with ⟨h1, h12, hsym, hbnd⟩
    refine ⟨mul_pos hc h1, mul_le_mul_of_nonneg_left h12 hc.le, ?_, ?_⟩
    · intro i j; simp [Matrix.smul_apply, hsym i j]
    · intro ξ
      have hsm : matNormSq (c • M) ξ = c * matNormSq M ξ := by
        unfold matNormSq matInner
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [Matrix.smul_apply]; ring
      rw [hsm]
      constructor
      · calc c * l1 * vecNormSq ξ = c * (l1 * vecNormSq ξ) := by ring
          _ ≤ c * matNormSq M ξ := mul_le_mul_of_nonneg_left (hbnd ξ).1 hc.le
      · calc c * matNormSq M ξ ≤ c * (l2 * vecNormSq ξ) := mul_le_mul_of_nonneg_left (hbnd ξ).2 hc.le
          _ = c * l2 * vecNormSq ξ := by ring
  have hscale_inv : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (c l1 l2 : ℝ),
      0 < c → IsSymmElliptic M l1 l2 → (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    intro M c l1 l2 hc hM
    have hM_unit : IsUnit M.det := hM.isUnit_det
    have hcM_unit : IsUnit (c • M).det := (hscale_ell M c l1 l2 hc hM).isUnit_det
    have hmul : (c • M) * (c⁻¹ • M⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_nonsing_inv M hM_unit]
    calc (c • M)⁻¹ = (c • M)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (c • M)⁻¹ * ((c • M) * (c⁻¹ • M⁻¹)) := by rw [hmul]
      _ = ((c • M)⁻¹ * (c • M)) * (c⁻¹ • M⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (c⁻¹ • M⁻¹) := by rw [Matrix.nonsing_inv_mul _ hcM_unit]
      _ = c⁻¹ • M⁻¹ := Matrix.one_mul _
  have hpt : ∀ᵐ x ∂volume.restrict Ω,
      let v : Fin 3 → ℝ := fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i
      γPlus⁻¹ * ((σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ v) ≤
        (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ v ∧
      (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ v ≤
        γMinus⁻¹ * ((σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ v) := by
    filter_upwards [hAD.2.2.2, hAσ.2.2.2, hLoewner, hσ_pos] with x hxD hxσ ⟨hL1, hL2⟩ hσp
    intro v
    have hlow := loewner_inv_antitone hxσ (hscale_ell (A_D x) γPlus dMin dMax hγp hxD) hL2 v
    have hupp := loewner_inv_antitone (hscale_ell (A_D x) γMinus dMin dMax hγm hxD) hxσ hL1 v
    rw [hscale_inv (A_D x) γPlus dMin dMax hγp hxD] at hlow
    rw [hscale_inv (A_D x) γMinus dMin dMax hγm hxD] at hupp
    have hsm_p : matNormSq (γPlus⁻¹ • (A_D x)⁻¹) v = γPlus⁻¹ * matNormSq (A_D x)⁻¹ v := by
      unfold matNormSq matInner
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Matrix.smul_apply]; ring
    have hsm_m : matNormSq (γMinus⁻¹ • (A_D x)⁻¹) v = γMinus⁻¹ * matNormSq (A_D x)⁻¹ v := by
      unfold matNormSq matInner
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Matrix.smul_apply]; ring
    rw [hsm_p] at hlow
    rw [hsm_m] at hupp
    have hσinv : 0 ≤ (σ (ρ x))⁻¹ := inv_nonneg.mpr hσp.le
    constructor
    · calc γPlus⁻¹ * ((σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ v)
          = (σ (ρ x))⁻¹ * (γPlus⁻¹ * matNormSq (A_D x)⁻¹ v) := by ring
        _ ≤ (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ v := mul_le_mul_of_nonneg_left hlow hσinv
    · calc (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ v
          ≤ (σ (ρ x))⁻¹ * (γMinus⁻¹ * matNormSq (A_D x)⁻¹ v) := mul_le_mul_of_nonneg_left hupp hσinv
        _ = γMinus⁻¹ * ((σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ v) := by ring
  unfold mftActionAnisoStatic
  constructor
  · have h1 := integral_mono_ae (hInt_prop.const_mul γPlus⁻¹) hInt_aniso (hpt.mono (fun _ h => h.1))
    rw [integral_const_mul] at h1
    linarith
  · have h2 := integral_mono_ae hInt_aniso (hInt_prop.const_mul γMinus⁻¹) (hpt.mono (fun _ h => h.2))
    rw [integral_const_mul] at h2
    linarith

/-- **Theorem 4(1a) (Primal–dual SCGF enclosure in `EReal`).**
From `γ_+⁻¹ Φ_prop(Q) ≤ Φ_aniso(Q) ≤ γ_-⁻¹ Φ_prop(Q)`, Legendre–Fenchel scaling yields
`γ_-⁻¹ μ_prop(γ_- λ) ≤ μ_aniso(λ) ≤ γ_+⁻¹ μ_prop(γ_+ λ)` for all `λ ∈ ℝ`. -/
theorem theorem4_part1_scgf_enclosure
    {Φ_prop Φ_aniso : ℝ → ℝ} {γMinus γPlus : ℝ}
    (hγm : 0 < γMinus) (hγle : γMinus ≤ γPlus)
    (hRates : ∀ Q : ℝ, γPlus⁻¹ * Φ_prop Q ≤ Φ_aniso Q ∧ Φ_aniso Q ≤ γMinus⁻¹ * Φ_prop Q)
    (lam : ℝ) :
    ((γMinus⁻¹ : ℝ) : EReal) * scgfScalar Φ_prop (γMinus * lam) ≤ scgfScalar Φ_aniso lam ∧
    scgfScalar Φ_aniso lam ≤ ((γPlus⁻¹ : ℝ) : EReal) * scgfScalar Φ_prop (γPlus * lam) := by
  have hγp : 0 < γPlus := lt_of_lt_of_le hγm hγle
  constructor
  · rw [← scgfScalar_scaling hγm lam]
    exact scgfScalar_antitone (fun q => (hRates q).2) lam
  · rw [← scgfScalar_scaling hγp lam]
    exact scgfScalar_antitone (fun q => (hRates q).1) lam

/-! ## 2. Theorem 4(1b–1c): Rough-`L^∞` Equal-Tensor Coarea Equality -/

/-- **Joint convexity of the perspective `(a, b) ↦ a^2 / σ̃(b)` for concave positive `σ̃`.**
Proved directly by elementary Cauchy–Schwarz (no external convex analysis needed!). -/
theorem perspective_convex_of_concave {I : Set ℝ} {σtilde : ℝ → ℝ}
    (hpos : ∀ b ∈ I, 0 < σtilde b)
    (hconc : ∀ b₁ ∈ I, ∀ b₂ ∈ I, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * σtilde b₁ + θ * σtilde b₂ ≤ σtilde ((1 - θ) * b₁ + θ * b₂))
    {a₁ a₂ b₁ b₂ θ : ℝ} (hb₁ : b₁ ∈ I) (hb₂ : b₂ ∈ I) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) * a₁ + θ * a₂) ^ 2 / σtilde ((1 - θ) * b₁ + θ * b₂) ≤
      (1 - θ) * (a₁ ^ 2 / σtilde b₁) + θ * (a₂ ^ 2 / σtilde b₂) := by
  have hs1 : 0 < σtilde b₁ := hpos b₁ hb₁
  have hs2 : 0 < σtilde b₂ := hpos b₂ hb₂
  have hmix_pos : 0 < (1 - θ) * σtilde b₁ + θ * σtilde b₂ := by
    by_cases h0 : θ = 0
    · subst h0; simp [hs1]
    · have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h0)
      nlinarith
  have hdenom : (1 - θ) * σtilde b₁ + θ * σtilde b₂ ≤ σtilde ((1 - θ) * b₁ + θ * b₂) :=
    hconc b₁ hb₁ b₂ hb₂ θ hθ0 hθ1
  have hstep1 :
      ((1 - θ) * a₁ + θ * a₂) ^ 2 / σtilde ((1 - θ) * b₁ + θ * b₂) ≤
      ((1 - θ) * a₁ + θ * a₂) ^ 2 / ((1 - θ) * σtilde b₁ + θ * σtilde b₂) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hmix_pos hdenom
  have hstep2 :
      ((1 - θ) * a₁ + θ * a₂) ^ 2 / ((1 - θ) * σtilde b₁ + θ * σtilde b₂) ≤
      (1 - θ) * (a₁ ^ 2 / σtilde b₁) + θ * (a₂ ^ 2 / σtilde b₂) := by
    rw [div_le_iff₀ hmix_pos]
    have hdiff :
        ((1 - θ) * (a₁ ^ 2 / σtilde b₁) + θ * (a₂ ^ 2 / σtilde b₂)) *
          ((1 - θ) * σtilde b₁ + θ * σtilde b₂) - ((1 - θ) * a₁ + θ * a₂) ^ 2 =
        (1 - θ) * θ * (a₁ * σtilde b₂ - a₂ * σtilde b₁) ^ 2 / (σtilde b₁ * σtilde b₂) := by
      field_simp [hs1.ne', hs2.ne']
      ring
    have hnn : 0 ≤ (1 - θ) * θ * (a₁ * σtilde b₂ - a₂ * σtilde b₁) ^ 2 / (σtilde b₁ * σtilde b₂) := by
      have h1 : 0 ≤ 1 - θ := by linarith
      have h2 : 0 ≤ (a₁ * σtilde b₂ - a₂ * σtilde b₁) ^ 2 := sq_nonneg _
      have h3 : 0 < σtilde b₁ * σtilde b₂ := mul_pos hs1 hs2
      exact div_nonneg (mul_nonneg (mul_nonneg h1 hθ0) h2) h3.le
    linarith
  exact le_trans hstep1 hstep2

/-- **Weak-form flux-tube identity (Step 4.2, valid for rough `L^∞` uniformly elliptic `A_D`).**
If `h ∈ H¹(Ω)` is weak `A_D`-harmonic (`C_D = ∫_Ω ∇h · A_D ∇h`), `G' = g` on `[0, 1]`, and
`Gh ∈ H¹(Ω)` has chain-rule gradient `g(h) ∇h` with `Gh - G(0) - (G(1)-G(0)) h ∈ H¹_{Γ_D}(Ω)`,
then `∫_Ω g(h) (∇h · A_D ∇h) = C_D ∫_0^1 g(s) ds`. -/
theorem theorem4_weak_flux_tube_identity
    {Ω : Set E3} {A_D : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (H1Zero : WeakH1 Ω → Prop)
    (h Gh φ : WeakH1 Ω) (g G : ℝ → ℝ)
    (hh_harm : IsWeakAHarmonic Ω H1Zero A_D h)
    (hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (g s) s)
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hGh_grad : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, Gh.grad x i = g (h.val x) * h.grad x i)
    (hφ_zero : H1Zero φ)
    (hφ_grad : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
      φ.grad x i = Gh.grad x i - (G 1 - G 0) * h.grad x i) :
    let CD : ℝ := ∫ x in Ω, matNormSq (A_D x) (h.grad x)
    (∫ x in Ω, g (h.val x) * matNormSq (A_D x) (h.grad x)) =
      CD * (∫ s in (0 : ℝ)..1, g s) := by
  intro CD
  have hFTC : (∫ s in (0 : ℝ)..1, g s) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hG_deriv s (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [hFTC]
  have horth : (∫ x in Ω, matInner (A_D x) (φ.grad x) (h.grad x)) = 0 := hh_harm φ hφ_zero
  have hsplit : (∫ x in Ω, matInner (A_D x) (φ.grad x) (h.grad x)) =
      (∫ x in Ω, g (h.val x) * matNormSq (A_D x) (h.grad x)) - (G 1 - G 0) * CD := by
    have hcongr : (∫ x in Ω, matInner (A_D x) (φ.grad x) (h.grad x)) =
        ∫ x in Ω, (matInner (A_D x) (Gh.grad x) (h.grad x) -
          (G 1 - G 0) * matNormSq (A_D x) (h.grad x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_grad] with x hx
      unfold matNormSq matInner
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hx i]; ring
    have hGh_eq : (∫ x in Ω, matInner (A_D x) (Gh.grad x) (h.grad x)) =
        ∫ x in Ω, g (h.val x) * matNormSq (A_D x) (h.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [hGh_grad] with x hx
      unfold matNormSq matInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hx i]; ring
    have hsub : (∫ x in Ω, (matInner (A_D x) (Gh.grad x) (h.grad x) -
          (G 1 - G 0) * matNormSq (A_D x) (h.grad x))) =
        (∫ x in Ω, matInner (A_D x) (Gh.grad x) (h.grad x)) -
        ∫ x in Ω, (G 1 - G 0) * matNormSq (A_D x) (h.grad x) :=
      integral_sub
        (integrable_matInner_of_elliptic hAD Gh.memLp_grad h.memLp_grad)
        ((integrable_matInner_of_elliptic hAD h.memLp_grad h.memLp_grad).const_mul (G 1 - G 0))
    rw [hcongr, hsub, hGh_eq, integral_const_mul]
  linarith

/-- **Pointwise `A_D⁻¹` Cauchy–Schwarz lower bound for rough coarea (Step 4.2).**
At every point `x` where `w = ∇h · A_D ∇h > 0`, for any `v ∈ ℝ³`,
`((v · ∇h) / w)^2 * w ≤ vᵀ A_D⁻¹ v`. -/
lemma pointwise_coarea_cs {A_D : Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax : ℝ}
    (hAD : IsSymmElliptic A_D dMin dMax) (gradh v : Fin 3 → ℝ) :
    let w : ℝ := matNormSq A_D gradh
    let a : ℝ := if w = 0 then 0 else vecDot v gradh / w
    a ^ 2 * w ≤ matNormSq A_D⁻¹ v := by
  intro w a
  have hinv := hAD.inv_elliptic
  have hvn : 0 ≤ matNormSq A_D⁻¹ v :=
    le_trans (mul_nonneg hinv.1.le (vecNormSq_nonneg v)) (hinv.2.2.2 v).1
  by_cases hw0 : w = 0
  · simp [a, hw0, hvn]
  · have hw_nn : 0 ≤ w := le_trans (mul_nonneg hAD.1.le (vecNormSq_nonneg gradh)) (hAD.2.2.2 gradh).1
    have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hcs := dot_sq_le_matNormSq_mul_inv hAD gradh v
    rw [vecDot_comm] at hcs
    have ha_eq : a = vecDot v gradh / w := by simp [a, hw0]
    rw [ha_eq]
    have hrew : (vecDot v gradh / w) ^ 2 * w = (vecDot v gradh) ^ 2 / w := by
      field_simp [hw_pos.ne']
    rw [hrew, div_le_iff₀' hw_pos]
    linarith

/-- **Fundamental lemma of the calculus of variations on `(0, 1]`.**
If `g ∈ L¹(0, 1)` satisfies `∫_0^1 ψ(s) g(s) ds = 0` for every continuous `ψ ∈ C([0, 1])`,
then `g = 0` a.e. on `(0, 1]`. Proved via continuous piecewise-linear cutoff approximations
to `1_{[0, t]}` + dominated convergence + `IntervalIntegrable.ae_hasDerivAt_integral`. -/
lemma ae_eq_zero_of_forall_continuous_integral_eq_zero
    {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (horth : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (0 : ℝ) 1) →
      (∫ s in Set.Ioc (0 : ℝ) 1, ψ s * g s) = 0) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), g s = 0 := by
  -- Step 1: For every t ∈ [0, 1], ∫ s in (0:ℝ)..t, g s = 0
  have hint_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..t, g s) = 0 := by
    intro t ht
    -- Continuous ramp ψ_n(s) = max 0 (min 1 (1 - (n + 1) * (s - t))) → 1_{s ≤ t}
    let ψ : ℕ → ℝ → ℝ := fun n s => max 0 (min 1 (1 - ((n : ℝ) + 1) * (s - t)))
    have hψ_cont : ∀ n : ℕ, ContinuousOn (ψ n) (Set.Icc (0 : ℝ) 1) := by
      intro n; dsimp [ψ]; fun_prop
    have hψ_bnd : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ ψ n s ∧ ψ n s ≤ 1 := by
      intro n s; dsimp [ψ]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hlim : Tendsto (fun n : ℕ => ∫ s in Set.Ioc (0 : ℝ) 1, ψ n s * g s) atTop
        (𝓝 (∫ s in Set.Ioc (0 : ℝ) 1, (if s ≤ t then (1 : ℝ) else 0) * g s)) := by
      refine tendsto_integral_of_dominated_convergence (fun s => ‖g s‖) ?_ hg.norm ?_ ?_
      · intro n
        have hmeas : AEStronglyMeasurable (ψ n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          ((hψ_cont n).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        exact hmeas.mul hg.aestronglyMeasurable
      · intro n
        filter_upwards with s
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ_bnd n s).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bnd n s).2
      · filter_upwards with s
        by_cases hst : s ≤ t
        · have hconst : ∀ n : ℕ, ψ n s = 1 := by
            intro n; dsimp [ψ]
            have hge : 1 ≤ 1 - ((n : ℝ) + 1) * (s - t) := by
              have h1 : 0 ≤ ((n : ℝ) + 1) * (t - s) := mul_nonneg (by positivity) (by linarith)
              linarith
            rw [min_eq_left hge, max_eq_right zero_le_one]
          simp only [hst, ↓reduceIte, hconst]
          exact tendsto_const_nhds
        · push Not at hst
          have hev : ∀ᶠ n : ℕ in atTop, ψ n s = 0 := by
            rw [Filter.eventually_atTop]
            refine ⟨Nat.ceil (1 / (s - t)), fun n hn => ?_⟩
            dsimp [ψ]
            have h1 : 1 / (s - t) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
            have h2 : 1 ≤ ((n : ℝ) + 1) * (s - t) := by
              have hst_pos : 0 < s - t := by linarith
              have := (div_le_iff₀ hst_pos).mp h1
              nlinarith
            have hle0 : min 1 (1 - ((n : ℝ) + 1) * (s - t)) ≤ 0 :=
              le_trans (min_le_right _ _) (by linarith)
            exact max_eq_left hle0
          simp only [not_le.mpr hst, ↓reduceIte, zero_mul]
          exact tendsto_const_nhds.congr' (hev.mono (fun n hn => by simp [hn]))
    have hzero_seq : ∀ n : ℕ, (∫ s in Set.Ioc (0 : ℝ) 1, ψ n s * g s) = 0 :=
      fun n => horth (ψ n) (hψ_cont n)
    simp_rw [hzero_seq] at hlim
    have hlim_eq : (∫ s in Set.Ioc (0 : ℝ) 1, (if s ≤ t then (1 : ℝ) else 0) * g s) = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    have hset_eq : (∫ s in Set.Ioc (0 : ℝ) 1, (if s ≤ t then (1 : ℝ) else 0) * g s) =
        ∫ s in (0 : ℝ)..t, g s := by
      rw [intervalIntegral.integral_of_le ht.1]
      have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right ht.2
      have hind : (fun s : ℝ => (if s ≤ t then (1 : ℝ) else 0) * g s) =
          Set.indicator (Set.Iic t) g := by
        funext s
        by_cases h : s ≤ t
        · simp only [h, ↓reduceIte, one_mul]; exact (Set.indicator_of_mem (Set.mem_Iic.mpr h) g).symm
        · simp only [h, ↓reduceIte, zero_mul]; exact (Set.indicator_of_notMem (show s ∉ Set.Iic t from h) g).symm
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      congr 2
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨hs1, hs0, _⟩; exact ⟨hs0, hs1⟩
      · rintro ⟨hs0, hs1⟩; exact ⟨hs1, hs0, le_trans hs1 ht.2⟩
    linarith
  -- Step 2: Apply Lebesgue Differentiation Theorem on (0, 1)
  have hint_int : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hg
  have hae_deriv := hint_int.ae_hasDerivAt_integral
  have hae_ne1 : ∀ᵐ s : ℝ ∂volume, s ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hae_res : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      (s ∈ Set.uIcc (0 : ℝ) 1 → ∀ c ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => ∫ u in c..x, g u) (g s) s) ∧ s ≠ 1 :=
    ae_restrict_of_ae (hae_deriv.and hae_ne1)
  filter_upwards [hae_res, ae_restrict_mem measurableSet_Ioc] with s ⟨hds, hs1⟩ hs_mem
  have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs1⟩
  have h1 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, g u) (g s) s :=
    hds (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hs_mem.1.le, hs_mem.2⟩)
      0 (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  have h2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, g u) 0 s := by
    have hev : (fun x => ∫ u in (0 : ℝ)..x, g u) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with x hx
      exact hint_zero x ⟨hx.1.le, hx.2.le⟩
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-- **Derivation of `ajbar = Q / C_D` a.e. from `CoareaDisintegrationOT6` and `j ∈ H_{div,0}(Ω)`
(Step 4.2 of the paper).**
Testing `j ∈ H_{div,0}(Ω)` against `φ_ψ = Ψ(h) - Ψ(1) h ∈ H¹_{Γ_D}(Ω)` (`Ψ' = ψ`) yields
`∫_0^1 ψ(s) (ajbar(s) - Q / C_D) ds = 0` for all `ψ ∈ C([0, 1])`, forcing `ajbar = Q / C_D` a.e. -/
theorem theorem4_coarea_ajbar_ae
    {Ω : Set E3} {A_D : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax CD Q : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (H1Zero : WeakH1 Ω → Prop)
    (h : WeakH1 Ω) (σtilde : ℝ → ℝ) (k : E3 → ℝ) (j : E3 → Fin 3 → ℝ) (a_k : E3 → ℝ)
    (hj_divfree : IsWeakDivFreeNoFlux Ω H1Zero j)
    (hj_flux : (∫ x in Ω, vecDot (h.grad x) (j x)) = Q)
    (hDis : CoareaDisintegrationOT6 Ω CD σtilde h.val k
      (fun x => if matNormSq (A_D x) (h.grad x) = 0 then 0 else
        vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x))
      a_k
      (fun x => matNormSq (A_D x) (h.grad x)))
    (hTest : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (0 : ℝ) 1) →
      ∃ φ : WeakH1 Ω, H1Zero φ ∧
        ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
          φ.grad x i = (ψ (h.val x) - ∫ s in (0 : ℝ)..1, ψ s) * h.grad x i) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), hDis.ajbar s = Q / CD := by
  have hCD : 0 < CD := hDis.hCD
  have hdiff_int : Integrable (fun s : ℝ => hDis.ajbar s - Q / CD)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hDis.ajbar_int.sub (integrable_const (Q / CD))
  have horth : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (0 : ℝ) 1) →
      (∫ s in Set.Ioc (0 : ℝ) 1, ψ s * (hDis.ajbar s - Q / CD)) = 0 := by
    intro ψ hψ
    rcases hTest ψ hψ with ⟨φ, hφ_zero, hφ_grad⟩
    have hjφ0 : (∫ x in Ω, vecDot (j x) (φ.grad x)) = 0 := hj_divfree.2 φ hφ_zero
    -- On Ω, a_j(x) * w(x) = vecDot (j x) (h.grad x) a.e. (since w = 0 ⇒ ∇h = 0 by ellipticity of A_D)
    have haj_mul : ∀ᵐ x ∂volume.restrict Ω,
        ψ (h.val x) * (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) * matNormSq (A_D x) (h.grad x) =
        ψ (h.val x) * vecDot (j x) (h.grad x) := by
      filter_upwards [hAD.2.2.2] with x hxD
      by_cases hw : matNormSq (A_D x) (h.grad x) = 0
      · have h1 : dMin * vecNormSq (h.grad x) ≤ 0 := by linarith [(hxD.2.2.2 (h.grad x)).1]
        have h2 : vecNormSq (h.grad x) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right h1 hxD.1) (vecNormSq_nonneg _)
        have h3 := (vecNormSq_eq_zero_iff (h.grad x)).mp h2
        have hdot : vecDot (j x) (h.grad x) = 0 := by
          unfold vecDot; simp [h3]
        simp only [hw, ↓reduceIte, mul_zero, hdot]
      · simp only [hw, ↓reduceIte]; rw [mul_assoc, div_mul_cancel₀ _ hw]
    -- Also vecDot (j x) (φ.grad x) = ψ(h(x)) * (j · ∇h) - (∫_0^1 ψ) * (j · ∇h)
    have hsplit_ae : ∀ᵐ x ∂volume.restrict Ω,
        vecDot (j x) (φ.grad x) =
          ψ (h.val x) * (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
            vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) * matNormSq (A_D x) (h.grad x) -
          (∫ s in (0 : ℝ)..1, ψ s) * vecDot (h.grad x) (j x) := by
      filter_upwards [hφ_grad, haj_mul] with x hφx hajx
      rw [hajx, vecDot_comm (h.grad x) (j x)]
      unfold vecDot
      calc ∑ i : Fin 3, j x i * φ.grad x i
          = ∑ i : Fin 3, (ψ (h.val x) * (j x i * h.grad x i) -
              (∫ s in (0 : ℝ)..1, ψ s) * (j x i * h.grad x i)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [hφx i]; ring
        _ = ψ (h.val x) * (∑ i : Fin 3, j x i * h.grad x i) -
              (∫ s in (0 : ℝ)..1, ψ s) * (∑ i : Fin 3, j x i * h.grad x i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    -- Integrability of the two terms on Ω
    have hInt_jφ : Integrable (fun x => vecDot (j x) (φ.grad x)) (volume.restrict Ω) :=
      integrable_vecDot_of_memLp hj_divfree.1 φ.memLp_grad
    have hInt_jh : Integrable (fun x => (∫ s in (0 : ℝ)..1, ψ s) * vecDot (h.grad x) (j x))
        (volume.restrict Ω) :=
      (integrable_vecDot_of_memLp h.memLp_grad hj_divfree.1).const_mul _
    have hInt_term1 : Integrable (fun x =>
        ψ (h.val x) * (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) * matNormSq (A_D x) (h.grad x))
        (volume.restrict Ω) := by
      have heq : (fun x => ψ (h.val x) * (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
            vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) * matNormSq (A_D x) (h.grad x)) =ᵐ[volume.restrict Ω]
          (fun x => vecDot (j x) (φ.grad x) + (∫ s in (0 : ℝ)..1, ψ s) * vecDot (h.grad x) (j x)) := by
        filter_upwards [hsplit_ae] with x hx; linarith
      exact (hInt_jφ.add hInt_jh).congr heq.symm
    have hInt_eq : (∫ x in Ω, ψ (h.val x) * (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) * matNormSq (A_D x) (h.grad x)) =
        (∫ s in (0 : ℝ)..1, ψ s) * Q := by
      have h0 : (∫ x in Ω, vecDot (j x) (φ.grad x)) =
          (∫ x in Ω, ψ (h.val x) * (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
            vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) * matNormSq (A_D x) (h.grad x)) -
          (∫ x in Ω, (∫ s in (0 : ℝ)..1, ψ s) * vecDot (h.grad x) (j x)) := by
        rw [integral_congr_ae hsplit_ae, integral_sub hInt_term1 hInt_jh]
      rw [hjφ0, integral_const_mul, hj_flux] at h0
      linarith
    have hpush := hDis.pushforward_aj ψ hψ
    rw [hInt_eq] at hpush
    -- Now compute ∫_0^1 ψ(s) (ajbar(s) - Q / CD) ds = 0
    have hψ_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ψ s‖ ≤ M := by
      rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ with ⟨M, hM⟩
      exact ⟨M, hM⟩
    rcases hψ_bdd with ⟨M, hM⟩
    have hψ_aem : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hψ.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hInt_ψaj : Integrable (fun s => ψ s * hDis.ajbar s) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hDis.ajbar_int.bdd_mul hψ_aem (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hM s ⟨hs.1.le, hs.2⟩)
    have hInt_ψc : Integrable (fun s => ψ s * (Q / CD)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hψ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const (Q / CD)
    have hrew : (fun s : ℝ => ψ s * (hDis.ajbar s - Q / CD)) =
        fun s => ψ s * hDis.ajbar s - ψ s * (Q / CD) := by funext s; ring
    rw [hrew, integral_sub hInt_ψaj hInt_ψc, hpush, integral_mul_const,
      ← intervalIntegral.integral_of_le zero_le_one]
    ring
  have hae0 := ae_eq_zero_of_forall_continuous_integral_eq_zero hdiff_int horth
  filter_upwards [hae0] with s hs
  linarith

/-- **Derivation of the weak-derivative IBP identity for `kbar` from `CoareaDisintegrationOT6`
and `IsWeakAHarmonic` (Step 4.2 of the paper).**
Testing weak `A_D`-harmonicity of `h` against `w_φ = φ(h) k - φ(0) k_1 (1 - h) - φ(1) k_2 h ∈ H¹_{Γ_D}(Ω)`
yields `∫_0^1 φ'(s) kbar(s) ds + ∫_0^1 φ(s) akbar(s) ds = φ(1) k_2 - φ(0) k_1` for all `φ ∈ C¹([0, 1])`. -/
theorem theorem4_coarea_kbar_weak_ibp
    {Ω : Set E3} {A_D : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax CD k1 k2 : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (H1Zero : WeakH1 Ω → Prop)
    (h Kρ : WeakH1 Ω) (σtilde : ℝ → ℝ) (a_j : E3 → ℝ)
    (hh_harm : IsWeakAHarmonic Ω H1Zero A_D h)
    (hCD_eq : (∫ x in Ω, matNormSq (A_D x) (h.grad x)) = CD)
    (hDis : CoareaDisintegrationOT6 Ω CD σtilde h.val Kρ.val a_j
      (fun x => if matNormSq (A_D x) (h.grad x) = 0 then 0 else
        vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x))
      (fun x => matNormSq (A_D x) (h.grad x)))
    (φ φ' : ℝ → ℝ)
    (hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1))
    (hφ'_cont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1))
    (w : WeakH1 Ω) (hw_zero : H1Zero w)
    (hw_grad : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
      w.grad x i = φ' (h.val x) * Kρ.val x * h.grad x i +
        φ (h.val x) * Kρ.grad x i - (φ 1 * k2 - φ 0 * k1) * h.grad x i)
    (hInt_term1 : Integrable (fun x : E3 =>
      φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x)) (volume.restrict Ω))
    (hInt_term2 : Integrable (fun x : E3 =>
      φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x)) (volume.restrict Ω)) :
    (∫ s in Set.Ioc (0 : ℝ) 1, φ' s * hDis.kbar s) +
      (∫ s in Set.Ioc (0 : ℝ) 1, φ s * hDis.akbar s) =
      φ 1 * k2 - φ 0 * k1 := by
  have hCD : 0 < CD := hDis.hCD
  have horth : (∫ x in Ω, matInner (A_D x) (w.grad x) (h.grad x)) = 0 := hh_harm w hw_zero
  -- ak * matNormSq = matInner (A_D x) (Kρ.grad x) (h.grad x) a.e. by symmetry + ellipticity of A_D
  have hak_mul : ∀ᵐ x ∂volume.restrict Ω,
      φ (h.val x) *
        (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) /
            matNormSq (A_D x) (h.grad x)) *
        matNormSq (A_D x) (h.grad x) =
      φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x) := by
    filter_upwards [hAD.2.2.2] with x hxD
    have hdot_eq : vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) =
        matInner (A_D x) (Kρ.grad x) (h.grad x) := by
      unfold vecDot matMulVec matInner
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hxD.2.2.1 j i]; ring
    by_cases hw0 : matNormSq (A_D x) (h.grad x) = 0
    · have h1 : dMin * vecNormSq (h.grad x) ≤ 0 := by linarith [(hxD.2.2.2 (h.grad x)).1]
      have h2 : vecNormSq (h.grad x) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 hxD.1) (vecNormSq_nonneg _)
      have h3 := (vecNormSq_eq_zero_iff (h.grad x)).mp h2
      have hmi0 : matInner (A_D x) (Kρ.grad x) (h.grad x) = 0 := by
        unfold matInner; simp [h3]
      simp only [hw0, ↓reduceIte, mul_zero, hmi0]
    · simp only [hw0, ↓reduceIte]; rw [mul_assoc, div_mul_cancel₀ _ hw0, hdot_eq]
  have hsplit : ∀ᵐ x ∂volume.restrict Ω,
      matInner (A_D x) (w.grad x) (h.grad x) =
        φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x) +
        φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x) -
        (φ 1 * k2 - φ 0 * k1) * matNormSq (A_D x) (h.grad x) := by
    filter_upwards [hw_grad] with x hwx
    unfold matNormSq matInner
    simp_rw [hwx]
    calc ∑ i : Fin 3, ∑ j : Fin 3,
          (φ' (h.val x) * Kρ.val x * h.grad x i + φ (h.val x) * Kρ.grad x i -
            (φ 1 * k2 - φ 0 * k1) * h.grad x i) * A_D x i j * h.grad x j
        = ∑ i : Fin 3, ∑ j : Fin 3,
          (φ' (h.val x) * Kρ.val x * (h.grad x i * A_D x i j * h.grad x j) +
           φ (h.val x) * (Kρ.grad x i * A_D x i j * h.grad x j) -
           (φ 1 * k2 - φ 0 * k1) * (h.grad x i * A_D x i j * h.grad x j)) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = _ := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hInt_term3 : Integrable (fun x : E3 => (φ 1 * k2 - φ 0 * k1) * matNormSq (A_D x) (h.grad x))
      (volume.restrict Ω) :=
    (integrable_matInner_of_elliptic hAD h.memLp_grad h.memLp_grad).const_mul _
  have h0 : (∫ x in Ω, φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x)) +
      (∫ x in Ω, φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x)) =
      (φ 1 * k2 - φ 0 * k1) * CD := by
    have h12 : Integrable (fun x : E3 =>
        φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x) +
        φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x)) (volume.restrict Ω) :=
      hInt_term1.add hInt_term2
    have h1 : (∫ x in Ω, matInner (A_D x) (w.grad x) (h.grad x)) =
        (∫ x in Ω, φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x)) +
        (∫ x in Ω, φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x)) -
        (∫ x in Ω, (φ 1 * k2 - φ 0 * k1) * matNormSq (A_D x) (h.grad x)) := by
      rw [integral_congr_ae hsplit, integral_sub h12 hInt_term3,
        integral_add hInt_term1 hInt_term2]
    rw [horth, integral_const_mul, hCD_eq] at h1
    linarith
  have hak_int :
      (∫ x in Ω, φ (h.val x) *
        (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) /
            matNormSq (A_D x) (h.grad x)) *
        matNormSq (A_D x) (h.grad x)) =
      ∫ x in Ω, φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x) :=
    integral_congr_ae hak_mul
  rw [hDis.pushforward_k φ' hφ'_cont, hDis.pushforward_ak φ hφ_cont, hak_int]
  have hsum : (1 / CD) * (∫ x in Ω, φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x)) +
      (1 / CD) * (∫ x in Ω, φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x)) =
      (1 / CD) * ((∫ x in Ω, φ' (h.val x) * Kρ.val x * matNormSq (A_D x) (h.grad x)) +
        (∫ x in Ω, φ (h.val x) * matInner (A_D x) (Kρ.grad x) (h.grad x))) := by ring
  rw [hsum, h0]
  field_simp [hCD.ne']

/-- **Theorem 4(1c) (Rough-`L^∞` equal-tensor coarea lower bound via disintegration, proving
`ajbar = Q / C_D` a.e. directly from `CoareaDisintegrationOT6.pushforward_aj`).**
For concave `σ̃ = σ ∘ K⁻¹ > 0` on `K(I_ρ)`, every static admissible `(ρ, Kρ, j)` satisfies
`(C_D / 4) ∫_0^1 (Q / C_D + akbar(s))^2 / σ̃(kbar(s)) ds ≤ I^{(A_D,A_D)}[ρ, j]`. -/
theorem theorem4_part1_coarea_lower_bound
    {Ω : Set E3} {A_D : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax CD Q : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (H1Zero : WeakH1 Ω → Prop)
    (h : WeakH1 Ω) (σ σtilde : ℝ → ℝ) (ρ : E3 → ℝ) (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ)
    (hj_divfree : IsWeakDivFreeNoFlux Ω H1Zero j)
    (hj_flux : (∫ x in Ω, vecDot (h.grad x) (j x)) = Q)
    (hσ_eq : ∀ᵐ x ∂volume.restrict Ω, σ (ρ x) = σtilde (Kρ.val x) ∧ 0 < σtilde (Kρ.val x))
    (hDis : CoareaDisintegrationOT6 Ω CD σtilde h.val Kρ.val
      (fun x => if matNormSq (A_D x) (h.grad x) = 0 then 0 else
        vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x))
      (fun x => if matNormSq (A_D x) (h.grad x) = 0 then 0 else
        vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x))
      (fun x => matNormSq (A_D x) (h.grad x)))
    (hTest : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc (0 : ℝ) 1) →
      ∃ φ : WeakH1 Ω, H1Zero φ ∧
        ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
          φ.grad x i = (ψ (h.val x) - ∫ s in (0 : ℝ)..1, ψ s) * h.grad x i)
    (hkbar_pos : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 < σtilde (hDis.kbar s))
    (hInt_act : Integrable (fun x : E3 =>
      (σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i))
      (volume.restrict Ω))
    (hInt_coarea : Integrable (fun x : E3 =>
      ((if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) +
       (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x))) ^ 2 /
        σtilde (Kρ.val x) * matNormSq (A_D x) (h.grad x)) (volume.restrict Ω)) :
    (CD / 4) * (∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + hDis.akbar s) ^ 2 / σtilde (hDis.kbar s)) ≤
      mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j := by
  have hCD : 0 < CD := hDis.hCD
  have hajbar_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), hDis.ajbar s = Q / CD :=
    theorem4_coarea_ajbar_ae hAD H1Zero h σtilde Kρ.val j _ hj_divfree hj_flux hDis hTest
  have h1 : (∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + hDis.akbar s) ^ 2 / σtilde (hDis.kbar s)) =
      ∫ s in Set.Ioc (0 : ℝ) 1, (hDis.ajbar s + hDis.akbar s) ^ 2 / σtilde (hDis.kbar s) := by
    refine integral_congr_ae ?_
    filter_upwards [hajbar_ae] with s hs
    rw [hs]
  have h2 := hDis.cond_jensen hkbar_pos
  have h3 : (∫ x in Ω,
      ((if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) +
       (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x))) ^ 2 /
        σtilde (Kρ.val x) * matNormSq (A_D x) (h.grad x)) ≤
      ∫ x in Ω, (σ (ρ x))⁻¹ *
        matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) := by
    refine integral_mono_ae hInt_coarea hInt_act ?_
    filter_upwards [hAD.2.2.2, hσ_eq] with x hxD ⟨hσe, hσp⟩
    rw [hσe]
    have hcs := pointwise_coarea_cs hxD (h.grad x) (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)
    dsimp only at hcs
    have hsum_a :
        (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) +
        (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x)) =
        (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) /
            matNormSq (A_D x) (h.grad x)) := by
      by_cases hw : matNormSq (A_D x) (h.grad x) = 0
      · simp [hw]
      · simp [hw, vecDot_add_left, add_div]
    rw [hsum_a]
    have hrew :
        (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) /
            matNormSq (A_D x) (h.grad x)) ^ 2 / σtilde (Kρ.val x) * matNormSq (A_D x) (h.grad x) =
        (σtilde (Kρ.val x))⁻¹ *
          ((if matNormSq (A_D x) (h.grad x) = 0 then 0 else
            vecDot (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) /
              matNormSq (A_D x) (h.grad x)) ^ 2 * matNormSq (A_D x) (h.grad x)) := by
      field_simp [hσp.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hσp.le)
  unfold mftActionAnisoStatic
  rw [h1]
  have h4 : (CD / 4) * (∫ s in Set.Ioc (0 : ℝ) 1, (hDis.ajbar s + hDis.akbar s) ^ 2 / σtilde (hDis.kbar s)) ≤
      (CD / 4) * ((1 / CD) * ∫ x in Ω, (σ (ρ x))⁻¹ *
        matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)) :=
    mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
  have h5 : (CD / 4) * ((1 / CD) * ∫ x in Ω, (σ (ρ x))⁻¹ *
        matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)) =
      (1 / 4) * ∫ x in Ω, (σ (ρ x))⁻¹ *
        matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) := by
    field_simp [hCD.ne']
  linarith

/-- **Interior convex blending and limiting comparison.**

For a positive concave mobility on a convex interval, assume the stated
endpoint and profile membership and integrability of the original,
linear and blended costs. The cost is convex under interior blending.
If the given value is bounded above by every interior blend cost,
it is also bounded above by the original cost. This gives a scaled
bound for a competitor satisfying the displayed inequality.
The passage to infima over physical competitors remains separate. -/
theorem theorem4_part1_interior_blend_and_equality
    {I : Set ℝ} {σtilde : ℝ → ℝ} {CD Q k1 k2 Φ1D : ℝ}
    (hCD : 0 < CD)
    (hI_conv : Convex ℝ I)
    (hpos : ∀ b ∈ I, 0 < σtilde b)
    (hconc : ∀ b₁ ∈ I, ∀ b₂ ∈ I, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * σtilde b₁ + θ * σtilde b₂ ≤ σtilde ((1 - θ) * b₁ + θ * b₂))
    (hk1 : k1 ∈ I) (hk2 : k2 ∈ I)
    (kbar akbar : ℝ → ℝ)
    (hkbar_mem : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), kbar s ∈ I)
    (hInt_kbar : Integrable (fun s : ℝ => (Q / CD + akbar s) ^ 2 / σtilde (kbar s))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hInt_klin : Integrable (fun s : ℝ =>
      (Q / CD + (k2 - k1)) ^ 2 / σtilde ((1 - s) * k1 + s * k2))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hInt_blend : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun s : ℝ =>
        (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
          σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2)))
        (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    -- (1) Convexity bound for every interior blend θ ∈ (0, 1)
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 4) * (∫ s in Set.Ioc (0 : ℝ) 1,
        (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
          σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2))) ≤
      (1 - θ) * ((1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + akbar s) ^ 2 / σtilde (kbar s)) +
      θ * ((1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1,
        (Q / CD + (k2 - k1)) ^ 2 / σtilde ((1 - s) * k1 + s * k2))) ∧
    -- (2) Sending θ ↓ 0 gives Φ1D ≤ F_1D[kbar] whenever Φ1D ≤ F_1D[kbar_θ] for all θ ∈ (0, 1)
    ((∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        Φ1D ≤ (1 / 4) * (∫ s in Set.Ioc (0 : ℝ) 1,
          (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
            σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2)))) →
      Φ1D ≤ (1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + akbar s) ^ 2 / σtilde (kbar s)) ∧
    -- (3) Per-competitor action lower bound: any action a ≥ (CD/4) F_1D[kbar] satisfies CD * Φ1D ≤ a
    (∀ a : ℝ,
      (CD / 4) * (∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + akbar s) ^ 2 / σtilde (kbar s)) ≤ a →
      (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        Φ1D ≤ (1 / 4) * (∫ s in Set.Ioc (0 : ℝ) 1,
          (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
            σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2)))) →
      CD * Φ1D ≤ a) := by
  have hblend : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 4) * (∫ s in Set.Ioc (0 : ℝ) 1,
        (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
          σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2))) ≤
      (1 - θ) * ((1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + akbar s) ^ 2 / σtilde (kbar s)) +
      θ * ((1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1,
        (Q / CD + (k2 - k1)) ^ 2 / σtilde ((1 - s) * k1 + s * k2)) := by
    intro θ hθ
    have hmono : (∫ s in Set.Ioc (0 : ℝ) 1,
        (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
          σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2))) ≤
        ∫ s in Set.Ioc (0 : ℝ) 1,
          ((1 - θ) * ((Q / CD + akbar s) ^ 2 / σtilde (kbar s)) +
           θ * ((Q / CD + (k2 - k1)) ^ 2 / σtilde ((1 - s) * k1 + s * k2))) := by
      refine integral_mono_ae (hInt_blend θ hθ)
        ((hInt_kbar.const_mul (1 - θ)).add (hInt_klin.const_mul θ)) ?_
      filter_upwards [hkbar_mem, ae_restrict_mem measurableSet_Ioc] with s hks hs
      have hklin_mem : (1 - s) * k1 + s * k2 ∈ I :=
        hI_conv hk1 hk2 (by linarith [hs.2]) hs.1.le (by ring)
      have hlin_comb : Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1)) =
          (1 - θ) * (Q / CD + akbar s) + θ * (Q / CD + (k2 - k1)) := by ring
      rw [hlin_comb]
      exact perspective_convex_of_concave hpos hconc hks hklin_mem hθ.1.le hθ.2.le
    rw [integral_add (hInt_kbar.const_mul (1 - θ)) (hInt_klin.const_mul θ),
      integral_const_mul, integral_const_mul] at hmono
    linarith
  have hlim_step : (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        Φ1D ≤ (1 / 4) * (∫ s in Set.Ioc (0 : ℝ) 1,
          (Q / CD + ((1 - θ) * akbar s + θ * (k2 - k1))) ^ 2 /
            σtilde ((1 - θ) * kbar s + θ * ((1 - s) * k1 + s * k2)))) →
      Φ1D ≤ (1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + akbar s) ^ 2 / σtilde (kbar s) := by
    intro hlow
    set Fk : ℝ := (1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + akbar s) ^ 2 / σtilde (kbar s)
    set Fl : ℝ := (1 / 4) * ∫ s in Set.Ioc (0 : ℝ) 1,
      (Q / CD + (k2 - k1)) ^ 2 / σtilde ((1 - s) * k1 + s * k2)
    have htend : Tendsto (fun θ : ℝ => (1 - θ) * Fk + θ * Fl) (𝓝[>] 0) (𝓝 Fk) := by
      have hc : ContinuousAt (fun θ : ℝ => (1 - θ) * Fk + θ * Fl) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact le_trans (hlow θ hθ) (hblend θ hθ)
  refine ⟨hblend, hlim_step, ?_⟩
  intro a hlow_a hlow_blend
  have h1 := hlim_step hlow_blend
  have h2 : CD * Φ1D ≤ (CD / 4) * ∫ s in Set.Ioc (0 : ℝ) 1,
      (Q / CD + akbar s) ^ 2 / σtilde (kbar s) := by
    have := mul_le_mul_of_nonneg_left h1 hCD.le
    linarith
  linarith

/-- **Theorem 4(1b-lift) (Exact flux-tube lifted upper bound for equal-tensor anisotropic media).**
For any weak `A_D`-harmonic `h` with `C_D = ∫_Ω ∇h · A_D ∇h > 0` and any `C¹([0, 1])` 1D profile
`k1D` with derivative `k1D'` and `0 < σ̃(k1D(s))` on `[0, 1]`, lifting `Kρ(x) = k1D(h(x))`
(`∇Kρ = k1D'(h) ∇h`), `σ(ρ x) = σ̃(k1D(h x))` a.e., and `j(x) = (Q / C_D) A_D(x) ∇h(x)` gives
the exact 3D static action equality:
`mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j = C_D * ((1 / 4) * ∫ s in (0 : ℝ)..1, (Q / C_D + k1D' s)^2 / σ̃(k1D s))`! -/
theorem theorem4_part1_lifted_upper_bound
    {Ω : Set E3} {A_D : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax Q : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (H1Zero : WeakH1 Ω → Prop)
    (h Kρ Gh φ : WeakH1 Ω) (hh_harm : IsWeakAHarmonic Ω H1Zero A_D h)
    (σ σtilde : ℝ → ℝ) (ρ : E3 → ℝ) (j : E3 → Fin 3 → ℝ)
    (k1D k1D' G : ℝ → ℝ)
    (hk1D_cont : ContinuousOn k1D (Set.Icc (0 : ℝ) 1))
    (hk1D'_cont : ContinuousOn k1D' (Set.Icc (0 : ℝ) 1))
    (hσtilde_cont : ContinuousOn σtilde (k1D '' Set.Icc (0 : ℝ) 1))
    (hσtilde_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < σtilde (k1D s))
    (hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G
        ((Q / (∫ x in Ω, matNormSq (A_D x) (h.grad x)) + k1D' s) ^ 2 / σtilde (k1D s)) s)
    (hGh_grad : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
      Gh.grad x i =
        ((Q / (∫ x in Ω, matNormSq (A_D x) (h.grad x)) + k1D' (h.val x)) ^ 2 /
          σtilde (k1D (h.val x))) * h.grad x i)
    (hφ_zero : H1Zero φ)
    (hφ_grad : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
      φ.grad x i = Gh.grad x i - (G 1 - G 0) * h.grad x i)
    (hKρ_grad : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
      Kρ.grad x i = k1D' (h.val x) * h.grad x i)
    (hσ_eq : ∀ᵐ x ∂volume.restrict Ω, σ (ρ x) = σtilde (k1D (h.val x)))
    (hj_eq : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
      j x i = (Q / (∫ x in Ω, matNormSq (A_D x) (h.grad x))) * matMulVec (A_D x) (h.grad x) i) :
    let CD : ℝ := ∫ x in Ω, matNormSq (A_D x) (h.grad x)
    mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j =
      CD * ((1 / 4) * ∫ s in (0 : ℝ)..1, (Q / CD + k1D' s) ^ 2 / σtilde (k1D s)) := by
  intro CD
  let g : ℝ → ℝ := fun s => (Q / CD + k1D' s) ^ 2 / σtilde (k1D s)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.div ((continuousOn_const.add hk1D'_cont).pow 2)
      (hσtilde_cont.comp hk1D_cont (Set.mapsTo_image k1D _))
      (fun s hs => (hσtilde_pos s hs).ne')
  have hft := theorem4_weak_flux_tube_identity hAD H1Zero h Gh φ g G
    hh_harm hG_deriv hg_cont hGh_grad hφ_zero hφ_grad
  have hpt : ∀ᵐ x ∂volume.restrict Ω,
      (σ (ρ x))⁻¹ * matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) =
      g (h.val x) * matNormSq (A_D x) (h.grad x) := by
    filter_upwards [hAD.2.2.2, hKρ_grad, hσ_eq, hj_eq] with x hxD hKg hσe hje
    have hvec : (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i) =
        fun i => (Q / CD + k1D' (h.val x)) * matMulVec (A_D x) (h.grad x) i := by
      funext i
      rw [hje i]
      have hlin : matMulVec (A_D x) (Kρ.grad x) i =
          k1D' (h.val x) * matMulVec (A_D x) (h.grad x) i := by
        unfold matMulVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => by rw [hKg l]; ring)
      rw [hlin]; ring
    rw [hvec, hσe]
    have hsm : matNormSq (A_D x)⁻¹ (fun i => (Q / CD + k1D' (h.val x)) * matMulVec (A_D x) (h.grad x) i) =
        (Q / CD + k1D' (h.val x)) ^ 2 * matNormSq (A_D x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i) := by
      unfold matNormSq matInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    have hcancel : matNormSq (A_D x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i) =
        matNormSq (A_D x) (h.grad x) := by
      rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
      have hmul : (fun i => matMulVec (A_D x) (h.grad x) i) = (A_D x).mulVec (h.grad x) := rfl
      rw [hmul, Matrix.mulVec_mulVec, hxD.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
    rw [hsm, hcancel]
    dsimp [g]; ring
  unfold mftActionAnisoStatic
  rw [integral_congr_ae hpt, hft]
  ring

/-- **Theorem 4(1). Equality of infima given cost comparisons.**

For a positive scale and a nonempty one-dimensional set, assume
the scaled lift into the static set and the lower bound on every
static cost. Equality of the abstract infima then follows without
an attainment assumption. The two hypotheses encode the required
comparisons for the intended application. -/
theorem theorem4_part1_infimum_equality
    {CD : ℝ} (hCD : 0 < CD) (S1D SAP : Set ℝ)
    (h1D_ne : S1D.Nonempty)
    (hLower : ∀ a ∈ SAP, CD * sInf S1D ≤ a)
    (hLift : ∀ b ∈ S1D, CD * b ∈ SAP) :
    sInf SAP = CD * sInf S1D := by
  rcases h1D_ne with ⟨b0, hb0⟩
  have hSAP_ne : SAP.Nonempty := ⟨CD * b0, hLift b0 hb0⟩
  have hUpper : sInf SAP ≤ CD * sInf S1D := by
    have hle : ∀ b ∈ S1D, sInf SAP / CD ≤ b := by
      intro b hb
      rw [div_le_iff₀ hCD]
      have := csInf_le ⟨CD * sInf S1D, hLower⟩ (hLift b hb)
      linarith
    have h1 := le_csInf ⟨b0, hb0⟩ hle
    exact (div_le_iff₀ hCD).mp h1 |> fun h => by linarith
  exact le_antisymm hUpper (le_csInf hSAP_ne hLower)

/-! ## 3. Theorem 4(2): Exact Iff Thomson-Improvement Criterion & Separation Witnesses -/

/-- **Theorem 4(2a) (Exact iff Thomson-improvement criterion `Δ_Th = C_B R_fol - 1 ≥ 0`).**
Let `C_D = ∫_Ω ∇h · A_D ∇h > 0`, `C_B = ∫_Ω ∇ψ_B · B ∇ψ_B > 0`, and
`R_fol = C_D^{-2} ∫_Ω (A_D ∇h)ᵀ B⁻¹ (A_D ∇h)`. Assuming `∫_Ω ∇ψ_B · (A_D ∇h) = C_D`
(which follows immediately from `ψ_B - h ∈ H¹_{Γ_D}(Ω)` and `A_D`-harmonicity of `h`):
(i) `C_B⁻¹ ≤ R_fol`, equivalently `Δ_Th := C_B * R_fol - 1 ≥ 0`;
(ii) `C_B * R_fol = 1` if and only if `A_D ∇h = (C_D / C_B) B ∇ψ_B` a.e. in `Ω` (equivalently
`B⁻¹ A_D ∇h = (C_D / C_B) ∇ψ_B` a.e. in `Ω`), so `Δ_Th > 0` iff `B⁻¹ A_D ∇h` is NOT a
constant scalar multiple of `∇ψ_B` a.e. in `Ω`! -/
theorem theorem4_part2_thomson_iff_criterion
    {Ω : Set E3} {A_D B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax bMin bMax : ℝ}
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax)
    (hB : IsUniformlyEllipticField Ω B bMin bMax)
    (h ψB : WeakH1 Ω)
    (hCD_pos : 0 < ∫ x in Ω, matNormSq (A_D x) (h.grad x))
    (hCB_pos : 0 < ∫ x in Ω, matNormSq (B x) (ψB.grad x))
    (hPair : (∫ x in Ω, vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i)) =
      ∫ x in Ω, matNormSq (A_D x) (h.grad x)) :
    let CD : ℝ := ∫ x in Ω, matNormSq (A_D x) (h.grad x)
    let CB : ℝ := ∫ x in Ω, matNormSq (B x) (ψB.grad x)
    let Rfol : ℝ := CD⁻¹ ^ 2 * ∫ x in Ω, matNormSq (B x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i)
    CB⁻¹ ≤ Rfol ∧
    0 ≤ CB * Rfol - 1 ∧
    (CB * Rfol - 1 = 0 ↔
      ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
        matMulVec (A_D x) (h.grad x) i = c * matMulVec (B x) (ψB.grad x) i) := by
  intro CD CB Rfol
  have hmem_ADh : ∀ i : Fin 3, MemLp (fun x => matMulVec (A_D x) (h.grad x) i) 2 (volume.restrict Ω) :=
    memLp_matMulVec_of_elliptic hAD h.memLp_grad
  have hmem_Bψ : ∀ i : Fin 3, MemLp (fun x => matMulVec (B x) (ψB.grad x) i) 2 (volume.restrict Ω) :=
    memLp_matMulVec_of_elliptic hB ψB.memLp_grad
  have hBinv_ell : IsUniformlyEllipticField Ω (fun x => (B x)⁻¹) bMax⁻¹ bMin⁻¹ := by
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
  -- Exact identity: ∫_Ω |u_fol - CB⁻¹ B ∇ψ_B|²_{B⁻¹} = R_fol - C_B⁻¹!
  set w : E3 → Fin 3 → ℝ := fun x i =>
    CD⁻¹ * matMulVec (A_D x) (h.grad x) i - CB⁻¹ * matMulVec (B x) (ψB.grad x) i
  have hmem_w : ∀ i : Fin 3, MemLp (fun x => w x i) 2 (volume.restrict Ω) :=
    fun i => ((hmem_ADh i).const_mul CD⁻¹).sub ((hmem_Bψ i).const_mul CB⁻¹)
  have hint_w : Integrable (fun x => matNormSq (B x)⁻¹ (w x)) (volume.restrict Ω) :=
    integrable_matInner_of_elliptic hBinv_ell hmem_w hmem_w
  have hw_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ matNormSq (B x)⁻¹ (w x) := by
    filter_upwards [hBinv_ell.2.2.2] with x hx
    exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
  have hdiff_id : (∫ x in Ω, matNormSq (B x)⁻¹ (w x)) = Rfol - CB⁻¹ := by
    have hpt : ∀ᵐ x ∂volume.restrict Ω,
        matNormSq (B x)⁻¹ (w x) =
        CD⁻¹ ^ 2 * matNormSq (B x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i) -
        2 * (CD⁻¹ * CB⁻¹) * vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i) +
        CB⁻¹ ^ 2 * matNormSq (B x) (ψB.grad x) := by
      filter_upwards [hB.2.2.2] with x hxB
      have hBinv_sym := hxB.inv_symm
      set u : Fin 3 → ℝ := fun i => matMulVec (A_D x) (h.grad x) i
      set v : Fin 3 → ℝ := fun i => matMulVec (B x) (ψB.grad x) i
      have hw_eq : w x = fun i => CD⁻¹ * u i + (-CB⁻¹) * v i := by
        funext i; dsimp [w, u, v]; ring
      have hexp : matNormSq (B x)⁻¹ (w x) =
          CD⁻¹ ^ 2 * matNormSq (B x)⁻¹ u - 2 * (CD⁻¹ * CB⁻¹) * matInner (B x)⁻¹ u v +
          CB⁻¹ ^ 2 * matNormSq (B x)⁻¹ v := by
        rw [hw_eq]
        unfold matNormSq
        rw [matInner_add_left, matInner_symm hBinv_sym (fun i => CD⁻¹ * u i),
          matInner_symm hBinv_sym (fun i => (-CB⁻¹) * v i), matInner_add_left, matInner_add_left,
          matInner_smul_left, matInner_smul_right, matInner_smul_left, matInner_smul_right,
          matInner_smul_left, matInner_smul_right, matInner_smul_left, matInner_smul_right,
          matInner_symm hBinv_sym v u]
        ring
      have hcross : matInner (B x)⁻¹ u v = vecDot (ψB.grad x) u := by
        rw [matInner_eq_dotProduct]
        have hv_eq : v = (B x).mulVec (ψB.grad x) := rfl
        rw [hv_eq, Matrix.mulVec_mulVec, hxB.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
        rfl
      have hvv : matNormSq (B x)⁻¹ v = matNormSq (B x) (ψB.grad x) := by
        rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
        have hv_eq : v = (B x).mulVec (ψB.grad x) := rfl
        rw [hv_eq, Matrix.mulVec_mulVec, hxB.inv_mul_self, Matrix.one_mulVec, dotProduct_comm]
      rw [hexp, hcross, hvv]
    rw [integral_congr_ae hpt]
    have hI1 : Integrable (fun x => CD⁻¹ ^ 2 * matNormSq (B x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i))
        (volume.restrict Ω) :=
      (integrable_matInner_of_elliptic hBinv_ell hmem_ADh hmem_ADh).const_mul (CD⁻¹ ^ 2)
    have hI2 : Integrable (fun x => 2 * (CD⁻¹ * CB⁻¹) * vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i))
        (volume.restrict Ω) :=
      (integrable_vecDot_of_memLp ψB.memLp_grad hmem_ADh).const_mul (2 * (CD⁻¹ * CB⁻¹))
    have hI3 : Integrable (fun x => CB⁻¹ ^ 2 * matNormSq (B x) (ψB.grad x)) (volume.restrict Ω) :=
      (integrable_matInner_of_elliptic hB ψB.memLp_grad ψB.memLp_grad).const_mul (CB⁻¹ ^ 2)
    have hI12 : Integrable (fun x =>
        CD⁻¹ ^ 2 * matNormSq (B x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i) -
        2 * (CD⁻¹ * CB⁻¹) * vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i))
        (volume.restrict Ω) := hI1.sub hI2
    rw [integral_add hI12 hI3, integral_sub hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul, hPair]
    dsimp [Rfol, CD, CB]
    field_simp [hCD_pos.ne', hCB_pos.ne']
    ring
  have hge0 : 0 ≤ Rfol - CB⁻¹ := by
    rw [← hdiff_id]
    exact integral_nonneg_of_ae hw_nn
  have hCB_le : CB⁻¹ ≤ Rfol := by linarith
  have hΔ_nn : 0 ≤ CB * Rfol - 1 := by
    have h1 : 1 ≤ CB * Rfol := by
      calc (1 : ℝ) = CB * CB⁻¹ := (mul_inv_cancel₀ hCB_pos.ne').symm
        _ ≤ CB * Rfol := mul_le_mul_of_nonneg_left hCB_le hCB_pos.le
    linarith
  have hiff : CB * Rfol - 1 = 0 ↔
      ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
        matMulVec (A_D x) (h.grad x) i = c * matMulVec (B x) (ψB.grad x) i := by
    constructor
    · intro h0
      have hR_eq : Rfol - CB⁻¹ = 0 := by
        have h1 : CB * Rfol = 1 := by linarith
        have h2 : Rfol = CB⁻¹ := by
          calc Rfol = CB⁻¹ * (CB * Rfol) := by rw [← mul_assoc, inv_mul_cancel₀ hCB_pos.ne', one_mul]
            _ = CB⁻¹ * 1 := by rw [h1]
            _ = CB⁻¹ := mul_one _
        linarith
      rw [← hdiff_id] at hR_eq
      have hae0 : ∀ᵐ x ∂volume.restrict Ω, matNormSq (B x)⁻¹ (w x) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hw_nn hint_w).mp hR_eq
      refine ⟨CD / CB, ?_⟩
      filter_upwards [hae0, hBinv_ell.2.2.2] with x hx0 hxBinv
      have h1 : bMax⁻¹ * vecNormSq (w x) ≤ 0 := by linarith [(hxBinv.2.2.2 (w x)).1]
      have h2 : vecNormSq (w x) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right h1 hBinv_ell.1) (vecNormSq_nonneg _)
      have h3 := (vecNormSq_eq_zero_iff (w x)).mp h2
      intro i
      have hwi : CD⁻¹ * matMulVec (A_D x) (h.grad x) i - CB⁻¹ * matMulVec (B x) (ψB.grad x) i = 0 :=
        congr_fun h3 i
      have hmul := congrArg (fun t : ℝ => CD * t) hwi
      rw [mul_zero, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hCD_pos.ne', one_mul] at hmul
      have hrew : CD * CB⁻¹ * matMulVec (B x) (ψB.grad x) i = (CD / CB) * matMulVec (B x) (ψB.grad x) i := by
        rw [div_eq_mul_inv]
      linarith
    · rintro ⟨c, hc⟩
      -- Determine c = CD / CB from hPair!
      have hc_eq : c = CD / CB := by
        have hpair_c : (∫ x in Ω, vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i)) =
            c * CB := by
          have hcongr : (∫ x in Ω, vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i)) =
              ∫ x in Ω, c * matNormSq (B x) (ψB.grad x) := by
            refine integral_congr_ae ?_
            filter_upwards [hc] with x hx
            unfold vecDot matNormSq matInner
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp only
            rw [hx i]
            unfold matMulVec
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [hcongr, integral_const_mul]
        rw [hPair] at hpair_c
        change CD = c * CB at hpair_c
        rw [hpair_c, mul_div_cancel_right₀ c hCB_pos.ne']
      subst hc_eq
      have hw0 : ∀ᵐ x ∂volume.restrict Ω, matNormSq (B x)⁻¹ (w x) = 0 := by
        filter_upwards [hc] with x hx
        have hw_zero : w x = 0 := by
          funext i; dsimp [w]; rw [hx i]
          rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hCD_pos.ne', one_mul, sub_self]
        rw [hw_zero]; unfold matNormSq matInner; simp
      have hdiff0 : Rfol - CB⁻¹ = 0 := by rw [← hdiff_id]; exact integral_eq_zero_of_ae hw0
      have hR : Rfol = CB⁻¹ := by linarith
      rw [hR, mul_inv_cancel₀ hCB_pos.ne', sub_self]
  exact ⟨hCB_le, hΔ_nn, hiff⟩

/-- **Theorem 4(2b) (Exact 2-layer parallel composite slab gap formula, `eq. (6.3)`).** -/
theorem theorem4_part2_two_layer_slab
    {L A f1 f2 D1 D2 σ1 σ2 : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hf1 : 0 < f1) (hf2 : 0 < f2)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) :
    let CB : ℝ := (A / L) * (f1 * σ1 + f2 * σ2)
    let Rfol : ℝ := (L / A) * (f1 * D1 ^ 2 / σ1 + f2 * D2 ^ 2 / σ2) / (f1 * D1 + f2 * D2) ^ 2
    Rfol - CB⁻¹ =
      (L / A) * (f1 * f2 * (D1 * σ2 - D2 * σ1) ^ 2) /
        (σ1 * σ2 * (f1 * D1 + f2 * D2) ^ 2 * (f1 * σ1 + f2 * σ2)) ∧
    (0 < Rfol - CB⁻¹ ↔ D1 / σ1 ≠ D2 / σ2) := by
  intro CB Rfol
  have hDsum : 0 < f1 * D1 + f2 * D2 := by positivity
  have hσsum : 0 < f1 * σ1 + f2 * σ2 := by positivity
  have hid :
      Rfol - CB⁻¹ =
        (L / A) * (f1 * f2 * (D1 * σ2 - D2 * σ1) ^ 2) /
          (σ1 * σ2 * (f1 * D1 + f2 * D2) ^ 2 * (f1 * σ1 + f2 * σ2)) := by
    dsimp [CB, Rfol]
    field_simp [hL.ne', hA.ne', hσ1.ne', hσ2.ne', hDsum.ne', hσsum.ne']
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hden : 0 < σ1 * σ2 * (f1 * D1 + f2 * D2) ^ 2 * (f1 * σ1 + f2 * σ2) := by positivity
  have hpre : 0 < (L / A) * (f1 * f2) := by positivity
  constructor
  · intro hpos heq
    have hcross : D1 * σ2 - D2 * σ1 = 0 := by
      have h1 : D1 * σ2 = D2 * σ1 := by
        have := (div_eq_div_iff hσ1.ne' hσ2.ne').mp heq
        exact this
      linarith
    rw [hcross] at hpos
    simp at hpos
  · intro hne
    have hcross_ne : D1 * σ2 - D2 * σ1 ≠ 0 := by
      intro h0
      apply hne
      rw [div_eq_div_iff hσ1.ne' hσ2.ne']
      linarith
    have hsq : 0 < (D1 * σ2 - D2 * σ1) ^ 2 := sq_pos_of_ne_zero hcross_ne
    have hnum : 0 < (L / A) * (f1 * f2 * (D1 * σ2 - D2 * σ1) ^ 2) := by positivity
    exact div_pos hnum hden

/-- **Theorem 4 Remark (Off-diagonal constant-tensor gap with zero bulk curl).**
On the laterally periodic slab `[0, L] × 𝕋²` with `a_{xx} > 0`, `a_{xx} a_{yy} - a_{xy}^2 > 0`,
`C_B = (A/L) a_{xx}` and `R_fol = (L/A) a_{yy} / (a_{xx} a_{yy} - a_{xy}^2)` satisfy
`R_fol - C_B⁻¹ = (L/A) a_{xy}^2 / (a_{xx} (a_{xx} a_{yy} - a_{xy}^2)) > 0 ↔ a_{xy} ≠ 0`. -/
theorem theorem4_remark_offdiag_slab_gap
    {L A axx ayy axy : ℝ}
    (hL : 0 < L) (hA : 0 < A) (haxx : 0 < axx) (hdet : 0 < axx * ayy - axy ^ 2) :
    let CB : ℝ := (A / L) * axx
    let Rfol : ℝ := (L / A) * (ayy / (axx * ayy - axy ^ 2))
    Rfol - CB⁻¹ = (L / A) * (axy ^ 2 / (axx * (axx * ayy - axy ^ 2))) ∧
    (0 < Rfol - CB⁻¹ ↔ axy ≠ 0) := by
  intro CB Rfol
  have hid : Rfol - CB⁻¹ = (L / A) * (axy ^ 2 / (axx * (axx * ayy - axy ^ 2))) := by
    dsimp [CB, Rfol]
    have h1 : (A / L * axx)⁻¹ = (L / A) * axx⁻¹ := by field_simp [hL.ne', hA.ne', haxx.ne']
    rw [h1, ← mul_sub]
    congr 1
    rw [sub_eq_iff_eq_add, div_eq_iff hdet.ne']
    have h2 : (axy ^ 2 / (axx * (axx * ayy - axy ^ 2)) + axx⁻¹) * (axx * ayy - axy ^ 2) =
        axy ^ 2 / axx + (axx * ayy - axy ^ 2) / axx := by
      field_simp [haxx.ne', hdet.ne']
    rw [h2]
    field_simp [haxx.ne']
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hden : 0 < axx * (axx * ayy - axy ^ 2) := mul_pos haxx hdet
  constructor
  · intro hpos h0; subst h0; simp at hpos
  · intro hne
    exact mul_pos (div_pos hL hA) (div_pos (sq_pos_of_ne_zero hne) hden)

/-- **Theorem 4 Remark (Inequivalence of `Δ_Th` and `Δ_Dir`).**
(i) Transverse step `b(y) ∈ {1/2, 3/2}` on `[0, 1]³`: `C_B = G_B = 1` (`Δ_Dir = 0`) while
`R_fol = 4/3` (`Δ_Th = 1/3 > 0`);
(ii) Longitudinal step `b(x) ∈ {1/2, 3/2}` on `[0, 1]³`: `C_B = 3/4, R_fol = 4/3` (`Δ_Th = 0`)
while `G_B = 1` (`Δ_Dir = 1/3 > 0`). -/
theorem theorem4_remark_delta_th_vs_delta_dir :
    (let CB : ℝ := (1 / 2) * (1 / 2) + (1 / 2) * (3 / 2)
     let GB : ℝ := (1 / 2) * (1 / 2) + (1 / 2) * (3 / 2)
     let Rfol : ℝ := (1 / 2) * (1 / 2)⁻¹ + (1 / 2) * (3 / 2)⁻¹
     GB / CB - 1 = 0 ∧ CB * Rfol - 1 = 1 / 3) ∧
    (let CB : ℝ := ((1 / 2) * (1 / 2)⁻¹ + (1 / 2) * (3 / 2)⁻¹)⁻¹
     let GB : ℝ := (1 / 2) * (1 / 2) + (1 / 2) * (3 / 2)
     let Rfol : ℝ := (1 / 2) * (1 / 2)⁻¹ + (1 / 2) * (3 / 2)⁻¹
     CB * Rfol - 1 = 0 ∧ GB / CB - 1 = 1 / 3) := by
  constructor <;> norm_num

end MFT3DLaws

end
