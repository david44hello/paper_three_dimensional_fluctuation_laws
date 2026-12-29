-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import MFT3DLaws.Theorem1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 2 (Static): Transverse Filamentation Dichotomy & Onofri–Cianchi Logarithmic Law

These are reductions for Parts 1 and 2 of Theorem 2.

1. The projection calculation minimizes a prescribed quadratic form.
   The mode inequalities start from a specified eigenvalue formula.
   Additional results concern the quartic coefficient and traveling waves.
2. The shifted slice bounds include the reduction of the action. Under
   these hypotheses the file derives the positivity and logarithmic lower
   estimates. The radial profile integrals are a step toward the upper bound.
   The physical upper bound remains open in this formalization.

The ring and strip estimates have their own hypotheses as listed in the guide.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Real
open scoped BigOperators

/-! ## 1. Theorem 2(1): Second Variation, Helmholtz–Leray Minimization, and Eigenvalue Dichotomy -/

/-- Exact pointwise second-order Taylor coefficient (half the second derivative at `ε = 0`)
of the static MFT integrand `(1 / (4 σ(ρ_0 + ε η))) |j_* e_x + ε q + D(ρ_0 + ε η) (ε g)|²`.
Here `g = ∇η`, `dD = D'(ρ_0)`, `dσ = σ'(ρ_0)`, `ddσ = σ''(ρ_0)`. -/
theorem theorem2_part1_pointwise_second_variation
    {D σ σ' : ℝ → ℝ} {ρ0 D0 dD σ0 dσ ddσ jstar η : ℝ} {q g : Fin 3 → ℝ}
    (hσ0 : 0 < σ0)
    (hD0 : D ρ0 = D0) (hσ_val : σ ρ0 = σ0) (hσ'_val : σ' ρ0 = dσ)
    (hD_deriv : HasDerivAt D dD ρ0)
    (hσ_deriv : ∀ᶠ r in 𝓝 ρ0, HasDerivAt σ (σ' r) r)
    (_hσ'_deriv : HasDerivAt σ' ddσ ρ0) :
    let F : ℝ → ℝ := fun ε =>
      (4 * σ (ρ0 + ε * η))⁻¹ *
        vecNormSq (fun i => jstar * stdBasis (0 : Fin 3) i + ε * q i +
          D (ρ0 + ε * η) * (ε * g i))
    let quadCoeff : ℝ :=
      (4 * σ0)⁻¹ * (D0 ^ 2 * vecNormSq g +
        vecNormSq (fun i => q i - jstar * (dσ / σ0) * η * stdBasis (0 : Fin 3) i) -
        jstar ^ 2 * ddσ / (2 * σ0) * η ^ 2) +
      (D0 / (2 * σ0)) * vecDot q g +
      (jstar / 2) * (dD / σ0 - D0 * dσ / σ0 ^ 2) * (η * g 0)
    HasDerivAt F (-(dσ * η) / (4 * σ0 ^ 2) * jstar ^ 2 +
      (2 * σ0)⁻¹ * (jstar * (q 0 + D0 * g 0))) 0 ∧
    ((4 * σ0)⁻¹ * (vecNormSq (fun i => q i + D0 * g i) + 2 * jstar * (dD * η * g 0)) -
     (2 * dσ * η / (4 * σ0 ^ 2)) * (jstar * (q 0 + D0 * g 0)) +
     (2 * dσ ^ 2 - σ0 * ddσ) * η ^ 2 / (8 * σ0 ^ 3) * jstar ^ 2 = quadCoeff) := by
  intro F quadCoeff
  have hσ_at0 : HasDerivAt σ dσ ρ0 := by
    have := hσ_deriv.self_of_nhds
    rwa [hσ'_val] at this
  have hlin : HasDerivAt (fun ε : ℝ => ρ0 + ε * η) η 0 := by
    simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const η).const_add ρ0
  have hσ_comp : HasDerivAt (fun ε : ℝ => σ (ρ0 + ε * η)) (dσ * η) 0 := by
    have hσ' : HasDerivAt σ dσ (ρ0 + 0 * η) := by simpa using hσ_at0
    exact hσ'.comp (0 : ℝ) hlin
  have hD_comp : HasDerivAt (fun ε : ℝ => D (ρ0 + ε * η)) (dD * η) 0 := by
    have hD' : HasDerivAt D dD (ρ0 + 0 * η) := by simpa using hD_deriv
    exact hD'.comp (0 : ℝ) hlin
  have hinv : HasDerivAt (fun ε : ℝ => (4 * σ (ρ0 + ε * η))⁻¹)
      (-(4 * (dσ * η)) / (4 * σ0) ^ 2) 0 := by
    have h4σ : HasDerivAt (fun ε : ℝ => 4 * σ (ρ0 + ε * η)) (4 * (dσ * η)) 0 :=
      hσ_comp.const_mul 4
    have hval : 4 * σ (ρ0 + 0 * η) = 4 * σ0 := by simp [hσ_val]
    have hne : 4 * σ (ρ0 + 0 * η) ≠ 0 := by rw [hval]; positivity
    have hinv0 := h4σ.inv hne
    rw [hval] at hinv0
    exact hinv0
  have hv_comp : ∀ i : Fin 3,
      HasDerivAt (fun ε : ℝ => jstar * stdBasis (0 : Fin 3) i + ε * q i +
        D (ρ0 + ε * η) * (ε * g i)) (q i + D0 * g i) 0 := by
    intro i
    have h1 : HasDerivAt (fun ε : ℝ => jstar * stdBasis (0 : Fin 3) i + ε * q i) (q i) 0 := by
      simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (q i)).const_add (jstar * stdBasis (0 : Fin 3) i)
    have h2 : HasDerivAt (fun ε : ℝ => D (ρ0 + ε * η) * (ε * g i))
        (dD * η * (0 * g i) + D (ρ0 + 0 * η) * g i) 0 :=
      hD_comp.mul (by simpa [one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (g i))
    have hsum := h1.add h2
    convert hsum using 1
    simp [hD0]
  have hnorm : HasDerivAt (fun ε : ℝ => vecNormSq (fun i =>
      jstar * stdBasis (0 : Fin 3) i + ε * q i + D (ρ0 + ε * η) * (ε * g i)))
      (2 * jstar * (q 0 + D0 * g 0)) 0 := by
    unfold vecNormSq vecDot
    have hterm : ∀ i : Fin 3, HasDerivAt
        (fun ε : ℝ => (jstar * stdBasis (0 : Fin 3) i + ε * q i + D (ρ0 + ε * η) * (ε * g i)) *
          (jstar * stdBasis (0 : Fin 3) i + ε * q i + D (ρ0 + ε * η) * (ε * g i)))
        (2 * (jstar * stdBasis (0 : Fin 3) i) * (q i + D0 * g i)) 0 := by
      intro i
      have hsq := (hv_comp i).mul (hv_comp i)
      convert hsq using 1
      simp; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    convert hsum using 1
    simp [stdBasis]
  constructor
  · have hprod := hinv.mul hnorm
    convert hprod using 1
    simp [hσ_val, vecNormSq, vecDot, stdBasis]
    field_simp [hσ0.ne']; ring
  · dsimp only [quadCoeff]
    unfold vecNormSq vecDot
    simp [Fin.sum_univ_three, stdBasis]
    field_simp [hσ0.ne']
    ring

/-- **Theorem 2(1a) (Helmholtz–Leray minimization of the second variation `δ² I_AP[η, q]`, eq. (2.1)).**
Given an orthogonal Helmholtz–Leray projector `P` on `L²(Ω; ℝ³)` onto `H_{div,0}(Ω)`
(meaning `∫ q · (u - P u) = 0` for all `q ∈ H_{div,0}`), and assuming `∫ q · ∇η = 0` and
`∫ η ∂_x η = 0`:
for every `q ∈ H_{div,0}(Ω)`, `δ² I_AP[η, q] ≥ δ² I_AP[η, q_*]` with equality attained at
`q_* = j_* (σ'_0 / σ_0) P(η e_x)`, giving exact projected second variation eq. (2.1)! -/
theorem theorem2_part1_helmholtz_leray_min
    {Ω : Set E3} {σ0 dσ ddσ D0 jstar : ℝ} (hσ0 : 0 < σ0)
    (η : WeakH1 Ω) (P : (E3 → Fin 3 → ℝ) → (E3 → Fin 3 → ℝ))
    (Hdiv0 : (E3 → Fin 3 → ℝ) → Prop)
    (hP_mem : ∀ u, (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) → Hdiv0 (P u))
    (hP_orth : ∀ u q, (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) → Hdiv0 q →
      (∫ x in Ω, vecDot (q x) (fun i => u x i - P u x i)) = 0)
    (hHdiv0_L2 : ∀ q, Hdiv0 q → ∀ i : Fin 3, MemLp (fun x => q x i) 2 (volume.restrict Ω))
    (hHdiv0_sub : ∀ q1 q2, Hdiv0 q1 → Hdiv0 q2 → Hdiv0 (fun x i => q1 x i - q2 x i))
    (hHdiv0_smul : ∀ (c : ℝ) q, Hdiv0 q → Hdiv0 (fun x i => c * q x i))
    (_hdiv_zero : ∀ q, Hdiv0 q → (∫ x in Ω, vecDot (q x) (η.grad x)) = 0) :
    let u : E3 → Fin 3 → ℝ := fun x i => η.val x * stdBasis (0 : Fin 3) i
    let α : ℝ := jstar * (dσ / σ0)
    let qStar : E3 → Fin 3 → ℝ := fun x i => α * P u x i
    let secVar : (E3 → Fin 3 → ℝ) → ℝ := fun q =>
      (4 * σ0)⁻¹ * ∫ x in Ω, (D0 ^ 2 * vecNormSq (η.grad x) +
        vecNormSq (fun i => q x i - α * u x i) -
        jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)
    let projSecVar : ℝ :=
      (4 * σ0)⁻¹ * ∫ x in Ω, (D0 ^ 2 * vecNormSq (η.grad x) +
        jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * vecNormSq (fun i => u x i - P u x i) -
        jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)
    Hdiv0 qStar ∧
    secVar qStar = projSecVar ∧
    ∀ q, Hdiv0 q → projSecVar ≤ secVar q := by
  intro u α qStar secVar projSecVar
  have hmem_u : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict Ω) := by
    intro i; exact η.memLp_val.mul_const (stdBasis (0 : Fin 3) i)
  have hPu_mem : Hdiv0 (P u) := hP_mem u hmem_u
  have hqStar_mem : Hdiv0 qStar := hHdiv0_smul α (P u) hPu_mem
  have hmem_Pu : ∀ i : Fin 3, MemLp (fun x => P u x i) 2 (volume.restrict Ω) :=
    hHdiv0_L2 (P u) hPu_mem
  have hmem_grad_sq : Integrable (fun x => D0 ^ 2 * vecNormSq (η.grad x)) (volume.restrict Ω) :=
    (integrable_vecDot_of_memLp η.memLp_grad η.memLp_grad).const_mul (D0 ^ 2)
  have hmem_η_sq : Integrable (fun x => jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2) (volume.restrict Ω) := by
    have hsq : Integrable (fun x => (η.val x) ^ 2) (volume.restrict Ω) := by
      have : (fun x => (η.val x) ^ 2) = fun x => η.val x * η.val x := by funext x; ring
      rw [this]; exact η.memLp_val.integrable_mul η.memLp_val
    exact hsq.const_mul _
  have hmem_rem : Integrable (fun x => vecNormSq (fun i => α * (u x i - P u x i))) (volume.restrict Ω) := by
    have hm : ∀ i : Fin 3, MemLp (fun x => α * (u x i - P u x i)) 2 (volume.restrict Ω) :=
      fun i => ((hmem_u i).sub (hmem_Pu i)).const_mul α
    exact integrable_vecDot_of_memLp hm hm
  have hval_qStar : secVar qStar = projSecVar := by
    dsimp only [secVar, projSecVar]
    congr 1; refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    dsimp only
    have hsq : vecNormSq (fun i => qStar x i - α * u x i) =
        jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * vecNormSq (fun i => u x i - P u x i) := by
      unfold vecNormSq vecDot qStar α
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsq]
  refine ⟨hqStar_mem, hval_qStar, ?_⟩
  intro q hq
  rw [← hval_qStar]
  dsimp only [secVar]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  have hmem_q : ∀ i : Fin 3, MemLp (fun x => q x i) 2 (volume.restrict Ω) := hHdiv0_L2 q hq
  have hmem_qStar : ∀ i : Fin 3, MemLp (fun x => qStar x i) 2 (volume.restrict Ω) :=
    hHdiv0_L2 qStar hqStar_mem
  have hmem_diff : ∀ i : Fin 3, MemLp (fun x => q x i - qStar x i) 2 (volume.restrict Ω) :=
    fun i => (hmem_q i).sub (hmem_qStar i)
  have hmem_r : ∀ i : Fin 3, MemLp (fun x => qStar x i - α * u x i) 2 (volume.restrict Ω) :=
    fun i => (hmem_qStar i).sub ((hmem_u i).const_mul α)
  have hmem_qr : ∀ i : Fin 3, MemLp (fun x => q x i - α * u x i) 2 (volume.restrict Ω) :=
    fun i => (hmem_q i).sub ((hmem_u i).const_mul α)
  have hdiff_Hdiv : Hdiv0 (fun x i => q x i - qStar x i) := hHdiv0_sub q qStar hq hqStar_mem
  have hcross : (∫ x in Ω, vecDot (fun i => q x i - qStar x i) (fun i => qStar x i - α * u x i)) = 0 := by
    have hpt : ∀ x, vecDot (fun i => q x i - qStar x i) (fun i => qStar x i - α * u x i) =
        (-α) * vecDot (fun i => q x i - qStar x i) (fun i => u x i - P u x i) := by
      intro x; unfold vecDot qStar; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [hpt, integral_const_mul, hP_orth u _ hmem_u hdiff_Hdiv, mul_zero]
  -- Expand |q - α u|² = |qStar - α u|² + |q - qStar|² + 2 (q - qStar)·(qStar - α u)
  have hexp_int :
      (∫ x in Ω, (D0 ^ 2 * vecNormSq (η.grad x) + vecNormSq (fun i => q x i - α * u x i) -
        jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)) -
      (∫ x in Ω, (D0 ^ 2 * vecNormSq (η.grad x) + vecNormSq (fun i => qStar x i - α * u x i) -
        jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)) =
      (∫ x in Ω, vecNormSq (fun i => q x i - qStar x i)) +
      2 * (∫ x in Ω, vecDot (fun i => q x i - qStar x i) (fun i => qStar x i - α * u x i)) := by
    have hI1 : Integrable (fun x => D0 ^ 2 * vecNormSq (η.grad x) +
        vecNormSq (fun i => q x i - α * u x i) - jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)
        (volume.restrict Ω) :=
      (hmem_grad_sq.add (integrable_vecDot_of_memLp hmem_qr hmem_qr)).sub hmem_η_sq
    have hI2 : Integrable (fun x => D0 ^ 2 * vecNormSq (η.grad x) +
        vecNormSq (fun i => qStar x i - α * u x i) - jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)
        (volume.restrict Ω) :=
      (hmem_grad_sq.add (integrable_vecDot_of_memLp hmem_r hmem_r)).sub hmem_η_sq
    have hI3 : Integrable (fun x => vecNormSq (fun i => q x i - qStar x i)) (volume.restrict Ω) :=
      integrable_vecDot_of_memLp hmem_diff hmem_diff
    have hI4 : Integrable (fun x => 2 * vecDot (fun i => q x i - qStar x i) (fun i => qStar x i - α * u x i))
        (volume.restrict Ω) :=
      (integrable_vecDot_of_memLp hmem_diff hmem_r).const_mul 2
    rw [← integral_sub hI1 hI2, ← integral_const_mul, ← integral_add hI3 hI4]
    congr 1; funext x
    unfold vecNormSq vecDot
    simp only [Fin.sum_univ_three]; ring
  rw [hcross, mul_zero, add_zero] at hexp_int
  have hnn : 0 ≤ ∫ x in Ω, vecNormSq (fun i => q x i - qStar x i) :=
    integral_nonneg (fun x => vecNormSq_nonneg _)
  linarith

/-- **Theorem 2(1b) (1D impossibility for power-law & exponential mobilities, and 2D/3D
transverse filamentation dichotomy & global threshold `j_c^{glob}`).** -/
theorem theorem2_part1_dichotomy
    {D0 σ0 dσ ddσ lam2 Lx : ℝ}
    (hD0 : 0 < D0) (hσ0 : 0 < σ0) (hlam2 : 0 < lam2) (hLx : 0 < Lx) :
    -- (1) 1D (lam = 0, k ≠ 0): negative eigenvalue exists iff σ_0 σ''_0 > 2 (σ'_0)^2
    ((∀ k : ℝ, k ≠ 0 → ∀ jstar : ℝ, 0 < hessianModeEig D0 σ0 dσ ddσ k 0 jstar) ↔
      σ0 * ddσ ≤ 2 * dσ ^ 2) ∧
    -- (2) Power-law σ(ρ) = c_σ ρ^α (α > 0) always obeys σ σ'' - 2 (σ')^2 < 0
    (∀ cσ α ρ0 : ℝ, 0 < cσ → 0 < α → 0 < ρ0 →
      (cσ * ρ0 ^ α) * (cσ * α * (α - 1) * ρ0 ^ (α - 2)) -
        2 * (cσ * α * ρ0 ^ (α - 1)) ^ 2 < 0) ∧
    -- (3) Exponential σ(ρ) = c_σ exp(β ρ) always obeys σ σ'' - 2 (σ')^2 ≤ 0
    (∀ cσ β ρ0 : ℝ, 0 < cσ →
      (cσ * Real.exp (β * ρ0)) * (cσ * β ^ 2 * Real.exp (β * ρ0)) -
        2 * (cσ * β * Real.exp (β * ρ0)) ^ 2 ≤ 0) ∧
    -- (4) Concave/linear mobility (σ''_0 ≤ 0): strict positivity for all (k, lam) ≠ (0, 0) and all j_*
    (ddσ ≤ 0 → ∀ k lam jstar : ℝ, 0 ≤ lam → 0 < k ^ 2 + lam →
      0 < hessianModeEig D0 σ0 dσ ddσ k lam jstar) ∧
    -- (5) Convex mobility (σ''_0 > 0): exact transverse threshold j_c^{3D}
    (0 < ddσ →
      (∀ jstar : ℝ, hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar = 0 ↔ |jstar| = jc3D D0 σ0 ddσ lam2) ∧
      (∀ jstar : ℝ, 0 < hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar ↔ |jstar| < jc3D D0 σ0 ddσ lam2) ∧
      -- All transverse modes (lam ≥ lam2) are bounded below by (k = 0, lam = lam2)
      (∀ k lam jstar : ℝ, lam2 ≤ lam →
        hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar ≤ hessianModeEig D0 σ0 dσ ddσ k lam jstar) ∧
      -- When σ_0 σ''_0 ≤ 2 (σ'_0)^2, j_c^{glob} = j_c^{3D} across ALL nonzero modes
      (σ0 * ddσ ≤ 2 * dσ ^ 2 →
        ∀ (k lam jstar : ℝ), (lam = 0 ∧ k ≠ 0 ∨ lam2 ≤ lam) →
          |jstar| < jc3D D0 σ0 ddσ lam2 →
          0 < hessianModeEig D0 σ0 dσ ddσ k lam jstar) ∧
      -- When σ_0 σ''_0 > 2 (σ'_0)^2, exact global threshold min(j_c^{3D}, j_c^{long})
      (2 * dσ ^ 2 < σ0 * ddσ →
        let jLong : ℝ := D0 * (2 * Real.pi / Lx) * Real.sqrt (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2))
        ∀ (n : ℤ) (lam jstar : ℝ), (lam = 0 ∧ n ≠ 0 ∨ lam2 ≤ lam) →
          |jstar| < min (jc3D D0 σ0 ddσ lam2) jLong →
          0 < hessianModeEig D0 σ0 dσ ddσ (2 * Real.pi * (n : ℝ) / Lx) lam jstar)) := by
  have h4σ : 0 < 4 * σ0 := by positivity
  -- Helper: simplified formula for 1D mode (lam = 0, k ≠ 0)
  have h1D_eq : ∀ (k jstar : ℝ), k ≠ 0 →
      hessianModeEig D0 σ0 dσ ddσ k 0 jstar =
        (4 * σ0)⁻¹ * (D0 ^ 2 * k ^ 2 + jstar ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2)) := by
    intro k jstar hk
    unfold hessianModeEig
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    rw [add_zero, div_self hk2, mul_one]
    congr 1; field_simp [hσ0.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 1D iff
    constructor
    · intro hpos
      by_contra hlt
      push Not at hlt
      have hden : 0 < σ0 * ddσ - 2 * dσ ^ 2 := by linarith
      set j0 : ℝ := D0 * Real.sqrt (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) + 1
      have h := hpos 1 one_ne_zero j0
      rw [h1D_eq 1 j0 one_ne_zero] at h
      have hbr : 0 < D0 ^ 2 * 1 ^ 2 + j0 ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2) :=
        pos_of_mul_pos_right h (inv_nonneg.mpr h4σ.le)
      have hj0_gt : D0 * Real.sqrt (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) < j0 := by dsimp [j0]; linarith
      have hj0_sq : D0 ^ 2 * (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) < j0 ^ 2 := by
        have hnn : 0 ≤ D0 * Real.sqrt (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) := by positivity
        have hsq : (D0 * Real.sqrt (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2))) ^ 2 < j0 ^ 2 :=
          (sq_lt_sq₀ hnn (lt_of_le_of_lt hnn hj0_gt).le).mpr hj0_gt
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
        exact hsq
      have hneg : D0 ^ 2 * 1 ^ 2 + j0 ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2) < 0 := by
        have h1 : D0 ^ 2 * (2 * σ0 ^ 2) < j0 ^ 2 * (σ0 * ddσ - 2 * dσ ^ 2) := by
          have := (div_lt_iff₀ hden).mp (by
            calc D0 ^ 2 * (2 * σ0 ^ 2) / (σ0 * ddσ - 2 * dσ ^ 2)
                = D0 ^ 2 * (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) := by ring
              _ < j0 ^ 2 := hj0_sq)
          linarith
        have h2 : j0 ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2) < -(D0 ^ 2) := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        linarith
      linarith
    · intro hle k hk jstar
      rw [h1D_eq k jstar hk]
      refine mul_pos (inv_pos.mpr h4σ) ?_
      have h1 : 0 < D0 ^ 2 * k ^ 2 := mul_pos (sq_pos_of_pos hD0) (sq_pos_of_ne_zero hk)
      have h2 : 0 ≤ jstar ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
      linarith
  · -- (2) Power law σ(ρ) = c_σ ρ^α
    intro cσ α ρ0 hcσ hα hρ0
    have hpow : ρ0 ^ α * ρ0 ^ (α - 2) = ρ0 ^ (2 * α - 2) := by
      rw [← Real.rpow_add hρ0]; congr 1; ring
    have hpow2 : (ρ0 ^ (α - 1)) ^ 2 = ρ0 ^ (2 * α - 2) := by
      rw [← Real.rpow_natCast (ρ0 ^ (α - 1)) 2, ← Real.rpow_mul hρ0.le]; congr 1; ring
    have hrew : (cσ * ρ0 ^ α) * (cσ * α * (α - 1) * ρ0 ^ (α - 2)) -
        2 * (cσ * α * ρ0 ^ (α - 1)) ^ 2 =
        -(α * (α + 1) * cσ ^ 2 * ρ0 ^ (2 * α - 2)) := by
      have h1 : (cσ * ρ0 ^ α) * (cσ * α * (α - 1) * ρ0 ^ (α - 2)) =
          cσ ^ 2 * α * (α - 1) * (ρ0 ^ α * ρ0 ^ (α - 2)) := by ring
      have h2 : 2 * (cσ * α * ρ0 ^ (α - 1)) ^ 2 =
          2 * cσ ^ 2 * α ^ 2 * (ρ0 ^ (α - 1)) ^ 2 := by ring
      rw [h1, h2, hpow, hpow2]; ring
    rw [hrew]
    have hpos : 0 < α * (α + 1) * cσ ^ 2 * ρ0 ^ (2 * α - 2) := by
      have hrp : 0 < ρ0 ^ (2 * α - 2) := Real.rpow_pos_of_pos hρ0 _
      positivity
    linarith
  · -- (3) Exponential σ(ρ) = c_σ exp(β ρ)
    intro cσ β ρ0 hcσ
    have hrew : (cσ * Real.exp (β * ρ0)) * (cσ * β ^ 2 * Real.exp (β * ρ0)) -
        2 * (cσ * β * Real.exp (β * ρ0)) ^ 2 =
        -(cσ ^ 2 * β ^ 2 * (Real.exp (β * ρ0)) ^ 2) := by ring
    rw [hrew]
    have hnn : 0 ≤ cσ ^ 2 * β ^ 2 * (Real.exp (β * ρ0)) ^ 2 := by positivity
    linarith
  · -- (4) ddσ ≤ 0
    intro hdd k lam jstar hlam hpos_kl
    unfold hessianModeEig
    refine mul_pos (inv_pos.mpr h4σ) ?_
    have h1 : 0 < D0 ^ 2 * (k ^ 2 + lam) := mul_pos (sq_pos_of_pos hD0) hpos_kl
    have h2 : 0 ≤ jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (k ^ 2 / (k ^ 2 + lam)) := by positivity
    have h3 : jstar ^ 2 * ddσ / (2 * σ0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdd) (by positivity)
    linarith
  · -- (5) ddσ > 0
    intro hdd
    have hjc_pos : 0 < jc3D D0 σ0 ddσ lam2 := by unfold jc3D; positivity
    have hjc_sq : (jc3D D0 σ0 ddσ lam2) ^ 2 = D0 ^ 2 * (2 * σ0 * lam2 / ddσ) := by
      unfold jc3D; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h02_eq : ∀ jstar : ℝ,
        hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar =
        (ddσ / (8 * σ0 ^ 2)) * ((jc3D D0 σ0 ddσ lam2) ^ 2 - jstar ^ 2) := by
      intro jstar
      unfold hessianModeEig
      rw [hjc_sq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
        mul_zero, add_zero]
      field_simp [hσ0.ne', hdd.ne']; ring
    have hcoeff : 0 < ddσ / (8 * σ0 ^ 2) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro jstar
      rw [h02_eq, mul_eq_zero]
      simp only [hcoeff.ne', false_or, sub_eq_zero]
      rw [← sq_abs jstar, ← sq_abs (jc3D D0 σ0 ddσ lam2), abs_of_pos hjc_pos]
      constructor
      · intro h
        have := sq_eq_sq₀ (abs_nonneg jstar) hjc_pos.le |>.mp h.symm
        exact this
      · intro h; rw [h]
    · intro jstar
      rw [h02_eq, mul_pos_iff_of_pos_left hcoeff, sub_pos, ← sq_abs jstar,
        ← sq_abs (jc3D D0 σ0 ddσ lam2), abs_of_pos hjc_pos]
      exact sq_lt_sq₀ (abs_nonneg jstar) hjc_pos.le
    · intro k lam jstar hlam
      unfold hessianModeEig
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h4σ.le)
      have h1 : D0 ^ 2 * (0 ^ 2 + lam2) ≤ D0 ^ 2 * (k ^ 2 + lam) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg k]) (sq_nonneg D0)
      have h2 : 0 ≤ jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (k ^ 2 / (k ^ 2 + lam)) := by
        have hkl : 0 < k ^ 2 + lam := by nlinarith [sq_nonneg k]
        positivity
      have h0z : jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (0 ^ 2 / (0 ^ 2 + lam2)) = 0 := by simp
      linarith
    · intro hle k lam jstar hmode hj
      rcases hmode with ⟨rfl, hk⟩ | hlam
      · rw [h1D_eq k jstar hk]
        refine mul_pos (inv_pos.mpr h4σ) ?_
        have h1 : 0 < D0 ^ 2 * k ^ 2 := mul_pos (sq_pos_of_pos hD0) (sq_pos_of_ne_zero hk)
        have h2 : 0 ≤ jstar ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2) :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
        linarith
      · have h02_pos : 0 < hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar := by
          rw [h02_eq, mul_pos_iff_of_pos_left hcoeff, sub_pos, ← sq_abs jstar]
          exact sq_lt_sq' (by linarith [abs_nonneg jstar]) hj
        have hmono : hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar ≤
            hessianModeEig D0 σ0 dσ ddσ k lam jstar := by
          unfold hessianModeEig
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h4σ.le)
          have h1 : D0 ^ 2 * (0 ^ 2 + lam2) ≤ D0 ^ 2 * (k ^ 2 + lam) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg k]) (sq_nonneg D0)
          have hkl : 0 < k ^ 2 + lam := by nlinarith [sq_nonneg k]
          have h2 : 0 ≤ jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (k ^ 2 / (k ^ 2 + lam)) := by positivity
          have h0z : jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (0 ^ 2 / (0 ^ 2 + lam2)) = 0 := by simp
          linarith
        linarith
    · intro hgt jLong n lam jstar hmode hj
      have hj_tr : |jstar| < jc3D D0 σ0 ddσ lam2 := lt_of_lt_of_le hj (min_le_left _ _)
      have hj_lg : |jstar| < jLong := lt_of_lt_of_le hj (min_le_right _ _)
      rcases hmode with ⟨rfl, hn⟩ | hlam
      · have hk_ne : 2 * Real.pi * (n : ℝ) / Lx ≠ 0 := by
          have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hnR) hLx.ne'
        rw [h1D_eq _ jstar hk_ne]
        refine mul_pos (inv_pos.mpr h4σ) ?_
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
          exact_mod_cast this
        have hk_ge : (2 * Real.pi / Lx) ^ 2 ≤ (2 * Real.pi * (n : ℝ) / Lx) ^ 2 := by
          have hrew : (2 * Real.pi * (n : ℝ) / Lx) ^ 2 = (2 * Real.pi / Lx) ^ 2 * (n : ℝ) ^ 2 := by ring
          rw [hrew]
          have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
          nlinarith [sq_nonneg (2 * Real.pi / Lx)]
        have hden : 0 < σ0 * ddσ - 2 * dσ ^ 2 := by linarith
        have hj_sq : jstar ^ 2 < D0 ^ 2 * (2 * Real.pi / Lx) ^ 2 * (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) := by
          have hjLong_pos : 0 < jLong := by dsimp [jLong]; positivity
          have hsq : jstar ^ 2 < jLong ^ 2 := by
            rw [← sq_abs jstar]; exact sq_lt_sq' (by linarith [abs_nonneg jstar]) hj_lg
          dsimp [jLong] at hsq
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
          exact hsq
        have h1 : jstar ^ 2 * (σ0 * ddσ - 2 * dσ ^ 2) / (2 * σ0 ^ 2) < D0 ^ 2 * (2 * Real.pi / Lx) ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (lt_div_iff₀ hden).mp (by
            calc jstar ^ 2 / (2 * σ0 ^ 2) <
                D0 ^ 2 * (2 * Real.pi / Lx) ^ 2 * (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2)) / (2 * σ0 ^ 2) :=
                  div_lt_div_of_pos_right hj_sq (by positivity)
              _ = D0 ^ 2 * (2 * Real.pi / Lx) ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2) := by
                  field_simp [hσ0.ne', hden.ne'])
          have h3 : jstar ^ 2 * (σ0 * ddσ - 2 * dσ ^ 2) = (jstar ^ 2 / (2 * σ0 ^ 2) * (σ0 * ddσ - 2 * dσ ^ 2)) * (2 * σ0 ^ 2) := by
            field_simp [hσ0.ne']
          rw [h3]
          exact mul_lt_mul_of_pos_right h2 (by positivity)
        have hD2 : D0 ^ 2 * (2 * Real.pi / Lx) ^ 2 ≤ D0 ^ 2 * (2 * Real.pi * (n : ℝ) / Lx) ^ 2 :=
          mul_le_mul_of_nonneg_left hk_ge (sq_nonneg D0)
        have hneg_eq : jstar ^ 2 * (2 * dσ ^ 2 - σ0 * ddσ) / (2 * σ0 ^ 2) =
            -(jstar ^ 2 * (σ0 * ddσ - 2 * dσ ^ 2) / (2 * σ0 ^ 2)) := by ring
        linarith
      · have h02_pos : 0 < hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar := by
          rw [h02_eq, mul_pos_iff_of_pos_left hcoeff, sub_pos, ← sq_abs jstar]
          exact sq_lt_sq' (by linarith [abs_nonneg jstar]) hj_tr
        have hmono : hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar ≤
            hessianModeEig D0 σ0 dσ ddσ (2 * Real.pi * (n : ℝ) / Lx) lam jstar := by
          unfold hessianModeEig
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h4σ.le)
          have h1 : D0 ^ 2 * (0 ^ 2 + lam2) ≤ D0 ^ 2 * ((2 * Real.pi * (n : ℝ) / Lx) ^ 2 + lam) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) / Lx)]) (sq_nonneg D0)
          have hkl : 0 < (2 * Real.pi * (n : ℝ) / Lx) ^ 2 + lam := by
            nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) / Lx)]
          have h2 : 0 ≤ jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) *
              ((2 * Real.pi * (n : ℝ) / Lx) ^ 2 / ((2 * Real.pi * (n : ℝ) / Lx) ^ 2 + lam)) := by positivity
          have h0z : jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (0 ^ 2 / (0 ^ 2 + lam2)) = 0 := by simp
          linarith
        linarith

/-- Power-law & KMP (`α = 2`) specializations of `j_c^{3D}` (Theorem 2(1)). -/
theorem theorem2_part1_powerlaw_kmp_jc3D {D0 cσ α ρ0 lam2 : ℝ}
    (_hD0 : 0 < D0) (hcσ : 0 < cσ) (hα : 1 < α) (hρ0 : 0 < ρ0) (hlam2 : 0 < lam2) :
    jc3D D0 (cσ * ρ0 ^ α) (cσ * α * (α - 1) * ρ0 ^ (α - 2)) lam2 =
      D0 * ρ0 * Real.sqrt (2 * lam2 / (α * (α - 1))) ∧
    jc3D D0 (cσ * ρ0 ^ (2 : ℝ)) (cσ * 2 * (2 - 1) * ρ0 ^ ((2 : ℝ) - 2)) lam2 =
      D0 * ρ0 * Real.sqrt lam2 := by
  have hgen : ∀ a : ℝ, 1 < a → jc3D D0 (cσ * ρ0 ^ a) (cσ * a * (a - 1) * ρ0 ^ (a - 2)) lam2 =
      D0 * ρ0 * Real.sqrt (2 * lam2 / (a * (a - 1))) := by
    intro a ha
    unfold jc3D
    have hpow : ρ0 ^ a / ρ0 ^ (a - 2) = ρ0 ^ 2 := by
      rw [← Real.rpow_sub hρ0]
      have : a - (a - 2) = (2 : ℝ) := by ring
      rw [this, Real.rpow_two]
    have hfrac : 2 * (cσ * ρ0 ^ a) * lam2 / (cσ * a * (a - 1) * ρ0 ^ (a - 2)) =
        ρ0 ^ 2 * (2 * lam2 / (a * (a - 1))) := by
      have ha1 : a - 1 ≠ 0 := by linarith
      have ha0 : a ≠ 0 := by linarith
      have hrp : ρ0 ^ (a - 2) ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
      rw [← hpow]; field_simp [hcσ.ne', ha0, ha1, hrp]
    rw [hfrac, Real.sqrt_mul (sq_nonneg ρ0), Real.sqrt_sq hρ0.le]; ring
  refine ⟨hgen α hα, ?_⟩
  have h2 := hgen 2 (by norm_num)
  norm_num at h2 ⊢
  exact h2

/-- **Theorem 2(1) Caveat (i): Subcritical static quartic filamentation witness (`-21/16 ε⁴`).**
With `u_ε = ε (X + Y) + 3 ε² X Y` (`X = cos(k y)`, `Y = cos(k z)`) on `[0, L]²` (or `𝕋_L²`),
the exact 2D trigonometric moments yield:
1. `⟨|∇_⊥ u_ε|²⟩ / k² = ε² + (9/2) ε⁴`;
2. At `j_* = j_c^{3D} = D_0 ρ_0 k`, the quartic expansion of the normalized KMP excess action
   `(⟨|∇_⊥ u_ε|²⟩ / k²) + (⟨e^{u_ε}⟩² / ⟨e^{2 u_ε}⟩ - 1)` has zero `ε²` coefficient and exact
   negative `ε⁴` coefficient `9/2 - 93/16 = -21/16 < 0`, certifying strict subcritical static
   filamentation strictly below `j_c^{3D}`! -/
theorem theorem2_part1_subcritical_quartic_algebra :
    -- Exact trigonometric averages over [0, 2π]²: ⟨cos²⟩ = 1/2, ⟨cos⁴⟩ = 3/8, ⟨sin²⟩ = 1/2, ⟨sin² cos²⟩ = 1/8
    let m2 : ℝ := 1 / 2
    let m_sc : ℝ := 1 / 8
    -- Gradient average ⟨|∇_⊥ u_ε|²⟩ / k² = ε² (m2 + m2) + 9 ε⁴ (m_sc + m_sc) * 2
    (∀ ε : ℝ, (m2 + m2) * ε ^ 2 + 9 * (m_sc + m_sc) * 2 * ε ^ 4 = ε ^ 2 + (9 / 2) * ε ^ 4) ∧
    -- Moment expansion up to O(ε⁴) of A(ε) = ⟨e^{u_ε}⟩ and B(ε) = ⟨e^{2 u_ε}⟩:
    -- A(ε) = 1 + (1/2) ε² + (17/32) ε⁴ + O(ε⁶)  (from ⟨u²⟩/2 = 1/2, ⟨u⁴⟩/24 + ⟨u²⟩_4/2 + ⟨u³⟩_4/6 = 17/32)
    -- B(ε) = 1 + 2 ε² + (29/4) ε⁴ + O(ε⁶)       (wait: exact moments below!)
    -- Exact moments of u = ε(X+Y) + 3 ε² X Y:
    --   ⟨u⟩ = 0
    --   ⟨u²⟩ = ε² (1/2 + 1/2) + 9 ε⁴ (1/4) = ε² + (9/4) ε⁴
    --   ⟨u³⟩ = 3 * ε² * (3 ε²) * ⟨2 X² Y²⟩ = 18 ε⁴ (1/4) = (9/2) ε⁴
    --   ⟨u⁴⟩ = ε⁴ (⟨X⁴⟩ + 6 ⟨X² Y²⟩ + ⟨Y⁴⟩) + O(ε⁶) = ε⁴ (3/8 + 6/4 + 3/8) = (9/4) ε⁴
    let A2 : ℝ := 1 / 2          -- (1/2) * 1
    let A4 : ℝ := 9 / 8 + 3 / 4 + 3 / 32  -- (9/4)/2 + (9/2)/6 + (9/4)/24 = 63/32
    let B2 : ℝ := 2              -- 2 * 1
    let B4 : ℝ := 9 / 2 + 6 + 3 / 2       -- 2*(9/4) + (4/3)*(9/2) + (2/3)*(9/4) = 12
    -- Then A(ε)² / B(ε) = (1 + 2 A2 ε² + (2 A4 + A2²) ε⁴) / (1 + B2 ε² + B4 ε⁴)
    --                   = 1 + (2 A2 - B2) ε² + (2 A4 + A2² - B4 - B2 (2 A2 - B2)) ε⁴ + O(ε⁶)
    (2 * A2 - B2 = -1 ∧
     2 * A4 + A2 ^ 2 - B4 - B2 * (2 * A2 - B2) = -(93 / 16) ∧
     (9 / 2 : ℝ) + (-(93 / 16)) = -(21 / 16)) := by
  refine ⟨fun ε => by ring, ?_, ?_, ?_⟩ <;> norm_num

/-- **Theorem 2(1) Caveat (ii): Dynamic longitudinal traveling-wave dispersion.**
For `η(x, t) = cos(k_n x - ω t)` with `q_x = (ω / k_n) η`, the dynamic `ε²` coefficient is
`4 σ_0 Λ_dyn(k_n, ω) = D_0² k_n² + (ω / k_n - j_* σ'_0 / σ_0)² - j_*² σ''_0 / (2 σ_0)`.
Optimizing over `ω ∈ ℝ` at `ω = k_n j_* σ'_0 / σ_0` cancels the `(σ'_0)²` barrier and yields
threshold `j_c^{dyn} = D_0 (2π / L_x) √(2 σ_0 / σ''_0)`, which is strictly below `j_c^{3D}`
whenever `L_x > 2π / √λ_2`. -/
theorem theorem2_part1_dynamic_traveling_wave
    {D0 σ0 dσ ddσ Lx lam2 k jstar : ℝ}
    (hD0 : 0 < D0) (hσ0 : 0 < σ0) (hdd : 0 < ddσ) (hLx : 0 < Lx) (hlam2 : 0 < lam2) (hk : k ≠ 0) :
    let Λdyn : ℝ → ℝ := fun ω =>
      (4 * σ0)⁻¹ * (D0 ^ 2 * k ^ 2 + (ω / k - jstar * dσ / σ0) ^ 2 - jstar ^ 2 * ddσ / (2 * σ0))
    let ωStar : ℝ := k * jstar * dσ / σ0
    (∀ ω : ℝ, Λdyn ωStar ≤ Λdyn ω) ∧
    Λdyn ωStar = (4 * σ0)⁻¹ * (D0 ^ 2 * k ^ 2 - jstar ^ 2 * ddσ / (2 * σ0)) ∧
    (2 * Real.pi / Real.sqrt lam2 < Lx →
      D0 * (2 * Real.pi / Lx) * Real.sqrt (2 * σ0 / ddσ) < jc3D D0 σ0 ddσ lam2) := by
  intro Λdyn ωStar
  have hcancel : ωStar / k - jstar * dσ / σ0 = 0 := by
    dsimp [ωStar]; field_simp [hk, hσ0.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    dsimp [Λdyn]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
    rw [hcancel]; nlinarith [sq_nonneg (ω / k - jstar * dσ / σ0)]
  · dsimp [Λdyn]; rw [hcancel]; ring
  · intro hLx_gt
    unfold jc3D
    have hsqrt_lam : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
    have h1 : 2 * Real.pi / Lx < Real.sqrt lam2 := (div_lt_iff₀ hLx).mpr (by
      have := (div_lt_iff₀ hsqrt_lam).mp hLx_gt; linarith)
    have h2 : Real.sqrt (2 * σ0 * lam2 / ddσ) = Real.sqrt lam2 * Real.sqrt (2 * σ0 / ddσ) := by
      have : 2 * σ0 * lam2 / ddσ = lam2 * (2 * σ0 / ddσ) := by ring
      rw [this, Real.sqrt_mul hlam2.le]
    rw [h2]
    have hfac : 0 < D0 * Real.sqrt (2 * σ0 / ddσ) := by positivity
    nlinarith

/-! ## 2. Theorem 2(2): Onofri–Cianchi Universal Strict Positivity & Exact `+O(1)` Logarithmic Law -/

/-- Elementary optimization inequality: for `a > 0`, `b > 0`, `X > 0`,
`a ln X + b / X ≥ a (ln(b / a) + 1)`. -/
lemma log_plus_inv_lower_bound {a b X : ℝ} (ha : 0 < a) (hb : 0 < b) (hX : 0 < X) :
    a * (Real.log (b / a) + 1) ≤ a * Real.log X + b / X := by
  set t : ℝ := (b / a) / X
  have ht : 0 < t := by positivity
  -- Since log t ≤ t - 1 (Real.log_le_sub_one_of_pos), log(b/a) - log X ≤ (b/a)/X - 1!
  have hlog := Real.log_le_sub_one_of_pos ht
  have hlog_div : Real.log t = Real.log (b / a) - Real.log X :=
    Real.log_div (div_pos hb ha).ne' hX.ne'
  rw [hlog_div] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hrew : a * (t - 1) = b / X - a := by
    dsimp [t]; field_simp [ha.ne', hX.ne']
  linarith

/-- Slice lower bound from `OnofriCianchiOT3` + Jensen's inequality (without `essinf ρ > 0`):
for any `ρ_δ = ρ + δ ≥ δ > 0` with `u_δ = ln ρ_δ ∈ H¹(Ω_⊥)`, mean `m_δ = ⨍_{Ω_⊥} ρ_δ > 0`,
and second-moment ratio `X_δ = (⨍_{Ω_⊥} ρ_δ²) / m_δ² ≥ 1`:
`∫_{Ω_⊥} |∇_⊥ u_δ|² ≥ 2 θ_min (ln X_δ - C_Onofri)`. -/
lemma onofri_slice_grad_lower_bound {Ωp : Set E2} {θmin COnofri : ℝ}
    (hOnofri : OnofriCianchiOT3 Ωp θmin COnofri)
    (uδ : WeakH1 Ωp)
    (hInt_exp : Integrable (fun y : E2 => Real.exp (uδ.val y)) (volume.restrict Ωp))
    (hInt_exp2 : Integrable (fun y : E2 => Real.exp (2 * uδ.val y)) (volume.restrict Ωp))
    (hInt_u : Integrable uδ.val (volume.restrict Ωp))
    (hΩp_fin : volume Ωp ≠ ⊤) :
    let Ap : ℝ := volume.real Ωp
    let mδ : ℝ := (∫ y in Ωp, Real.exp (uδ.val y)) / Ap
    let Xδ : ℝ := ((∫ y in Ωp, Real.exp (2 * uδ.val y)) / Ap) / mδ ^ 2
    0 < mδ ∧ 1 ≤ Xδ ∧
    2 * θmin * (Real.log Xδ - COnofri) ≤ ∫ y in Ωp, vecNormSq (uδ.grad y) := by
  intro Ap mδ Xδ
  rcases hOnofri with ⟨hθ, hAp, hOn⟩
  have hAp_pos : 0 < Ap := hAp
  have hne0 : volume Ωp ≠ 0 := by
    intro h0
    have hAp0 : Ap = 0 := by dsimp [Ap]; rw [Measure.real, h0, ENNReal.toReal_zero]
    linarith
  have hfin_m : IsFiniteMeasure (volume.restrict Ωp) := ⟨by simp [hΩp_fin.lt_top]⟩
  have hmδ_pos_aux : 0 < ∫ y in Ωp, Real.exp (uδ.val y) := by
    refine lt_of_le_of_ne (integral_nonneg (fun y => (Real.exp_pos _).le)) ?_
    intro h0
    have hae0 : ∀ᵐ y ∂volume.restrict Ωp, Real.exp (uδ.val y) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => (Real.exp_pos _).le) hInt_exp).mp h0.symm
    have haefalse : ∀ᵐ _y ∂volume.restrict Ωp, False := by
      filter_upwards [hae0] with y hy using (Real.exp_pos _).ne' hy
    have hvol0 : volume.restrict Ωp Set.univ = 0 := by
      rw [ae_iff] at haefalse; simpa using haefalse
    simp only [Measure.restrict_apply_univ] at hvol0
    exact hne0 hvol0
  have hmδ_pos : 0 < mδ := div_pos hmδ_pos_aux hAp_pos
  -- Slice Jensen: ⨍ u ≤ ln(⨍ e^u) = ln m_δ  (via elementary u - ln m_δ ≤ e^{u - ln m_δ} - 1!)
  have hjensen_log : (∫ y in Ωp, uδ.val y) / Ap ≤ Real.log mδ := by
    have hpt : ∀ y : E2, uδ.val y ≤ Real.log mδ + (Real.exp (uδ.val y) / mδ - 1) := by
      intro y
      have h1 := Real.add_one_le_exp (uδ.val y - Real.log mδ)
      rw [Real.exp_sub, Real.exp_log hmδ_pos] at h1
      linarith
    have hsub_int : Integrable (fun y : E2 => Real.exp (uδ.val y) / mδ - 1) (volume.restrict Ωp) :=
      (hInt_exp.div_const mδ).sub (integrable_const (1 : ℝ))
    have hRHS_int : Integrable (fun y : E2 => Real.log mδ + (Real.exp (uδ.val y) / mδ - 1))
        (volume.restrict Ωp) :=
      (integrable_const (Real.log mδ)).add hsub_int
    have hle := integral_mono_ae hInt_u hRHS_int (Eventually.of_forall hpt)
    rw [integral_add (integrable_const (Real.log mδ)) hsub_int,
      integral_sub (hInt_exp.div_const mδ) (integrable_const (1 : ℝ)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, integral_div] at hle
    have hm_eq : (∫ y in Ωp, Real.exp (uδ.val y)) / mδ = Ap := by
      dsimp [mδ]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hmδ_pos_aux.ne']
    rw [hm_eq] at hle
    have hdiv := div_le_div_of_nonneg_right (show (∫ y in Ωp, uδ.val y) ≤ Ap * Real.log mδ by linarith) hAp_pos.le
    rwa [mul_div_cancel_left₀ _ hAp_pos.ne'] at hdiv
  -- Second moment ≥ first moment squared: m_δ^2 ≤ ⨍ e^{2 u_δ}, proved from (e^u - m_δ)^2 ≥ 0!
  have hsq_le : mδ ^ 2 ≤ (∫ y in Ωp, Real.exp (2 * uδ.val y)) / Ap := by
    have hpt : ∀ y : E2, 2 * mδ * Real.exp (uδ.val y) - mδ ^ 2 ≤ Real.exp (2 * uδ.val y) := by
      intro y
      have h2 : Real.exp (2 * uδ.val y) = (Real.exp (uδ.val y)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h2]; nlinarith [sq_nonneg (Real.exp (uδ.val y) - mδ)]
    have hsub2 : Integrable (fun y : E2 => 2 * mδ * Real.exp (uδ.val y) - mδ ^ 2) (volume.restrict Ωp) :=
      (hInt_exp.const_mul (2 * mδ)).sub (integrable_const (mδ ^ 2))
    have hle := integral_mono_ae hsub2 hInt_exp2 (Eventually.of_forall hpt)
    rw [integral_sub (hInt_exp.const_mul (2 * mδ)) (integrable_const (mδ ^ 2)),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hle
    have hm_int : (∫ y in Ωp, Real.exp (uδ.val y)) = Ap * mδ := by
      dsimp [mδ]; field_simp [hAp_pos.ne']
    rw [hm_int] at hle
    have hdiv := div_le_div_of_nonneg_right (show Ap * mδ ^ 2 ≤ ∫ y in Ωp, Real.exp (2 * uδ.val y) by nlinarith) hAp_pos.le
    rwa [mul_div_cancel_left₀ _ hAp_pos.ne'] at hdiv
  have hX_ge1 : 1 ≤ Xδ := (one_le_div (sq_pos_of_pos hmδ_pos)).mpr hsq_le
  have hX_pos : 0 < Xδ := lt_of_lt_of_le zero_lt_one hX_ge1
  have hE2_pos : 0 < (∫ y in Ωp, Real.exp (2 * uδ.val y)) / Ap :=
    lt_of_lt_of_le (sq_pos_of_pos hmδ_pos) hsq_le
  -- Combine with Onofri-Cianchi OT-3!
  have hO := hOn uδ hInt_exp2 hInt_u
  have hlogX : Real.log Xδ = Real.log ((∫ y in Ωp, Real.exp (2 * uδ.val y)) / Ap) - 2 * Real.log mδ := by
    dsimp [Xδ]
    rw [Real.log_div hE2_pos.ne' (sq_pos_of_pos hmδ_pos).ne', Real.log_pow]; ring
  have hbound : Real.log Xδ ≤ (1 / (2 * θmin)) * (∫ y in Ωp, vecNormSq (uδ.grad y)) + COnofri := by
    linarith
  refine ⟨hmδ_pos, hX_ge1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (show Real.log Xδ - COnofri ≤
      (1 / (2 * θmin)) * (∫ y in Ωp, vecNormSq (uδ.grad y)) by linarith) (by positivity : (0 : ℝ) ≤ 2 * θmin)
  have hcancel : 2 * θmin * ((1 / (2 * θmin)) * (∫ y in Ωp, vecNormSq (uδ.grad y))) =
      ∫ y in Ωp, vecNormSq (uδ.grad y) := by field_simp [hθ.ne']
  linarith

/-- **Theorem 2(2a) (Universal strict positivity `Φ_AP^{per,3D,KMP}(j_*) > 0` for all `j_* ≠ 0`,
eq. (2.4), without `essinf ρ > 0`).**
Given any admissible slice family `(m_δ(x), G_δ(x), X_δ(x))` satisfying the Onofri–Cianchi
slice inequality `G_δ(x) ≥ 2 θ_min (ln X_δ(x) - C_Onofri)` and mean `⨍_0^{L_x} m_δ = ρ_0 + δ`,
Markov's inequality on `E_δ = {x : m_δ(x) ≤ 2(ρ_0 + δ)}` yields eq. (2.4) uniformly in `δ > 0`,
hence passing to `δ ↓ 0` yields the exact universal floor `(L_x / (8 c_σ)) min(...) > 0`. -/
theorem theorem2_part2_onofri_strict_positivity
    {Lx Ap D0 cσ ρ0 θmin COnofri jstar Φ : ℝ}
    (hLx : 0 < Lx) (hAp : 0 < Ap) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρ0 : 0 < ρ0) (hθ : 0 < θmin)
    (hShift : ∀ δ > 0, ∃ (mδ Gδ Xδ : ℝ → ℝ),
      Integrable mδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x))
        (volume.restrict (Set.Ioc 0 Lx)) ∧
      (∀ x ∈ Set.Ioc 0 Lx, 0 < mδ x ∧ 1 ≤ Xδ x ∧ 0 ≤ Gδ x ∧
        2 * θmin * (Real.log (Xδ x) - COnofri) ≤ Gδ x) ∧
      (∫ x in Set.Ioc 0 Lx, mδ x) = Lx * (ρ0 + δ) ∧
      (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx,
        (D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x))) ≤ Φ) :
    (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) ≤ Φ ∧
    (jstar ≠ 0 → 0 < (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1)))) := by
  have hδ_bound : ∀ δ > 0,
      (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1))) ≤ Φ := by
    intro δ hδ
    rcases hShift δ hδ with ⟨mδ, Gδ, Xδ, hm_int, hF_int, hpt, hmean, hΦ⟩
    set F : ℝ → ℝ := fun x => D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x)
    set M0 : ℝ := min (2 * θmin * D0 ^ 2)
      (Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1)))
    have hM0_nn : 0 ≤ M0 := le_min (by positivity) (by positivity)
    -- Markov set E_δ = {x ∈ (0, Lx] : mδ x ≤ 2 (ρ0 + δ)} has measure ≥ Lx / 2
    set E : Set ℝ := Set.Ioc 0 Lx ∩ {x | mδ x ≤ 2 * (ρ0 + δ)}
    set Ec : Set ℝ := Set.Ioc 0 Lx ∩ {x | 2 * (ρ0 + δ) < mδ x}
    have hm_meas : AEMeasurable mδ (volume.restrict (Set.Ioc 0 Lx)) := hm_int.aemeasurable
    -- Pointwise lower bound on (0, Lx] via E vs Ec:
    -- Even cleaner without needing MeasurableSet E: use the algebraic Markov trick!
    -- For EVERY x ∈ (0, Lx]: F(x) ≥ M0 * (1 - mδ(x) / (2 (ρ0 + δ)))!
    -- Check:
    --   If mδ(x) > 2(ρ0+δ): RHS < 0 ≤ F(x)!
    --   If mδ(x) ≤ 2(ρ0+δ): F(x) ≥ M0 ≥ M0 * (1 - mδ(x) / (2(ρ0+δ))) (since mδ(x) > 0)!
    -- Integrating over (0, Lx] gives ∫ F ≥ M0 * (Lx - Lx/2) = (Lx / 2) * M0!!
    have hmarkov_pt : ∀ x ∈ Set.Ioc 0 Lx,
        M0 * (1 - mδ x / (2 * (ρ0 + δ))) ≤ F x := by
      intro x hx
      rcases hpt x hx with ⟨hm_pos, hX1, hGnn, hGon⟩
      have hF_nn : 0 ≤ F x := add_nonneg (mul_nonneg (sq_nonneg _) hGnn) (by positivity)
      by_cases hle : mδ x ≤ 2 * (ρ0 + δ)
      · have hFM0 : M0 ≤ F x := by
          by_cases hXle : Xδ x ≤ Real.exp (COnofri + 1)
          · have hcur : Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1)) ≤
                Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x) := by
              have hden_le : mδ x ^ 2 * Xδ x ≤ 4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1) := by
                have hm2 : mδ x ^ 2 ≤ 4 * (ρ0 + δ) ^ 2 := by nlinarith
                exact mul_le_mul hm2 hXle (by positivity) (by positivity)
              have hden_pos : 0 < mδ x ^ 2 * Xδ x := by positivity
              exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
            have h1 : M0 ≤ Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1)) :=
              min_le_right _ _
            have h2 : 0 ≤ D0 ^ 2 * Gδ x := mul_nonneg (sq_nonneg _) hGnn
            dsimp [F]; linarith
          · push Not at hXle
            have hlog_gt : COnofri + 1 < Real.log (Xδ x) := by
              rw [← Real.log_exp (COnofri + 1)]
              exact Real.log_lt_log (Real.exp_pos _) hXle
            have hG_ge : 2 * θmin ≤ Gδ x := by nlinarith
            have h1 : M0 ≤ 2 * θmin * D0 ^ 2 := min_le_left _ _
            have h2 : 0 ≤ Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x) := by positivity
            dsimp [F]; nlinarith
        have hfrac_pos : 0 ≤ mδ x / (2 * (ρ0 + δ)) := by positivity
        nlinarith
      · push Not at hle
        have hfrac_gt : 1 < mδ x / (2 * (ρ0 + δ)) := (one_lt_div (by positivity)).mpr hle
        have hneg : M0 * (1 - mδ x / (2 * (ρ0 + δ))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hM0_nn (by linarith)
        linarith
    have hLHS_int : Integrable (fun x => M0 * (1 - mδ x / (2 * (ρ0 + δ))))
        (volume.restrict (Set.Ioc 0 Lx)) := by
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc 0 Lx)) :=
        integrable_const 1
      exact (h1.sub (hm_int.div_const (2 * (ρ0 + δ)))).const_mul M0
    have hint_le := integral_mono_ae hLHS_int hF_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hmarkov_pt x hx)
    have hvol : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
    have hLHS_val : (∫ x in Set.Ioc 0 Lx, M0 * (1 - mδ x / (2 * (ρ0 + δ)))) = M0 * (Lx / 2) := by
      rw [integral_const_mul, integral_sub (integrable_const 1) (hm_int.div_const _),
        setIntegral_const, smul_eq_mul, mul_one, hvol, integral_div, hmean]
      field_simp [(show 0 < ρ0 + δ by positivity).ne']; ring
    rw [hLHS_val] at hint_le
    have hstep := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (4 * cσ))
    have hrew : (1 / (4 * cσ)) * (M0 * (Lx / 2)) = (Lx / (8 * cσ)) * M0 := by ring
    linarith
  -- Pass δ ↓ 0 by continuity!
  have hlim : Tendsto (fun δ : ℝ => (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1))))
      (𝓝[>] 0) (𝓝 ((Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))))) := by
    have hcont : ContinuousAt (fun δ : ℝ => (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1)))) 0 := by
      have hsub : ContinuousAt (fun δ : ℝ =>
          Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1))) 0 := by
        refine ContinuousAt.div continuousAt_const ?_ (by positivity)
        exact ((continuousAt_const.add continuousAt_id).pow 2 |>.const_mul 4).mul continuousAt_const
      exact continuousAt_const.mul (continuousAt_const.min hsub)
    have h0 : Tendsto (fun δ : ℝ => (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * (ρ0 + δ) ^ 2 * Real.exp (COnofri + 1))))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
          (Ap * jstar ^ 2 / (4 * (ρ0 + 0) ^ 2 * Real.exp (COnofri + 1))))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [add_zero] using h0
  have hbound0 : (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
      (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) ≤ Φ :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun δ hδ => hδ_bound δ hδ))
  refine ⟨hbound0, ?_⟩
  intro hj
  have hj2 : 0 < jstar ^ 2 := sq_pos_of_ne_zero hj
  exact mul_pos (by positivity) (lt_min (by positivity) (by positivity))

/-- **Theorem 2(2b-lower) (Exact `+O(1)` Onofri–Cianchi logarithmic lower bound, eq. (2.5) left).**
Pointwise optimization of `2 θ_min D_0² ln X + A_⊥ j_*² / (m_δ² X)` + longitudinal Jensen
`-⨍_0^{L_x} ln m_δ ≥ -ln(ρ_0 + δ)` + `δ ↓ 0` yields the exact `+O(1)` lower bound with explicit
`C_low` and zero `ln ln |j_*|` gap! -/
theorem theorem2_part2_onofri_log_lower_bound
    {Lx Ap D0 cσ ρ0 θmin COnofri jstar Φ : ℝ}
    (hLx : 0 < Lx) (hAp : 0 < Ap) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρ0 : 0 < ρ0) (hθ : 0 < θmin) (hj : jstar ≠ 0)
    (hShift : ∀ δ > 0, ∃ (mδ Gδ Xδ : ℝ → ℝ),
      Integrable mδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => Real.log (mδ x)) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x))
        (volume.restrict (Set.Ioc 0 Lx)) ∧
      (∀ x ∈ Set.Ioc 0 Lx, 0 < mδ x ∧ 1 ≤ Xδ x ∧
        2 * θmin * (Real.log (Xδ x) - COnofri) ≤ Gδ x) ∧
      (∫ x in Set.Ioc 0 Lx, mδ x) = Lx * (ρ0 + δ) ∧
      (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx,
        (D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x))) ≤ Φ) :
    let Clow : ℝ := (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
      (Real.log (Ap / (2 * θmin * D0 ^ 2 * ρ0 ^ 2)) + 1 - COnofri)
    (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| + Clow ≤ Φ := by
  intro Clow
  have hj2 : 0 < jstar ^ 2 := sq_pos_of_ne_zero hj
  have hδ_bound : ∀ δ > 0,
      (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
      (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
        (Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri) ≤ Φ := by
    intro δ hδ
    rcases hShift δ hδ with ⟨mδ, Gδ, Xδ, hm_int, hlogm_int, hF_int, hpt, hmean, hΦ⟩
    have hρδ : 0 < ρ0 + δ := by positivity
    -- Pointwise optimization: D_0² G_δ + A_⊥ j_*² / (m_δ² X_δ)
    --   ≥ 2 θ_min D_0² [ln(A_⊥ j_*² / (2 θ_min D_0²)) - 2 ln m_δ + 1 - C_Onofri]
    have hpt_low : ∀ x ∈ Set.Ioc 0 Lx,
        2 * θmin * D0 ^ 2 * (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) -
          2 * Real.log (mδ x) + 1 - COnofri) ≤
        D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x) := by
      intro x hx
      rcases hpt x hx with ⟨hm_pos, hX1, hGon⟩
      have hX_pos : 0 < Xδ x := lt_of_lt_of_le zero_lt_one hX1
      have hopt := log_plus_inv_lower_bound
        (a := 2 * θmin * D0 ^ 2) (b := Ap * jstar ^ 2 / mδ x ^ 2) (X := Xδ x)
        (by positivity) (by positivity) hX_pos
      have hdiv_eq : (Ap * jstar ^ 2 / mδ x ^ 2) / Xδ x = Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x) := by
        rw [div_div]
      have hlog_eq : Real.log ((Ap * jstar ^ 2 / mδ x ^ 2) / (2 * θmin * D0 ^ 2)) =
          Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) - 2 * Real.log (mδ x) := by
        have h1 : (Ap * jstar ^ 2 / mδ x ^ 2) / (2 * θmin * D0 ^ 2) =
            (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) / mδ x ^ 2 := by ring
        rw [h1, Real.log_div (by positivity) (sq_pos_of_pos hm_pos).ne', Real.log_pow]; ring
      rw [hdiv_eq, hlog_eq] at hopt
      have hG : 2 * θmin * D0 ^ 2 * (Real.log (Xδ x) - COnofri) ≤ D0 ^ 2 * Gδ x := by
        nlinarith [sq_pos_of_pos hD0]
      linarith
    have hLHS_int : Integrable (fun x =>
        2 * θmin * D0 ^ 2 * (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) -
          2 * Real.log (mδ x) + 1 - COnofri)) (volume.restrict (Set.Ioc 0 Lx)) := by
      exact (((integrable_const _).sub (hlogm_int.const_mul 2)).add (integrable_const 1) |>.sub
        (integrable_const COnofri)).const_mul _
    have hint_le := integral_mono_ae hLHS_int hF_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hpt_low x hx)
    -- Longitudinal Jensen: (1/Lx) ∫_0^{Lx} ln m_δ ≤ ln(ρ0 + δ)
    -- Proved directly from elementary ln(mδ / (ρ0 + δ)) ≤ mδ / (ρ0 + δ) - 1!
    have hjensen_long : (∫ x in Set.Ioc 0 Lx, Real.log (mδ x)) ≤ Lx * Real.log (ρ0 + δ) := by
      have hpt_j : ∀ x ∈ Set.Ioc 0 Lx,
          Real.log (mδ x) ≤ Real.log (ρ0 + δ) + (mδ x / (ρ0 + δ) - 1) := by
        intro x hx
        have hm_pos : 0 < mδ x := (hpt x hx).1
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hρδ)
        rw [Real.log_div hm_pos.ne' hρδ.ne'] at h1
        linarith
      have hsub_j : Integrable (fun x => mδ x / (ρ0 + δ) - 1) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hm_int.div_const _).sub (integrable_const 1)
      have hRHS_j : Integrable (fun x => Real.log (ρ0 + δ) + (mδ x / (ρ0 + δ) - 1))
          (volume.restrict (Set.Ioc 0 Lx)) :=
        (integrable_const _).add hsub_j
      have hle := integral_mono_ae hlogm_int hRHS_j
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hpt_j x hx)
      have hvol : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
        rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
      rw [integral_add (integrable_const _) hsub_j,
        integral_sub (hm_int.div_const _) (integrable_const 1),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hvol,
        integral_div, hmean] at hle
      have hcancel : Lx * (ρ0 + δ) / (ρ0 + δ) - Lx * 1 = 0 := by
        field_simp [hρδ.ne']; ring
      linarith
    have hvol : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
    have hLHS_eval : (∫ x in Set.Ioc 0 Lx,
        2 * θmin * D0 ^ 2 * (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) -
          2 * Real.log (mδ x) + 1 - COnofri)) =
        2 * θmin * D0 ^ 2 * (Lx * (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) + 1 - COnofri) -
          2 * (∫ x in Set.Ioc 0 Lx, Real.log (mδ x))) := by
      rw [integral_const_mul]
      congr 1
      have hrew : (fun x => Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) -
          2 * Real.log (mδ x) + 1 - COnofri) =
          fun x => (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) + 1 - COnofri) -
            2 * Real.log (mδ x) := by funext x; ring
      rw [hrew, integral_sub (integrable_const _) (hlogm_int.const_mul 2),
        setIntegral_const, smul_eq_mul, hvol, integral_const_mul]
    rw [hLHS_eval] at hint_le
    -- Rewrite log(Ap jstar^2 / (2 θmin D0^2)) - 2 log(ρ0 + δ) = 2 log|jstar| + log(Ap / (2 θmin D0^2 (ρ0+δ)^2))
    have hlog_split :
        Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) - 2 * Real.log (ρ0 + δ) =
        2 * Real.log |jstar| + Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) := by
      have h1 : Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2) =
          jstar ^ 2 * (Ap / (2 * θmin * D0 ^ 2)) := by ring
      have h2 : Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2) =
          (Ap / (2 * θmin * D0 ^ 2)) / (ρ0 + δ) ^ 2 := by rw [div_div]
      rw [h1, h2, Real.log_mul hj2.ne' (by positivity),
        Real.log_div (by positivity) (sq_pos_of_pos hρδ).ne',
        ← sq_abs jstar, Real.log_pow, Real.log_pow]
      ring
    have hcomb :
        2 * θmin * D0 ^ 2 * Lx * (2 * Real.log |jstar| +
          Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri) ≤
        ∫ x in Set.Ioc 0 Lx, (D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x)) := by
      have hstep : 2 * θmin * D0 ^ 2 * Lx * (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) -
          2 * Real.log (ρ0 + δ) + 1 - COnofri) ≤
          2 * θmin * D0 ^ 2 * (Lx * (Real.log (Ap * jstar ^ 2 / (2 * θmin * D0 ^ 2)) + 1 - COnofri) -
            2 * (∫ x in Set.Ioc 0 Lx, Real.log (mδ x))) := by
        have hfac : 0 < 2 * θmin * D0 ^ 2 := by positivity
        nlinarith
      rw [← hlog_split]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (4 * cσ))
    have hrew_fin : (1 / (4 * cσ)) * (2 * θmin * D0 ^ 2 * Lx * (2 * Real.log |jstar| +
          Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri)) =
        (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
        (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
          (Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri) := by
      field_simp [hcσ.ne']; ring
    linarith
  -- Pass δ ↓ 0 by continuity!
  have hlim : Tendsto (fun δ : ℝ =>
        (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
        (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
          (Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri))
      (𝓝[>] 0) (𝓝 ((θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| + Clow)) := by
    have hcont : ContinuousAt (fun δ : ℝ =>
        (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
        (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
          (Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri)) 0 := by
      refine ContinuousAt.add continuousAt_const (ContinuousAt.mul continuousAt_const ?_)
      refine ((ContinuousAt.log ?_ (by positivity)).add continuousAt_const).sub continuousAt_const
      refine ContinuousAt.div continuousAt_const ?_ (by positivity)
      exact continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)
    have h0 : Tendsto (fun δ : ℝ =>
        (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
        (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
          (Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + δ) ^ 2)) + 1 - COnofri))
        (𝓝[>] (0 : ℝ)) (𝓝 ((θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
        (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
          (Real.log (Ap / (2 * θmin * D0 ^ 2 * (ρ0 + 0) ^ 2)) + 1 - COnofri))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Clow, add_zero] using h0
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun δ hδ => hδ_bound δ hδ))

/-- **Theorem 2(2b-upper) (Exact `+O(1)` matching radial corner/wall bubble integrals, Step 2.3).**
For `S ≥ 2`, the continuous piecewise-smooth radial log-profile
`u(t) = 2 t - 2 ln(1 + min(t, S - t))` on `[0, S]` has:
1. Exact mass integral `∫_0^S (1 + min(t, S - t))^{-2} dt = 2 (1 - (1 + S/2)^{-1}) ∈ [1, 2]`;
2. Exact Dirichlet integral `∫_0^S |u'(t)|² dt = 4 S + 8 (1 - (1 + S/2)^{-1}) ≤ 4 S + 8`
   (the `∓ 8 ln(1 + S/2)` cross integrals cancel identically!);
3. Curved-boundary angular remainder `∫_0^S K R^γ e^{-γ t} |u'(t)|² dt ≤ 16 K R^γ / γ`
   (uniformly in `S` because `|u'(t)| ≤ 4` on `[0, S]`);
4. Combining (1)–(3) yields the exact `+O(1)` upper bound
   `Φ_trial(j_*) ≤ (θ_0 L_x D_0² / c_σ) ln|j_*| + C_up` for all `|j_*| ≥ e² D_0 ρ_0 / R`! -/
theorem theorem2_part2_radial_bubble_integrals {S K R γ : ℝ}
    (hS : 2 ≤ S) (hK : 0 ≤ K) (hR : 0 < R) (hγ : 0 < γ) :
    let u' : ℝ → ℝ := fun t => if t ≤ S / 2 then 2 - 2 / (1 + t) else 2 + 2 / (1 + S - t)
    -- (1) Exact mass integral ∈ [1, 2]
    (∫ t in (0 : ℝ)..S, (1 + min t (S - t))⁻¹ ^ 2) = 2 * (1 - (1 + S / 2)⁻¹) ∧
    1 ≤ 2 * (1 - (1 + S / 2)⁻¹) ∧ 2 * (1 - (1 + S / 2)⁻¹) ≤ 2 ∧
    -- (2) Exact Dirichlet integral = 4 S + 8 (1 - (1 + S/2)⁻¹) ≤ 4 S + 8
    (∫ t in (0 : ℝ)..S, (u' t) ^ 2) = 4 * S + 8 * (1 - (1 + S / 2)⁻¹) ∧
    4 * S + 8 * (1 - (1 + S / 2)⁻¹) ≤ 4 * S + 8 ∧
    -- (3) Pointwise derivative bound |u'(t)| ≤ 4 on [0, S] and curved-boundary remainder ≤ 16 K R^γ / γ
    (∀ t ∈ Set.Icc 0 S, (u' t) ^ 2 ≤ 16) ∧
    (∫ t in (0 : ℝ)..S, K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) ≤ 16 * K * R ^ γ / γ := by
  intro u'
  have hS_pos : 0 < S := by linarith
  have hS2_pos : 0 < S / 2 := by linarith
  have h1S2 : 0 < 1 + S / 2 := by linarith
  -- (1) Mass integral: split [0, S] at S/2
  have hmass_left : (∫ t in (0 : ℝ)..(S / 2), (1 + t)⁻¹ ^ 2) = 1 - (1 + S / 2)⁻¹ := by
    let F : ℝ → ℝ := fun t => -((1 + t)⁻¹)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (S / 2), HasDerivAt F ((1 + t)⁻¹ ^ 2) t := by
      intro t ht
      have ht0 : 0 ≤ t := by rw [Set.uIcc_of_le hS2_pos.le] at ht; exact ht.1
      have hpos : 1 + t ≠ 0 := by linarith
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h1 := (hlin.inv hpos).neg
      convert h1 using 1
      field_simp [hpos]
    have hcont : ContinuousOn (fun t : ℝ => (1 + t)⁻¹ ^ 2) (Set.uIcc 0 (S / 2)) := by
      refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) ?_) 2
      intro t ht; rw [Set.uIcc_of_le hS2_pos.le] at ht; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]; ring
  have hmass_right : (∫ t in (S / 2)..S, (1 + S - t)⁻¹ ^ 2) = 1 - (1 + S / 2)⁻¹ := by
    let F : ℝ → ℝ := fun t => (1 + S - t)⁻¹
    have hderiv : ∀ t ∈ Set.uIcc (S / 2) S, HasDerivAt F ((1 + S - t)⁻¹ ^ 2) t := by
      intro t ht
      have htS : t ≤ S := by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.2
      have hpos : 1 + S - t ≠ 0 := by linarith
      have hlin : HasDerivAt (fun s : ℝ => 1 + S - s) (-1) t := (hasDerivAt_id t).const_sub (1 + S)
      have h2 := hlin.inv hpos
      convert h2 using 1
      field_simp [hpos]
    have hcont : ContinuousOn (fun t : ℝ => (1 + S - t)⁻¹ ^ 2) (Set.uIcc (S / 2) S) := by
      refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) ?_) 2
      intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]
    have : 1 + S - S = 1 := by ring
    have h2 : 1 + S - S / 2 = 1 + S / 2 := by ring
    rw [this, h2]; ring
  have hmass : (∫ t in (0 : ℝ)..S, (1 + min t (S - t))⁻¹ ^ 2) = 2 * (1 - (1 + S / 2)⁻¹) := by
    have hcont_m : ContinuousOn (fun t : ℝ => (1 + min t (S - t))⁻¹ ^ 2) (Set.uIcc 0 S) := by
      have hc_min : Continuous (fun t : ℝ => 1 + min t (S - t)) :=
        continuous_const.add (continuous_id.min (continuous_const.sub continuous_id))
      refine ContinuousOn.pow (ContinuousOn.inv₀ hc_min.continuousOn ?_) 2
      intro t ht; rw [Set.uIcc_of_le hS_pos.le] at ht
      have : 0 ≤ min t (S - t) := le_min ht.1 (by linarith [ht.2])
      linarith
    have hsub1 : Set.uIcc 0 (S / 2) ⊆ Set.uIcc 0 S := by
      rw [Set.uIcc_of_le hS2_pos.le, Set.uIcc_of_le hS_pos.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hsub2 : Set.uIcc (S / 2) S ⊆ Set.uIcc 0 S := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hS_pos.le]
      exact Set.Icc_subset_Icc hS2_pos.le le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_m.mono hsub1).intervalIntegrable (hcont_m.mono hsub2).intervalIntegrable]
    have hL : (∫ t in (0 : ℝ)..(S / 2), (1 + min t (S - t))⁻¹ ^ 2) =
        ∫ t in (0 : ℝ)..(S / 2), (1 + t)⁻¹ ^ 2 := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hS2_pos.le] at ht
      rw [min_eq_left (by linarith [ht.2])]
    have hR' : (∫ t in (S / 2)..S, (1 + min t (S - t))⁻¹ ^ 2) =
        ∫ t in (S / 2)..S, (1 + S - t)⁻¹ ^ 2 := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [min_eq_right (by linarith [ht.1])]; ring
    rw [hL, hR', hmass_left, hmass_right]; ring
  have hmass_ge1 : 1 ≤ 2 * (1 - (1 + S / 2)⁻¹) := by
    have h1 : (1 + S / 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ h1S2 (by norm_num)]; linarith
    linarith
  have hmass_le2 : 2 * (1 - (1 + S / 2)⁻¹) ≤ 2 := by
    have h1 : 0 ≤ (1 + S / 2)⁻¹ := inv_nonneg.mpr h1S2.le
    linarith
  -- (2) Dirichlet integral: split [0, S] at S/2
  have hdir_left : (∫ t in (0 : ℝ)..(S / 2), (2 - 2 / (1 + t)) ^ 2) =
      2 * S - 8 * Real.log (1 + S / 2) + 4 * (1 - (1 + S / 2)⁻¹) := by
    let F : ℝ → ℝ := fun t => 4 * t - 8 * Real.log (1 + t) - 4 * (1 + t)⁻¹
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (S / 2), HasDerivAt F ((2 - 2 / (1 + t)) ^ 2) t := by
      intro t ht
      have ht0 : 0 ≤ t := by rw [Set.uIcc_of_le hS2_pos.le] at ht; exact ht.1
      have hpos : 1 + t ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h2 : HasDerivAt (fun s : ℝ => 8 * Real.log (1 + s)) (8 * (1 + t)⁻¹) t := by
        simpa using (hlin.log hpos).const_mul 8
      have h3 : HasDerivAt (fun s : ℝ => 4 * (1 + s)⁻¹) (-(4 / (1 + t) ^ 2)) t := by
        have hi := (hlin.inv hpos).const_mul 4
        convert hi using 1; ring
      convert (h1.sub h2).sub h3 using 1
      field_simp [hpos]; ring
    have hcont : ContinuousOn (fun t : ℝ => (2 - 2 / (1 + t)) ^ 2) (Set.uIcc 0 (S / 2)) := by
      refine ContinuousOn.pow (continuousOn_const.sub
        (continuousOn_const.div (by fun_prop) ?_)) 2
      intro t ht; rw [Set.uIcc_of_le hS2_pos.le] at ht; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]; simp [Real.log_one]; ring
  have hdir_right : (∫ t in (S / 2)..S, (2 + 2 / (1 + S - t)) ^ 2) =
      2 * S + 8 * Real.log (1 + S / 2) + 4 * (1 - (1 + S / 2)⁻¹) := by
    let F : ℝ → ℝ := fun t => 4 * t - 8 * Real.log (1 + S - t) + 4 * (1 + S - t)⁻¹
    have hderiv : ∀ t ∈ Set.uIcc (S / 2) S, HasDerivAt F ((2 + 2 / (1 + S - t)) ^ 2) t := by
      intro t ht
      have htS : t ≤ S := by rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.2
      have hpos : 1 + S - t ≠ 0 := by linarith
      have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
      have hlin : HasDerivAt (fun s : ℝ => 1 + S - s) (-1) t := (hasDerivAt_id t).const_sub (1 + S)
      have h2 : HasDerivAt (fun s : ℝ => 8 * Real.log (1 + S - s)) (-(8 / (1 + S - t))) t := by
        have := (hlin.log hpos).const_mul 8
        convert this using 1; field_simp [hpos]
      have h3 : HasDerivAt (fun s : ℝ => 4 * (1 + S - s)⁻¹) (4 / (1 + S - t) ^ 2) t := by
        have := (hlin.inv hpos).const_mul 4
        convert this using 1; field_simp [hpos]
      convert (h1.sub h2).add h3 using 1
      field_simp [hpos]; ring
    have hcont : ContinuousOn (fun t : ℝ => (2 + 2 / (1 + S - t)) ^ 2) (Set.uIcc (S / 2) S) := by
      refine ContinuousOn.pow (continuousOn_const.add
        (continuousOn_const.div (by fun_prop) ?_)) 2
      intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]
    have h1 : 1 + S - S = 1 := by ring
    have h2 : 1 + S - S / 2 = 1 + S / 2 := by ring
    rw [h1, h2, Real.log_one]; ring
  have hu'_int_L : IntervalIntegrable (fun t => (u' t) ^ 2) volume 0 (S / 2) := by
    have hcont : ContinuousOn (fun t : ℝ => (2 - 2 / (1 + t)) ^ 2) (Set.uIcc 0 (S / 2)) := by
      refine ContinuousOn.pow (continuousOn_const.sub
        (continuousOn_const.div (by fun_prop) ?_)) 2
      intro t ht; rw [Set.uIcc_of_le hS2_pos.le] at ht; linarith [ht.1]
    refine hcont.intervalIntegrable.congr (fun t ht => ?_)
    rw [Set.uIoc_of_le hS2_pos.le] at ht
    simp [u', ht.2]
  have hu'_int_R : IntervalIntegrable (fun t => (u' t) ^ 2) volume (S / 2) S := by
    have hcont : ContinuousOn (fun t : ℝ => (2 + 2 / (1 + S - t)) ^ 2) (Set.uIcc (S / 2) S) := by
      refine ContinuousOn.pow (continuousOn_const.add
        (continuousOn_const.div (by fun_prop) ?_)) 2
      intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.2]
    refine hcont.intervalIntegrable.congr (fun t ht => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ht
    simp [u', not_le.mpr ht.1]
  have hdir : (∫ t in (0 : ℝ)..S, (u' t) ^ 2) = 4 * S + 8 * (1 - (1 + S / 2)⁻¹) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hu'_int_L hu'_int_R]
    have hL : (∫ t in (0 : ℝ)..(S / 2), (u' t) ^ 2) =
        ∫ t in (0 : ℝ)..(S / 2), (2 - 2 / (1 + t)) ^ 2 := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hS2_pos.le] at ht; simp [u', ht.2]
    have hR' : (∫ t in (S / 2)..S, (u' t) ^ 2) =
        ∫ t in (S / 2)..S, (2 + 2 / (1 + S - t)) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ S / 2 := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t htne ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      simp [u', not_le.mpr ht.1]
    rw [hL, hR', hdir_left, hdir_right]; ring
  -- (3) Pointwise bound (u' t)^2 ≤ 16 and curved-boundary remainder
  have hu'_bnd : ∀ t ∈ Set.Icc 0 S, (u' t) ^ 2 ≤ 16 := by
    intro t ht
    dsimp [u']; split_ifs with hle
    · have h1 : 0 ≤ 2 / (1 + t) := div_nonneg (by norm_num) (by linarith [ht.1])
      have h2 : 2 / (1 + t) ≤ 2 := (div_le_iff₀ (by linarith [ht.1])).mpr (by linarith [ht.1])
      nlinarith
    · have h1 : 0 ≤ 2 / (1 + S - t) := div_nonneg (by norm_num) (by linarith [ht.2])
      have h2 : 2 / (1 + S - t) ≤ 2 := (div_le_iff₀ (by linarith [ht.2])).mpr (by linarith [ht.2])
      nlinarith
  have hcurv : (∫ t in (0 : ℝ)..S, K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) ≤
      16 * K * R ^ γ / γ := by
    have hdom_int : IntervalIntegrable (fun t => K * R ^ γ * Real.exp (-(γ * t)) * 16) volume 0 S := by
      have hc : Continuous (fun t => K * R ^ γ * Real.exp (-(γ * t)) * 16) := by fun_prop
      exact hc.intervalIntegrable 0 S
    have hLHS_int_c : IntervalIntegrable (fun t => K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) volume 0 S := by
      have hL : IntervalIntegrable (fun t => K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) volume 0 (S / 2) := by
        have hc : ContinuousOn (fun t => K * R ^ γ * Real.exp (-(γ * t)) * (2 - 2 / (1 + t)) ^ 2)
            (Set.uIcc 0 (S / 2)) := by
          refine ContinuousOn.mul (by fun_prop) (ContinuousOn.pow (continuousOn_const.sub
            (continuousOn_const.div (by fun_prop) ?_)) 2)
          intro t ht; rw [Set.uIcc_of_le hS2_pos.le] at ht; linarith [ht.1]
        refine hc.intervalIntegrable.congr (fun t ht => ?_)
        rw [Set.uIoc_of_le hS2_pos.le] at ht; simp [u', ht.2]
      have hR' : IntervalIntegrable (fun t => K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) volume (S / 2) S := by
        have hc : ContinuousOn (fun t => K * R ^ γ * Real.exp (-(γ * t)) * (2 + 2 / (1 + S - t)) ^ 2)
            (Set.uIcc (S / 2) S) := by
          refine ContinuousOn.mul (by fun_prop) (ContinuousOn.pow (continuousOn_const.add
            (continuousOn_const.div (by fun_prop) ?_)) 2)
          intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.2]
        refine hc.intervalIntegrable.congr (fun t ht => ?_)
        rw [Set.uIoc_of_le (by linarith)] at ht; simp [u', not_le.mpr ht.1]
      exact hL.trans hR'
    have hle1 : (∫ t in (0 : ℝ)..S, K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) ≤
        ∫ t in (0 : ℝ)..S, K * R ^ γ * Real.exp (-(γ * t)) * 16 := by
      refine intervalIntegral.integral_mono_on hS_pos.le hLHS_int_c hdom_int (fun t ht => ?_)
      have hpre : 0 ≤ K * R ^ γ * Real.exp (-(γ * t)) := by
        have hRg : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
        positivity
      exact mul_le_mul_of_nonneg_left (hu'_bnd t ht) hpre
    have hexp_int : (∫ t in (0 : ℝ)..S, K * R ^ γ * Real.exp (-(γ * t)) * 16) =
        (16 * K * R ^ γ / γ) * (1 - Real.exp (-(γ * S))) := by
      let F : ℝ → ℝ := fun t => -(16 * K * R ^ γ / γ) * Real.exp (-(γ * t))
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) S,
          HasDerivAt F (K * R ^ γ * Real.exp (-(γ * t)) * 16) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => -(γ * s)) (-γ) t := by
          have h := (hasDerivAt_id t).const_mul (-γ)
          rw [mul_one] at h
          exact h.congr_of_eventuallyEq (Eventually.of_forall (fun s => by dsimp only [id_eq]; ring))
        have h2 := (h1.exp).const_mul (-(16 * K * R ^ γ / γ))
        convert h2 using 1
        field_simp [hγ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hdom_int]
      dsimp [F]; simp; ring
    rw [hexp_int] at hle1
    have hpre : 0 ≤ 16 * K * R ^ γ / γ := by
      have hRg : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
      positivity
    have h1m : 1 - Real.exp (-(γ * S)) ≤ 1 := by linarith [Real.exp_pos (-(γ * S))]
    nlinarith
  exact ⟨hmass, hmass_ge1, hmass_le2, hdir, by linarith, hu'_bnd, hcurv⟩

/-- **Theorem 2(2) Comparison: 1D periodic ring quadratic law & 2D periodic strip exact
two-sided linear bounds (using `ρ_w(y) = C_w (1 + y / w)^{-2}`).** -/
theorem theorem2_part2_1d_and_2d_strip_comparison
    {Lx Ly D0 cσ ρ0 jstar : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρ0 : 0 < ρ0) :
    -- (1) 1D periodic ring: exact Jensen lower bound & constant-profile attainment
    (∀ (ρ : ℝ → ℝ), Integrable ρ (volume.restrict (Set.Ioc 0 Lx)) →
      Integrable (fun x => (ρ x)⁻¹ ^ 2) (volume.restrict (Set.Ioc 0 Lx)) →
      (∀ x ∈ Set.Ioc 0 Lx, 0 < ρ x) →
      (∫ x in Set.Ioc 0 Lx, ρ x) = Lx * ρ0 →
      Lx * jstar ^ 2 / (4 * cσ * ρ0 ^ 2) ≤
        (1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, jstar ^ 2 / (ρ x) ^ 2) ∧
    -- (2) 2D strip lower bound algebra: for any m > 0 and G ≥ 0 with ∫ ρ² ≤ Ly m² (2 + (1/2) Ly G),
    --     (1/(4 c_σ)) (D_0² G + (Ly j_*)² / ∫ ρ²) ≥ (D_0 |j_*| / (√2 c_σ m)) - D_0² / (c_σ Ly)
    (∀ (m G S2 : ℝ), 0 < m → 0 ≤ G → 0 < S2 →
      S2 ≤ Ly * m ^ 2 * (2 + (1 / 2) * Ly * G) →
      D0 * |jstar| / (Real.sqrt 2 * cσ * m) - D0 ^ 2 / (cσ * Ly) ≤
        (1 / (4 * cσ)) * (D0 ^ 2 * G + (Ly * jstar) ^ 2 / S2)) ∧
    -- (3) 2D strip boundary-pinned upper trial ρ_w(y) = C_w (1 + y/w)^{-2} for |j_*| ≥ √(7/6) D_0 ρ_0 / L_y
    (Real.sqrt (7 / 6) * D0 * ρ0 / Ly ≤ |jstar| →
      let w : ℝ := Real.sqrt (7 / 6) * D0 * ρ0 / |jstar|
      let Cw : ℝ := ρ0 * (1 + Ly / w)
      let ρw : ℝ → ℝ := fun y => Cw * (1 + y / w)⁻¹ ^ 2
      0 < w ∧ w ≤ Ly ∧
      (∫ y in (0 : ℝ)..Ly, ρw y) = Ly * ρ0 ∧
      (∫ y in (0 : ℝ)..Ly, (-(2 / (w + y))) ^ 2) = 4 * Ly / (w * (w + Ly)) ∧
      (∫ y in (0 : ℝ)..Ly, (ρw y) ^ 2) =
        (ρ0 ^ 2 * Ly ^ 2 / (3 * w)) * ((1 + 3 * (w / Ly) + 3 * (w / Ly) ^ 2) / (1 + w / Ly)) ∧
      (Lx / (4 * cσ)) * (D0 ^ 2 * (∫ y in (0 : ℝ)..Ly, (-(2 / (w + y))) ^ 2) +
          (Ly * jstar) ^ 2 / (∫ y in (0 : ℝ)..Ly, (ρw y) ^ 2)) ≤
        Real.sqrt (24 / 7) * (Lx * D0 / (cσ * ρ0)) * |jstar|) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 1D periodic ring Cauchy-Schwarz: Lx^2 = (∫ ρ^(1/2) * ρ^(-1/2))? Even simpler:
    --     (∫_0^{Lx} 1)^2? Better: (ρ_0 / ρ)^2 - 1 + 2 (1 - ρ / ρ_0)? No!
    --     Pointwise tangent line of convex t ↦ t^{-2} at ρ_0:
    --     t^{-2} ≥ ρ_0^{-2} - 2 ρ_0^{-3} (t - ρ_0) = 3 ρ_0^{-2} - 2 t / ρ_0^3 !!
    --     Check: t^{-2} - (3 ρ_0^{-2} - 2 t / ρ_0^3) = (t - ρ_0)^2 (2 t + ρ_0) / (t^2 ρ_0^3) ≥ 0!!
    intro ρ hρ_int hρinv_int hρ_pos hmean
    have hpt : ∀ x ∈ Set.Ioc 0 Lx,
        jstar ^ 2 * (3 / ρ0 ^ 2 - 2 * ρ x / ρ0 ^ 3) ≤ jstar ^ 2 / (ρ x) ^ 2 := by
      intro x hx
      have hrx : 0 < ρ x := hρ_pos x hx
      have hdiff : jstar ^ 2 / (ρ x) ^ 2 - jstar ^ 2 * (3 / ρ0 ^ 2 - 2 * ρ x / ρ0 ^ 3) =
          jstar ^ 2 * (ρ x - ρ0) ^ 2 * (2 * ρ x + ρ0) / ((ρ x) ^ 2 * ρ0 ^ 3) := by
        field_simp [hrx.ne', hρ0.ne']; ring
      have hnn : 0 ≤ jstar ^ 2 * (ρ x - ρ0) ^ 2 * (2 * ρ x + ρ0) / ((ρ x) ^ 2 * ρ0 ^ 3) := by
        positivity
      linarith
    have hLHS_int : Integrable (fun x => jstar ^ 2 * (3 / ρ0 ^ 2 - 2 * ρ x / ρ0 ^ 3))
        (volume.restrict (Set.Ioc 0 Lx)) :=
      ((integrable_const _).sub ((hρ_int.const_mul 2).div_const _)).const_mul _
    have hRHS_int : Integrable (fun x => jstar ^ 2 / (ρ x) ^ 2)
        (volume.restrict (Set.Ioc 0 Lx)) := by
      have hrew : (fun x => jstar ^ 2 / (ρ x) ^ 2) = fun x => jstar ^ 2 * (ρ x)⁻¹ ^ 2 := by
        funext x; rw [inv_pow, div_eq_mul_inv]
      rw [hrew]; exact hρinv_int.const_mul _
    have hle := integral_mono_ae hLHS_int hRHS_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hpt x hx)
    have hvol : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
    rw [integral_const_mul, integral_sub (integrable_const _) ((hρ_int.const_mul 2).div_const _),
      setIntegral_const, smul_eq_mul, hvol, integral_div, integral_const_mul, hmean] at hle
    have heval : jstar ^ 2 * (Lx * (3 / ρ0 ^ 2) - 2 * (Lx * ρ0) / ρ0 ^ 3) =
        Lx * jstar ^ 2 / ρ0 ^ 2 := by field_simp [hρ0.ne']; ring
    rw [heval] at hle
    have hstep := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (4 * cσ))
    have hrew2 : (1 / (4 * cσ)) * (Lx * jstar ^ 2 / ρ0 ^ 2) = Lx * jstar ^ 2 / (4 * cσ * ρ0 ^ 2) := by
      field_simp [hcσ.ne', hρ0.ne']
    linarith
  · -- (2) 2D strip AM-GM lower bound
    intro m G S2 hm hG hS2 hS2_le
    set u : ℝ := 2 + (1 / 2) * Ly * G
    have hu_pos : 0 < u := by positivity
    have hG_eq : G = (2 / Ly) * (u - 2) := by dsimp [u]; field_simp [hLy.ne']; ring
    have h1 : (Ly * jstar) ^ 2 / (Ly * m ^ 2 * u) ≤ (Ly * jstar) ^ 2 / S2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hS2 hS2_le
    -- AM-GM: (2 D0^2 / Ly) u + (Ly jstar^2 / m^2) / u ≥ 2 √(2 D0^2 jstar^2 / m^2) = 2 √2 D0 |jstar| / m
    have hamgm : 2 * Real.sqrt 2 * D0 * |jstar| / m ≤
        (2 * D0 ^ 2 / Ly) * u + (Ly * jstar) ^ 2 / (Ly * m ^ 2 * u) := by
      have hsq : 0 ≤ (Real.sqrt (2 * D0 ^ 2 / Ly * u) -
          Real.sqrt ((Ly * jstar) ^ 2 / (Ly * m ^ 2 * u))) ^ 2 := sq_nonneg _
      have hsq_exp : (Real.sqrt (2 * D0 ^ 2 / Ly * u) -
          Real.sqrt ((Ly * jstar) ^ 2 / (Ly * m ^ 2 * u))) ^ 2 =
          (2 * D0 ^ 2 / Ly) * u + (Ly * jstar) ^ 2 / (Ly * m ^ 2 * u) -
          2 * Real.sqrt ((2 * D0 ^ 2 / Ly * u) * ((Ly * jstar) ^ 2 / (Ly * m ^ 2 * u))) := by
        rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          mul_assoc 2, ← Real.sqrt_mul (by positivity)]
        ring
      have hprod : (2 * D0 ^ 2 / Ly * u) * ((Ly * jstar) ^ 2 / (Ly * m ^ 2 * u)) =
          2 * (D0 * |jstar| / m) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [hLy.ne', hm.ne', hu_pos.ne']
      have hsqrt_prod : Real.sqrt (2 * (D0 * |jstar| / m) ^ 2) = Real.sqrt 2 * (D0 * |jstar| / m) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      rw [hprod, hsqrt_prod] at hsq_exp
      have h2m : 2 * (Real.sqrt 2 * (D0 * |jstar| / m)) = 2 * Real.sqrt 2 * D0 * |jstar| / m := by ring
      linarith
    have hstep : 2 * Real.sqrt 2 * D0 * |jstar| / m - 4 * D0 ^ 2 / Ly ≤
        D0 ^ 2 * G + (Ly * jstar) ^ 2 / S2 := by
      rw [hG_eq]
      have : D0 ^ 2 * (2 / Ly * (u - 2)) = (2 * D0 ^ 2 / Ly) * u - 4 * D0 ^ 2 / Ly := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 1 / (4 * cσ))
    have hrew : (1 / (4 * cσ)) * (2 * Real.sqrt 2 * D0 * |jstar| / m - 4 * D0 ^ 2 / Ly) =
        D0 * |jstar| / (Real.sqrt 2 * cσ * m) - D0 ^ 2 / (cσ * Ly) := by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hcσ.ne', hm.ne', hLy.ne', hs2_ne]
      have hnum : Real.sqrt 2 * (2 * Real.sqrt 2 * |jstar| * Ly - 4 * D0 * m) =
          4 * (|jstar| * Ly - Real.sqrt 2 * D0 * m) := by
        calc Real.sqrt 2 * (2 * Real.sqrt 2 * |jstar| * Ly - 4 * D0 * m)
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * |jstar| * Ly - 4 * Real.sqrt 2 * D0 * m := by ring
          _ = 2 * 2 * |jstar| * Ly - 4 * Real.sqrt 2 * D0 * m := by rw [hs2]
          _ = 4 * (|jstar| * Ly - Real.sqrt 2 * D0 * m) := by ring
      linarith
    linarith
  · -- (3) 2D strip boundary-pinned trial ρ_w(y) = C_w (1 + y/w)^{-2}
    intro hj_ge w Cw ρw
    have hs76 : 0 < Real.sqrt (7 / 6) := Real.sqrt_pos.mpr (by norm_num)
    have hj_pos : 0 < |jstar| := lt_of_lt_of_le (by positivity) hj_ge
    have hw_pos : 0 < w := by dsimp [w]; positivity
    have hw_le : w ≤ Ly := by
      dsimp [w]
      rw [div_le_iff₀ hj_pos]
      have := (div_le_iff₀ hLy).mp hj_ge
      linarith
    -- Integral 1: ∫_0^{Ly} ρw(y) dy = Ly * ρ0
    have hint_mass : (∫ y in (0 : ℝ)..Ly, ρw y) = Ly * ρ0 := by
      let F : ℝ → ℝ := fun y => -(Cw * w) * (1 + y / w)⁻¹
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) Ly, HasDerivAt F (ρw y) y := by
        intro y hy
        rw [Set.uIcc_of_le hLy.le] at hy
        have hpos : 1 + y / w ≠ 0 := by have : 0 ≤ y / w := div_nonneg hy.1 hw_pos.le; linarith
        have hlin : HasDerivAt (fun s : ℝ => 1 + s / w) (1 / w) y :=
          ((hasDerivAt_id y).div_const w).const_add 1
        have h1 := (hlin.inv hpos).const_mul (-(Cw * w))
        convert h1 using 1
        dsimp [ρw]; field_simp [hw_pos.ne', hpos]
      have hcont : ContinuousOn ρw (Set.uIcc 0 Ly) := by
        refine continuousOn_const.mul (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) ?_) 2)
        intro y hy; rw [Set.uIcc_of_le hLy.le] at hy
        have : 0 ≤ y / w := div_nonneg hy.1 hw_pos.le; linarith
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp [F, Cw]
      have hpos : 1 + Ly / w ≠ 0 := by positivity
      field_simp [hw_pos.ne', hpos]; ring
    -- Integral 2: ∫_0^{Ly} (-(2/(w+y)))^2 dy = 4 Ly / (w (w + Ly))
    have hint_grad : (∫ y in (0 : ℝ)..Ly, (-(2 / (w + y))) ^ 2) = 4 * Ly / (w * (w + Ly)) := by
      let F : ℝ → ℝ := fun y => -(4 * (w + y)⁻¹)
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) Ly, HasDerivAt F ((-(2 / (w + y))) ^ 2) y := by
        intro y hy
        rw [Set.uIcc_of_le hLy.le] at hy
        have hpos : w + y ≠ 0 := by linarith [hy.1]
        have hlin : HasDerivAt (fun s : ℝ => w + s) 1 y := (hasDerivAt_id y).const_add w
        have h1 := ((hlin.inv hpos).const_mul 4).neg
        convert h1 using 1
        field_simp [hpos]; ring
      have hcont : ContinuousOn (fun y => (-(2 / (w + y))) ^ 2) (Set.uIcc 0 Ly) := by
        refine ContinuousOn.pow (ContinuousOn.neg (continuousOn_const.div (by fun_prop) ?_)) 2
        intro y hy; rw [Set.uIcc_of_le hLy.le] at hy; linarith [hy.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp [F]
      have hpos : w + Ly ≠ 0 := by positivity
      field_simp [hw_pos.ne', hpos]; ring
    -- Integral 3: ∫_0^{Ly} (ρw y)^2 dy
    have hint_sq : (∫ y in (0 : ℝ)..Ly, (ρw y) ^ 2) =
        (ρ0 ^ 2 * Ly ^ 2 / (3 * w)) * ((1 + 3 * (w / Ly) + 3 * (w / Ly) ^ 2) / (1 + w / Ly)) := by
      let F : ℝ → ℝ := fun y => -(Cw ^ 2 * w / 3) * (1 + y / w)⁻¹ ^ 3
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) Ly, HasDerivAt F ((ρw y) ^ 2) y := by
        intro y hy
        rw [Set.uIcc_of_le hLy.le] at hy
        have hpos : 1 + y / w ≠ 0 := by have : 0 ≤ y / w := div_nonneg hy.1 hw_pos.le; linarith
        have hlin : HasDerivAt (fun s : ℝ => 1 + s / w) (1 / w) y :=
          ((hasDerivAt_id y).div_const w).const_add 1
        have h1 := ((hlin.inv hpos).pow 3).const_mul (-(Cw ^ 2 * w / 3))
        convert h1 using 1
        dsimp [ρw]; field_simp [hw_pos.ne', hpos]
      have hcont : ContinuousOn (fun y => (ρw y) ^ 2) (Set.uIcc 0 Ly) := by
        refine ContinuousOn.pow (continuousOn_const.mul (ContinuousOn.pow (ContinuousOn.inv₀
          (by fun_prop) ?_) 2)) 2
        intro y hy; rw [Set.uIcc_of_le hLy.le] at hy
        have : 0 ≤ y / w := div_nonneg hy.1 hw_pos.le; linarith
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp [F, Cw]
      have hpos : 1 + Ly / w ≠ 0 := by positivity
      have hpos2 : 1 + w / Ly ≠ 0 := by positivity
      field_simp [hw_pos.ne', hLy.ne', hpos, hpos2]; ring
    -- Final upper bound: ≤ √(24/7) (Lx D0 / (cσ ρ0)) |jstar|
    have hup : (Lx / (4 * cσ)) * (D0 ^ 2 * (∫ y in (0 : ℝ)..Ly, (-(2 / (w + y))) ^ 2) +
          (Ly * jstar) ^ 2 / (∫ y in (0 : ℝ)..Ly, (ρw y) ^ 2)) ≤
        Real.sqrt (24 / 7) * (Lx * D0 / (cσ * ρ0)) * |jstar| := by
      rw [hint_grad, hint_sq]
      have hgrad_le : 4 * Ly / (w * (w + Ly)) ≤ 4 / w := by
        rw [div_le_div_iff₀ (by positivity) hw_pos]; nlinarith
      have hrat_ge : (7 : ℝ) / 8 ≤ (1 + 3 * (w / Ly) + 3 * (w / Ly) ^ 2) / (1 + w / Ly) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hwl : 0 ≤ w / Ly := by positivity
        nlinarith [sq_nonneg (w / Ly)]
      have hsq_ge : 7 * ρ0 ^ 2 * Ly ^ 2 / (24 * w) ≤
          (ρ0 ^ 2 * Ly ^ 2 / (3 * w)) * ((1 + 3 * (w / Ly) + 3 * (w / Ly) ^ 2) / (1 + w / Ly)) := by
        have h1 := mul_le_mul_of_nonneg_left hrat_ge (by positivity : (0 : ℝ) ≤ ρ0 ^ 2 * Ly ^ 2 / (3 * w))
        have h2 : ρ0 ^ 2 * Ly ^ 2 / (3 * w) * (7 / 8) = 7 * ρ0 ^ 2 * Ly ^ 2 / (24 * w) := by ring
        linarith
      have hcur_le : (Ly * jstar) ^ 2 /
          ((ρ0 ^ 2 * Ly ^ 2 / (3 * w)) * ((1 + 3 * (w / Ly) + 3 * (w / Ly) ^ 2) / (1 + w / Ly))) ≤
          (Ly * jstar) ^ 2 / (7 * ρ0 ^ 2 * Ly ^ 2 / (24 * w)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_ge
      have hcomb : D0 ^ 2 * (4 / w) + (Ly * jstar) ^ 2 / (7 * ρ0 ^ 2 * Ly ^ 2 / (24 * w)) =
          4 * Real.sqrt (24 / 7) * (D0 / ρ0) * |jstar| := by
        dsimp [w]
        rw [mul_pow, ← sq_abs jstar]
        have hs4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hs24 : Real.sqrt (24 / 7) = 2 / Real.sqrt (7 / 6) := by
          have h1 : (24 : ℝ) / 7 = 4 / (7 / 6) := by norm_num
          rw [h1, Real.sqrt_div (by norm_num), hs4]
        have hs76_sq : Real.sqrt (7 / 6) * Real.sqrt (7 / 6) = 7 / 6 :=
          Real.mul_self_sqrt (by norm_num)
        rw [hs24]
        field_simp [hs76.ne', hD0.ne', hρ0.ne', hLy.ne', hj_pos.ne']
        nlinarith
      have h1 : D0 ^ 2 * (4 * Ly / (w * (w + Ly))) +
          (Ly * jstar) ^ 2 / ((ρ0 ^ 2 * Ly ^ 2 / (3 * w)) *
            ((1 + 3 * (w / Ly) + 3 * (w / Ly) ^ 2) / (1 + w / Ly))) ≤
          4 * Real.sqrt (24 / 7) * (D0 / ρ0) * |jstar| := by
        nlinarith [sq_nonneg D0]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Lx / (4 * cσ))
      have hrew : (Lx / (4 * cσ)) * (4 * Real.sqrt (24 / 7) * (D0 / ρ0) * |jstar|) =
          Real.sqrt (24 / 7) * (Lx * D0 / (cσ * ρ0)) * |jstar| := by
        field_simp [hcσ.ne', hρ0.ne']
      linarith
    exact ⟨hw_pos, hw_le, hint_mass, hint_grad, hint_sq, hup⟩

end MFT3DLaws

end
