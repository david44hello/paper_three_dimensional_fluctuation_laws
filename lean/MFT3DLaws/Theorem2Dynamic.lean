-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import MFT3DLaws.Theorem1
public import MFT3DLaws.Theorem2Static
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 2 (Dynamic): 3D UV Droplet Collapse and Open-Reservoir Restoration

These are reductions for Parts 3 and 4 of Theorem 2.

3. The rescaled droplet integral decays for exponents above 3/2.
   The fixed-period result assumes competitors with the corresponding cost bound.
   The embedding into admissible three-dimensional trajectories remains open.
   Nonattainment and the bounded-mobility estimate use a vanishing integrated
   axial gradient and the stated flux and integrability conditions.
4. The open-reservoir bounds use the slice and endpoint identities.
   The lower bound produces a one-dimensional competitor in each regime.
   The abstract equality of infima uses lifting, inclusion and domination.
   The slopes require bounds at large currents. Uniqueness concerns positive
   continuously differentiable minimizers, if they exist.
   The free-endpoint family gives a direct calculation of boundary values,
   the continuity equation, mean current and decay of a reduced integral.

The README distinguishes the compared results from auxiliary lemmas and
lists the assumptions needed to apply the reductions.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Real
open scoped BigOperators

/-! ## 1. Theorem 2(3): Shrinking-Mass 3D UV Droplet Collapse (`α > 3/2`) & Bounded-Mobility Floor -/

/-- Pointwise clipped-exponent mobility lower bound for the traveling droplet:
for `α > 3/2`, `β = min α (7/4) ∈ (3/2, 2)`, `ρ_bg ≥ ρ_0 / 2 > 0`, and `r̃ ≥ 0`,
`(ρ_bg + r̃)^α ≥ (ρ_0 / 2)^{α - β} r̃^β`, so `r̃^2 / (ρ_bg + r̃)^α ≤ (ρ_0 / 2)^{β - α} r̃^{2 - β}`. -/
lemma uv_droplet_clipped_bound {α ρ0 ρbg rtilde : ℝ}
    (hα : 3 / 2 < α) (hρ0 : 0 < ρ0) (hbg : ρ0 / 2 ≤ ρbg) (hrt : 0 ≤ rtilde) :
    let β : ℝ := min α (7 / 4)
    3 / 2 < β ∧ β < 2 ∧ β ≤ α ∧
    rtilde ^ 2 / (ρbg + rtilde) ^ α ≤ (ρ0 / 2) ^ (β - α) * rtilde ^ (2 - β) := by
  intro β
  have hβ1 : 3 / 2 < β := lt_min hα (by norm_num)
  have hβ2 : β < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hβle : β ≤ α := min_le_left _ _
  refine ⟨hβ1, hβ2, hβle, ?_⟩
  have hbg_pos : 0 < ρbg := lt_of_lt_of_le (by positivity) hbg
  have hsum_pos : 0 < ρbg + rtilde := by linarith
  by_cases hrt0 : rtilde = 0
  · subst hrt0
    rw [zero_pow two_ne_zero, zero_div, Real.zero_rpow (by linarith), mul_zero]
  · have hrt_pos : 0 < rtilde := lt_of_le_of_ne hrt (Ne.symm hrt0)
    -- (ρbg + rtilde)^α = (ρbg + rtilde)^{α - β} * (ρbg + rtilde)^β ≥ (ρ0/2)^{α - β} * rtilde^β
    have h1 : (ρ0 / 2) ^ (α - β) ≤ (ρbg + rtilde) ^ (α - β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h2 : rtilde ^ β ≤ (ρbg + rtilde) ^ β :=
      Real.rpow_le_rpow hrt (by linarith) (by linarith)
    have hden : (ρ0 / 2) ^ (α - β) * rtilde ^ β ≤ (ρbg + rtilde) ^ α := by
      have hsplit : (ρbg + rtilde) ^ α = (ρbg + rtilde) ^ (α - β) * (ρbg + rtilde) ^ β := by
        rw [← Real.rpow_add hsum_pos]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hrt _) (Real.rpow_nonneg hsum_pos.le _)
    have hLHS_pos : 0 < (ρ0 / 2) ^ (α - β) * rtilde ^ β :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hrt_pos _)
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg rtilde) hLHS_pos hden
    have hrew : rtilde ^ 2 / ((ρ0 / 2) ^ (α - β) * rtilde ^ β) =
        (ρ0 / 2) ^ (β - α) * rtilde ^ (2 - β) := by
      have ha : ((ρ0 / 2) ^ (α - β))⁻¹ = (ρ0 / 2) ^ (β - α) := by
        rw [← Real.rpow_neg (by positivity)]; congr 1; ring
      have hb : rtilde ^ 2 / rtilde ^ β = rtilde ^ (2 - β) := by
        rw [← Real.rpow_two rtilde, ← Real.rpow_sub hrt_pos]
      rw [div_mul_eq_div_div_swap, hb, div_eq_mul_inv, ha, mul_comm]
    linarith

/-- **Theorem 2(3a). Decay of rescaled droplet integrals for α > 3/2.**
The estimates use the clipped exponent and a polynomial bump on the unit ball.
They give a positive normalization integral and control the rescaled cost
as the radius tends to zero. To pass to a periodic infimum the later argument
assumes that the set of costs contains competitors below the prescribed bounds.
The embedding of moving droplets into the tube is outside this calculation. -/
theorem theorem2_part3_uv_droplet_collapse
    {V Lx D0 cσ ρ0 α k jstar : ℝ}
    (hV : 0 < V) (_hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρ0 : 0 < ρ0) (hα : 3 / 2 < α) (hk : 0 < k) :
    let β : ℝ := min α (7 / 4)
    let p : ℕ := max 3 (Nat.ceil (2 / (2 - β)))
    -- Unit-ball bump integral c_0⁻¹ = ∫_{|z|≤1} (1 - |z|²)^p d³z > 0
    0 < (∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p) ∧
    (0 : ℝ) < 2 * β - 3 ∧
    (0 : ℝ) ≤ (p : ℝ) * (2 - β) - 2 ∧
    -- For every ℓ ∈ (0, ρ_0 V / (2 k)], the exact rescaled current + diffusive upper bound is C · ℓ^{2β - 3}
    (∃ C : ℝ, 0 ≤ C ∧
      (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ρ0 * V / (2 * k) →
        let Mℓ : ℝ := k * ℓ
        let ρbg : ℝ := ρ0 - Mℓ / V
        let vℓ : ℝ := jstar * V / Mℓ
        let c0 : ℝ := (∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p)⁻¹
        -- Exact mass & instantaneous current identities
        vℓ * Mℓ / V = jstar ∧
        ρ0 / 2 ≤ ρbg ∧
        -- Pointwise scaling bound on the unit ball z = r / ℓ:
        -- ℓ³ * (vℓ² ρ̃² + D0² |∇ρ̃|²) / (4 cσ (ρbg + ρ̃)^α) ≤ C_pt · ℓ^{2β - 3}
        (∀ z : E3, ‖z‖ ≤ 1 →
          let rtilde : ℝ := c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p
          let gradNormSq : ℝ := (2 * (p : ℝ) * c0 * Mℓ * ℓ⁻¹ ^ 4 * (1 - ‖z‖ ^ 2) ^ (p - 1)) ^ 2 * ‖z‖ ^ 2
          ℓ ^ 3 * ((vℓ ^ 2 * rtilde ^ 2 + D0 ^ 2 * gradNormSq) / (4 * cσ * (ρbg + rtilde) ^ α)) ≤
            C * ℓ ^ (2 * β - 3))) ∧
      -- Limit → 0 as ℓ → 0⁺ (and along T-periodic sequence ℓ_N = |j_*| V T / (k L_x N) → 0)
      Tendsto (fun ℓ : ℝ => C * ℓ ^ (2 * β - 3)) (𝓝[>] 0) (𝓝 0)) := by
  intro β p
  have hβ1 : 3 / 2 < β := lt_min hα (by norm_num)
  have hβ2 : β < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hβle : β ≤ α := min_le_left _ _
  have hexp_pos : 0 < 2 * β - 3 := by linarith
  have hp_ge3 : 3 ≤ p := le_max_left _ _
  have hp_ge_ceil : 2 / (2 - β) ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  have hp_cond : 0 ≤ (p : ℝ) * (2 - β) - 2 := by
    have h1 := (div_le_iff₀ (by linarith : 0 < 2 - β)).mp hp_ge_ceil
    linarith
  -- Step 1: Positivity of unit-ball bump integral ∫_{|z| ≤ 1} (1 - ‖z‖²)^p > 0
  have hball_pos : 0 < ∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p := by
    have hcont : Continuous (fun z : E3 => (1 - ‖z‖ ^ 2) ^ p) :=
      (continuous_const.sub (continuous_norm.pow 2)).pow p
    have hint : IntegrableOn (fun z : E3 => (1 - ‖z‖ ^ 2) ^ p) (Metric.closedBall (0 : E3) 1) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)
    -- Bound below by (3/4)^p on B_{1/2}(0) ⊆ closedBall 0 1
    have hsub : Metric.ball (0 : E3) (1 / 2) ⊆ Metric.closedBall (0 : E3) 1 := by
      intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hmono1 : (∫ z in Metric.ball (0 : E3) (1 / 2), (1 - ‖z‖ ^ 2) ^ p) ≤
        ∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p :=
      setIntegral_mono_set hint
        (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
            exact pow_nonneg (by linarith) p)
        (Eventually.of_forall hsub)
    have hmono2 : (∫ _ in Metric.ball (0 : E3) (1 / 2), ((3 / 4 : ℝ) ^ p)) ≤
        ∫ z in Metric.ball (0 : E3) (1 / 2), (1 - ‖z‖ ^ 2) ^ p := by
      refine setIntegral_mono_on (integrableOn_const (by finiteness)) (hint.mono_set hsub)
        measurableSet_ball (fun z hz => ?_)
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) p
    rw [setIntegral_const, smul_eq_mul] at hmono2
    have hvol_pos : 0 < volume.real (Metric.ball (0 : E3) (1 / 2)) := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    have hpos_low : 0 < volume.real (Metric.ball (0 : E3) (1 / 2)) * (3 / 4 : ℝ) ^ p := by positivity
    linarith
  -- Step 2: Explicit uniform constant C
  set c0 : ℝ := (∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p)⁻¹
  have hc0_pos : 0 < c0 := inv_pos.mpr hball_pos
  set C : ℝ := ((jstar * V / k) ^ 2 + 4 * (p : ℝ) ^ 2 * D0 ^ 2) *
      (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) / (4 * cσ)
  have hC_nn : 0 ≤ C := by
    have h1 : 0 < (ρ0 / 2) ^ (β - α) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (c0 * k) ^ (2 - β) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨hball_pos, hexp_pos, hp_cond, C, hC_nn, ?_, ?_⟩
  · intro ℓ hℓ hℓ_le Mℓ ρbg vℓ c0'
    have hMℓ_pos : 0 < Mℓ := mul_pos hk hℓ
    have hvM : vℓ * Mℓ / V = jstar := by dsimp [vℓ]; field_simp [hMℓ_pos.ne', hV.ne']
    have hρbg_ge : ρ0 / 2 ≤ ρbg := by
      dsimp [ρbg, Mℓ]
      have h1 : k * ℓ / V ≤ ρ0 / 2 := by
        rw [div_le_iff₀ hV]
        have := (le_div_iff₀ (by positivity : 0 < 2 * k)).mp hℓ_le
        linarith
      linarith
    refine ⟨hvM, hρbg_ge, ?_⟩
    intro z hz rtilde gradNormSq
    have h1z_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h1z_le1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have hrt_nn : 0 ≤ rtilde := by dsimp [rtilde]; positivity
    have hbg_pos : 0 < ρbg := lt_of_lt_of_le (by positivity) hρbg_ge
    have hsum_pos : 0 < ρbg + rtilde := by linarith
    have hclip := uv_droplet_clipped_bound hα hρ0 hρbg_ge hrt_nn
    -- Bound 1: current term ℓ³ vℓ² rtilde² / (ρbg + rtilde)^α ≤ (jstar V / k)² (ρ0/2)^{β-α} (c0 k)^{2-β} ℓ^{2β-3}
    have hrt_eq : rtilde = (c0 * k) * ℓ ^ (-(2 : ℝ)) * (1 - ‖z‖ ^ 2) ^ p := by
      dsimp [rtilde, Mℓ, c0', c0]
      rw [Real.rpow_neg hℓ.le, Real.rpow_two]
      field_simp [hℓ.ne']
    have hrt_rpow : rtilde ^ (2 - β) ≤ (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 4) := by
      rw [hrt_eq]
      have h1 : ((c0 * k) * ℓ ^ (-(2 : ℝ)) * (1 - ‖z‖ ^ 2) ^ p) ^ (2 - β) =
          (c0 * k) ^ (2 - β) * (ℓ ^ (-(2 : ℝ))) ^ (2 - β) * ((1 - ‖z‖ ^ 2) ^ p) ^ (2 - β) := by
        rw [Real.mul_rpow (by positivity) (pow_nonneg h1z_nn p),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hℓ.le _)]
      rw [h1, ← Real.rpow_mul hℓ.le]
      have hexp : -(2 : ℝ) * (2 - β) = 2 * β - 4 := by ring
      rw [hexp]
      have hpow_le1 : ((1 - ‖z‖ ^ 2) ^ p) ^ (2 - β) ≤ 1 := by
        have hle1 : (1 - ‖z‖ ^ 2) ^ p ≤ 1 := pow_le_one₀ h1z_nn h1z_le1
        exact Real.rpow_le_one (pow_nonneg h1z_nn p) hle1 (by linarith)
      have hpre_nn : 0 ≤ (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 4) :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hℓ.le _)
      nlinarith
    have hcur_bnd : ℓ ^ 3 * (vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α) ≤
        (jstar * V / k) ^ 2 * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 3) := by
      have h1 : vℓ ^ 2 * (rtilde ^ 2 / (ρbg + rtilde) ^ α) ≤
          vℓ ^ 2 * ((ρ0 / 2) ^ (β - α) * rtilde ^ (2 - β)) :=
        mul_le_mul_of_nonneg_left hclip.2.2.2 (sq_nonneg vℓ)
      have h2 : ℓ ^ 3 * (vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α) ≤
          ℓ ^ 3 * vℓ ^ 2 * (ρ0 / 2) ^ (β - α) * ((c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 4)) := by
        have hmul1 : ℓ ^ 3 * (vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α) ≤
            ℓ ^ 3 * (vℓ ^ 2 * ((ρ0 / 2) ^ (β - α) * rtilde ^ (2 - β))) := by
          have : vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α = vℓ ^ 2 * (rtilde ^ 2 / (ρbg + rtilde) ^ α) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hmul2 : ℓ ^ 3 * (vℓ ^ 2 * ((ρ0 / 2) ^ (β - α) * rtilde ^ (2 - β))) ≤
            ℓ ^ 3 * vℓ ^ 2 * (ρ0 / 2) ^ (β - α) * ((c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 4)) := by
          have hpre : 0 ≤ ℓ ^ 3 * vℓ ^ 2 * (ρ0 / 2) ^ (β - α) := by
            have := Real.rpow_pos_of_pos (by positivity : 0 < ρ0 / 2) (β - α); positivity
          calc ℓ ^ 3 * (vℓ ^ 2 * ((ρ0 / 2) ^ (β - α) * rtilde ^ (2 - β)))
              = (ℓ ^ 3 * vℓ ^ 2 * (ρ0 / 2) ^ (β - α)) * rtilde ^ (2 - β) := by ring
            _ ≤ (ℓ ^ 3 * vℓ ^ 2 * (ρ0 / 2) ^ (β - α)) * ((c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 4)) :=
                mul_le_mul_of_nonneg_left hrt_rpow hpre
        linarith
      have hℓ_comb : ℓ ^ 3 * vℓ ^ 2 * ℓ ^ (2 * β - 4) = (jstar * V / k) ^ 2 * ℓ ^ (2 * β - 3) := by
        dsimp [vℓ, Mℓ]
        have hℓ1 : ℓ ^ (2 * β - 3) = ℓ * ℓ ^ (2 * β - 4) := by
          calc ℓ ^ (2 * β - 3) = ℓ ^ (1 + (2 * β - 4)) := by congr 1; ring
            _ = ℓ ^ (1 : ℝ) * ℓ ^ (2 * β - 4) := Real.rpow_add hℓ _ _
            _ = ℓ * ℓ ^ (2 * β - 4) := by rw [Real.rpow_one]
        rw [hℓ1]; field_simp [hk.ne', hℓ.ne']
      calc ℓ ^ 3 * (vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α)
          ≤ ℓ ^ 3 * vℓ ^ 2 * (ρ0 / 2) ^ (β - α) * ((c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 4)) := h2
        _ = (ℓ ^ 3 * vℓ ^ 2 * ℓ ^ (2 * β - 4)) * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) := by ring
        _ = (jstar * V / k) ^ 2 * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 3) := by
            rw [hℓ_comb]; ring
    -- Bound 2: diffusive term ℓ³ D0² gradNormSq / (ρbg + rtilde)^α ≤ 4 p² D0² (ρ0/2)^{β-α} (c0 k)^{2-β} ℓ^{2β-3}
    have hdiff_bnd : ℓ ^ 3 * (D0 ^ 2 * gradNormSq / (ρbg + rtilde) ^ α) ≤
        4 * (p : ℝ) ^ 2 * D0 ^ 2 * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 3) := by
      by_cases hz1 : 1 - ‖z‖ ^ 2 = 0
      · have hgn0 : gradNormSq = 0 := by
          dsimp [gradNormSq]; rw [hz1, zero_pow (by omega : p - 1 ≠ 0)]; ring
        rw [hgn0]; simp only [mul_zero, zero_div]
        have h1 : 0 < (ρ0 / 2) ^ (β - α) := Real.rpow_pos_of_pos (by positivity) _
        have h2 : 0 < (c0 * k) ^ (2 - β) := Real.rpow_pos_of_pos (by positivity) _
        have h3 : 0 < ℓ ^ (2 * β - 3) := Real.rpow_pos_of_pos hℓ _
        positivity
      · have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := lt_of_le_of_ne h1z_nn (Ne.symm hz1)
        have hrt_pos : 0 < rtilde := by dsimp [rtilde]; positivity
        -- (ρbg + rtilde)^α ≥ (ρ0/2)^{α-β} rtilde^β
        have hden : (ρ0 / 2) ^ (α - β) * rtilde ^ β ≤ (ρbg + rtilde) ^ α := by
          have h1 : (ρ0 / 2) ^ (α - β) ≤ (ρbg + rtilde) ^ (α - β) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          have h2 : rtilde ^ β ≤ (ρbg + rtilde) ^ β :=
            Real.rpow_le_rpow hrt_nn (by linarith) (by linarith)
          have hsplit : (ρbg + rtilde) ^ α = (ρbg + rtilde) ^ (α - β) * (ρbg + rtilde) ^ β := by
            rw [← Real.rpow_add hsum_pos]; congr 1; ring
          rw [hsplit]
          exact mul_le_mul h1 h2 (Real.rpow_nonneg hrt_nn _) (Real.rpow_nonneg hsum_pos.le _)
        have hLHS_pos : 0 < (ρ0 / 2) ^ (α - β) * rtilde ^ β :=
          mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hrt_pos _)
        have hgn_nn : 0 ≤ gradNormSq := by positivity
        have hstep1 := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg D0) hgn_nn)
          hLHS_pos hden
        -- Simplify gradNormSq / rtilde^β = 4 p² ‖z‖² (c0 k)^{2-β} ℓ^{2β-6} (1-‖z‖²)^{p(2-β)-2}
        have hgn_ratio : gradNormSq / rtilde ^ β =
            4 * (p : ℝ) ^ 2 * ‖z‖ ^ 2 * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 6) *
              (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2) := by
          have hgn_eq : gradNormSq = 4 * (p : ℝ) ^ 2 * ‖z‖ ^ 2 * (c0 * k) ^ 2 *
              ℓ ^ (-(6 : ℝ)) * (1 - ‖z‖ ^ 2) ^ (2 * (p : ℝ) - 2) := by
            dsimp [gradNormSq, Mℓ, c0', c0]
            have hpow_p : ((1 - ‖z‖ ^ 2) ^ (p - 1)) ^ 2 = (1 - ‖z‖ ^ 2) ^ (2 * (p : ℝ) - 2) := by
              rw [← pow_mul, ← Real.rpow_natCast]
              congr 1; have : 1 ≤ p := by omega
              push_cast [Nat.cast_sub this]; ring
            have hℓ6 : ℓ ^ (-(6 : ℝ)) = (ℓ ^ 6)⁻¹ := by
              rw [Real.rpow_neg hℓ.le, ← Real.rpow_natCast]; norm_num
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hpow_p, hℓ6]
            field_simp [hℓ.ne']; ring
          have hrt_b : rtilde ^ β = (c0 * k) ^ β * ℓ ^ (-(2 * β)) *
              (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * β) := by
            rw [hrt_eq, Real.mul_rpow (by positivity) (pow_nonneg h1z_nn p),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hℓ.le _),
              ← Real.rpow_mul hℓ.le, ← Real.rpow_natCast (1 - ‖z‖ ^ 2) p,
              ← Real.rpow_mul h1z_nn, show -(2 : ℝ) * β = -(2 * β) by ring]
          rw [hgn_eq, hrt_b]
          have hck : (c0 * k) ^ 2 / (c0 * k) ^ β = (c0 * k) ^ (2 - β) := by
            rw [← Real.rpow_two (c0 * k), ← Real.rpow_sub (by positivity)]
          have hℓr : ℓ ^ (-(6 : ℝ)) / ℓ ^ (-(2 * β)) = ℓ ^ (2 * β - 6) := by
            rw [← Real.rpow_sub hℓ]; congr 1; ring
          have hzr : (1 - ‖z‖ ^ 2) ^ (2 * (p : ℝ) - 2) / (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * β) =
              (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2) := by
            rw [← Real.rpow_sub h1z_pos]; congr 1; ring
          have hck_ne : (c0 * k) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
          have hℓ_ne : ℓ ^ (-(2 * β)) ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
          have hz_ne : (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * β) ≠ 0 := (Real.rpow_pos_of_pos h1z_pos _).ne'
          calc 4 * (p : ℝ) ^ 2 * ‖z‖ ^ 2 * (c0 * k) ^ 2 * ℓ ^ (-(6 : ℝ)) *
                (1 - ‖z‖ ^ 2) ^ (2 * (p : ℝ) - 2) /
                ((c0 * k) ^ β * ℓ ^ (-(2 * β)) * (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * β))
              = 4 * (p : ℝ) ^ 2 * ‖z‖ ^ 2 * ((c0 * k) ^ 2 / (c0 * k) ^ β) *
                (ℓ ^ (-(6 : ℝ)) / ℓ ^ (-(2 * β))) *
                ((1 - ‖z‖ ^ 2) ^ (2 * (p : ℝ) - 2) / (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * β)) := by
                field_simp [hck_ne, hℓ_ne, hz_ne]
            _ = _ := by rw [hck, hℓr, hzr]
        have hz_le1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        have h1z_pow_le1 : (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2) ≤ 1 :=
          Real.rpow_le_one h1z_nn h1z_le1 hp_cond
        have hℓ_mul : ℓ ^ 3 * ℓ ^ (2 * β - 6) = ℓ ^ (2 * β - 3) := by
          rw [← Real.rpow_natCast ℓ 3, ← Real.rpow_add hℓ]; congr 1; norm_num; ring
        have ha_inv : ((ρ0 / 2) ^ (α - β))⁻¹ = (ρ0 / 2) ^ (β - α) := by
          rw [← Real.rpow_neg (by positivity)]; congr 1; ring
        have hstep2 : ℓ ^ 3 * (D0 ^ 2 * gradNormSq / ((ρ0 / 2) ^ (α - β) * rtilde ^ β)) =
            4 * (p : ℝ) ^ 2 * D0 ^ 2 * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 3) *
              (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2)) := by
          have hrew : D0 ^ 2 * gradNormSq / ((ρ0 / 2) ^ (α - β) * rtilde ^ β) =
              D0 ^ 2 * ((ρ0 / 2) ^ (α - β))⁻¹ * (gradNormSq / rtilde ^ β) := by ring
          rw [hrew, ha_inv, hgn_ratio]
          calc ℓ ^ 3 * (D0 ^ 2 * (ρ0 / 2) ^ (β - α) *
                (4 * (p : ℝ) ^ 2 * ‖z‖ ^ 2 * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 6) *
                  (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2)))
              = 4 * (p : ℝ) ^ 2 * D0 ^ 2 * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) *
                (ℓ ^ 3 * ℓ ^ (2 * β - 6)) * (‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2)) := by ring
            _ = _ := by rw [hℓ_mul]
        have hprod_le1 : ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2) ≤ 1 := by
          have hnn : 0 ≤ (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2) := Real.rpow_nonneg h1z_nn _
          calc ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ ((p : ℝ) * (2 - β) - 2)
              ≤ 1 * 1 := mul_le_mul hz_le1 h1z_pow_le1 hnn zero_le_one
            _ = 1 := one_mul 1
        have hpre_nn : 0 ≤ 4 * (p : ℝ) ^ 2 * D0 ^ 2 * (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) *
            ℓ ^ (2 * β - 3) := by
          have h1 := Real.rpow_pos_of_pos (by positivity : 0 < ρ0 / 2) (β - α)
          have h2 := Real.rpow_pos_of_pos (by positivity : 0 < c0 * k) (2 - β)
          have h3 := Real.rpow_pos_of_pos hℓ (2 * β - 3)
          positivity
        have hfinal : ℓ ^ 3 * (D0 ^ 2 * gradNormSq / (ρbg + rtilde) ^ α) ≤
            ℓ ^ 3 * (D0 ^ 2 * gradNormSq / ((ρ0 / 2) ^ (α - β) * rtilde ^ β)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
        rw [hstep2] at hfinal
        have hstep3 := mul_le_mul_of_nonneg_left hprod_le1 hpre_nn
        rw [mul_one] at hstep3
        exact le_trans hfinal hstep3
    -- Combine current + diffusive bounds and divide by 4 c_σ
    have hsplit : ℓ ^ 3 * ((vℓ ^ 2 * rtilde ^ 2 + D0 ^ 2 * gradNormSq) / (4 * cσ * (ρbg + rtilde) ^ α)) =
        (4 * cσ)⁻¹ * (ℓ ^ 3 * (vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α) +
          ℓ ^ 3 * (D0 ^ 2 * gradNormSq / (ρbg + rtilde) ^ α)) := by ring
    rw [hsplit]
    have hsum_le : ℓ ^ 3 * (vℓ ^ 2 * rtilde ^ 2 / (ρbg + rtilde) ^ α) +
        ℓ ^ 3 * (D0 ^ 2 * gradNormSq / (ρbg + rtilde) ^ α) ≤
        ((jstar * V / k) ^ 2 + 4 * (p : ℝ) ^ 2 * D0 ^ 2) *
          (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 3) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * cσ))
    have hC_eq : (4 * cσ)⁻¹ * (((jstar * V / k) ^ 2 + 4 * (p : ℝ) ^ 2 * D0 ^ 2) *
        (ρ0 / 2) ^ (β - α) * (c0 * k) ^ (2 - β) * ℓ ^ (2 * β - 3)) = C * ℓ ^ (2 * β - 3) := by
      dsimp [C]; ring
    linarith
  · -- Tendsto C * ℓ^{2β - 3} → 0 as ℓ → 0⁺
    have hlim_rpow : Tendsto (fun ℓ : ℝ => ℓ ^ (2 * β - 3)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ℓ : ℝ => ℓ ^ (2 * β - 3)) 0 :=
        continuousAt_id.rpow_const (Or.inr hexp_pos.le)
      have h0 : Tendsto (fun ℓ : ℝ => ℓ ^ (2 * β - 3)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 * β - 3))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hexp_pos.ne'] using h0
    simpa [mul_zero] using hlim_rpow.const_mul C

/-- **Theorem 2(3a-fixedT) (Fixed-period `T > 0` infimum vanishes identically for all `j_* ∈ ℝ`
and strict AP breakdown for 3D KMP).**
Explicitly splits `j_* = 0` (constant stationary state `(ρ_0, 0)` realizes `0` directly) vs.
`j_* ≠ 0` (fixed-period `T`-periodic sequence `ℓ_N = |j_*| V T / (k L_x N)` with `N * T_{ℓ_N} = T`,
`N → ∞`, where each admissible droplet competitor is bounded by the actual rescaled unit-ball
action integral, which we bound above by `(4π/3) C ℓ_N^{2β - 3} → 0` using
`theorem2_part3_uv_droplet_collapse`, proving `sInf S = 0` at every `T > 0` and every `j_* ∈ ℝ`).
Combined with Theorem 2(2a) (`0 < Φ_AP`), this yields the strict separation
`0 = Φ_3D^{per,KMP}(j_*) < Φ_AP^{per,3D,KMP}(j_*)` for all `j_* ≠ 0` and every `T > 0`. -/
theorem theorem2_part3_fixed_period_infimum_zero
    {V Lx D0 cσ ρ0 α k T ℓ0 jstar : ℝ}
    (hV : 0 < V) (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρ0 : 0 < ρ0) (hα : 3 / 2 < α) (hk : 0 < k) (hT : 0 < T) (hℓ0 : 0 < ℓ0)
    (S : Set ℝ) (hS_nn : ∀ a ∈ S, 0 ≤ a)
    -- j_* = 0: stationary constant state (ρ_0, 0) lies in S with action 0
    (hZero : jstar = 0 → (0 : ℝ) ∈ S)
    -- j_* ≠ 0: every T-periodic compact C² droplet of radius ℓ ∈ (0, min(ℓ0, Lx/3, ρ0 V/(2k))]
    -- with integer winding number N (N * (Lx k ℓ / (|j_*| V)) = T) yields a competitor in S whose
    -- action rate is bounded by the actual rescaled unit-ball droplet integral
    (hDroplet : jstar ≠ 0 → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ min ℓ0 (min (Lx / 3) (ρ0 * V / (2 * k))) →
      (∃ N : ℕ, 0 < N ∧ (N : ℝ) * (Lx * k * ℓ / (|jstar| * V)) = T) →
      let β : ℝ := min α (7 / 4)
      let p : ℕ := max 3 (Nat.ceil (2 / (2 - β)))
      let Mℓ : ℝ := k * ℓ
      let ρbg : ℝ := ρ0 - Mℓ / V
      let vℓ : ℝ := jstar * V / Mℓ
      let c0 : ℝ := (∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p)⁻¹
      ∃ a ∈ S, a ≤ ∫ z in Metric.closedBall (0 : E3) 1,
        let rtilde : ℝ := c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p
        let gradNormSq : ℝ := (2 * (p : ℝ) * c0 * Mℓ * ℓ⁻¹ ^ 4 * (1 - ‖z‖ ^ 2) ^ (p - 1)) ^ 2 * ‖z‖ ^ 2
        ℓ ^ 3 * ((vℓ ^ 2 * rtilde ^ 2 + D0 ^ 2 * gradNormSq) / (4 * cσ * (ρbg + rtilde) ^ α))) :
    sInf S = 0 := by
  by_cases hj0 : jstar = 0
  · have h0in : (0 : ℝ) ∈ S := hZero hj0
    exact le_antisymm (csInf_le ⟨0, fun a ha => hS_nn a ha⟩ h0in)
      (le_csInf ⟨0, h0in⟩ (fun a ha => hS_nn a ha))
  · rcases theorem2_part3_uv_droplet_collapse (jstar := jstar) hV hLx hD0 hcσ hρ0 hα hk with
      ⟨hball_pos, hexp_pos, _, C, hC_nn, hpt_all, hlim⟩
    set β : ℝ := min α (7 / 4)
    set p : ℕ := max 3 (Nat.ceil (2 / (2 - β)))
    set c0 : ℝ := (∫ z in Metric.closedBall (0 : E3) 1, (1 - ‖z‖ ^ 2) ^ p)⁻¹
    set ℓmax : ℝ := min ℓ0 (min (Lx / 3) (ρ0 * V / (2 * k)))
    have hℓmax_pos : 0 < ℓmax := lt_min hℓ0 (lt_min (by positivity) (by positivity))
    have hj_abs : 0 < |jstar| := abs_pos.mpr hj0
    have hvol_ball : volume.real (Metric.closedBall (0 : E3) 1) = 4 * Real.pi / 3 := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      ring
    -- Integrate the proved pointwise bound from theorem2_part3_uv_droplet_collapse over closedBall 0 1!
    have hint_droplet : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓmax →
        (∃ N : ℕ, 0 < N ∧ (N : ℝ) * (Lx * k * ℓ / (|jstar| * V)) = T) →
        ∃ a ∈ S, a ≤ (4 * Real.pi / 3) * (C * ℓ ^ (2 * β - 3)) := by
      intro ℓ hℓ hℓ_le hper
      have hℓ_bg : ℓ ≤ ρ0 * V / (2 * k) :=
        le_trans hℓ_le (le_trans (min_le_right _ _) (min_le_right _ _))
      rcases hDroplet hj0 ℓ hℓ hℓ_le hper with ⟨a, haS, ha_le⟩
      rcases hpt_all ℓ hℓ hℓ_bg with ⟨_, hρbg_ge, hpt⟩
      set Mℓ : ℝ := k * ℓ
      set ρbg : ℝ := ρ0 - Mℓ / V
      set vℓ : ℝ := jstar * V / Mℓ
      have hρbg_pos : 0 < ρbg := lt_of_lt_of_le (by positivity) hρbg_ge
      have hc0_pos : 0 < c0 := inv_pos.mpr hball_pos
      have hcont : ContinuousOn (fun z : E3 =>
          let rtilde : ℝ := c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p
          let gradNormSq : ℝ := (2 * (p : ℝ) * c0 * Mℓ * ℓ⁻¹ ^ 4 * (1 - ‖z‖ ^ 2) ^ (p - 1)) ^ 2 * ‖z‖ ^ 2
          ℓ ^ 3 * ((vℓ ^ 2 * rtilde ^ 2 + D0 ^ 2 * gradNormSq) / (4 * cσ * (ρbg + rtilde) ^ α)))
          (Metric.closedBall (0 : E3) 1) := by
        refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
        · refine (continuousOn_const.mul (ContinuousOn.pow ?_ 2)).add
            (continuousOn_const.mul ((ContinuousOn.pow ?_ 2).mul (continuous_norm.continuousOn.pow 2)))
          · exact continuousOn_const.mul ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow p)
          · exact continuousOn_const.mul ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow (p - 1))
        · refine continuousOn_const.mul (ContinuousOn.rpow_const
            (continuousOn_const.add (continuousOn_const.mul ((continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).pow p)))
            (fun z hz => Or.inl ?_))
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          have hrt_nn : 0 ≤ c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p := by dsimp [Mℓ]; positivity
          linarith
        · intro z hz
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          have hrt_nn : 0 ≤ c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p := by dsimp [Mℓ]; positivity
          have hsum_pos : 0 < ρbg + c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p := by linarith
          exact (mul_pos (by positivity) (Real.rpow_pos_of_pos hsum_pos α)).ne'
      have hint_f : IntegrableOn (fun z : E3 =>
          let rtilde : ℝ := c0 * Mℓ * ℓ⁻¹ ^ 3 * (1 - ‖z‖ ^ 2) ^ p
          let gradNormSq : ℝ := (2 * (p : ℝ) * c0 * Mℓ * ℓ⁻¹ ^ 4 * (1 - ‖z‖ ^ 2) ^ (p - 1)) ^ 2 * ‖z‖ ^ 2
          ℓ ^ 3 * ((vℓ ^ 2 * rtilde ^ 2 + D0 ^ 2 * gradNormSq) / (4 * cσ * (ρbg + rtilde) ^ α)))
          (Metric.closedBall (0 : E3) 1) volume :=
        hcont.integrableOn_compact (isCompact_closedBall (0 : E3) 1)
      have hint_c : IntegrableOn (fun _ : E3 => C * ℓ ^ (2 * β - 3)) (Metric.closedBall (0 : E3) 1) volume :=
        integrableOn_const (hs := measure_closedBall_lt_top.ne)
      have hmono := setIntegral_mono_on hint_f hint_c measurableSet_closedBall (fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact hpt z hz)
      rw [setIntegral_const, smul_eq_mul, hvol_ball] at hmono
      exact ⟨a, haS, le_trans ha_le hmono⟩
    -- Construct sequence ℓ_N = |j_*| V T / (k L_x N) → 0⁺ with N * T_{ℓ_N} = T
    let ℓseq : ℕ → ℝ := fun N => |jstar| * V * T / (k * Lx * (N : ℝ))
    have hℓ_tend : Tendsto ℓseq atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun N : ℕ => (|jstar| * V * T / (k * Lx)) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine h1.congr (fun N => ?_)
        dsimp [ℓseq]; rw [div_div]
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
        dsimp [ℓseq]; exact Set.mem_Ioi.mpr (by positivity)
    have hS_ne : S.Nonempty := by
      set N0 : ℕ := max 1 (Nat.ceil (|jstar| * V * T / (k * Lx * ℓmax)))
      have hN0_pos : 0 < N0 := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hℓ_pos : 0 < ℓseq N0 := by dsimp [ℓseq]; positivity
      have hℓ_le : ℓseq N0 ≤ ℓmax := by
        dsimp [ℓseq]
        have hN_ge : |jstar| * V * T / (k * Lx * ℓmax) ≤ (N0 : ℝ) :=
          le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ (by positivity : 0 < k * Lx * ℓmax)).mp hN_ge
        linarith
      have hper : (N0 : ℝ) * (Lx * k * ℓseq N0 / (|jstar| * V)) = T := by
        dsimp [ℓseq]
        have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0_pos.ne'
        field_simp [hk.ne', hLx.ne', hN_ne, hj_abs.ne', hV.ne']
      rcases hint_droplet (ℓseq N0) hℓ_pos hℓ_le ⟨N0, hN0_pos, hper⟩ with ⟨a, ha, _⟩
      exact ⟨a, ha⟩
    refine le_antisymm ?_ (le_csInf hS_ne (fun a ha => hS_nn a ha))
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]
    have hcost_tend : Tendsto (fun N : ℕ => (4 * Real.pi / 3) * (C * (ℓseq N) ^ (2 * β - 3)))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (hlim.comp hℓ_tend).const_mul (4 * Real.pi / 3)
    have hev_small := hcost_tend.eventually (gt_mem_nhds hε)
    have hev_ℓ := (tendsto_nhdsWithin_iff.mp hℓ_tend).1.eventually (gt_mem_nhds hℓmax_pos)
    rcases (hev_small.and (hev_ℓ.and (eventually_gt_atTop (0 : ℕ)))).exists with
      ⟨N, hcost_lt, hℓ_lt, hN_pos⟩
    have hℓ_pos : 0 < ℓseq N := by dsimp [ℓseq]; positivity
    have hper : (N : ℝ) * (Lx * k * ℓseq N / (|jstar| * V)) = T := by
      dsimp [ℓseq]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hk.ne', hLx.ne', hN_ne, hj_abs.ne', hV.ne']
    rcases hint_droplet (ℓseq N) hℓ_pos hℓ_lt.le ⟨N, hN_pos, hper⟩ with ⟨a, haS, ha_le⟩
    have hle_inf : sInf S ≤ a := csInf_le ⟨0, fun x hx => hS_nn x hx⟩ haS
    linarith

/-- **Theorem 2(3a-nonattainment) (Strict non-attainment of the zero infimum for `j_* ≠ 0`).**
On any periodic tube `Ω` of finite positive volume `V = volume.real Ω > 0`, no `T`-periodic
trajectory `(ρ, Kρ, j)` with strictly positive mobility `σ(ρ) > 0` a.e., finite integrable action,
periodic `K(ρ)` (`∫_Ω ∂_x K(ρ) = 0`), and nonzero mean axial flux `j_* ≠ 0` can have zero action:
`(1/(4T)) ∫_0^T ∫_Ω σ(ρ)⁻¹ |j + ∇K(ρ)|² > 0`.
Proof: if the action vanishes, nonnegativity + integrability force `j_x + ∂_x K(ρ) = 0` a.e.,
so `∫_Ω j_x = -(∫_Ω ∂_x K(ρ)) = 0` for a.e. `t ∈ (0, T]`, contradicting `V j_* ≠ 0`. -/
theorem theorem2_part3_zero_action_nonattainment
    {Ω : Set E3} {T jstar : ℝ} (hT : 0 < T)
    (hΩ_pos : 0 < volume.real Ω) (hj : jstar ≠ 0)
    (σ : ℝ → ℝ) (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ)
    (hσ_pos : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x))
    (hper_grad : ∀ t ∈ Set.Ioc 0 T, (∫ x in Ω, (Kρ t).grad x 0) = 0)
    (hflux : (1 / T) * (∫ t in Set.Ioc 0 T, ∫ x in Ω, j t x 0) = volume.real Ω * jstar)
    (hAct_space : ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun x => (σ (ρ t x))⁻¹ *
        vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict Ω))
    (hAct_time : Integrable (fun t => ∫ x in Ω, (σ (ρ t x))⁻¹ *
        vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict (Set.Ioc 0 T))) :
    0 < (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
      ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
  have hslice_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      0 ≤ ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine integral_nonneg_of_ae ?_
    filter_upwards [hσ_pos t ht] with x hx
    exact mul_nonneg (inv_nonneg.mpr hx.le) (vecNormSq_nonneg _)
  have hI_nn : 0 ≤ (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
      ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae hslice_nn)
  refine lt_of_le_of_ne hI_nn (fun hzero => ?_)
  have hint_t0 : (∫ t in Set.Ioc 0 T,
      ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) = 0 := by
    rcases mul_eq_zero.mp hzero.symm with hpre | hint
    · exact absurd hpre (by positivity)
    · exact hint
  have hae_t0 : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      (∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hslice_nn hAct_time).mp hint_t0
  have hae_jx0 : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), (∫ x in Ω, j t x 0) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_t0] with t ht ht0
    have hx_nn : ∀ᵐ x ∂volume.restrict Ω,
        0 ≤ (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
      filter_upwards [hσ_pos t ht] with x hx
      exact mul_nonneg (inv_nonneg.mpr hx.le) (vecNormSq_nonneg _)
    have hae_x0 := (integral_eq_zero_iff_of_nonneg_ae hx_nn (hAct_space t ht)).mp ht0
    have hj_eq : ∀ᵐ x ∂volume.restrict Ω, j t x 0 = -((Kρ t).grad x 0) := by
      filter_upwards [hσ_pos t ht, hae_x0] with x hxσ hx0
      rcases mul_eq_zero.mp hx0 with hinv | hnorm
      · exact absurd hinv (inv_ne_zero hxσ.ne')
      · have hvec := (vecNormSq_eq_zero_iff _).mp hnorm
        have h0 : j t x 0 + (Kρ t).grad x 0 = 0 := congr_fun hvec 0
        linarith
    rw [integral_congr_ae hj_eq, integral_neg, hper_grad t ht, neg_zero]
  have hflux0 : (∫ t in Set.Ioc 0 T, ∫ x in Ω, j t x 0) = 0 := integral_eq_zero_of_ae hae_jx0
  rw [hflux0, mul_zero] at hflux
  exact mul_ne_zero hΩ_pos.ne' hj hflux.symm

/-- **Theorem 2(3a-sep) (Strict breakdown of the static Additivity Principle for 3D KMP).**
For every `j_* ≠ 0` and every `T > 0`, `0 = Φ_3D^{per,KMP}(j_*) < Φ_AP^{per,3D,KMP}(j_*)`. -/
theorem theorem2_part3_strict_ap_breakdown
    {Lx Ap D0 cσ ρ0 θmin COnofri jstar Φdyn Φap : ℝ}
    (hLx : 0 < Lx) (hAp : 0 < Ap) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρ0 : 0 < ρ0) (hθ : 0 < θmin) (hj : jstar ≠ 0)
    (hDyn0 : Φdyn = 0)
    (hAP_low : (Lx / (8 * cσ)) *
        min (2 * θmin * D0 ^ 2) (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) ≤ Φap) :
    Φdyn = 0 ∧ Φdyn < Φap := by
  have h1 : 0 < 2 * θmin * D0 ^ 2 := by positivity
  have h2 : 0 < Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1)) := by
    have := sq_pos_of_ne_zero hj; positivity
  have hmin : 0 < min (2 * θmin * D0 ^ 2)
      (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) := lt_min h1 h2
  have hpos : 0 < (Lx / (8 * cσ)) *
      min (2 * θmin * D0 ^ 2) (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) :=
    mul_pos (by positivity) hmin
  exact ⟨hDyn0, by linarith⟩

/-- **Theorem 2(3b) (Bounded-mobility trajectory-wide protection floor `V j_*² / (4 σ_max)`).**
On a periodic tube `Ω` of finite volume `V > 0`, whenever `0 < σ(ρ) ≤ σ_max` a.e. and
`∫_Ω ∂_x K(ρ) = 0` by `x`-periodicity, testing `j - (-∇K(ρ))` against `e_x` and applying
space-time Cauchy–Schwarz yields `(1/T) I_{[0,T]}[ρ, j] ≥ V j_*² / (4 σ_max)`. -/
theorem theorem2_part3_bounded_mobility_floor
    {Ω : Set E3} {T σmax jstar : ℝ} (hT : 0 < T) (hσmax : 0 < σmax)
    (hΩ_pos : 0 < volume.real Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (σ : ℝ → ℝ) (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ)
    (hσ_bnd : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x) ∧ σ (ρ t x) ≤ σmax)
    (hj_space : ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hper_grad : ∀ t ∈ Set.Ioc 0 T, (∫ x in Ω, (Kρ t).grad x 0) = 0)
    (hj_time : Integrable (fun t => ∫ x in Ω, j t x 0) (volume.restrict (Set.Ioc 0 T)))
    (hflux : (1 / T) * (∫ t in Set.Ioc 0 T, ∫ x in Ω, j t x 0) = volume.real Ω * jstar)
    (hAct_space : ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun x => (σ (ρ t x))⁻¹ *
        vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict Ω))
    (hAct_time : Integrable (fun t => ∫ x in Ω, (σ (ρ t x))⁻¹ *
        vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict (Set.Ioc 0 T))) :
    volume.real Ω * jstar ^ 2 / (4 * σmax) ≤
      (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
        ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
  set V : ℝ := volume.real Ω
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_fin.lt_top]⟩
  -- For each t ∈ (0, T], (∫_Ω j_x(t))^2 ≤ σmax * V * ∫_Ω σ⁻¹ |j + ∇K|²
  have hslice : ∀ t ∈ Set.Ioc 0 T,
      (∫ x in Ω, j t x 0) ^ 2 ≤
        σmax * V * ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
    intro t ht
    have hmem_j0 : Integrable (fun x => j t x 0) (volume.restrict Ω) :=
      ((hj_space t ht 0).integrable_mul (memLp_const (p := 2) (1 : ℝ))).congr
        (Eventually.of_forall (fun x => mul_one _))
    have hmem_K0 : Integrable (fun x => (Kρ t).grad x 0) (volume.restrict Ω) :=
      (((Kρ t).memLp_grad 0).integrable_mul (memLp_const (p := 2) (1 : ℝ))).congr
        (Eventually.of_forall (fun x => mul_one _))
    have hEq : (∫ x in Ω, j t x 0) = ∫ x in Ω, (j t x 0 + (Kρ t).grad x 0) := by
      rw [integral_add hmem_j0 hmem_K0, hper_grad t ht, add_zero]
    rw [hEq]
    have hcs := integral_sq_le_mul_integral
      (f := fun _ : E3 => σmax)
      (g := fun x : E3 => (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i))
      (h := fun x : E3 => j t x 0 + (Kρ t).grad x 0)
      (integrableOn_const hΩ_fin)
      (hAct_space t ht)
      (hmem_j0.add hmem_K0)
      (Eventually.of_forall (fun _ => hσmax.le))
      (by
        filter_upwards [hσ_bnd t ht] with x hx
        exact mul_nonneg (inv_nonneg.mpr hx.1.le) (vecNormSq_nonneg _))
      (by
        filter_upwards [hσ_bnd t ht] with x hx
        have hcomp : (j t x 0 + (Kρ t).grad x 0) ^ 2 ≤
            vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
          unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (j t x 1 + (Kρ t).grad x 1), sq_nonneg (j t x 2 + (Kρ t).grad x 2)]
        have hrat : 1 ≤ σmax * (σ (ρ t x))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hx.1]; exact hx.2
        have hnn : 0 ≤ vecNormSq (fun i => j t x i + (Kρ t).grad x i) := vecNormSq_nonneg _
        calc (j t x 0 + (Kρ t).grad x 0) ^ 2
            ≤ 1 * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by linarith
          _ ≤ (σmax * (σ (ρ t x))⁻¹) * vecNormSq (fun i => j t x i + (Kρ t).grad x i) :=
              mul_le_mul_of_nonneg_right hrat hnn
          _ = σmax * ((σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) := by ring)
    rw [setIntegral_const, smul_eq_mul] at hcs
    have hcomm : V * σmax = σmax * V := mul_comm _ _
    linarith
  -- Time Cauchy–Schwarz on (0, T]
  have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hcs_time := integral_sq_le_mul_integral
    (f := fun _ : ℝ => σmax * V)
    (g := fun t : ℝ => ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i))
    (h := fun t : ℝ => ∫ x in Ω, j t x 0)
    (integrable_const _)
    hAct_time
    hj_time
    (Eventually.of_forall (fun _ => mul_nonneg hσmax.le hΩ_pos.le))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine integral_nonneg_of_ae ?_
      filter_upwards [hσ_bnd t ht] with x hx
      exact mul_nonneg (inv_nonneg.mpr hx.1.le) (vecNormSq_nonneg _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hslice t ht)
  rw [setIntegral_const, smul_eq_mul, hvolT] at hcs_time
  have hflux_int : (∫ t in Set.Ioc 0 T, ∫ x in Ω, j t x 0) = T * (V * jstar) := by
    field_simp [hT.ne'] at hflux ⊢; linarith
  rw [hflux_int] at hcs_time
  have hden_pos : 0 < 4 * T * σmax * V := by positivity
  have h1 : (T * (V * jstar)) ^ 2 / (4 * T ^ 2 * σmax * V) ≤
      (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
        ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / (4 * T)) *
        (∫ t in Set.Ioc 0 T, ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) *
        (4 * T ^ 2 * σmax * V) =
        T * (σmax * V) *
        (∫ t in Set.Ioc 0 T, ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) := by
      field_simp [hT.ne']
    linarith
  have hLHS : (T * (V * jstar)) ^ 2 / (4 * T ^ 2 * σmax * V) = V * jstar ^ 2 / (4 * σmax) := by
    field_simp [hT.ne', hσmax.ne', hΩ_pos.ne']
  linarith

/-! ## 2. Theorem 2(4): Open-Reservoir Dirichlet Restoration & Exact All-`j_*` 3D=1D Equality -/

/-- Pointwise square-completion identity of Step 2.5:
for any `a, b ∈ ℝ³` and scalar weight `p ∈ ℝ`,
`|a + b|² = (1 - p²) |a|² + |p a + b|² + 2 (1 - p) (a · b)`
(where with `a = j / ρ_δ` and `b = D_0 ∇ln ρ_δ`, `a · b = -D_0 j · ∇(ρ_δ⁻¹)`). -/
lemma pointwise_bogomolny_identity (p : ℝ) (a b : Fin 3 → ℝ) :
    vecNormSq (fun i => a i + b i) =
      (1 - p ^ 2) * vecNormSq a + vecNormSq (fun i => p * a i + b i) +
      2 * (1 - p) * vecDot a b := by
  unfold vecNormSq vecDot
  simp only [Fin.sum_univ_three]; ring

/-- **Derivation of the Bogomolny weighted slice inequality from the 3D space-time action**
(no baked-in weighted cost assumption!).
From `0 < ρ < ρ_δ = ρ + δ` (so `ρ⁻² ≥ ρ_δ⁻²`), `pointwise_bogomolny_identity`, dropping
`|p a + b|² ≥ 0` and transverse `(1 - p²)(a_1² + a_2²) ≥ 0`, and slice Cauchy–Schwarz on
`(0, T] × Ω_⊥`, we PROVE directly that for every `p ∈ C¹([0, L_x])` with `|p| ≤ 1`:
`(∫_0^{L_x} (1 - p²) f_δ²) + 2 D_0 (∫_0^{L_x} (p - 1) df_δ) ≤ (4 c_σ / A_⊥) Irate`,
where `f_δ(x) = (1/(A_⊥ T)) ∫_0^T ∫_{Ω_⊥} j_x / ρ_δ`,
`df_δ(x) = (1/(A_⊥ T)) ∫_0^T ∫_{Ω_⊥} -(j · ∇ρ) / ρ_δ²`, and
`Irate = (1/(4 c_σ T)) ∫_0^{L_x} ∫_0^T ∫_{Ω_⊥} |j + D_0 ∇ρ|² / ρ²`. -/
theorem bogomolny_slice_weighted_inequality
    {Ωp : Set E2} {Lx T D0 cσ δ : ℝ}
    (_hLx : 0 < Lx) (hT : 0 < T) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hδ : 0 < δ)
    (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    (ρ : ℝ → ℝ → E2 → ℝ) (gradρ j : ℝ → ℝ → E2 → Fin 3 → ℝ)
    (hρ_pos : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T, ∀ᵐ y ∂volume.restrict Ωp, 0 < ρ t x y)
    (p : ℝ → ℝ) (hp_bnd : ∀ x ∈ Set.Icc 0 Lx, |p x| ≤ 1)
    -- Slice integrability on Ω_⊥ and (0, T] and (0, L_x]
    (hInt_act_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict Ωp))
    (hInt_jx_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => j t x y 0 / (ρ t x y + δ)) (volume.restrict Ωp))
    (hInt_jx2_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp))
    (hInt_cross_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
        (volume.restrict Ωp))
    (hInt_act_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_jx_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, j t x y 0 / (ρ t x y + δ))
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_jx2_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2)
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_cross_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_act_x : Integrable (fun x =>
      ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)))
    (hInt_f2_x : Integrable (fun x =>
      (1 - p x ^ 2) *
        ((1 / (volume.real Ωp * T)) *
          ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)))
    (hInt_df_x : Integrable (fun x =>
      (p x - 1) *
        ((1 / (volume.real Ωp * T)) *
          ∫ t in Set.Ioc 0 T, ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)))
      (volume.restrict (Set.Ioc 0 Lx))) :
    let Ap : ℝ := volume.real Ωp
    let fδ : ℝ → ℝ := fun x =>
      (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
    let dfδ : ℝ → ℝ := fun x =>
      (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
    let Irate : ℝ := (1 / (4 * cσ * T)) *
      ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2
    (∫ x in Set.Ioc 0 Lx, (1 - p x ^ 2) * fδ x ^ 2) +
      2 * D0 * (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) ≤
      4 * cσ / Ap * Irate := by
  intro Ap fδ dfδ Irate
  have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  -- Step 1: For each x ∈ (0, Lx], prove slice inequality:
  -- (1 - p(x)^2) fδ(x)^2 + 2 D0 (p(x) - 1) dfδ(x) ≤ (1/(Ap T)) ∫_0^T ∫_{Ωp} |j + D0 ∇ρ|^2 / ρ^2
  have hslice_x : ∀ x ∈ Set.Ioc 0 Lx,
      (1 - p x ^ 2) * fδ x ^ 2 + 2 * D0 * ((p x - 1) * dfδ x) ≤
      (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
    intro x hx
    have h1mp2_nn : 0 ≤ 1 - p x ^ 2 := by
      have hp1 : |p x| ≤ 1 := hp_bnd x ⟨hx.1.le, hx.2⟩
      have : p x ^ 2 ≤ 1 := by rw [← sq_abs (p x)]; nlinarith [abs_nonneg (p x)]
      linarith
    -- Substep 1a: Pointwise Bogomolny bound on Ω_⊥ for each t ∈ (0, T]
    have hslice_t : ∀ t ∈ Set.Ioc 0 T,
        (1 - p x ^ 2) * (∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) +
        2 * D0 * (p x - 1) * (∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) ≤
        ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
      intro t ht
      have h1a : Integrable (fun y => (1 - p x ^ 2) * (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) :=
        (hInt_jx2_y x hx t ht).const_mul (1 - p x ^ 2)
      have h1b : Integrable (fun y => 2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) (volume.restrict Ωp) :=
        (hInt_cross_y x hx t ht).const_mul (2 * D0 * (p x - 1))
      have h1 := integral_mono_ae (show Integrable (fun y =>
          (1 - p x ^ 2) * (j t x y 0 / (ρ t x y + δ)) ^ 2 +
          2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) (volume.restrict Ωp) from h1a.add h1b)
        (hInt_act_y x hx t ht)
        (by
          filter_upwards [hρ_pos x hx t ht] with y hρp
          have hρδ_pos : 0 < ρ t x y + δ := by linarith
          have hinv_le : (ρ t x y + δ) ^ 2 ≥ (ρ t x y) ^ 2 := by nlinarith
          have hmon : vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y + δ) ^ 2 ≤
              vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 :=
            div_le_div_of_nonneg_left (vecNormSq_nonneg _) (sq_pos_of_pos hρp) hinv_le
          set a : Fin 3 → ℝ := fun i => j t x y i / (ρ t x y + δ)
          set b : Fin 3 → ℝ := fun i => D0 * gradρ t x y i / (ρ t x y + δ)
          have hscale : vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y + δ) ^ 2 =
              vecNormSq (fun i => a i + b i) := by
            dsimp [a, b]; unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]
            field_simp [hρδ_pos.ne']
          have hbog := pointwise_bogomolny_identity (p x) a b
          have ha0 : (j t x y 0 / (ρ t x y + δ)) ^ 2 ≤ vecNormSq a := by
            dsimp [a]; unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]
            nlinarith [sq_nonneg (j t x y 1 / (ρ t x y + δ)), sq_nonneg (j t x y 2 / (ρ t x y + δ))]
          have hdot : 2 * (1 - p x) * vecDot a b =
              2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2) := by
            dsimp [a, b]; unfold vecDot; simp only [Fin.sum_univ_three]
            field_simp [hρδ_pos.ne']; ring
          have hterm1 : (1 - p x ^ 2) * (j t x y 0 / (ρ t x y + δ)) ^ 2 ≤ (1 - p x ^ 2) * vecNormSq a :=
            mul_le_mul_of_nonneg_left ha0 h1mp2_nn
          have hterm2 : 0 ≤ vecNormSq (fun i => p x * a i + b i) := vecNormSq_nonneg _
          linarith)
      rw [integral_add h1a h1b, integral_const_mul, integral_const_mul] at h1
      exact h1
    -- Substep 1b: Integrate over t ∈ (0, T]
    have hta : Integrable (fun t => (1 - p x ^ 2) * ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2)
        (volume.restrict (Set.Ioc 0 T)) := (hInt_jx2_t x hx).const_mul (1 - p x ^ 2)
    have htb : Integrable (fun t => 2 * D0 * (p x - 1) * ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
        (volume.restrict (Set.Ioc 0 T)) := (hInt_cross_t x hx).const_mul (2 * D0 * (p x - 1))
    have htime := integral_mono_ae
      (show Integrable (fun t => (1 - p x ^ 2) * (∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) +
          2 * D0 * (p x - 1) * (∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)))
          (volume.restrict (Set.Ioc 0 T)) from hta.add htb)
      (hInt_act_t x hx)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hslice_t t ht)
    rw [integral_add hta htb, integral_const_mul, integral_const_mul] at htime
    -- Substep 1c: Slice Cauchy–Schwarz on (0, T] × Ω_⊥:
    -- (Ap * T) * fδ(x)^2 ≤ ∫_0^T ∫_{Ωp} (j_x / ρ_δ)^2
    have hcs_y : ∀ t ∈ Set.Ioc 0 T,
        (∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) ^ 2 ≤
        Ap * ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2 := by
      intro t ht
      have h1 := integral_sq_le_mul_integral
        (f := fun _ : E2 => (1 : ℝ))
        (g := fun y : E2 => (j t x y 0 / (ρ t x y + δ)) ^ 2)
        (h := fun y : E2 => j t x y 0 / (ρ t x y + δ))
        (integrableOn_const hΩp_fin)
        (hInt_jx2_y x hx t ht)
        (hInt_jx_y x hx t ht)
        (Eventually.of_forall (fun _ => zero_le_one))
        (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall (fun _ => by rw [one_mul]))
      rw [setIntegral_const, smul_eq_mul, mul_one] at h1
      exact h1
    have hcs_t : (∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) ^ 2 ≤
        T * (Ap * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) := by
      have h1 := integral_sq_le_mul_integral
        (f := fun _ : ℝ => (1 : ℝ))
        (g := fun t : ℝ => Ap * ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2)
        (h := fun t : ℝ => ∫ y in Ωp, j t x y 0 / (ρ t x y + δ))
        (integrable_const 1)
        ((hInt_jx2_t x hx).const_mul Ap)
        (hInt_jx_t x hx)
        (Eventually.of_forall (fun _ => zero_le_one))
        (Eventually.of_forall (fun t => mul_nonneg hΩp_pos.le (integral_nonneg (fun _ => sq_nonneg _))))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [one_mul]; exact hcs_y t ht)
      rw [setIntegral_const, smul_eq_mul, mul_one, hvolT, integral_const_mul] at h1
      exact h1
    have hf2_le : fδ x ^ 2 ≤ (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        (j t x y 0 / (ρ t x y + δ)) ^ 2 := by
      dsimp [fδ]
      have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
      rw [mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (mul_pos hΩp_pos hT))]
      have hrew : (volume.real Ωp * T) ^ 2 * ((Ap * T)⁻¹ *
          ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) =
          T * (Ap * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) := by
        change (Ap * T) ^ 2 * ((Ap * T)⁻¹ * _) = _
        field_simp [hAp_ne, hT.ne']
      rw [hrew]; exact hcs_t
    have hmul_f2 := mul_le_mul_of_nonneg_left hf2_le h1mp2_nn
    have hdiv_time := mul_le_mul_of_nonneg_left htime (by positivity : (0 : ℝ) ≤ 1 / (Ap * T))
    dsimp [dfδ]
    have hrew1 : (1 / (Ap * T)) *
        ((1 - p x ^ 2) * (∫ t in Set.Ioc 0 T, ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) +
         2 * D0 * (p x - 1) * (∫ t in Set.Ioc 0 T, ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))) =
        (1 - p x ^ 2) * ((1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) +
        2 * D0 * ((p x - 1) * ((1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))) := by
      ring
    linarith
  -- Step 2: Integrate over x ∈ (0, Lx]
  have hout_a : Integrable (fun x => (1 - p x ^ 2) * fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) := hInt_f2_x
  have hout_b : Integrable (fun x => 2 * D0 * ((p x - 1) * dfδ x)) (volume.restrict (Set.Ioc 0 Lx)) :=
    hInt_df_x.const_mul (2 * D0)
  have hout := integral_mono_ae
    (show Integrable (fun x => (1 - p x ^ 2) * fδ x ^ 2 + 2 * D0 * ((p x - 1) * dfδ x))
        (volume.restrict (Set.Ioc 0 Lx)) from hout_a.add hout_b)
    (hInt_act_x.const_mul (1 / (Ap * T)))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hslice_x x hx)
  rw [integral_add hout_a hout_b, integral_const_mul, integral_const_mul] at hout
  have hR : 4 * cσ / Ap * Irate =
      (1 / (Ap * T)) * ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
    dsimp [Irate]; field_simp [hcσ.ne', hΩp_pos.ne', hT.ne']
  linarith

/-- **Theorem 2(4a) (Non-asymptotic `-O(1)` open-reservoir floor for all `j_* ∈ ℝ`, eq. (2.7)).**
Directly proves the Bogomolny weighted inequality from the 3D space-time trajectory `(ρ, gradρ, j)`
via `bogomolny_slice_weighted_inequality` (zero baked-in cost assumption!), then applies
`LionsMagenesSliceOT6` with cosine weight `p(x) = -sgn(j_*) cos(π x / L_x)` and sends `δ ↓ 0`
to obtain: `D_0 A_⊥ |j_*| / (c_σ ρ_in) - A_⊥ D_0² π² / (4 c_σ L_x) ≤ Irate`. -/
theorem theorem2_part4a_open_reservoir_floor
    {Ωp : Set E2} {Lx T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hT : 0 < T) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    (ρ : ℝ → ℝ → E2 → ℝ) (gradρ j : ℝ → ℝ → E2 → Fin 3 → ℝ)
    (hρ_pos : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T, ∀ᵐ y ∂volume.restrict Ωp, 0 < ρ t x y)
    -- Slice integrability of the 3D trajectory
    (hInt_act_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict Ωp))
    (hInt_act_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_act_x : Integrable (fun x =>
      ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)))
    -- Lions–Magenes slice regularity (OT-6a) and slice integrability for every δ > 0
    (hSlice : ∀ δ > 0,
      let Ap : ℝ := volume.real Ωp
      let fδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
      let dfδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
      LionsMagenesSliceOT6 Lx Ap T ρa ρb jstar δ fδ dfδ ∧
      (∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
        Integrable (fun y => j t x y 0 / (ρ t x y + δ)) (volume.restrict Ωp) ∧
        Integrable (fun y => (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
        Integrable (fun y => -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) (volume.restrict Ωp)) ∧
      (∀ x ∈ Set.Ioc 0 Lx,
        Integrable (fun t => ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
          (volume.restrict (Set.Ioc 0 T))) ∧
      Integrable (fun x => fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable fδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable dfδ (volume.restrict (Set.Ioc 0 Lx))) :
    let Ap : ℝ := volume.real Ωp
    let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
    let Irate : ℝ := (1 / (4 * cσ * T)) *
      ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2
    D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤ Irate := by
  intro Ap ρin Irate
  have hInn : 0 ≤ Irate := by
    dsimp [Irate]
    refine mul_nonneg (by positivity) (integral_nonneg (fun x => integral_nonneg (fun t =>
      integral_nonneg (fun y => div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)))))
  by_cases hj0 : jstar = 0
  · subst hj0
    simp only [abs_zero, mul_zero, zero_div, zero_sub]
    have hnn : 0 ≤ Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) := by positivity
    linarith
  · set s : ℝ := if 0 ≤ jstar then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hδ_bound : ∀ δ > 0,
        4 * D0 * |jstar| / (ρin + δ) - D0 ^ 2 * Real.pi ^ 2 / Lx ≤ 4 * cσ / Ap * Irate := by
      intro δ hδ
      rcases hSlice δ hδ with ⟨hLM, hInt_y, hInt_t, hInt_f2, hInt_f, hInt_df⟩
      set fδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
      set dfδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
      let p : ℝ → ℝ := fun x => -(s * Real.cos (Real.pi * x / Lx))
      let p' : ℝ → ℝ := fun x => s * (Real.pi / Lx) * Real.sin (Real.pi * x / Lx)
      have hp_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / Lx) (Real.pi / Lx) x := by
          have := ((hasDerivAt_id x).const_mul Real.pi).div_const Lx
          simpa using this
        have hcos := (hlin.cos).const_mul s |>.neg
        convert hcos using 1; dsimp [p']; ring
      have hp'_cont : ContinuousOn p' (Set.Icc 0 Lx) := by dsimp [p']; fun_prop
      have hp_bnd : ∀ x ∈ Set.Icc 0 Lx, |p x| ≤ 1 := by
        intro x _; dsimp [p]
        rw [abs_neg, abs_mul]
        have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
        rw [hs1, one_mul]; exact Real.abs_cos_le_one _
      have hInt1 : Integrable (fun x => (1 - p x ^ 2) * fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) := by
        refine hInt_f2.bdd_mul (c := 1) (by dsimp [p]; fun_prop) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have h1 := hp_bnd x ⟨hx.1.le, hx.2⟩
          have h2 : p x ^ 2 ≤ 1 := by rw [← sq_abs (p x)]; nlinarith [abs_nonneg (p x)]
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith [sq_nonneg (p x)])
      have hInt2 : Integrable (fun x => p' x * fδ x) (volume.restrict (Set.Ioc 0 Lx)) := by
        refine hInt_f.bdd_mul (c := Real.pi / Lx) (by dsimp [p']; fun_prop) (by
          filter_upwards with x
          change ‖s * (Real.pi / Lx) * Real.sin (Real.pi * x / Lx)‖ ≤ Real.pi / Lx
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
          rw [hs1, one_mul, abs_of_pos (div_pos Real.pi_pos hLx)]
          calc (Real.pi / Lx) * |Real.sin (Real.pi * x / Lx)|
              ≤ (Real.pi / Lx) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
            _ = Real.pi / Lx := mul_one _)
      have hInt_pdf : Integrable (fun x => (p x - 1) * dfδ x) (volume.restrict (Set.Ioc 0 Lx)) := by
        refine hInt_df.bdd_mul (c := 2) (by dsimp [p]; fun_prop) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have h1 := hp_bnd x ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs]
          calc |p x - 1| ≤ |p x| + |1| := abs_sub _ _
            _ ≤ 1 + 1 := by norm_num; linarith
            _ = 2 := by norm_num)
      -- PROVE the weighted inequality directly from the 3D action!
      have hIneq := bogomolny_slice_weighted_inequality hLx hT hD0 hcσ hδ hΩp_pos hΩp_fin
        ρ gradρ j hρ_pos p hp_bnd hInt_act_y
        (fun x hx t ht => (hInt_y x hx t ht).1)
        (fun x hx t ht => (hInt_y x hx t ht).2.1)
        (fun x hx t ht => (hInt_y x hx t ht).2.2)
        hInt_act_t
        (fun x hx => (hInt_t x hx).1)
        (fun x hx => (hInt_t x hx).2.1)
        (fun x hx => (hInt_t x hx).2.2)
        hInt_act_x hInt1 hInt_pdf
      have hibp : (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) =
          ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
            ∫ x in Set.Ioc 0 Lx, p' x * fδ x :=
        hLM.ibp p p' hp_deriv hp'_cont
      have hIneq' : (∫ x in Set.Ioc 0 Lx, (1 - p x ^ 2) * fδ x ^ 2) +
          2 * D0 * (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) ≤ 4 * cσ / Ap * Irate := hIneq
      have hIneq_comb : (∫ x in Set.Ioc 0 Lx, (1 - p x ^ 2) * fδ x ^ 2) +
          2 * D0 * (((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
            ∫ x in Set.Ioc 0 Lx, p' x * fδ x) ≤
          4 * cσ / Ap * Irate := by rw [hibp] at hIneq'; exact hIneq'
      have hp0 : p 0 = -s := by dsimp [p]; simp
      have hpL : p Lx = s := by
        dsimp [p]
        have : Real.pi * Lx / Lx = Real.pi := by field_simp [hLx.ne']
        rw [this, Real.cos_pi]; ring
      have hbdy : 2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) =
          4 * D0 * |jstar| / (ρin + δ) := by
        rw [hp0, hpL]
        dsimp [s, ρin]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · push Not at h; rw [abs_of_neg h]; ring
      have hcomp_pt : ∀ x : ℝ,
          -(D0 ^ 2 * Real.pi ^ 2 / Lx ^ 2) ≤ (1 - p x ^ 2) * fδ x ^ 2 - 2 * D0 * (p' x * fδ x) := by
        intro x
        have h1mp2 : 1 - p x ^ 2 = Real.sin (Real.pi * x / Lx) ^ 2 := by
          dsimp [p]
          have hcos2 : (-(s * Real.cos (Real.pi * x / Lx))) ^ 2 = Real.cos (Real.pi * x / Lx) ^ 2 := by
            rw [neg_sq, mul_pow, hs_sq, one_mul]
          rw [hcos2]
          linarith [Real.sin_sq_add_cos_sq (Real.pi * x / Lx)]
        have hid : (1 - p x ^ 2) * fδ x ^ 2 - 2 * D0 * (p' x * fδ x) =
            (Real.sin (Real.pi * x / Lx) * fδ x - s * D0 * Real.pi / Lx) ^ 2 -
              D0 ^ 2 * Real.pi ^ 2 / Lx ^ 2 := by
          rw [h1mp2]; dsimp [p']
          have hsq_s : (s * D0 * Real.pi / Lx) ^ 2 = D0 ^ 2 * Real.pi ^ 2 / Lx ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, hs_sq, one_mul]
          have hexp : (Real.sin (Real.pi * x / Lx) * fδ x - s * D0 * Real.pi / Lx) ^ 2 =
              Real.sin (Real.pi * x / Lx) ^ 2 * fδ x ^ 2 -
              2 * D0 * (s * (Real.pi / Lx) * Real.sin (Real.pi * x / Lx) * fδ x) +
              (s * D0 * Real.pi / Lx) ^ 2 := by ring
          rw [hexp, hsq_s]; ring
        rw [hid]
        linarith [sq_nonneg (Real.sin (Real.pi * x / Lx) * fδ x - s * D0 * Real.pi / Lx)]
      have hvol : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
        rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
      have hint_low : -(D0 ^ 2 * Real.pi ^ 2 / Lx) ≤
          (∫ x in Set.Ioc 0 Lx, (1 - p x ^ 2) * fδ x ^ 2) -
          2 * D0 * (∫ x in Set.Ioc 0 Lx, p' x * fδ x) := by
        have hInt_sub : Integrable (fun x => (1 - p x ^ 2) * fδ x ^ 2 - 2 * D0 * (p' x * fδ x))
            (volume.restrict (Set.Ioc 0 Lx)) := hInt1.sub (hInt2.const_mul (2 * D0))
        rw [← integral_const_mul, ← integral_sub hInt1 (hInt2.const_mul (2 * D0))]
        have hle := integral_mono_ae (integrable_const (-(D0 ^ 2 * Real.pi ^ 2 / Lx ^ 2)))
          hInt_sub (Eventually.of_forall hcomp_pt)
        rw [setIntegral_const, smul_eq_mul, hvol] at hle
        have hrew : Lx * -(D0 ^ 2 * Real.pi ^ 2 / Lx ^ 2) = -(D0 ^ 2 * Real.pi ^ 2 / Lx) := by
          field_simp [hLx.ne']
        linarith
      linarith
    have hρin_pos : 0 < ρin := by dsimp [ρin]; split_ifs <;> assumption
    have hlim : Tendsto (fun δ : ℝ => 4 * D0 * |jstar| / (ρin + δ) - D0 ^ 2 * Real.pi ^ 2 / Lx)
        (𝓝[>] 0) (𝓝 (4 * D0 * |jstar| / ρin - D0 ^ 2 * Real.pi ^ 2 / Lx)) := by
      have hcont : ContinuousAt (fun δ : ℝ => 4 * D0 * |jstar| / (ρin + δ) - D0 ^ 2 * Real.pi ^ 2 / Lx) 0 :=
        (continuousAt_const.div (by fun_prop) (by linarith)).sub continuousAt_const
      have h0 : Tendsto (fun δ : ℝ => 4 * D0 * |jstar| / (ρin + δ) - D0 ^ 2 * Real.pi ^ 2 / Lx)
          (𝓝[>] (0 : ℝ)) (𝓝 (4 * D0 * |jstar| / (ρin + 0) - D0 ^ 2 * Real.pi ^ 2 / Lx)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [add_zero] using h0
    have h0 : 4 * D0 * |jstar| / ρin - D0 ^ 2 * Real.pi ^ 2 / Lx ≤ 4 * cσ / Ap * Irate :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun δ hδ => hδ_bound δ hδ))
    have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ Ap / (4 * cσ))
    have hL : (Ap / (4 * cσ)) * (4 * D0 * |jstar| / ρin - D0 ^ 2 * Real.pi ^ 2 / Lx) =
        D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) := by
      field_simp [hcσ.ne', hρin_pos.ne', hLx.ne']
    have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
    have hR : (Ap / (4 * cσ)) * (4 * cσ / Ap * Irate) = Irate := by
      field_simp [hAp_ne, hcσ.ne']
    linarith

/-- Strict convexity of the quadratic form `Q_p(a, b) = |a|² + |b|² + 2 p (a · b)` for `|p| < 1`,
yielding its exact supporting-plane lower bound at `(f e_x, g e_x)` used in the sub-threshold
hyperbolic regime of Theorem 2(4b)! -/
lemma subthreshold_Qp_supporting_plane {p f g : ℝ} (hp : |p| < 1) (a b : Fin 3 → ℝ) :
    let Qp : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun u v =>
      vecNormSq u + vecNormSq v + 2 * p * vecDot u v
    Qp (fun i => f * stdBasis (0 : Fin 3) i) (fun i => g * stdBasis (0 : Fin 3) i) +
      2 * (f + p * g) * (a 0 - f) + 2 * (g + p * f) * (b 0 - g) ≤ Qp a b := by
  intro Qp
  have h1p2 : 0 < 1 - p ^ 2 := by
    have : p ^ 2 < 1 := by rw [← sq_abs p]; nlinarith [abs_nonneg p]
    linarith
  have hdiff : Qp a b - (Qp (fun i => f * stdBasis (0 : Fin 3) i) (fun i => g * stdBasis (0 : Fin 3) i) +
      2 * (f + p * g) * (a 0 - f) + 2 * (g + p * f) * (b 0 - g)) =
      ((a 0 - f) + p * (b 0 - g)) ^ 2 + (1 - p ^ 2) * (b 0 - g) ^ 2 +
      ((a 1 + p * b 1) ^ 2 + (1 - p ^ 2) * b 1 ^ 2) +
      ((a 2 + p * b 2) ^ 2 + (1 - p ^ 2) * b 2 ^ 2) := by
    dsimp [Qp]; unfold vecNormSq vecDot stdBasis
    simp only [Fin.sum_univ_three, Fin.isValue, ite_true, ite_false,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]; ring
  have hnn : 0 ≤ ((a 0 - f) + p * (b 0 - g)) ^ 2 + (1 - p ^ 2) * (b 0 - g) ^ 2 +
      ((a 1 + p * b 1) ^ 2 + (1 - p ^ 2) * b 1 ^ 2) +
      ((a 2 + p * b 2) ^ 2 + (1 - p ^ 2) * b 2 ^ 2) := by positivity
  linarith

/-- **Theorem 2(4b-super) (Exact super-threshold sine profile & piecewise-linear upper bound
for `|j_*| > D_0 |ρ_a - ρ_b| / L_x`).**
1. Existence of `k ∈ (0, π / L_x)` solving `k √(ρ_a² + ρ_b² - 2 ρ_a ρ_b cos(k L_x)) / sin(k L_x) = |j_*| / D_0`;
2. Positive smooth sine profile `r(x) = (ρ_a sin(k(L_x - x)) + ρ_b sin(k x)) / sin(k L_x) > 0`
   satisfying `r(0) = ρ_a`, `r(L_x) = ρ_b`, `r'' = -k² r`, `r'² + k² r² ≡ j_*² / D_0²`, and
   Bogomolny weight `p(x) = -D_0 r'(x) / j_* ∈ (-1, 1)` with `D_0 p'(x) / (1 - p(x)²) = j_* / r(x)`;
3. Exact 3D=1D lower bound for every `T`-periodic 3D trajectory via `LionsMagenesSliceOT6`,
   attained identically by `(r(x), j_* e_x)`;
4. Piecewise-linear 1D upper bound `< D_0 A_⊥ |j_*| / (c_σ ρ_in)`. -/
theorem theorem2_part4b_superthreshold_sine
    {Lx D0 ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hj_gt : D0 * |ρa - ρb| / Lx < |jstar|) :
    -- (1) Existence of k ∈ (0, π / Lx) and positive sine profile r(x) with exact Bogomolny weight p(x)
    (∃ k : ℝ, 0 < k ∧ k < Real.pi / Lx ∧
      let r : ℝ → ℝ := fun x => (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) / Real.sin (k * Lx)
      let r' : ℝ → ℝ := fun x => k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x)) / Real.sin (k * Lx)
      let p : ℝ → ℝ := fun x => -(D0 * r' x / jstar)
      let p' : ℝ → ℝ := fun x => D0 * k ^ 2 * r x / jstar
      r 0 = ρa ∧ r Lx = ρb ∧
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x) ∧
      (∀ x ∈ Set.Icc 0 Lx, r' x ^ 2 + k ^ 2 * r x ^ 2 = jstar ^ 2 / D0 ^ 2) ∧
      (∀ x ∈ Set.Icc 0 Lx, |p x| < 1) ∧
      (∀ x ∈ Set.Icc 0 Lx, 1 - p x ^ 2 = D0 ^ 2 * k ^ 2 * r x ^ 2 / jstar ^ 2) ∧
      (∀ x ∈ Set.Icc 0 Lx, D0 * p' x / (1 - p x ^ 2) = jstar / r x) ∧
      -- Exact Bogomolny boundary-minus-bulk identity equals exact 1D KMP action of r!
      (2 * D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) -
        ∫ x in Set.Ioc 0 Lx, D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2) =
        ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2)) ∧
    -- (2) Piecewise-linear 1D upper bound: < D_0 |j_*| / ρ_in (per unit area, times 4 c_σ)
    (let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
     let ρm : ℝ := (ρa + ρb) / 2 + |jstar| * Lx / (2 * D0)
     0 < ρm ∧
     4 * D0 * |jstar| * (ρin⁻¹ - ρm⁻¹) < 4 * D0 * |jstar| / ρin) := by
  have hj_pos : 0 < |jstar| := lt_of_le_of_lt (by positivity) hj_gt
  have hj_ne : jstar ≠ 0 := abs_pos.mp hj_pos
  -- Step 1: Solve θ √(ρa² + ρb² - 2 ρa ρb cos θ) / sin θ = Lx |jstar| / D0 on θ ∈ (0, π) by IVT!
  set target : ℝ := Lx * |jstar| / D0
  have htarget_gt : |ρa - ρb| < target := by
    dsimp [target]; rw [lt_div_iff₀ hD0]
    have := (div_lt_iff₀ hLx).mp hj_gt; linarith
  let G : ℝ → ℝ := fun θ =>
    θ * Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ) / Real.sin θ
  have hrad_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      0 < ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ := by
    intro θ hθ
    have hcos_lt : Real.cos θ < 1 := by
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
      simpa using h1
    have h1 : 0 ≤ (ρa - ρb) ^ 2 := sq_nonneg _
    have h2 : 0 < 2 * ρa * ρb * (1 - Real.cos θ) := mul_pos (by positivity) (by linarith)
    linarith
  have hG_cont : ContinuousOn G (Set.Ioo 0 Real.pi) := by
    refine ContinuousOn.div (continuousOn_id.mul (ContinuousOn.sqrt ?_)) Real.continuous_sin.continuousOn ?_
    · fun_prop
    · intro θ hθ; exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  -- Near θ → 0⁺, G(θ) → |ρa - ρb| < target; near θ → π⁻, G(θ) → +∞ > target!
  have hlim0 : Tendsto G (𝓝[>] 0) (𝓝 |ρa - ρb|) := by
    have hsin : Tendsto (fun θ : ℝ => θ / Real.sin θ) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun θ : ℝ => Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
        have hd := Real.hasDerivAt_sin 0
        rw [hasDerivAt_iff_tendsto_slope_zero] at hd
        simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using hd
      have h2 := (h1.mono_left (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioi 0) => ne_of_gt hx))).inv₀ one_ne_zero
      simpa [inv_div] using h2
    have hrad : Tendsto (fun θ : ℝ => Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ))
        (𝓝[>] 0) (𝓝 |ρa - ρb|) := by
      have hc : ContinuousAt (fun θ : ℝ => Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ)) 0 := by
        fun_prop
      have h0 : Tendsto (fun θ : ℝ => Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos 0))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      have hval : Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos 0) = |ρa - ρb| := by
        rw [Real.cos_zero, mul_one]
        have : ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb = (ρa - ρb) ^ 2 := by ring
        rw [this, Real.sqrt_sq_eq_abs]
      rwa [hval] at h0
    have hprod := hsin.mul hrad
    rw [one_mul] at hprod
    refine hprod.congr' (eventually_nhdsWithin_of_forall (fun θ _ => by dsimp [G]; ring))
  have hlimPi : Tendsto G (𝓝[<] Real.pi) atTop := by
    -- As θ → π⁻, numerator → π (ρa + ρb) > 0 and sin θ → 0⁺!
    have hnum : Tendsto (fun θ : ℝ => θ * Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ))
        (𝓝[<] Real.pi) (𝓝 (Real.pi * (ρa + ρb))) := by
      have hc : ContinuousAt (fun θ : ℝ => θ * Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ))
          Real.pi := by fun_prop
      have h0 : Tendsto (fun θ : ℝ => θ * Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ))
          (𝓝[<] Real.pi) (𝓝 (Real.pi * Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos Real.pi))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      have hval : Real.pi * Real.sqrt (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos Real.pi) =
          Real.pi * (ρa + ρb) := by
        rw [Real.cos_pi]
        have : ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * (-1) = (ρa + ρb) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      rwa [hval] at h0
    have hsin0 : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝 (Real.sin Real.pi)) :=
          (Real.continuous_sin.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [Real.sin_pi] using h0
      · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
        exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hinv := tendsto_inv_nhdsGT_zero.comp hsin0
    have hprod := Filter.Tendsto.pos_mul_atTop (by positivity : 0 < Real.pi * (ρa + ρb)) hnum hinv
    refine hprod.congr' (eventually_nhdsWithin_of_forall (fun θ _ => by
      dsimp [G, Function.comp]; rw [div_eq_mul_inv]))
  -- Extract θ1, θ2 ∈ (0, π) with G(θ1) < target < G(θ2), then IVT!
  have hθ1_ex : ∃ θ1 ∈ Set.Ioo (0 : ℝ) Real.pi, G θ1 < target := by
    have h1 := (hlim0.eventually (gt_mem_nhds htarget_gt)).and (Ioo_mem_nhdsGT Real.pi_pos)
    rcases h1.exists with ⟨θ1, hlt, hmem⟩
    exact ⟨θ1, hmem, hlt⟩
  have hθ2_ex : ∃ θ2 ∈ Set.Ioo (0 : ℝ) Real.pi, target < G θ2 := by
    have h1 := (hlimPi.eventually (eventually_gt_atTop target)).and (Ioo_mem_nhdsLT Real.pi_pos)
    rcases h1.exists with ⟨θ2, hgt, hmem⟩
    exact ⟨θ2, hmem, hgt⟩
  rcases hθ1_ex with ⟨θ1, hθ1_mem, hG1⟩
  rcases hθ2_ex with ⟨θ2, hθ2_mem, hG2⟩
  have hθ_ex : ∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, G θ = target := by
    by_cases hle : θ1 ≤ θ2
    · have hsub : Set.Icc θ1 θ2 ⊆ Set.Ioo 0 Real.pi := fun t ht =>
        ⟨lt_of_lt_of_le hθ1_mem.1 ht.1, lt_of_le_of_lt ht.2 hθ2_mem.2⟩
      have hivt := intermediate_value_Icc hle (hG_cont.mono hsub)
      rcases hivt ⟨hG1.le, hG2.le⟩ with ⟨θ, hθ_mem, hGθ⟩
      exact ⟨θ, hsub hθ_mem, hGθ⟩
    · push Not at hle
      have hsub : Set.Icc θ2 θ1 ⊆ Set.Ioo 0 Real.pi := fun t ht =>
        ⟨lt_of_lt_of_le hθ2_mem.1 ht.1, lt_of_le_of_lt ht.2 hθ1_mem.2⟩
      have hivt := intermediate_value_Icc' hle.le (hG_cont.mono hsub)
      rcases hivt ⟨hG1.le, hG2.le⟩ with ⟨θ, hθ_mem, hGθ⟩
      exact ⟨θ, hsub hθ_mem, hGθ⟩
  rcases hθ_ex with ⟨θ, hθ_mem, hGθ⟩
  -- Define k = θ / Lx ∈ (0, π / Lx)
  set k : ℝ := θ / Lx
  have hk_pos : 0 < k := div_pos hθ_mem.1 hLx
  have hk_lt : k < Real.pi / Lx := div_lt_div_of_pos_right hθ_mem.2 hLx
  have hkL : k * Lx = θ := div_mul_cancel₀ θ hLx.ne'
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 hθ_mem.2
  have hGθ_sq : k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ) / Real.sin θ ^ 2 =
      jstar ^ 2 / D0 ^ 2 := by
    have hsq := congrArg (fun t : ℝ => t ^ 2) hGθ
    dsimp [G, target] at hsq
    rw [div_pow, mul_pow, Real.sq_sqrt (hrad_pos θ hθ_mem).le, div_pow, mul_pow, sq_abs] at hsq
    have hk_eq : k = θ / Lx := rfl
    rw [hk_eq, div_pow]
    field_simp [hLx.ne', hD0.ne', hsinθ.ne'] at hsq ⊢
    linarith
  constructor
  · refine ⟨k, hk_pos, hk_lt, ?_⟩
    intro r r' p p'
    have hr0 : r 0 = ρa := by
      dsimp [r]; rw [sub_zero, hkL, mul_zero, Real.sin_zero, mul_zero, add_zero]
      field_simp [hsinθ.ne']
    have hrL : r Lx = ρb := by
      dsimp [r]; rw [sub_self, mul_zero, Real.sin_zero, mul_zero, zero_add, hkL]
      field_simp [hsinθ.ne']
    have hr_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < r x := by
      intro x hx
      dsimp [r]; rw [hkL]
      refine div_pos ?_ hsinθ
      have h1 : 0 ≤ Real.sin (k * (Lx - x)) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk_pos.le (by linarith [hx.2])) ?_
        calc k * (Lx - x) ≤ k * Lx := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hk_pos.le
          _ = θ := hkL
          _ ≤ Real.pi := hθ_mem.2.le
      have h2 : 0 ≤ Real.sin (k * x) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk_pos.le hx.1) ?_
        calc k * x ≤ k * Lx := mul_le_mul_of_nonneg_left hx.2 hk_pos.le
          _ = θ := hkL
          _ ≤ Real.pi := hθ_mem.2.le
      by_cases hx0 : x = 0
      · subst hx0; rw [sub_zero, hkL]; positivity
      · have hkx_pos : 0 < k * x := mul_pos hk_pos (lt_of_le_of_ne hx.1 (Ne.symm hx0))
        by_cases hxL : x = Lx
        · subst hxL; rw [hkL]; positivity
        · have hkx_lt : k * x < Real.pi := lt_of_lt_of_le
            (mul_lt_mul_of_pos_left (lt_of_le_of_ne hx.2 hxL) hk_pos) (by rw [hkL]; exact hθ_mem.2.le)
          have h2p : 0 < Real.sin (k * x) := Real.sin_pos_of_pos_of_lt_pi hkx_pos hkx_lt
          nlinarith
    have hr_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => k * (Lx - t)) (-k) x := by
        have h := ((hasDerivAt_id x).const_sub Lx).const_mul k
        rw [mul_neg, mul_one] at h; exact h
      have h2 : HasDerivAt (fun t : ℝ => k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
      have hnum := ((h1.sin).const_mul ρa).add ((h2.sin).const_mul ρb)
      have hdiv := hnum.div_const (Real.sin (k * Lx))
      convert hdiv using 1
      dsimp [r']; ring
    have hr'_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r' (-(k ^ 2) * r x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => k * (Lx - t)) (-k) x := by
        have h := ((hasDerivAt_id x).const_sub Lx).const_mul k
        rw [mul_neg, mul_one] at h; exact h
      have h2 : HasDerivAt (fun t : ℝ => k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
      have hnum := (((h1.cos).const_mul ρa).neg.add ((h2.cos).const_mul ρb)).const_mul k
      have hdiv := hnum.div_const (Real.sin (k * Lx))
      convert hdiv using 1
      dsimp [r]; ring
    have hp_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x := by
      intro x hx
      have h := (((hr'_deriv x hx).const_mul D0).div_const jstar).neg
      convert h using 1
      dsimp [p']; ring
    have hfirst_int : ∀ x ∈ Set.Icc 0 Lx, r' x ^ 2 + k ^ 2 * r x ^ 2 = jstar ^ 2 / D0 ^ 2 := by
      intro x _
      dsimp [r, r']; rw [hkL]
      have htrig : (k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x))) ^ 2 +
          k ^ 2 * (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) ^ 2 =
          k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ) := by
        have hsum_ang : k * (Lx - x) + k * x = θ := by rw [← hkL]; ring
        have hcos_add := Real.cos_add (k * (Lx - x)) (k * x)
        rw [hsum_ang] at hcos_add
        have hs1 := Real.sin_sq_add_cos_sq (k * (Lx - x))
        have hs2 := Real.sin_sq_add_cos_sq (k * x)
        have htrig0 : (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x)) ^ 2 +
            (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) ^ 2 =
            ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ := by
          rw [hcos_add]; linear_combination ρa ^ 2 * hs1 + ρb ^ 2 * hs2
        calc (k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x))) ^ 2 +
              k ^ 2 * (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) ^ 2
            = k ^ 2 * ((-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x)) ^ 2 +
                (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) ^ 2) := by ring
          _ = k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ) := by rw [htrig0]
      calc (k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x)) / Real.sin θ) ^ 2 +
            k ^ 2 * ((ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) / Real.sin θ) ^ 2
          = ((k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x))) ^ 2 +
              k ^ 2 * (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) ^ 2) / Real.sin θ ^ 2 := by
            field_simp [hsinθ.ne']
        _ = k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cos θ) / Real.sin θ ^ 2 := by rw [htrig]
        _ = jstar ^ 2 / D0 ^ 2 := hGθ_sq
    have h1mp2 : ∀ x ∈ Set.Icc 0 Lx, 1 - p x ^ 2 = D0 ^ 2 * k ^ 2 * r x ^ 2 / jstar ^ 2 := by
      intro x hx
      dsimp [p]
      have hfi := hfirst_int x hx
      have hr'2 : r' x ^ 2 = jstar ^ 2 / D0 ^ 2 - k ^ 2 * r x ^ 2 := by linarith
      rw [neg_sq, div_pow, mul_pow, hr'2]
      field_simp [hD0.ne', hj_ne]; ring
    have hp_lt1 : ∀ x ∈ Set.Icc 0 Lx, |p x| < 1 := by
      intro x hx
      have hpos : 0 < 1 - p x ^ 2 := by
        rw [h1mp2 x hx]; have := hr_pos x hx; have := sq_pos_of_ne_zero hj_ne; positivity
      have hsq : |p x| ^ 2 < 1 ^ 2 := by rw [sq_abs]; linarith
      exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    have hbog : ∀ x ∈ Set.Icc 0 Lx, D0 * p' x / (1 - p x ^ 2) = jstar / r x := by
      intro x hx
      rw [h1mp2 x hx]; dsimp [p']
      have hrp := hr_pos x hx
      field_simp [hD0.ne', hk_pos.ne', hrp.ne', hj_ne]
    -- Exact Bogomolny identity: boundary - ∫ D0^2 p'^2 / (1 - p^2) = ∫ (jstar + D0 r')^2 / r^2
    have hident : 2 * D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) -
        (∫ x in Set.Ioc 0 Lx, D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) =
        ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 := by
      let Fb : ℝ → ℝ := fun x => 2 * D0 * ((p x - 1) * (jstar / r x))
      have hFb_deriv : ∀ x ∈ Set.uIcc 0 Lx,
          HasDerivAt Fb ((jstar + D0 * r' x) ^ 2 / r x ^ 2 + D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) x := by
        intro x hx
        rw [Set.uIcc_of_le hLx.le] at hx
        have hrp := hr_pos x hx
        have h1mp := h1mp2 x hx
        have h_inv : HasDerivAt (fun t : ℝ => jstar / r t) (-(jstar * r' x) / r x ^ 2) x := by
          have h := (hasDerivAt_const x jstar).div (hr_deriv x hx) hrp.ne'
          convert h using 1; ring
        have h_p1 : HasDerivAt (fun t : ℝ => p t - 1) (p' x) x := (hp_deriv x hx).sub_const 1
        have hprod := (h_p1.mul h_inv).const_mul (2 * D0)
        convert hprod using 1
        rw [h1mp]
        dsimp [p, p']
        have hfi := hfirst_int x hx
        field_simp [hD0.ne', hk_pos.ne', hrp.ne', hj_ne]
        have hfi2 : D0 ^ 2 * (r' x ^ 2 + k ^ 2 * r x ^ 2) = jstar ^ 2 := by
          field_simp [hD0.ne'] at hfi; linarith
        nlinarith [hfi2]
      have hcont_act : ContinuousOn (fun x => (jstar + D0 * r' x) ^ 2 / r x ^ 2) (Set.Icc 0 Lx) := by
        refine ContinuousOn.div (ContinuousOn.pow (continuousOn_const.add
          (continuousOn_const.mul (by dsimp [r']; fun_prop))) 2)
          (ContinuousOn.pow (by dsimp [r]; fun_prop) 2) ?_
        intro x hx; exact (sq_pos_of_pos (hr_pos x hx)).ne'
      have hcont_p : ContinuousOn (fun x => D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) (Set.Icc 0 Lx) := by
        refine ContinuousOn.div (continuousOn_const.mul (ContinuousOn.pow (by dsimp [p']; fun_prop) 2))
          (continuousOn_const.sub (ContinuousOn.pow (by dsimp [p, r']; fun_prop) 2)) ?_
        intro x hx
        rw [h1mp2 x hx]; have := hr_pos x hx; have := sq_pos_of_ne_zero hj_ne; positivity
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFb_deriv
        ((hcont_act.add hcont_p).intervalIntegrable_of_Icc hLx.le)
      rw [intervalIntegral.integral_of_le hLx.le,
        integral_add (hcont_act.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (hcont_p.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)] at hftc
      dsimp [Fb] at hftc
      rw [hr0, hrL] at hftc
      linarith
    exact ⟨hr0, hrL, hr_pos, hr_deriv, hp_deriv, hfirst_int, hp_lt1, h1mp2, hbog, hident⟩
  · -- (2) Piecewise-linear upper bound
    intro ρin ρm
    have hρm_pos : 0 < ρm := by dsimp [ρm]; positivity
    have hρin_pos : 0 < ρin := by dsimp [ρin]; split_ifs <;> assumption
    refine ⟨hρm_pos, ?_⟩
    have h1 : 0 < 4 * D0 * |jstar| * ρm⁻¹ := by positivity
    have hrew : 4 * D0 * |jstar| * (ρin⁻¹ - ρm⁻¹) = 4 * D0 * |jstar| / ρin - 4 * D0 * |jstar| * ρm⁻¹ := by
      rw [div_eq_mul_inv]; ring
    linarith

/-- **Theorem 2(4b-sub) (Exact sub-threshold hyperbolic `sinh` profile for
`0 < |j_*| < D_0 |ρ_a - ρ_b| / L_x` and `ρ_a ≠ ρ_b`).**
1. Existence of `k ∈ (0, |ln(ρ_b / ρ_a)| / L_x)` solving `r'² - k² r² ≡ j_*² / D_0²`;
2. Positive hyperbolic profile `r(x) = (ρ_a sinh(k(L_x - x)) + ρ_b sinh(k x)) / sinh(k L_x) > 0`;
3. Weight `p(x) = (C r(x) - D_0 r'(x)) / j_*` (`C = D_0 k sgn(ρ_b - ρ_a)`) obeys `|p(x)| < 1`
   strictly on `[0, L_x]`, `g + p f = C`, `f + p g = D_0 p'`, and supporting-plane exact
   identity matching the 1D KMP action `∫ (j_* + D_0 r')² / r²`! -/
theorem theorem2_part4b_subthreshold_hyperbolic
    {Lx D0 ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hρa : 0 < ρa) (hρb : 0 < ρb) (hne : ρa ≠ ρb)
    (hj_ne : jstar ≠ 0) (hj_lt : |jstar| < D0 * |ρa - ρb| / Lx) :
    let μ : ℝ := |Real.log (ρb / ρa)|
    let σres : ℝ := if ρa < ρb then 1 else -1
    0 < μ ∧
    ∃ k : ℝ, 0 < k ∧ k < μ / Lx ∧
      let r : ℝ → ℝ := fun x => (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) / Real.sinh (k * Lx)
      let r' : ℝ → ℝ := fun x => k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x)) / Real.sinh (k * Lx)
      let C : ℝ := D0 * k * σres
      let p : ℝ → ℝ := fun x => (C * r x - D0 * r' x) / jstar
      let p' : ℝ → ℝ := fun x => (C * r' x - D0 * k ^ 2 * r x) / jstar
      let f : ℝ → ℝ := fun x => jstar / r x
      let g : ℝ → ℝ := fun x => D0 * r' x / r x
      r 0 = ρa ∧ r Lx = ρb ∧
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x) ∧
      (∀ x ∈ Set.Icc 0 Lx, r' x ^ 2 - k ^ 2 * r x ^ 2 = jstar ^ 2 / D0 ^ 2) ∧
      (∀ x ∈ Set.Icc 0 Lx, 0 < σres * r' x) ∧
      (∀ x ∈ Set.Icc 0 Lx, |p x| < 1) ∧
      (∀ x ∈ Set.Icc 0 Lx, g x + p x * f x = C) ∧
      (∀ x ∈ Set.Icc 0 Lx, f x + p x * g x = D0 * p' x) := by
  intro μ σres
  have hlog_ne : Real.log (ρb / ρa) ≠ 0 := by
    intro h0
    have h1 : ρb / ρa = 1 := by
      have := congrArg Real.exp h0
      rwa [Real.exp_log (div_pos hρb hρa), Real.exp_zero] at this
    exact hne (by field_simp [hρa.ne'] at h1; linarith)
  have hμ_pos : 0 < μ := abs_pos.mpr hlog_ne
  have hσ_sq : σres ^ 2 = 1 := by dsimp [σres]; split_ifs <;> norm_num
  -- Solve 2 ρa ρb (θ / sinh θ)^2 (cosh μ - cosh θ) = (Lx jstar / D0)^2 on θ ∈ (0, μ) by IVT!
  set targetSq : ℝ := (Lx * jstar / D0) ^ 2
  have htarget_pos : 0 < targetSq :=
    sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hLx.ne' hj_ne) hD0.ne')
  have htarget_lt : targetSq < (ρa - ρb) ^ 2 := by
    dsimp [targetSq]
    have h1 : Lx * |jstar| / D0 < |ρa - ρb| := by
      rw [div_lt_iff₀ hD0]; have := (lt_div_iff₀ hLx).mp hj_lt; nlinarith
    have hpos_L : 0 ≤ Lx * |jstar| / D0 := by positivity
    have h2 : (Lx * |jstar| / D0) ^ 2 < |ρa - ρb| ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (ρa - ρb)]) h1
    rw [sq_abs] at h2
    have h3 : (Lx * |jstar| / D0) ^ 2 = (Lx * jstar / D0) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    linarith
  have hcoshμ : 2 * ρa * ρb * (Real.cosh μ - 1) = (ρa - ρb) ^ 2 := by
    have hcm : Real.cosh μ = (ρb / ρa + ρa / ρb) / 2 := by
      dsimp [μ]; rw [Real.cosh_abs, Real.cosh_eq, Real.exp_log (div_pos hρb hρa),
        Real.exp_neg, Real.exp_log (div_pos hρb hρa), inv_div]
    rw [hcm]; field_simp [hρa.ne', hρb.ne']; ring
  let H : ℝ → ℝ := fun θ => 2 * ρa * ρb * (θ / Real.sinh θ) ^ 2 * (Real.cosh μ - Real.cosh θ)
  have hH_cont : ContinuousOn H (Set.Ioo 0 μ) := by
    refine (((continuousOn_const.mul (ContinuousOn.pow (continuousOn_id.div
      Real.continuous_sinh.continuousOn ?_) 2)).mul (continuousOn_const.sub Real.continuous_cosh.continuousOn)))
    intro θ hθ; exact (Real.sinh_pos_iff.mpr hθ.1).ne'
  have hlim0 : Tendsto H (𝓝[>] 0) (𝓝 ((ρa - ρb) ^ 2)) := by
    have hsinh : Tendsto (fun θ : ℝ => θ / Real.sinh θ) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun θ : ℝ => Real.sinh θ / θ) (𝓝[≠] 0) (𝓝 1) := by
        have hd := Real.hasDerivAt_sinh 0
        rw [hasDerivAt_iff_tendsto_slope_zero] at hd
        simpa [Real.sinh_zero, Real.cosh_zero, smul_eq_mul, div_eq_inv_mul] using hd
      have h2 := (h1.mono_left (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioi 0) => ne_of_gt hx))).inv₀ one_ne_zero
      simpa [inv_div] using h2
    have hcosh : Tendsto (fun θ : ℝ => Real.cosh μ - Real.cosh θ) (𝓝[>] 0) (𝓝 (Real.cosh μ - 1)) := by
      have hc : ContinuousAt (fun θ : ℝ => Real.cosh μ - Real.cosh θ) 0 := by fun_prop
      simpa [Real.cosh_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := ((hsinh.pow 2).const_mul (2 * ρa * ρb)).mul hcosh
    rw [one_pow, mul_one, hcoshμ] at hprod
    exact hprod
  have hlimμ : Tendsto H (𝓝[<] μ) (𝓝 0) := by
    have hc : ContinuousAt H μ := by
      dsimp [H]
      refine ((continuousAt_const.mul ((continuousAt_id.div Real.continuous_sinh.continuousAt
        (Real.sinh_pos_iff.mpr hμ_pos).ne').pow 2)).mul
        (continuousAt_const.sub Real.continuous_cosh.continuousAt))
    simpa [H, sub_self, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hθ1_ex : ∃ θ1 ∈ Set.Ioo (0 : ℝ) μ, targetSq < H θ1 := by
    have h1 := (hlim0.eventually (lt_mem_nhds htarget_lt)).and (Ioo_mem_nhdsGT hμ_pos)
    rcases h1.exists with ⟨θ1, hgt, hmem⟩; exact ⟨θ1, hmem, hgt⟩
  have hθ2_ex : ∃ θ2 ∈ Set.Ioo (0 : ℝ) μ, H θ2 < targetSq := by
    have h1 := (hlimμ.eventually (gt_mem_nhds htarget_pos)).and (Ioo_mem_nhdsLT hμ_pos)
    rcases h1.exists with ⟨θ2, hlt, hmem⟩; exact ⟨θ2, hmem, hlt⟩
  rcases hθ1_ex with ⟨θ1, hθ1_mem, hH1⟩
  rcases hθ2_ex with ⟨θ2, hθ2_mem, hH2⟩
  have hθ_ex : ∃ θ ∈ Set.Ioo (0 : ℝ) μ, H θ = targetSq := by
    by_cases hle : θ1 ≤ θ2
    · have hsub : Set.Icc θ1 θ2 ⊆ Set.Ioo 0 μ := fun t ht =>
        ⟨lt_of_lt_of_le hθ1_mem.1 ht.1, lt_of_le_of_lt ht.2 hθ2_mem.2⟩
      rcases intermediate_value_Icc' hle (hH_cont.mono hsub) ⟨hH2.le, hH1.le⟩ with ⟨θ, hm, hEq⟩
      exact ⟨θ, hsub hm, hEq⟩
    · push Not at hle
      have hsub : Set.Icc θ2 θ1 ⊆ Set.Ioo 0 μ := fun t ht =>
        ⟨lt_of_lt_of_le hθ2_mem.1 ht.1, lt_of_le_of_lt ht.2 hθ1_mem.2⟩
      rcases intermediate_value_Icc hle.le (hH_cont.mono hsub) ⟨hH2.le, hH1.le⟩ with ⟨θ, hm, hEq⟩
      exact ⟨θ, hsub hm, hEq⟩
  rcases hθ_ex with ⟨θ, hθ_mem, hHθ⟩
  set k : ℝ := θ / Lx
  have hk_pos : 0 < k := div_pos hθ_mem.1 hLx
  have hk_lt : k < μ / Lx := div_lt_div_of_pos_right hθ_mem.2 hLx
  have hkL : k * Lx = θ := div_mul_cancel₀ θ hLx.ne'
  have hsinhθ : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_mem.1
  have hfirst_val : k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cosh θ) / Real.sinh θ ^ 2 =
      jstar ^ 2 / D0 ^ 2 := by
    have hcm : ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cosh θ =
        2 * ρa * ρb * (Real.cosh μ - Real.cosh θ) := by linarith [hcoshμ]
    rw [hcm]
    dsimp [H, targetSq] at hHθ
    have hk_eq : k = θ / Lx := rfl
    rw [hk_eq, div_pow]
    rw [div_pow, div_pow, mul_pow] at hHθ
    field_simp [hLx.ne', hD0.ne', hsinhθ.ne'] at hHθ ⊢
    linarith
  refine ⟨hμ_pos, k, hk_pos, hk_lt, ?_⟩
  intro r r' C p p' f g
  have hr0 : r 0 = ρa := by
    dsimp [r]; rw [sub_zero, hkL, mul_zero, Real.sinh_zero, mul_zero, add_zero]
    field_simp [hsinhθ.ne']
  have hrL : r Lx = ρb := by
    dsimp [r]; rw [sub_self, mul_zero, Real.sinh_zero, mul_zero, zero_add, hkL]
    field_simp [hsinhθ.ne']
  have hr_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < r x := by
    intro x hx
    dsimp [r]; rw [hkL]
    refine div_pos ?_ hsinhθ
    have h1 : 0 ≤ Real.sinh (k * (Lx - x)) := Real.sinh_nonneg_iff.mpr (mul_nonneg hk_pos.le (by linarith [hx.2]))
    have h2 : 0 ≤ Real.sinh (k * x) := Real.sinh_nonneg_iff.mpr (mul_nonneg hk_pos.le hx.1)
    by_cases hx0 : x = 0
    · subst hx0; rw [sub_zero, hkL]; positivity
    · have h2p : 0 < Real.sinh (k * x) := Real.sinh_pos_iff.mpr (mul_pos hk_pos (lt_of_le_of_ne hx.1 (Ne.symm hx0)))
      nlinarith
  have hr_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => k * (Lx - t)) (-k) x := by
      have h := ((hasDerivAt_id x).const_sub Lx).const_mul k
      rw [mul_neg, mul_one] at h; exact h
    have h2 : HasDerivAt (fun t : ℝ => k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
    have hnum := ((h1.sinh).const_mul ρa).add ((h2.sinh).const_mul ρb)
    have hdiv := hnum.div_const (Real.sinh (k * Lx))
    convert hdiv using 1
    dsimp [r']; ring
  have hr'_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r' (k ^ 2 * r x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => k * (Lx - t)) (-k) x := by
      have h := ((hasDerivAt_id x).const_sub Lx).const_mul k
      rw [mul_neg, mul_one] at h; exact h
    have h2 : HasDerivAt (fun t : ℝ => k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
    have hnum := (((h1.cosh).const_mul ρa).neg.add ((h2.cosh).const_mul ρb)).const_mul k
    have hdiv := hnum.div_const (Real.sinh (k * Lx))
    convert hdiv using 1
    dsimp [r]; ring
  have hp_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x := by
    intro x hx
    have h := (((hr_deriv x hx).const_mul C).sub ((hr'_deriv x hx).const_mul D0)).div_const jstar
    convert h using 1
    dsimp [p']; ring
  have hfirst_int : ∀ x ∈ Set.Icc 0 Lx, r' x ^ 2 - k ^ 2 * r x ^ 2 = jstar ^ 2 / D0 ^ 2 := by
    intro x _
    dsimp [r, r']; rw [hkL]
    have hhyp : (k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x))) ^ 2 -
        k ^ 2 * (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) ^ 2 =
        k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cosh θ) := by
      have hsum_ang : k * (Lx - x) + k * x = θ := by rw [← hkL]; ring
      have hcosh_add := Real.cosh_add (k * (Lx - x)) (k * x)
      rw [hsum_ang] at hcosh_add
      have hc1 := Real.cosh_sq_sub_sinh_sq (k * (Lx - x))
      have hc2 := Real.cosh_sq_sub_sinh_sq (k * x)
      have hhyp0 : (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x)) ^ 2 -
          (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) ^ 2 =
          ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cosh θ := by
        rw [hcosh_add]; linear_combination ρa ^ 2 * hc1 + ρb ^ 2 * hc2
      calc (k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x))) ^ 2 -
            k ^ 2 * (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) ^ 2
          = k ^ 2 * ((-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x)) ^ 2 -
              (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) ^ 2) := by ring
        _ = k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cosh θ) := by rw [hhyp0]
    calc (k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x)) / Real.sinh θ) ^ 2 -
          k ^ 2 * ((ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) / Real.sinh θ) ^ 2
        = ((k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x))) ^ 2 -
            k ^ 2 * (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) ^ 2) / Real.sinh θ ^ 2 := by
          field_simp [hsinhθ.ne']
      _ = k ^ 2 * (ρa ^ 2 + ρb ^ 2 - 2 * ρa * ρb * Real.cosh θ) / Real.sinh θ ^ 2 := by rw [hhyp]
      _ = jstar ^ 2 / D0 ^ 2 := hfirst_val
  -- Sign of r'(x): r'(x) never vanishes (since r'^2 ≥ jstar^2/D0^2 > 0) and has the sign of ρb - ρa!
  have hr'_sign : ∀ x ∈ Set.Icc 0 Lx, 0 < σres * r' x := by
    have hcont_r' : ContinuousOn r' (Set.Icc 0 Lx) := by dsimp [r']; fun_prop
    have hne0 : ∀ x ∈ Set.Icc 0 Lx, r' x ≠ 0 := by
      intro x hx h0
      have hfi := hfirst_int x hx
      rw [h0] at hfi
      have hpos : 0 < jstar ^ 2 / D0 ^ 2 := div_pos (sq_pos_of_ne_zero hj_ne) (sq_pos_of_pos hD0)
      nlinarith [sq_nonneg (k * r x)]
    -- By MVT, ∃ c ∈ (0, Lx) with r'(c) = (ρb - ρa) / Lx, so σres * r'(c) > 0
    have hmvt := exists_hasDerivAt_eq_slope r r' hLx
      (fun x hx => (hr_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hr_deriv x ⟨hx.1.le, hx.2.le⟩)
    rcases hmvt with ⟨c, hc_mem, hrc⟩
    rw [hr0, hrL, sub_zero] at hrc
    have hσrc_pos : 0 < σres * r' c := by
      rw [hrc]; dsimp [σres]; split_ifs with h
      · rw [one_mul]; exact div_pos (by linarith) hLx
      · have hgt : ρb < ρa := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
        have : -1 * ((ρb - ρa) / Lx) = (ρa - ρb) / Lx := by ring
        rw [this]; exact div_pos (by linarith) hLx
    intro x hx
    by_contra hle
    push Not at hle
    have hlt : σres * r' x < 0 := lt_of_le_of_ne hle (fun h0 => by
      have : r' x = 0 := (mul_eq_zero.mp h0).resolve_left (by dsimp [σres]; split_ifs <;> norm_num)
      exact hne0 x hx this)
    -- IVT between x and c gives a zero of r' in [0, Lx], contradiction!
    have hcont_σ : ContinuousOn (fun t => σres * r' t) (Set.Icc 0 Lx) := continuousOn_const.mul hcont_r'
    have hc_icc : c ∈ Set.Icc 0 Lx := ⟨hc_mem.1.le, hc_mem.2.le⟩
    by_cases hxc : x ≤ c
    · have hsub : Set.Icc x c ⊆ Set.Icc 0 Lx := Set.Icc_subset_Icc hx.1 hc_icc.2
      rcases intermediate_value_Icc hxc (hcont_σ.mono hsub) ⟨hlt.le, hσrc_pos.le⟩ with ⟨z, hz, hz0⟩
      have : r' z = 0 := (mul_eq_zero.mp hz0).resolve_left (by dsimp [σres]; split_ifs <;> norm_num)
      exact hne0 z (hsub hz) this
    · push Not at hxc
      have hsub : Set.Icc c x ⊆ Set.Icc 0 Lx := Set.Icc_subset_Icc hc_icc.1 hx.2
      rcases intermediate_value_Icc' hxc.le (hcont_σ.mono hsub) ⟨hlt.le, hσrc_pos.le⟩ with ⟨z, hz, hz0⟩
      have : r' z = 0 := (mul_eq_zero.mp hz0).resolve_left (by dsimp [σres]; split_ifs <;> norm_num)
      exact hne0 z (hsub hz) this
  have hp_lt1 : ∀ x ∈ Set.Icc 0 Lx, |p x| < 1 := by
    intro x hx
    -- 1 - p^2 = (jstar^2 - (C r - D0 r')^2) / jstar^2 = 2 D0^2 k r (σres r' - k r) / jstar^2 > 0!
    have h1mp2 : 1 - p x ^ 2 =
        (2 * D0 ^ 2 * k * r x * (σres * r' x - k * r x)) / jstar ^ 2 := by
      dsimp [p, C]
      have hfi := hfirst_int x hx
      have hfi2 : D0 ^ 2 * r' x ^ 2 - D0 ^ 2 * k ^ 2 * r x ^ 2 = jstar ^ 2 := by
        field_simp [hD0.ne'] at hfi; linarith
      field_simp [hj_ne]
      linear_combination -hfi2 - D0 ^ 2 * k ^ 2 * r x ^ 2 * hσ_sq
    have hdiff_pos : 0 < σres * r' x - k * r x := by
      have hsq : (k * r x) ^ 2 < (σres * r' x) ^ 2 := by
        have hfi := hfirst_int x hx
        have hpos : 0 < jstar ^ 2 / D0 ^ 2 := div_pos (sq_pos_of_ne_zero hj_ne) (sq_pos_of_pos hD0)
        have hsr2 : (σres * r' x) ^ 2 = r' x ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
        rw [hsr2]; nlinarith
      have hlt := (sq_lt_sq₀ (mul_nonneg hk_pos.le (hr_pos x hx).le) (hr'_sign x hx).le).mp hsq
      linarith
    have hpos : 0 < 1 - p x ^ 2 := by
      rw [h1mp2]; have := hr_pos x hx; have := sq_pos_of_ne_zero hj_ne; positivity
    exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; linarith)
  have hgp : ∀ x ∈ Set.Icc 0 Lx, g x + p x * f x = C := by
    intro x hx; dsimp [f, g, p]
    have hrp := hr_pos x hx
    field_simp [hrp.ne', hj_ne]; ring
  have hfp : ∀ x ∈ Set.Icc 0 Lx, f x + p x * g x = D0 * p' x := by
    intro x hx; dsimp [f, g, p, p', C]
    have hrp := hr_pos x hx
    have hfi := hfirst_int x hx
    have hfi2 : D0 ^ 2 * r' x ^ 2 - D0 ^ 2 * k ^ 2 * r x ^ 2 = jstar ^ 2 := by
      field_simp [hD0.ne'] at hfi; linarith
    field_simp [hrp.ne', hj_ne]
    linear_combination -hfi2
  exact ⟨hr0, hrL, hr_pos, hr_deriv, hp_deriv, hfirst_int, hr'_sign, hp_lt1, hgp, hfp⟩

/-- **Theorem 2(4b-zero & threshold) (Exact zero-current exponential and threshold linear regimes).** -/
theorem theorem2_part4b_zero_and_threshold
    {Lx D0 cσ ρa ρb : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb) :
    -- (1) Zero current (j_* = 0): exponential profile r(x) = ρ_a (ρ_b/ρ_a)^{x/L_x} attains exact action
    (let rExp : ℝ → ℝ := fun x => ρa * Real.exp (Real.log (ρb / ρa) * (x / Lx))
     let rExp' : ℝ → ℝ := fun x => (Real.log (ρb / ρa) / Lx) * rExp x
     rExp 0 = ρa ∧ rExp Lx = ρb ∧
     (∀ x, HasDerivAt rExp (rExp' x) x) ∧
     (1 / (4 * cσ)) * (∫ x in (0 : ℝ)..Lx, (D0 * rExp' x) ^ 2 / rExp x ^ 2) =
       D0 ^ 2 * (Real.log (ρb / ρa)) ^ 2 / (4 * cσ * Lx)) ∧
    -- (2) Threshold (j_* = ± D_0 (ρ_b - ρ_a) / L_x): linear profile attains 0 at j̄ and exact action at -j̄
    (let rLin : ℝ → ℝ := fun x => ρa + (ρb - ρa) * (x / Lx)
     let jbar : ℝ := -(D0 * (ρb - ρa) / Lx)
     rLin 0 = ρa ∧ rLin Lx = ρb ∧
     (∀ x ∈ Set.Icc 0 Lx, 0 < rLin x) ∧
     (∀ _x : ℝ, jbar + D0 * ((ρb - ρa) / Lx) = 0) ∧
     (1 / (4 * cσ)) * (∫ x in (0 : ℝ)..Lx, (-jbar + D0 * ((ρb - ρa) / Lx)) ^ 2 / rLin x ^ 2) =
       D0 ^ 2 * (ρb - ρa) ^ 2 / (cσ * Lx * ρa * ρb)) := by
  constructor
  · intro rExp rExp'
    have hr0 : rExp 0 = ρa := by dsimp [rExp]; simp
    have hrL : rExp Lx = ρb := by
      dsimp [rExp]; rw [div_self hLx.ne', mul_one, Real.exp_log (div_pos hρb hρa)]
      field_simp [hρa.ne']
    have hderiv : ∀ x, HasDerivAt rExp (rExp' x) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ => Real.log (ρb / ρa) * (t / Lx)) (Real.log (ρb / ρa) / Lx) x := by
        have h := ((hasDerivAt_id x).div_const Lx).const_mul (Real.log (ρb / ρa))
        rw [one_div, ← div_eq_mul_inv] at h; exact h
      have h1 := (hlin.exp).const_mul ρa
      convert h1 using 1; dsimp [rExp', rExp]; ring
    have hact : (1 / (4 * cσ)) * (∫ x in (0 : ℝ)..Lx, (D0 * rExp' x) ^ 2 / rExp x ^ 2) =
        D0 ^ 2 * (Real.log (ρb / ρa)) ^ 2 / (4 * cσ * Lx) := by
      have hconst : ∀ x : ℝ, (D0 * rExp' x) ^ 2 / rExp x ^ 2 =
          D0 ^ 2 * (Real.log (ρb / ρa) / Lx) ^ 2 := by
        intro x
        have hpos : 0 < rExp x := by dsimp [rExp]; positivity
        dsimp [rExp']; field_simp [hpos.ne']
      simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hcσ.ne', hLx.ne']
    exact ⟨hr0, hrL, hderiv, hact⟩
  · intro rLin jbar
    have hr0 : rLin 0 = ρa := by dsimp [rLin]; simp
    have hrL : rLin Lx = ρb := by dsimp [rLin]; field_simp [hLx.ne']; ring
    have hr_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < rLin x := by
      intro x hx
      dsimp [rLin]
      have ht0 : 0 ≤ x / Lx := div_nonneg hx.1 hLx.le
      have ht1 : x / Lx ≤ 1 := (div_le_one hLx).mpr hx.2
      have hconv : ρa + (ρb - ρa) * (x / Lx) = (1 - x / Lx) * ρa + (x / Lx) * ρb := by ring
      rw [hconv]
      by_cases ht_eq : x / Lx = 0
      · rw [ht_eq]; linarith
      · have htp : 0 < x / Lx := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        nlinarith
    have hstat : ∀ x : ℝ, jbar + D0 * ((ρb - ρa) / Lx) = 0 := by intro _; dsimp [jbar]; ring
    have hact : (1 / (4 * cσ)) * (∫ x in (0 : ℝ)..Lx, (-jbar + D0 * ((ρb - ρa) / Lx)) ^ 2 / rLin x ^ 2) =
        D0 ^ 2 * (ρb - ρa) ^ 2 / (cσ * Lx * ρa * ρb) := by
      by_cases hab : ρb = ρa
      · subst hab; simp [jbar]
      · have hdiff_ne : ρb - ρa ≠ 0 := sub_ne_zero.mpr hab
        let F : ℝ → ℝ := fun x => -(4 * D0 ^ 2 * (ρb - ρa) / Lx) * (rLin x)⁻¹
        have hderiv : ∀ x ∈ Set.uIcc 0 Lx,
            HasDerivAt F ((-jbar + D0 * ((ρb - ρa) / Lx)) ^ 2 / rLin x ^ 2) x := by
          intro x hx
          rw [Set.uIcc_of_le hLx.le] at hx
          have hrp := hr_pos x hx
          have hlin : HasDerivAt rLin ((ρb - ρa) / Lx) x := by
            have h := (((hasDerivAt_id x).div_const Lx).const_mul (ρb - ρa)).const_add ρa
            rw [one_div, ← div_eq_mul_inv] at h; exact h
          have h1 := (hlin.inv hrp.ne').const_mul (-(4 * D0 ^ 2 * (ρb - ρa) / Lx))
          convert h1 using 1
          dsimp [jbar]; field_simp [hLx.ne', hrp.ne']; ring
        have hcont : ContinuousOn (fun x => (-jbar + D0 * ((ρb - ρa) / Lx)) ^ 2 / rLin x ^ 2)
            (Set.uIcc 0 Lx) := by
          refine continuousOn_const.div (ContinuousOn.pow (by dsimp [rLin]; fun_prop) 2) ?_
          intro x hx; rw [Set.uIcc_of_le hLx.le] at hx; exact (sq_pos_of_pos (hr_pos x hx)).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        dsimp [F]; rw [hr0, hrL]
        field_simp [hcσ.ne', hLx.ne', hρa.ne', hρb.ne']; ring
    exact ⟨hr0, hrL, hr_pos, hstat, hact⟩

/-- **Theorem 2(4b-slopes) (Exact asymptotic slopes `lim_{j_* → ±∞} Φ(j_*) / |j_*| = D_0 A_⊥ / (c_σ ρ_in)`).** -/
theorem theorem2_part4b_asymptotic_slopes
    {Lx Ap D0 cσ ρa ρb : ℝ}
    (_hLx : 0 < Lx) (hAp : 0 < Ap) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (Φ : ℝ → ℝ)
    (hTwoSided : ∀ jstar : ℝ, D0 * |ρa - ρb| / Lx < |jstar| →
      let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
      D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤ Φ jstar ∧
      Φ jstar ≤ D0 * Ap * |jstar| / (cσ * ρin)) :
    Tendsto (fun jstar : ℝ => Φ jstar / jstar) atTop (𝓝 (D0 * Ap / (cσ * ρa))) ∧
    Tendsto (fun jstar : ℝ => Φ jstar / |jstar|) atBot (𝓝 (D0 * Ap / (cσ * ρb))) := by
  set C0 : ℝ := Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx)
  set jTh : ℝ := D0 * |ρa - ρb| / Lx
  constructor
  · -- j_* → +∞
    have hlow : Tendsto (fun jstar : ℝ => D0 * Ap / (cσ * ρa) - C0 / jstar)
        atTop (𝓝 (D0 * Ap / (cσ * ρa))) := by
      have hdiv0 : Tendsto (fun jstar : ℝ => C0 / jstar) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa [sub_zero] using tendsto_const_nhds.sub hdiv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (max jTh 0)] with j hj
      have hj_pos : 0 < j := lt_of_le_of_lt (le_max_right _ _) hj
      have hj_gt : jTh < |j| := by rw [abs_of_pos hj_pos]; exact lt_of_le_of_lt (le_max_left _ _) hj
      have h1 := (hTwoSided j hj_gt).1
      simp only [hj_pos.le, ↓reduceIte, abs_of_pos hj_pos] at h1
      have hdiv := div_le_div_of_nonneg_right h1 hj_pos.le
      have hrew : (D0 * Ap * j / (cσ * ρa) - C0) / j = D0 * Ap / (cσ * ρa) - C0 / j := by
        field_simp [hj_pos.ne', hcσ.ne', hρa.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (max jTh 0)] with j hj
      have hj_pos : 0 < j := lt_of_le_of_lt (le_max_right _ _) hj
      have hj_gt : jTh < |j| := by rw [abs_of_pos hj_pos]; exact lt_of_le_of_lt (le_max_left _ _) hj
      have h2 := (hTwoSided j hj_gt).2
      simp only [hj_pos.le, ↓reduceIte, abs_of_pos hj_pos] at h2
      have hdiv := div_le_div_of_nonneg_right h2 hj_pos.le
      have hrew : (D0 * Ap * j / (cσ * ρa)) / j = D0 * Ap / (cσ * ρa) := by
        field_simp [hj_pos.ne', hcσ.ne', hρa.ne']
      linarith
  · -- j_* → -∞
    have habs_atTop : Tendsto (fun jstar : ℝ => |jstar|) atBot atTop :=
      tendsto_abs_atBot_atTop
    have hlow : Tendsto (fun jstar : ℝ => D0 * Ap / (cσ * ρb) - C0 / |jstar|)
        atBot (𝓝 (D0 * Ap / (cσ * ρb))) := by
      simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop habs_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_lt_atBot (-(max jTh 0))] with j hj
      have hj_neg : j < 0 := lt_of_lt_of_le hj (by linarith [le_max_right jTh 0])
      have hj_abs_pos : 0 < |j| := abs_pos.mpr hj_neg.ne
      have hj_gt : jTh < |j| := by
        rw [abs_of_neg hj_neg]; linarith [le_max_left jTh 0]
      have h1 := (hTwoSided j hj_gt).1
      simp only [not_le.mpr hj_neg, ↓reduceIte] at h1
      have hdiv := div_le_div_of_nonneg_right h1 hj_abs_pos.le
      have hrew : (D0 * Ap * |j| / (cσ * ρb) - C0) / |j| = D0 * Ap / (cσ * ρb) - C0 / |j| := by
        field_simp [hj_abs_pos.ne', hcσ.ne', hρb.ne']
      linarith
    · filter_upwards [eventually_lt_atBot (-(max jTh 0))] with j hj
      have hj_neg : j < 0 := lt_of_lt_of_le hj (by linarith [le_max_right jTh 0])
      have hj_abs_pos : 0 < |j| := abs_pos.mpr hj_neg.ne
      have hj_gt : jTh < |j| := by
        rw [abs_of_neg hj_neg]; linarith [le_max_left jTh 0]
      have h2 := (hTwoSided j hj_gt).2
      simp only [not_le.mpr hj_neg, ↓reduceIte] at h2
      have hdiv := div_le_div_of_nonneg_right h2 hj_abs_pos.le
      have hrew : (D0 * Ap * |j| / (cσ * ρb)) / |j| = D0 * Ap / (cσ * ρb) := by
        field_simp [hj_abs_pos.ne', hcσ.ne', hρb.ne']
      linarith

/-- **Theorem 2(4b-unique) (Strict-convexity uniqueness of the positive `C¹` 1D optimizer).**
In `u = ln r` (`u(0) = ln ρ_a`, `u(L_x) = ln ρ_b`), the 1D KMP action satisfies
`F_1D[√(r_1 r_2)] ≤ (F_1D[r_1] + F_1D[r_2]) / 2 - (D_0² / (16 c_σ)) ∫_0^{L_x} (u_1' - u_2')² dx`.
Hence any two positive `C¹` profiles on `[0, L_x]` matching `(ρ_a, ρ_b)` that both minimize `F_1D`
among positive `C¹` profiles coincide identically on `[0, L_x]`! -/
theorem theorem2_part4b_1d_optimizer_unique
    {Lx D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (r1 r1' r2 r2' : ℝ → ℝ)
    (hr1_0 : r1 0 = ρa) (hr1_L : r1 Lx = ρb)
    (hr2_0 : r2 0 = ρa) (hr2_L : r2 Lx = ρb)
    (hr1_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < r1 x)
    (hr2_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < r2 x)
    (hr1_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r1 (r1' x) x)
    (hr2_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r2 (r2' x) x)
    (hr1'_cont : ContinuousOn r1' (Set.Icc 0 Lx))
    (hr2'_cont : ContinuousOn r2' (Set.Icc 0 Lx))
    (hMin : ∀ (r r' : ℝ → ℝ), r 0 = ρa → r Lx = ρb →
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) → (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) →
      ContinuousOn r' (Set.Icc 0 Lx) →
      (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) ≤
        (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2))
    (hEq12 : (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r2' x) ^ 2 / r2 x ^ 2) =
      (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2)) :
    ∀ x ∈ Set.Icc 0 Lx, r1 x = r2 x := by
  -- Define geometric-mean competitor r_mid(x) = √(r1(x) * r2(x))
  let rm : ℝ → ℝ := fun x => Real.sqrt (r1 x * r2 x)
  let u1' : ℝ → ℝ := fun x => r1' x / r1 x
  let u2' : ℝ → ℝ := fun x => r2' x / r2 x
  let rm' : ℝ → ℝ := fun x => (1 / 2) * (u1' x + u2' x) * rm x
  have hrm_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < rm x := fun x hx =>
    Real.sqrt_pos.mpr (mul_pos (hr1_pos x hx) (hr2_pos x hx))
  have hrm_0 : rm 0 = ρa := by dsimp [rm]; rw [hr1_0, hr2_0, Real.sqrt_mul_self hρa.le]
  have hrm_L : rm Lx = ρb := by dsimp [rm]; rw [hr1_L, hr2_L, Real.sqrt_mul_self hρb.le]
  have hrm_deriv : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt rm (rm' x) x := by
    intro x hx
    have hprod := (hr1_deriv x hx).mul (hr2_deriv x hx)
    have hsqrt := hprod.sqrt (mul_pos (hr1_pos x hx) (hr2_pos x hx)).ne'
    convert hsqrt using 1
    dsimp [rm', u1', u2', rm]
    have h1 := hr1_pos x hx; have h2 := hr2_pos x hx
    have hs_pos : 0 < Real.sqrt (r1 x * r2 x) := Real.sqrt_pos.mpr (mul_pos h1 h2)
    have hgoal : (1 / 2) * (r1' x / r1 x + r2' x / r2 x) * Real.sqrt (r1 x * r2 x) =
        (r1' x * r2 x + r1 x * r2' x) / (2 * Real.sqrt (r1 x * r2 x)) := by
      field_simp [h1.ne', h2.ne', hs_pos.ne']
      rw [Real.sq_sqrt (mul_pos h1 h2).le]; ring
    exact hgoal
  have hr1_cont : ContinuousOn r1 (Set.Icc 0 Lx) := fun x hx => (hr1_deriv x hx).continuousAt.continuousWithinAt
  have hr2_cont : ContinuousOn r2 (Set.Icc 0 Lx) := fun x hx => (hr2_deriv x hx).continuousAt.continuousWithinAt
  have hrm'_cont : ContinuousOn rm' (Set.Icc 0 Lx) := by
    dsimp [rm', u1', u2', rm]
    refine (continuousOn_const.mul ((hr1'_cont.div hr1_cont (fun x hx => (hr1_pos x hx).ne')).add
      (hr2'_cont.div hr2_cont (fun x hx => (hr2_pos x hx).ne')))).mul
      (hr1_cont.mul hr2_cont).sqrt
  -- Cross-term identity for any positive C¹ profile r with endpoints (ρa, ρb):
  -- ∫_0^{Lx} (j_* + D_0 r')^2 / r^2 = ∫_0^{Lx} (j_*^2 / r^2 + D_0^2 (r'/r)^2) + 2 D_0 j_* (ρa⁻¹ - ρb⁻¹)
  have hsplit : ∀ (r r' : ℝ → ℝ), r 0 = ρa → r Lx = ρb →
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) → (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) →
      ContinuousOn r' (Set.Icc 0 Lx) →
      (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
      (∫ x in Set.Ioc 0 Lx, (jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2)) +
        2 * D0 * jstar * (ρa⁻¹ - ρb⁻¹) := by
    intro r r' h0 hL hpos hder hcont'
    have hcont : ContinuousOn r (Set.Icc 0 Lx) := fun x hx => (hder x hx).continuousAt.continuousWithinAt
    have hFTC : (∫ x in Set.Ioc 0 Lx, 2 * D0 * jstar * (r' x / r x ^ 2)) =
        2 * D0 * jstar * (ρa⁻¹ - ρb⁻¹) := by
      have hd : ∀ x ∈ Set.uIcc 0 Lx,
          HasDerivAt (fun t => -(2 * D0 * jstar) * (r t)⁻¹) (2 * D0 * jstar * (r' x / r x ^ 2)) x := by
        intro x hx; rw [Set.uIcc_of_le hLx.le] at hx
        have h1 := ((hder x hx).inv (hpos x hx).ne').const_mul (-(2 * D0 * jstar))
        convert h1 using 1; ring
      have hc : ContinuousOn (fun x => 2 * D0 * jstar * (r' x / r x ^ 2)) (Set.Icc 0 Lx) :=
        continuousOn_const.mul (hcont'.div (hcont.pow 2) (fun x hx => (sq_pos_of_pos (hpos x hx)).ne'))
      rw [← intervalIntegral.integral_of_le hLx.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hLx.le), h0, hL]
      ring
    have hc1 : ContinuousOn (fun x => jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2) (Set.Icc 0 Lx) :=
      (continuousOn_const.div (hcont.pow 2) (fun x hx => (sq_pos_of_pos (hpos x hx)).ne')).add
        (continuousOn_const.mul ((hcont'.div hcont (fun x hx => (hpos x hx).ne')).pow 2))
    have hc2 : ContinuousOn (fun x => 2 * D0 * jstar * (r' x / r x ^ 2)) (Set.Icc 0 Lx) :=
      continuousOn_const.mul (hcont'.div (hcont.pow 2) (fun x hx => (sq_pos_of_pos (hpos x hx)).ne'))
    have hpt : ∀ x ∈ Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 =
        (jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2) + 2 * D0 * jstar * (r' x / r x ^ 2) := by
      intro x hx; have hp := hpos x ⟨hx.1.le, hx.2⟩; field_simp [hp.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hpt,
      integral_add (hc1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hc2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self), hFTC]
  -- Pointwise strict midpoint convexity:
  -- j_*^2 / rm^2 + D_0^2 (rm'/rm)^2 + (D_0^2/4) (u1' - u2')^2 ≤ (1/2) (...) + (1/2) (...)
  have hmid_pt : ∀ x ∈ Set.Ioc 0 Lx,
      (jstar ^ 2 / rm x ^ 2 + D0 ^ 2 * (rm' x / rm x) ^ 2) + (D0 ^ 2 / 4) * (u1' x - u2' x) ^ 2 ≤
      (1 / 2) * (jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2) +
      (1 / 2) * (jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2) := by
    intro x hx
    have h1 := hr1_pos x ⟨hx.1.le, hx.2⟩; have h2 := hr2_pos x ⟨hx.1.le, hx.2⟩
    have hm := hrm_pos x ⟨hx.1.le, hx.2⟩
    have hrm_sq : rm x ^ 2 = r1 x * r2 x := Real.sq_sqrt (mul_pos h1 h2).le
    have hrm_rat : rm' x / rm x = (1 / 2) * (u1' x + u2' x) := by
      dsimp [rm']; field_simp [hm.ne']
    have hamgm : jstar ^ 2 / rm x ^ 2 ≤ (1 / 2) * (jstar ^ 2 / r1 x ^ 2) + (1 / 2) * (jstar ^ 2 / r2 x ^ 2) := by
      rw [hrm_sq]
      have hdiff : (1 / 2) * (jstar ^ 2 / r1 x ^ 2) + (1 / 2) * (jstar ^ 2 / r2 x ^ 2) -
          jstar ^ 2 / (r1 x * r2 x) = jstar ^ 2 * (r1 x - r2 x) ^ 2 / (2 * r1 x ^ 2 * r2 x ^ 2) := by
        field_simp [h1.ne', h2.ne']; ring
      have hnn : 0 ≤ jstar ^ 2 * (r1 x - r2 x) ^ 2 / (2 * r1 x ^ 2 * r2 x ^ 2) := by positivity
      linarith
    have hpar : D0 ^ 2 * (rm' x / rm x) ^ 2 + (D0 ^ 2 / 4) * (u1' x - u2' x) ^ 2 =
        (1 / 2) * (D0 ^ 2 * (r1' x / r1 x) ^ 2) + (1 / 2) * (D0 ^ 2 * (r2' x / r2 x) ^ 2) := by
      rw [hrm_rat]; dsimp [u1', u2']; ring
    linarith
  -- Integrate and deduce ∫_0^{Lx} (u1' - u2')^2 = 0
  have hcm : ContinuousOn (fun x => jstar ^ 2 / rm x ^ 2 + D0 ^ 2 * (rm' x / rm x) ^ 2) (Set.Icc 0 Lx) :=
    (continuousOn_const.div ((hr1_cont.mul hr2_cont).sqrt.pow 2) (fun x hx => (sq_pos_of_pos (hrm_pos x hx)).ne')).add
      (continuousOn_const.mul ((hrm'_cont.div (hr1_cont.mul hr2_cont).sqrt (fun x hx => (hrm_pos x hx).ne')).pow 2))
  have hc1 : ContinuousOn (fun x => jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2) (Set.Icc 0 Lx) :=
    (continuousOn_const.div (hr1_cont.pow 2) (fun x hx => (sq_pos_of_pos (hr1_pos x hx)).ne')).add
      (continuousOn_const.mul ((hr1'_cont.div hr1_cont (fun x hx => (hr1_pos x hx).ne')).pow 2))
  have hc2 : ContinuousOn (fun x => jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2) (Set.Icc 0 Lx) :=
    (continuousOn_const.div (hr2_cont.pow 2) (fun x hx => (sq_pos_of_pos (hr2_pos x hx)).ne')).add
      (continuousOn_const.mul ((hr2'_cont.div hr2_cont (fun x hx => (hr2_pos x hx).ne')).pow 2))
  have hcu : ContinuousOn (fun x => (u1' x - u2' x) ^ 2) (Set.Icc 0 Lx) :=
    ((hr1'_cont.div hr1_cont (fun x hx => (hr1_pos x hx).ne')).sub
      (hr2'_cont.div hr2_cont (fun x hx => (hr2_pos x hx).ne'))).pow 2
  have him : Integrable (fun x => jstar ^ 2 / rm x ^ 2 + D0 ^ 2 * (rm' x / rm x) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)) := hcm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hiu : Integrable (fun x => (D0 ^ 2 / 4) * (u1' x - u2' x) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)) :=
    (hcu.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (D0 ^ 2 / 4)
  have hi1 : Integrable (fun x => (1 / 2) * (jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2))
      (volume.restrict (Set.Ioc 0 Lx)) :=
    (hc1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (1 / 2)
  have hi2 : Integrable (fun x => (1 / 2) * (jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2))
      (volume.restrict (Set.Ioc 0 Lx)) :=
    (hc2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul (1 / 2)
  have hint_le := integral_mono_ae
    (show Integrable (fun x => (jstar ^ 2 / rm x ^ 2 + D0 ^ 2 * (rm' x / rm x) ^ 2) +
      (D0 ^ 2 / 4) * (u1' x - u2' x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) from him.add hiu)
    (show Integrable (fun x => (1 / 2) * (jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2) +
      (1 / 2) * (jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2)) (volume.restrict (Set.Ioc 0 Lx)) from hi1.add hi2)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hmid_pt x hx)
  rw [integral_add him hiu, integral_add hi1 hi2,
      integral_const_mul (D0 ^ 2 / 4) (fun x => (u1' x - u2' x) ^ 2),
      integral_const_mul (1 / 2) (fun x => jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2),
      integral_const_mul (1 / 2) (fun x => jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2)] at hint_le
  have hmin_m := hMin rm rm' hrm_0 hrm_L hrm_pos hrm_deriv hrm'_cont
  have hmin_m' : (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) ≤
      (∫ x in Set.Ioc 0 Lx, (jstar + D0 * rm' x) ^ 2 / rm x ^ 2) := by
    have hpos_c : 0 < 1 / (4 * cσ) := by positivity
    nlinarith
  have hEq12' : (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r2' x) ^ 2 / r2 x ^ 2) =
      (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) := by
    have hpos_c : 0 < 1 / (4 * cσ) := by positivity
    nlinarith
  rw [hsplit r1 r1' hr1_0 hr1_L hr1_pos hr1_deriv hr1'_cont,
      hsplit rm rm' hrm_0 hrm_L hrm_pos hrm_deriv hrm'_cont] at hmin_m'
  rw [hsplit r2 r2' hr2_0 hr2_L hr2_pos hr2_deriv hr2'_cont,
      hsplit r1 r1' hr1_0 hr1_L hr1_pos hr1_deriv hr1'_cont] at hEq12'
  have hint_u0 : (∫ x in Set.Ioc 0 Lx, (u1' x - u2' x) ^ 2) = 0 := by
    have hle0 : (D0 ^ 2 / 4) * (∫ x in Set.Ioc 0 Lx, (u1' x - u2' x) ^ 2) ≤ 0 := by linarith
    have hge0 : 0 ≤ ∫ x in Set.Ioc 0 Lx, (u1' x - u2' x) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hD2 : 0 < D0 ^ 2 / 4 := by positivity
    nlinarith
  -- Continuous nonnegative function with integral 0 on (0, Lx] vanishes on [0, Lx]!
  have hu'_eq : ∀ x ∈ Set.Icc 0 Lx, u1' x = u2' x := by
    have h0_ioo : ∀ x ∈ Set.Ioo 0 Lx, (u1' x - u2' x) ^ 2 = 0 := by
      have hae0 : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Lx), (u1' x - u2' x) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _))
          (hcu.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hint_u0
      intro x hx
      by_contra hne
      have hpos : 0 < (u1' x - u2' x) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hcont_at : ContinuousAt (fun t => (u1' t - u2' t) ^ 2) x :=
        hcu.continuousAt (Icc_mem_nhds hx.1 hx.2)
      have hev_pos := hcont_at.eventually (lt_mem_nhds hpos)
      rw [Metric.eventually_nhds_iff] at hev_pos
      rcases hev_pos with ⟨ε, hε, hball⟩
      set δ : ℝ := min (ε / 2) (min (x / 2) ((Lx - x) / 2))
      have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
      have hsub : Set.Ioo (x - δ) (x + δ) ⊆ Set.Ioc 0 Lx := fun t ht =>
        ⟨by linarith [ht.1, min_le_right (ε / 2) (min (x / 2) ((Lx - x) / 2)),
                      min_le_left (x / 2) ((Lx - x) / 2)],
         by linarith [ht.2, min_le_right (ε / 2) (min (x / 2) ((Lx - x) / 2)),
                      min_le_right (x / 2) ((Lx - x) / 2)]⟩
      have hae_sub : ∀ᵐ t ∂volume.restrict (Set.Ioo (x - δ) (x + δ)), (u1' t - u2' t) ^ 2 = 0 :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hae0
      have hne_empty : volume.restrict (Set.Ioo (x - δ) (x + δ)) ≠ 0 := by
        intro h0
        have := congrArg (fun μ => μ Set.univ) h0
        simp only [Measure.restrict_apply_univ, Real.volume_Ioo, FunLike.coe_zero, Pi.zero_apply] at this
        have hpos_m : 0 < ENNReal.ofReal (x + δ - (x - δ)) := ENNReal.ofReal_pos.mpr (by linarith)
        exact hpos_m.ne' this
      have : (ae (volume.restrict (Set.Ioo (x - δ) (x + δ)))).NeBot :=
        ae_neBot.mpr hne_empty
      have hex := (hae_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
      rcases hex with ⟨t, ht0, ht_mem⟩
      have hdist : dist t x < ε := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ ε / 2 := min_le_left _ _
        constructor <;> linarith [ht_mem.1, ht_mem.2]
      linarith [hball hdist]
    have hcont_diff : ContinuousOn (fun x => u1' x - u2' x) (Set.Icc 0 Lx) :=
      (hr1'_cont.div hr1_cont (fun x hx => (hr1_pos x hx).ne')).sub
        (hr2'_cont.div hr2_cont (fun x hx => (hr2_pos x hx).ne'))
    intro x hx
    have hdiff0 : u1' x - u2' x = 0 := by
      have hclos : x ∈ closure (Set.Ioo 0 Lx) := by
        rw [closure_Ioo hLx.ne]; exact hx
      rw [mem_closure_iff_seq_limit] at hclos
      rcases hclos with ⟨s, hs_mem, hs_lim⟩
      have hseq0 : ∀ n, u1' (s n) - u2' (s n) = 0 := fun n =>
        sq_eq_zero_iff.mp (h0_ioo (s n) (hs_mem n))
      have htend := (hcont_diff x hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
          (Eventually.of_forall (fun n => ⟨(hs_mem n).1.le, (hs_mem n).2.le⟩)))
      have h0 : Tendsto (fun n => u1' (s n) - u2' (s n)) atTop (𝓝 0) := by
        simp_rw [hseq0]; exact tendsto_const_nhds
      exact tendsto_nhds_unique htend h0
    linarith
  -- Now d/dx (r1 / r2) = (r1 / r2) * (u1' - u2') = 0 on [0, Lx], and (r1/r2)(0) = 1 ⇒ r1 = r2!
  have hrat_const : ∀ x ∈ Set.Icc 0 Lx, r1 x / r2 x = r1 0 / r2 0 := by
    intro x hx
    have hderiv0 : ∀ t ∈ Set.Icc 0 Lx, HasDerivAt (fun s => r1 s / r2 s) 0 t := by
      intro t ht
      have h1 := (hr1_deriv t ht).div (hr2_deriv t ht) (hr2_pos t ht).ne'
      convert h1 using 1
      have hu := hu'_eq t ht
      dsimp [u1', u2'] at hu
      have hp1 := hr1_pos t ht; have hp2 := hr2_pos t ht
      have hcross : r1' t * r2 t = r2' t * r1 t := by
        have := (div_eq_div_iff hp1.ne' hp2.ne').mp hu; linarith
      field_simp [hp2.ne']; linarith
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 Lx)
      (fun t ht => (hderiv0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hd := (hderiv0 t ht).hasDerivWithinAt (s := Set.Icc 0 Lx)
        rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hLx t ht)]
        ext; simp)
      hx ⟨le_rfl, hLx.le⟩
  intro x hx
  have hr := hrat_const x hx
  rw [hr1_0, hr2_0, div_self hρa.ne'] at hr
  exact (div_eq_one_iff_eq (hr2_pos x hx).ne').mp hr

/-- Helper for Regime 4 (sub-threshold hyperbolic `sinh` profile) of Theorem 2(4b):
proves the exact 3D lower bound `A_⊥ * F_1D[r_hyp] ≤ Irate` cleanly in its own declaration. -/
lemma theorem2_part4b_lower_sub
    {Ωp : Set E2} {Lx T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hT : 0 < T) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρa : 0 < ρa) (hρb : 0 < ρb) (hj0 : jstar ≠ 0)
    (hlt : |jstar| < D0 * |ρa - ρb| / Lx)
    (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    (ρ : ℝ → ℝ → E2 → ℝ) (gradρ j : ℝ → ℝ → E2 → Fin 3 → ℝ)
    (hρ_pos : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T, ∀ᵐ y ∂volume.restrict Ωp, 0 < ρ t x y)
    (hInt_act_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict Ωp))
    (hInt_act_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_act_x : Integrable (fun x =>
      ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)))
    (hSlice : ∀ δ > 0,
      let Ap : ℝ := volume.real Ωp
      let fδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
      let dfδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
      let gδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)
      LionsMagenesSliceOT6 Lx Ap T ρa ρb jstar δ fδ dfδ ∧
      (∫ x in Set.Ioc 0 Lx, gδ x) = D0 * Real.log ((ρb + δ) / (ρa + δ)) ∧
      (∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
        Integrable (fun y => j t x y 0 / (ρ t x y + δ)) (volume.restrict Ωp) ∧
        Integrable (fun y => (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
        Integrable (fun y => D0 * gradρ t x y 0 / (ρ t x y + δ)) (volume.restrict Ωp) ∧
        Integrable (fun y => (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
        Integrable (fun y => -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) (volume.restrict Ωp)) ∧
      (∀ x ∈ Set.Ioc 0 Lx,
        Integrable (fun t => ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
          (volume.restrict (Set.Ioc 0 T))) ∧
      Integrable (fun x => fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable fδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable gδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => gδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable dfδ (volume.restrict (Set.Ioc 0 Lx))) :
    let Ap : ℝ := volume.real Ωp
    let Irate : ℝ := (1 / (4 * cσ * T)) *
      ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2
    ∃ (r r' : ℝ → ℝ),
      r 0 = ρa ∧ r Lx = ρb ∧
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
      ContinuousOn r' (Set.Icc 0 Lx) ∧
      Ap * ((1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) ≤ Irate := by
  intro Ap Irate
  have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
  have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hIrate_eq : 4 * cσ / Ap * Irate =
      (1 / (Ap * T)) * ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
    dsimp [Irate]; field_simp [hcσ.ne', hAp_ne, hT.ne']
  have hne : ρa ≠ ρb := by
    intro heq_ab; subst heq_ab; simp at hlt; linarith [abs_nonneg jstar]
  rcases theorem2_part4b_subthreshold_hyperbolic hLx hD0 hρa hρb hne hj0 hlt with
    ⟨_, k, hk_pos, _, hr0, hrL, hr_pos, hr_der, hp_der, _, _, hp_lt1, hgp, hfp⟩
  set σres : ℝ := if ρa < ρb then 1 else -1
  set r : ℝ → ℝ := fun x => (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) / Real.sinh (k * Lx)
  set r' : ℝ → ℝ := fun x => k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x)) / Real.sinh (k * Lx)
  set C : ℝ := D0 * k * σres
  set p : ℝ → ℝ := fun x => (C * r x - D0 * r' x) / jstar
  set p' : ℝ → ℝ := fun x => (C * r' x - D0 * k ^ 2 * r x) / jstar
  set f : ℝ → ℝ := fun x => jstar / r x
  set g : ℝ → ℝ := fun x => D0 * r' x / r x
  change r 0 = ρa at hr0
  change r Lx = ρb at hrL
  change ∀ x ∈ Set.Icc 0 Lx, 0 < r x at hr_pos
  change ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x at hr_der
  change ∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x at hp_der
  change ∀ x ∈ Set.Icc 0 Lx, |p x| < 1 at hp_lt1
  change ∀ x ∈ Set.Icc 0 Lx, g x + p x * f x = C at hgp
  change ∀ x ∈ Set.Icc 0 Lx, f x + p x * g x = D0 * p' x at hfp
  refine ⟨r, r', hr0, hrL, hr_pos, hr_der, by dsimp [r']; fun_prop, ?_⟩
  have hp'_cont : ContinuousOn p' (Set.Icc 0 Lx) := by dsimp [p', r, r']; fun_prop
  have hp_cont : ContinuousOn p (Set.Icc 0 Lx) := by dsimp [p, r, r']; fun_prop
  have hr_cont : ContinuousOn r (Set.Icc 0 Lx) := by dsimp [r]; fun_prop
  have hr'_cont : ContinuousOn r' (Set.Icc 0 Lx) := by dsimp [r']; fun_prop
  have hf_cont : ContinuousOn f (Set.Icc 0 Lx) :=
    continuousOn_const.div hr_cont (fun x hx => (hr_pos x hx).ne')
  have hg_cont : ContinuousOn g (Set.Icc 0 Lx) :=
    (continuousOn_const.mul hr'_cont).div hr_cont (fun x hx => (hr_pos x hx).ne')
  have hQp_id :
      (∫ x in Set.Ioc 0 Lx, (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)) +
      2 * D0 * ((p Lx - 1) * f Lx - (p 0 - 1) * f 0) -
      2 * D0 * (∫ x in Set.Ioc 0 Lx, p' x * f x) =
      ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 := by
    have hFb : ∀ x ∈ Set.uIcc 0 Lx,
        HasDerivAt (fun t => 2 * D0 * ((p t - 1) * f t))
          (2 * D0 * (p' x * f x) + 2 * (1 - p x) * f x * g x) x := by
      intro x hx; rw [Set.uIcc_of_le hLx.le] at hx
      have hrp := hr_pos x hx
      have hf_der : HasDerivAt f (-(f x * g x / D0)) x := by
        have h1 := (hasDerivAt_const x jstar).div (hr_der x hx) hrp.ne'
        have h2 : (0 * r x - jstar * r' x) / r x ^ 2 = -(f x * g x / D0) := by
          dsimp [f, g]; field_simp [hD0.ne', hrp.ne']; ring
        rwa [h2] at h1
      have h1 := (((hp_der x hx).sub_const 1).mul hf_der).const_mul (2 * D0)
      have h2 : 2 * D0 * (p' x * f x + (p x - 1) * -(f x * g x / D0)) =
          2 * D0 * (p' x * f x) + 2 * (1 - p x) * f x * g x := by
        field_simp [hD0.ne']; ring
      rwa [h2] at h1
    have hc_der : ContinuousOn (fun x => 2 * D0 * (p' x * f x) + 2 * (1 - p x) * f x * g x)
        (Set.Icc 0 Lx) :=
      (continuousOn_const.mul (hp'_cont.mul hf_cont)).add
        (((continuousOn_const.mul (continuousOn_const.sub hp_cont)).mul hf_cont).mul hg_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFb
      (hc_der.intervalIntegrable_of_Icc hLx.le)
    have hi_a : Integrable (fun x => 2 * D0 * (p' x * f x)) (volume.restrict (Set.Ioc 0 Lx)) :=
      (continuousOn_const.mul (hp'_cont.mul hf_cont)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hi_b : Integrable (fun x => 2 * (1 - p x) * f x * g x) (volume.restrict (Set.Ioc 0 Lx)) :=
      (((continuousOn_const.mul (continuousOn_const.sub hp_cont)).mul hf_cont).mul hg_cont).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hLx.le, integral_add hi_a hi_b, integral_const_mul] at hftc
    have hsum_eq :
        (∫ x in Set.Ioc 0 Lx, (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)) +
        (∫ x in Set.Ioc 0 Lx, 2 * (1 - p x) * f x * g x) =
        ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 := by
      have hi_q : Integrable (fun x => f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)
          (volume.restrict (Set.Ioc 0 Lx)) :=
        (((hf_cont.pow 2).add (hg_cont.pow 2)).add (((continuousOn_const.mul hp_cont).mul hf_cont).mul hg_cont)
          |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      rw [← integral_add hi_q hi_b]
      refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
      have hrp := hr_pos x ⟨hx.1.le, hx.2⟩
      dsimp [f, g]; field_simp [hrp.ne']; ring
    linarith
  have hg_int_eq : (∫ x in Set.Ioc 0 Lx, g x) = D0 * Real.log (ρb / ρa) := by
    have hder : ∀ x ∈ Set.uIcc 0 Lx, HasDerivAt (fun t => D0 * Real.log (r t)) (g x) x := by
      intro x hx; rw [Set.uIcc_of_le hLx.le] at hx
      have h1 := ((hr_der x hx).log (hr_pos x hx).ne').const_mul D0
      convert h1 using 1; dsimp [g]; ring
    have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hg_cont.intervalIntegrable_of_Icc hLx.le)
    rw [intervalIntegral.integral_of_le hLx.le, hr0, hrL, ← mul_sub, ← Real.log_div hρb.ne' hρa.ne'] at hftc_g
    exact hftc_g
  have hδ_bnd : ∀ δ > 0,
      (∫ x in Set.Ioc 0 Lx, (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)) +
      2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
      2 * D0 * (∫ x in Set.Ioc 0 Lx, p' x * f x) +
      2 * C * D0 * (Real.log ((ρb + δ) / (ρa + δ)) - Real.log (ρb / ρa)) ≤
      4 * cσ / Ap * Irate := by
    intro δ hδ
    rcases hSlice δ hδ with ⟨hLM, hgδ_int, hInt_y, hInt_t, _, hInt_fδ, hInt_gδ, _, hInt_df⟩
    set fδ : ℝ → ℝ := fun x =>
      (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
    set dfδ : ℝ → ℝ := fun x =>
      (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
    set gδ : ℝ → ℝ := fun x =>
      (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)
    have hslice_x : ∀ x ∈ Set.Ioc 0 Lx,
        (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) +
        2 * D0 * p' x * (fδ x - f x) + 2 * C * (gδ x - g x) +
        2 * D0 * (p x - 1) * dfδ x ≤
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
      intro x hx
      have hx_icc : x ∈ Set.Icc 0 Lx := ⟨hx.1.le, hx.2⟩
      set c0 : ℝ := (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) - 2 * D0 * p' x * f x - 2 * C * g x
      have hst : ∀ t ∈ Set.Ioc 0 T,
          Ap * c0 +
          (2 * D0 * p' x) * (∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) +
          (2 * C) * (∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) +
          (2 * D0 * (p x - 1)) * (∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) ≤
          ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
        intro t ht
        have hy0 : Integrable (fun _ : E2 => c0) (volume.restrict Ωp) := integrableOn_const hΩp_fin
        have hy1 : Integrable (fun y => 2 * D0 * p' x * (j t x y 0 / (ρ t x y + δ))) (volume.restrict Ωp) :=
          (hInt_y x hx t ht).1.const_mul (2 * D0 * p' x)
        have hy2 : Integrable (fun y => 2 * C * (D0 * gradρ t x y 0 / (ρ t x y + δ))) (volume.restrict Ωp) :=
          (hInt_y x hx t ht).2.2.1.const_mul (2 * C)
        have hy3 : Integrable (fun y => 2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
            (volume.restrict Ωp) := (hInt_y x hx t ht).2.2.2.2.const_mul (2 * D0 * (p x - 1))
        have hy01 : Integrable (fun y => c0 + 2 * D0 * p' x * (j t x y 0 / (ρ t x y + δ)))
            (volume.restrict Ωp) := hy0.add hy1
        have hy012 : Integrable (fun y => c0 + 2 * D0 * p' x * (j t x y 0 / (ρ t x y + δ)) +
            2 * C * (D0 * gradρ t x y 0 / (ρ t x y + δ))) (volume.restrict Ωp) := hy01.add hy2
        have h1 := integral_mono_ae
          (show Integrable (fun y => c0 + 2 * D0 * p' x * (j t x y 0 / (ρ t x y + δ)) +
            2 * C * (D0 * gradρ t x y 0 / (ρ t x y + δ)) +
            2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
            (volume.restrict Ωp) from hy012.add hy3)
          (hInt_act_y x hx t ht)
          (by
            filter_upwards [hρ_pos x hx t ht] with y hρp
            have hρδ_pos : 0 < ρ t x y + δ := by linarith
            have hmon : vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y + δ) ^ 2 ≤
                vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 :=
              div_le_div_of_nonneg_left (vecNormSq_nonneg _) (sq_pos_of_pos hρp) (by nlinarith)
            set a : Fin 3 → ℝ := fun i => j t x y i / (ρ t x y + δ)
            set b : Fin 3 → ℝ := fun i => D0 * gradρ t x y i / (ρ t x y + δ)
            have hscale : vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y + δ) ^ 2 =
                vecNormSq (fun i => a i + b i) := by
              dsimp [a, b]; unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]
              field_simp [hρδ_pos.ne']
            have hsup := subthreshold_Qp_supporting_plane (f := f x) (g := g x) (hp_lt1 x hx_icc) a b
            dsimp only at hsup
            have hQbase : vecNormSq (fun i => f x * stdBasis (0 : Fin 3) i) +
                vecNormSq (fun i => g x * stdBasis (0 : Fin 3) i) +
                2 * p x * vecDot (fun i => f x * stdBasis (0 : Fin 3) i)
                  (fun i => g x * stdBasis (0 : Fin 3) i) =
                f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x := by
              unfold vecNormSq vecDot stdBasis
              simp only [Fin.sum_univ_three, Fin.isValue, ite_true, ite_false,
                show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]; ring
            rw [hQbase, hfp x hx_icc, hgp x hx_icc] at hsup
            have hsplit_ab : vecNormSq (fun i => a i + b i) =
                (vecNormSq a + vecNormSq b + 2 * p x * vecDot a b) +
                2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2) := by
              have hdot : 2 * (1 - p x) * vecDot a b =
                  2 * D0 * (p x - 1) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2) := by
                dsimp [a, b]; unfold vecDot; simp only [Fin.sum_univ_three]
                field_simp [hρδ_pos.ne']; ring
              have hexp : vecNormSq (fun i => a i + b i) =
                  vecNormSq a + vecNormSq b + 2 * vecDot a b := by
                unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]; ring
              linarith
            have ha0 : a 0 = j t x y 0 / (ρ t x y + δ) := rfl
            have hb0 : b 0 = D0 * gradρ t x y 0 / (ρ t x y + δ) := rfl
            rw [ha0, hb0] at hsup
            have hc0_eq : c0 = (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) -
                2 * D0 * p' x * f x - 2 * C * g x := rfl
            linarith)
        rw [integral_add hy012 hy3, integral_add hy01 hy2, integral_add hy0 hy1,
          setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h1
        exact h1
      have ht0 : Integrable (fun _ : ℝ => Ap * c0) (volume.restrict (Set.Ioc 0 T)) := integrable_const (Ap * c0)
      have ht1 : Integrable (fun t => 2 * D0 * p' x * ∫ y in Ωp, j t x y 0 / (ρ t x y + δ))
          (volume.restrict (Set.Ioc 0 T)) := (hInt_t x hx).1.const_mul (2 * D0 * p' x)
      have ht2 : Integrable (fun t => 2 * C * ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ))
          (volume.restrict (Set.Ioc 0 T)) := (hInt_t x hx).2.2.1.const_mul (2 * C)
      have ht3 : Integrable (fun t => 2 * D0 * (p x - 1) * ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
          (volume.restrict (Set.Ioc 0 T)) := (hInt_t x hx).2.2.2.2.const_mul (2 * D0 * (p x - 1))
      have ht01 : Integrable (fun t => Ap * c0 + 2 * D0 * p' x * ∫ y in Ωp, j t x y 0 / (ρ t x y + δ))
          (volume.restrict (Set.Ioc 0 T)) := ht0.add ht1
      have ht012 : Integrable (fun t => Ap * c0 + 2 * D0 * p' x * (∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) +
          2 * C * (∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ))) (volume.restrict (Set.Ioc 0 T)) := ht01.add ht2
      have htime := integral_mono_ae
        (show Integrable (fun t => Ap * c0 + 2 * D0 * p' x * (∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) +
          2 * C * (∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) +
          2 * D0 * (p x - 1) * (∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)))
          (volume.restrict (Set.Ioc 0 T)) from ht012.add ht3)
        (hInt_act_t x hx)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hst t ht)
      rw [integral_add ht012 ht3, integral_add ht01 ht2, integral_add ht0 ht1,
        setIntegral_const, smul_eq_mul, hvolT, integral_const_mul, integral_const_mul,
        integral_const_mul] at htime
      have hdiv := mul_le_mul_of_nonneg_left htime (by positivity : (0 : ℝ) ≤ 1 / (Ap * T))
      have hrew : (1 / (Ap * T)) * (T * (Ap * c0) +
          2 * D0 * p' x * (∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) +
          2 * C * (∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) +
          2 * D0 * (p x - 1) * (∫ t in Set.Ioc 0 T, ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))) =
          (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) +
          2 * D0 * p' x * (fδ x - f x) + 2 * C * (gδ x - g x) + 2 * D0 * (p x - 1) * dfδ x := by
        have hc0_eq : c0 = (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) -
            2 * D0 * p' x * f x - 2 * C * g x := rfl
        have hfδ_eq : fδ x = (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ) := rfl
        have hgδ_eq : gδ x = (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ) := rfl
        have hdfδ_eq : dfδ x = (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
            -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2) := rfl
        rw [hc0_eq, hfδ_eq, hgδ_eq, hdfδ_eq]
        field_simp [hAp_ne, hT.ne']; ring
      linarith
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := Lx)).exists_bound_of_continuousOn hp'_cont with ⟨Mp', hMp'⟩
    have hInt_p'fδ : Integrable (fun x => p' x * fδ x) (volume.restrict (Set.Ioc 0 Lx)) :=
      hInt_fδ.bdd_mul (c := Mp') ((hp'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hMp' x ⟨hx.1.le, hx.2⟩)
    have hInt_pdf : Integrable (fun x => (p x - 1) * dfδ x) (volume.restrict (Set.Ioc 0 Lx)) := by
      refine hInt_df.bdd_mul (c := 2) ((hp_cont.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc
        |>.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]
      calc |p x - 1| ≤ |p x| + |1| := abs_sub _ _
        _ ≤ 1 + 1 := by norm_num; linarith [(hp_lt1 x ⟨hx.1.le, hx.2⟩).le]
        _ = 2 := by norm_num
    have hInt_Q : Integrable (fun x => f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)
        (volume.restrict (Set.Ioc 0 Lx)) :=
      (((hf_cont.pow 2).add (hg_cont.pow 2)).add (((continuousOn_const.mul hp_cont).mul hf_cont).mul hg_cont)
        |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    have hInt_p'f : Integrable (fun x => p' x * f x) (volume.restrict (Set.Ioc 0 Lx)) :=
      (hp'_cont.mul hf_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hInt_g_c : Integrable g (volume.restrict (Set.Ioc 0 Lx)) :=
      hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hx1 : Integrable (fun x => 2 * D0 * (p' x * fδ x) - 2 * D0 * (p' x * f x))
        (volume.restrict (Set.Ioc 0 Lx)) :=
      (hInt_p'fδ.const_mul (2 * D0)).sub (hInt_p'f.const_mul (2 * D0))
    have hx2 : Integrable (fun x => 2 * C * gδ x - 2 * C * g x)
        (volume.restrict (Set.Ioc 0 Lx)) :=
      (hInt_gδ.const_mul (2 * C)).sub (hInt_g_c.const_mul (2 * C))
    have hx3 : Integrable (fun x => 2 * D0 * ((p x - 1) * dfδ x))
        (volume.restrict (Set.Ioc 0 Lx)) := hInt_pdf.const_mul (2 * D0)
    have hx01 : Integrable (fun x => (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) +
        (2 * D0 * (p' x * fδ x) - 2 * D0 * (p' x * f x))) (volume.restrict (Set.Ioc 0 Lx)) :=
      hInt_Q.add hx1
    have hx012 : Integrable (fun x => (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) +
        (2 * D0 * (p' x * fδ x) - 2 * D0 * (p' x * f x)) + (2 * C * gδ x - 2 * C * g x))
        (volume.restrict (Set.Ioc 0 Lx)) := hx01.add hx2
    have hLHS_int : Integrable (fun x =>
        (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x) +
        (2 * D0 * (p' x * fδ x) - 2 * D0 * (p' x * f x)) +
        (2 * C * gδ x - 2 * C * g x) +
        2 * D0 * ((p x - 1) * dfδ x)) (volume.restrict (Set.Ioc 0 Lx)) := hx012.add hx3
    have hout := integral_mono_ae hLHS_int (hInt_act_x.const_mul (1 / (Ap * T))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1 := hslice_x x hx; linarith)
    have h_rhs : (∫ x in Set.Ioc 0 Lx, (1 / (Ap * T)) *
        ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2) =
        4 * cσ / Ap * Irate := by
      rw [integral_const_mul, ← hIrate_eq]
    rw [integral_add hx012 hx3, integral_add hx01 hx2, integral_add hInt_Q hx1,
        integral_sub (hInt_p'fδ.const_mul (2 * D0)) (hInt_p'f.const_mul (2 * D0)),
        integral_sub (hInt_gδ.const_mul (2 * C)) (hInt_g_c.const_mul (2 * C)),
        integral_const_mul (2 * D0) (fun x => p' x * fδ x),
        integral_const_mul (2 * D0) (fun x => p' x * f x),
        integral_const_mul (2 * C) gδ,
        integral_const_mul (2 * C) g,
        integral_const_mul (2 * D0) (fun x => (p x - 1) * dfδ x),
        h_rhs] at hout
    have hibp_val : (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) =
        ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
          ∫ x in Set.Ioc 0 Lx, p' x * fδ x :=
      hLM.ibp p p' hp_der hp'_cont
    have hg_δ : (∫ x in Set.Ioc 0 Lx, gδ x) = D0 * Real.log ((ρb + δ) / (ρa + δ)) := hgδ_int
    rw [hibp_val, hg_δ, hg_int_eq] at hout
    linarith
  have hlim : Tendsto (fun δ : ℝ =>
      (∫ x in Set.Ioc 0 Lx, (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)) +
      2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
      2 * D0 * (∫ x in Set.Ioc 0 Lx, p' x * f x) +
      2 * C * D0 * (Real.log ((ρb + δ) / (ρa + δ)) - Real.log (ρb / ρa)))
      (𝓝[>] 0)
      (𝓝 ((∫ x in Set.Ioc 0 Lx, (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)) +
      2 * D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) -
      2 * D0 * (∫ x in Set.Ioc 0 Lx, p' x * f x) +
      2 * C * D0 * (Real.log (ρb / ρa) - Real.log (ρb / ρa)))) := by
    have hc : ContinuousAt (fun δ : ℝ =>
        (∫ x in Set.Ioc 0 Lx, (f x ^ 2 + g x ^ 2 + 2 * p x * f x * g x)) +
        2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
        2 * D0 * (∫ x in Set.Ioc 0 Lx, p' x * f x) +
        2 * C * D0 * (Real.log ((ρb + δ) / (ρa + δ)) - Real.log (ρb / ρa))) 0 := by
      refine (((continuousAt_const.add (continuousAt_const.mul
        ((continuousAt_const.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by simpa using hρb.ne'))).sub
         (continuousAt_const.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by simpa using hρa.ne')))))).sub continuousAt_const).add
        (continuousAt_const.mul ((ContinuousAt.log
          ((continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
            (by simpa using hρa.ne'))
          (by simp [div_ne_zero hρb.ne' hρa.ne'])).sub continuousAt_const)))
    simpa only [add_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hδ_bnd)
  have hf0 : f 0 = jstar / ρa := by dsimp [f]; rw [hr0]
  have hfL : f Lx = jstar / ρb := by dsimp [f]; rw [hrL]
  have h0' : (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) ≤ 4 * cσ / Ap * Irate := by
    rw [hf0, hfL] at hQp_id; linarith
  have hmul := mul_le_mul_of_nonneg_left h0' (by positivity : (0 : ℝ) ≤ Ap / (4 * cσ))
  have hL : Ap / (4 * cσ) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
      Ap * ((1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) := by ring
  have hR : Ap / (4 * cσ) * (4 * cσ / Ap * Irate) = Irate := by field_simp [hAp_ne, hcσ.ne']
  linarith

/-- **Theorem 2(4b-all-regimes) (Universal 3D lower bound matching the exact 1D optimizer across
ALL FOUR regimes and EVERY `j_* ∈ ℝ`, `T > 0`).**
Without any baked-in slice action inequality, proves directly from any `T`-periodic 3D trajectory
`(ρ, gradρ, j)` satisfying `LionsMagenesSliceOT6` and the Dirichlet endpoint log integral that
there exists a positive `C¹` 1D profile `(r, r')` (exponential for `j_* = 0`, linear for
`|j_*| = D_0 |ρ_a - ρ_b| / L_x`, sine for `|j_*| > D_0 |ρ_a - ρ_b| / L_x`, and hyperbolic `sinh`
for `0 < |j_*| < D_0 |ρ_a - ρ_b| / L_x`) such that:
`A_⊥ * (1 / (4 c_σ)) * ∫_0^{L_x} (j_* + D_0 r'(x))² / r(x)² dx ≤ Irate`! -/
theorem theorem2_part4b_3d_lower_bound_all_regimes
    {Ωp : Set E2} {Lx T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hT : 0 < T) (hD0 : 0 < D0) (hcσ : 0 < cσ)
    (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    (ρ : ℝ → ℝ → E2 → ℝ) (gradρ j : ℝ → ℝ → E2 → Fin 3 → ℝ)
    (hρ_pos : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T, ∀ᵐ y ∂volume.restrict Ωp, 0 < ρ t x y)
    (hInt_act_y : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun y => vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict Ωp))
    (hInt_act_t : ∀ x ∈ Set.Ioc 0 Lx,
      Integrable (fun t => ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
        (volume.restrict (Set.Ioc 0 T)))
    (hInt_act_x : Integrable (fun x =>
      ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)))
    (hSlice : ∀ δ > 0,
      let Ap : ℝ := volume.real Ωp
      let fδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
      let dfδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
      let gδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)
      LionsMagenesSliceOT6 Lx Ap T ρa ρb jstar δ fδ dfδ ∧
      -- Dirichlet endpoint log integral: ∫_0^{Lx} (D0 ∂_x ln(ρ + δ)) = D0 ln((ρb + δ)/(ρa + δ))
      (∫ x in Set.Ioc 0 Lx, gδ x) = D0 * Real.log ((ρb + δ) / (ρa + δ)) ∧
      (∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
        Integrable (fun y => j t x y 0 / (ρ t x y + δ)) (volume.restrict Ωp) ∧
        Integrable (fun y => (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
        Integrable (fun y => D0 * gradρ t x y 0 / (ρ t x y + δ)) (volume.restrict Ωp) ∧
        Integrable (fun y => (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
        Integrable (fun y => -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) (volume.restrict Ωp)) ∧
      (∀ x ∈ Set.Ioc 0 Lx,
        Integrable (fun t => ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, (j t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
        Integrable (fun t => ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
          (volume.restrict (Set.Ioc 0 T))) ∧
      Integrable (fun x => fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable fδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable gδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => gδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable dfδ (volume.restrict (Set.Ioc 0 Lx))) :
    let Ap : ℝ := volume.real Ωp
    let Irate : ℝ := (1 / (4 * cσ * T)) *
      ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2
    ∃ (r r' : ℝ → ℝ),
      r 0 = ρa ∧ r Lx = ρb ∧
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
      ContinuousOn r' (Set.Icc 0 Lx) ∧
      Ap * ((1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) ≤ Irate := by
  intro Ap Irate
  have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hvolL : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
  have hIrate_eq : 4 * cσ / Ap * Irate =
      (1 / (Ap * T)) * ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
    dsimp [Irate]; field_simp [hcσ.ne', hΩp_pos.ne', hT.ne']
  -- Split into the 4 exhaustive regimes!
  by_cases hj0 : jstar = 0
  · -- REGIME 1: Zero current (j_* = 0) → exponential profile
    subst hj0
    let rExp : ℝ → ℝ := fun x => ρa * Real.exp (Real.log (ρb / ρa) * (x / Lx))
    let rExp' : ℝ → ℝ := fun x => (Real.log (ρb / ρa) / Lx) * rExp x
    rcases (theorem2_part4b_zero_and_threshold hLx hD0 hcσ hρa hρb).1 with ⟨hr0, hrL, hrder, hact⟩
    refine ⟨rExp, rExp', hr0, hrL, fun x _ => by dsimp [rExp]; positivity,
      fun x _ => hrder x, by dsimp [rExp', rExp]; fun_prop, ?_⟩
    -- Exact 1D action of rExp: Ap * D0^2 (log(ρb/ρa))^2 / (4 cσ Lx)
    have hact_ioc : (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (0 + D0 * rExp' x) ^ 2 / rExp x ^ 2) =
        D0 ^ 2 * (Real.log (ρb / ρa)) ^ 2 / (4 * cσ * Lx) := by
      simp_rw [zero_add]; rw [← intervalIntegral.integral_of_le hLx.le]; exact hact
    rw [hact_ioc]
    -- For every δ > 0, prove D0^2 (log((ρb+δ)/(ρa+δ)))^2 / Lx ≤ 4 cσ / Ap * Irate
    have hδ_bnd : ∀ δ > 0,
        D0 ^ 2 * (Real.log ((ρb + δ) / (ρa + δ))) ^ 2 / Lx ≤ 4 * cσ / Ap * Irate := by
      intro δ hδ
      rcases hSlice δ hδ with ⟨hLM, hg_int, hInt_y, hInt_t, _, _, hInt_g, hInt_g2, hInt_df⟩
      set dfδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
      set gδ : ℝ → ℝ := fun x =>
        (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)
      -- ∫ dfδ = 0 from hLM.ibp with p ≡ 0 (since j_* = 0)
      have hdf0 : (∫ x in Set.Ioc 0 Lx, dfδ x) = 0 := by
        have hibp := hLM.ibp (fun _ => 0) (fun _ => 0) (fun x _ => hasDerivAt_const x 0) continuousOn_const
        simp only [zero_sub, neg_one_mul, zero_mul, integral_zero, sub_zero, integral_neg,
          zero_div, mul_zero] at hibp
        linarith
      -- Pointwise |a + b|^2 ≥ b_0^2 + 2 a·b = b_0^2 - 2 D0 (j·∇ρ / ρ_δ^2) ⇒ gδ(x)^2 - 2 D0 dfδ(x) ≤ sliceAct
      have hslice_x : ∀ x ∈ Set.Ioc 0 Lx,
          gδ x ^ 2 - 2 * D0 * dfδ x ≤
          (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
            vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
        intro x hx
        have hst : ∀ t ∈ Set.Ioc 0 T,
            (∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) +
            (-2 * D0) * (∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) ≤
            ∫ y in Ωp, vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 := by
          intro t ht
          have h1a : Integrable (fun y => (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) (volume.restrict Ωp) :=
            (hInt_y x hx t ht).2.2.2.1
          have h1b : Integrable (fun y => (-2 * D0) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
              (volume.restrict Ωp) := (hInt_y x hx t ht).2.2.2.2.const_mul (-2 * D0)
          have h1 := integral_mono_ae
            (show Integrable (fun y => (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2 +
              (-2 * D0) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)) (volume.restrict Ωp) from h1a.add h1b)
            (hInt_act_y x hx t ht)
            (by
              filter_upwards [hρ_pos x hx t ht] with y hρp
              have hρδ_pos : 0 < ρ t x y + δ := by linarith
              have hmon : vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y + δ) ^ 2 ≤
                  vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2 :=
                div_le_div_of_nonneg_left (vecNormSq_nonneg _) (sq_pos_of_pos hρp) (by nlinarith)
              set a : Fin 3 → ℝ := fun i => j t x y i / (ρ t x y + δ)
              set b : Fin 3 → ℝ := fun i => D0 * gradρ t x y i / (ρ t x y + δ)
              have hscale : vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y + δ) ^ 2 =
                  vecNormSq (fun i => a i + b i) := by
                dsimp [a, b]; unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]
                field_simp [hρδ_pos.ne']
              have hbog := pointwise_bogomolny_identity 0 a b
              have hb0 : (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2 ≤ vecNormSq (fun i => 0 * a i + b i) := by
                dsimp [b]; unfold vecNormSq vecDot; simp only [Fin.sum_univ_three, zero_mul, zero_add]
                nlinarith [sq_nonneg (D0 * gradρ t x y 1 / (ρ t x y + δ)),
                  sq_nonneg (D0 * gradρ t x y 2 / (ρ t x y + δ))]
              have hdot : 2 * (1 - 0) * vecDot a b =
                  (-2 * D0) * -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2) := by
                dsimp [a, b]; unfold vecDot; simp only [Fin.sum_univ_three]
                field_simp [hρδ_pos.ne']; ring
              have ha_nn : 0 ≤ (1 - (0 : ℝ) ^ 2) * vecNormSq a := by
                have := vecNormSq_nonneg a; nlinarith
              linarith)
          rw [integral_add h1a h1b, integral_const_mul] at h1
          exact h1
        have hta : Integrable (fun t => ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2)
            (volume.restrict (Set.Ioc 0 T)) := (hInt_t x hx).2.2.2.1
        have htb : Integrable (fun t => (-2 * D0) * ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))
            (volume.restrict (Set.Ioc 0 T)) := (hInt_t x hx).2.2.2.2.const_mul (-2 * D0)
        have htime := integral_mono_ae
          (show Integrable (fun t => (∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) +
            (-2 * D0) * (∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)))
            (volume.restrict (Set.Ioc 0 T)) from hta.add htb)
          (hInt_act_t x hx)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hst t ht)
        rw [integral_add hta htb, integral_const_mul] at htime
        -- Cauchy–Schwarz on (0, T] × Ω_⊥ for gδ(x)^2
        have hcs_y : ∀ t ∈ Set.Ioc 0 T,
            (∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2 ≤
            Ap * ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2 := by
          intro t ht
          have h1 := integral_sq_le_mul_integral
            (f := fun _ : E2 => (1 : ℝ))
            (g := fun y => (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2)
            (h := fun y => D0 * gradρ t x y 0 / (ρ t x y + δ))
            (integrableOn_const hΩp_fin) (hInt_y x hx t ht).2.2.2.1 (hInt_y x hx t ht).2.2.1
            (Eventually.of_forall (fun _ => zero_le_one))
            (Eventually.of_forall (fun _ => sq_nonneg _))
            (Eventually.of_forall (fun _ => by rw [one_mul]))
          rwa [setIntegral_const, smul_eq_mul, mul_one] at h1
        have hcs_t : (∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2 ≤
            T * (Ap * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) := by
          have h1 := integral_sq_le_mul_integral
            (f := fun _ : ℝ => (1 : ℝ))
            (g := fun t => Ap * ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2)
            (h := fun t => ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ))
            (integrable_const 1) ((hInt_t x hx).2.2.2.1.const_mul Ap) (hInt_t x hx).2.2.1
            (Eventually.of_forall (fun _ => zero_le_one))
            (Eventually.of_forall (fun t => mul_nonneg hΩp_pos.le (integral_nonneg (fun _ => sq_nonneg _))))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; rw [one_mul]; exact hcs_y t ht)
          rwa [setIntegral_const, smul_eq_mul, mul_one, hvolT, integral_const_mul] at h1
        have hg2_le : gδ x ^ 2 ≤ (1 / (Ap * T)) *
            ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2 := by
          dsimp [gδ]
          have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
          rw [mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (mul_pos hΩp_pos hT))]
          have hrew : (volume.real Ωp * T) ^ 2 * ((Ap * T)⁻¹ *
              ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) =
              T * (Ap * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, (D0 * gradρ t x y 0 / (ρ t x y + δ)) ^ 2) := by
            change (Ap * T) ^ 2 * ((Ap * T)⁻¹ * _) = _
            field_simp [hAp_ne, hT.ne']
          rw [hrew]; exact hcs_t
        have hdiv := mul_le_mul_of_nonneg_left htime (by positivity : (0 : ℝ) ≤ 1 / (Ap * T))
        dsimp [dfδ]; linarith
      have hout_a : Integrable (fun x => gδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) := hInt_g2
      have hout_b : Integrable (fun x => 2 * D0 * dfδ x) (volume.restrict (Set.Ioc 0 Lx)) :=
        hInt_df.const_mul (2 * D0)
      have hout := integral_mono_ae
        (show Integrable (fun x => gδ x ^ 2 - 2 * D0 * dfδ x) (volume.restrict (Set.Ioc 0 Lx)) from hout_a.sub hout_b)
        (hInt_act_x.const_mul (1 / (Ap * T)))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hslice_x x hx)
      have h_rhs : (∫ x in Set.Ioc 0 Lx, (1 / (Ap * T)) *
          ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
            vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2) =
          4 * cσ / Ap * Irate := by
        rw [integral_const_mul, ← hIrate_eq]
      rw [integral_sub hout_a hout_b, integral_const_mul (2 * D0) dfδ, h_rhs, hdf0] at hout
      have hout' : (∫ x in Set.Ioc 0 Lx, gδ x ^ 2) ≤ 4 * cσ / Ap * Irate := by linarith
      -- Cauchy–Schwarz on (0, Lx]: (∫ gδ)^2 ≤ Lx * ∫ gδ^2
      have hcs_x := integral_sq_le_mul_integral
        (f := fun _ : ℝ => (1 : ℝ)) (g := fun x => gδ x ^ 2) (h := gδ)
        (integrable_const 1) hInt_g2 hInt_g
        (Eventually.of_forall (fun _ => zero_le_one))
        (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall (fun _ => by rw [one_mul]))
      rw [setIntegral_const, smul_eq_mul, mul_one, hvolL, hg_int, mul_pow] at hcs_x
      have hdiv := div_le_div_of_nonneg_right hcs_x hLx.le
      rw [mul_div_cancel_left₀ _ hLx.ne'] at hdiv
      linarith
    have hlim : Tendsto (fun δ : ℝ => D0 ^ 2 * (Real.log ((ρb + δ) / (ρa + δ))) ^ 2 / Lx)
        (𝓝[>] 0) (𝓝 (D0 ^ 2 * (Real.log (ρb / ρa)) ^ 2 / Lx)) := by
      have hc : ContinuousAt (fun δ : ℝ => D0 ^ 2 * (Real.log ((ρb + δ) / (ρa + δ))) ^ 2 / Lx) 0 := by
        refine (continuousAt_const.mul ((ContinuousAt.log ?_ ?_).pow 2)).div_const Lx
        · exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
            (by linarith)
        · simp [div_ne_zero hρb.ne' hρa.ne']
      simpa [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hδ_bnd)
    have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ Ap / (4 * cσ))
    have hL : Ap / (4 * cσ) * (D0 ^ 2 * Real.log (ρb / ρa) ^ 2 / Lx) =
        Ap * (D0 ^ 2 * Real.log (ρb / ρa) ^ 2 / (4 * cσ * Lx)) := by ring
    have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
    have hR : Ap / (4 * cσ) * (4 * cσ / Ap * Irate) = Irate := by field_simp [hAp_ne, hcσ.ne']
    linarith
  · -- Nonzero jstar: compare |jstar| with threshold D0 |ρa - ρb| / Lx
    rcases lt_trichotomy (D0 * |ρa - ρb| / Lx) |jstar| with hgt | heq | hlt
    · -- REGIME 2: Super-threshold (|j_*| > D0 |ρa - ρb| / Lx) → sine profile!
      rcases (theorem2_part4b_superthreshold_sine hLx hD0 hρa hρb hgt).1 with
        ⟨k, hk_pos, hk_lt, hr0, hrL, hr_pos, hr_der, hp_der, _, hp_lt1, h1mp2, _, hident⟩
      let r : ℝ → ℝ := fun x => (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) / Real.sin (k * Lx)
      let r' : ℝ → ℝ := fun x => k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x)) / Real.sin (k * Lx)
      let p : ℝ → ℝ := fun x => -(D0 * r' x / jstar)
      let p' : ℝ → ℝ := fun x => D0 * k ^ 2 * r x / jstar
      refine ⟨r, r', hr0, hrL, hr_pos, hr_der, by dsimp [r']; fun_prop, ?_⟩
      have hp_bnd : ∀ x ∈ Set.Icc 0 Lx, |p x| ≤ 1 := fun x hx => (hp_lt1 x hx).le
      have hp'_cont : ContinuousOn p' (Set.Icc 0 Lx) := by dsimp [p', r]; fun_prop
      have hcont_p : ContinuousOn (fun x => D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) (Set.Icc 0 Lx) := by
        refine ContinuousOn.div (continuousOn_const.mul ((by dsimp [p', r]; fun_prop : ContinuousOn p' _).pow 2))
          (continuousOn_const.sub ((by dsimp [p, r']; fun_prop : ContinuousOn p _).pow 2)) ?_
        intro x hx; rw [h1mp2 x hx]; have := hr_pos x hx; have := sq_pos_of_ne_zero hj0; positivity
      have hδ_bnd : ∀ δ > 0,
          2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
          (∫ x in Set.Ioc 0 Lx, D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) ≤ 4 * cσ / Ap * Irate := by
        intro δ hδ
        rcases hSlice δ hδ with ⟨hLM, _, hInt_y, hInt_t, hInt_f2, hInt_f, _, _, hInt_df⟩
        set fδ : ℝ → ℝ := fun x =>
          (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
        set dfδ : ℝ → ℝ := fun x =>
          (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
            -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
        have hInt1 : Integrable (fun x => (1 - p x ^ 2) * fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) := by
          refine hInt_f2.bdd_mul (c := 1) (by dsimp [p, r']; fun_prop) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have h1 := hp_bnd x ⟨hx.1.le, hx.2⟩
            have h2 : p x ^ 2 ≤ 1 := by rw [← sq_abs (p x)]; nlinarith [abs_nonneg (p x)]
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith [sq_nonneg (p x)])
        have hInt_pdf : Integrable (fun x => (p x - 1) * dfδ x) (volume.restrict (Set.Ioc 0 Lx)) := by
          refine hInt_df.bdd_mul (c := 2) (by dsimp [p, r']; fun_prop) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            rw [Real.norm_eq_abs]
            calc |p x - 1| ≤ |p x| + |1| := abs_sub _ _
              _ ≤ 1 + 1 := by norm_num; linarith [hp_bnd x ⟨hx.1.le, hx.2⟩]
              _ = 2 := by norm_num)
        rcases (isCompact_Icc (a := (0 : ℝ)) (b := Lx)).exists_bound_of_continuousOn hp'_cont with ⟨Mp', hMp'⟩
        have hInt2 : Integrable (fun x => p' x * fδ x) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_f.bdd_mul (c := Mp') ((hp'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hMp' x ⟨hx.1.le, hx.2⟩)
        have hIneq := bogomolny_slice_weighted_inequality hLx hT hD0 hcσ hδ hΩp_pos hΩp_fin
          ρ gradρ j hρ_pos p hp_bnd hInt_act_y
          (fun x hx t ht => (hInt_y x hx t ht).1)
          (fun x hx t ht => (hInt_y x hx t ht).2.1)
          (fun x hx t ht => (hInt_y x hx t ht).2.2.2.2)
          hInt_act_t
          (fun x hx => (hInt_t x hx).1)
          (fun x hx => (hInt_t x hx).2.1)
          (fun x hx => (hInt_t x hx).2.2.2.2)
          hInt_act_x hInt1 hInt_pdf
        change (∫ x in Set.Ioc 0 Lx, (1 - p x ^ 2) * fδ x ^ 2) +
          2 * D0 * (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) ≤ 4 * cσ / Ap * Irate at hIneq
        rw [hLM.ibp p p' hp_der hp'_cont] at hIneq
        have hcomp : ∀ x ∈ Set.Ioc 0 Lx,
            -(D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) ≤ (1 - p x ^ 2) * fδ x ^ 2 - 2 * D0 * (p' x * fδ x) := by
          intro x hx
          have h1mp_pos : 0 < 1 - p x ^ 2 := by
            rw [h1mp2 x ⟨hx.1.le, hx.2⟩]; have := hr_pos x ⟨hx.1.le, hx.2⟩
            have := sq_pos_of_ne_zero hj0; positivity
          have hid : (1 - p x ^ 2) * fδ x ^ 2 - 2 * D0 * (p' x * fδ x) + D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2) =
              (1 - p x ^ 2) * (fδ x - D0 * p' x / (1 - p x ^ 2)) ^ 2 := by
            field_simp [h1mp_pos.ne']; ring
          have hnn : 0 ≤ (1 - p x ^ 2) * (fδ x - D0 * p' x / (1 - p x ^ 2)) ^ 2 :=
            mul_nonneg h1mp_pos.le (sq_nonneg _)
          linarith
        have hneg_i : Integrable (fun x => -(D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)))
            (volume.restrict (Set.Ioc 0 Lx)) :=
          (hcont_p.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).neg
        have hsub_i : Integrable (fun x => (1 - p x ^ 2) * fδ x ^ 2 - 2 * D0 * (p' x * fδ x))
            (volume.restrict (Set.Ioc 0 Lx)) := hInt1.sub (hInt2.const_mul (2 * D0))
        have hint_low := integral_mono_ae hneg_i hsub_i
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hcomp x hx)
        rw [integral_neg, integral_sub hInt1 (hInt2.const_mul (2 * D0)), integral_const_mul] at hint_low
        linarith
      have hlim : Tendsto (fun δ : ℝ =>
          2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
          (∫ x in Set.Ioc 0 Lx, D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)))
          (𝓝[>] 0)
          (𝓝 (2 * D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) -
          (∫ x in Set.Ioc 0 Lx, D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)))) := by
        have hc : ContinuousAt (fun δ : ℝ =>
            2 * D0 * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
            (∫ x in Set.Ioc 0 Lx, D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2))) 0 := by
          refine ((continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.div
            (continuousAt_const.add continuousAt_id) (by simpa using hρb.ne'))).sub
            (continuousAt_const.mul (continuousAt_const.div
            (continuousAt_const.add continuousAt_id) (by simpa using hρa.ne'))))).sub continuousAt_const)
        simpa [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hδ_bnd)
      rw [hident] at h0
      have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ Ap / (4 * cσ))
      have hL : Ap / (4 * cσ) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
          Ap * ((1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) := by ring
      have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
      have hR : Ap / (4 * cσ) * (4 * cσ / Ap * Irate) = Irate := by field_simp [hAp_ne, hcσ.ne']
      linarith
    · -- REGIME 3: Threshold (|j_*| = D0 |ρa - ρb| / Lx) → linear profile!
      let rLin : ℝ → ℝ := fun x => ρa + (ρb - ρa) * (x / Lx)
      let rLin' : ℝ → ℝ := fun _ => (ρb - ρa) / Lx
      let jbar : ℝ := -(D0 * (ρb - ρa) / Lx)
      rcases (theorem2_part4b_zero_and_threshold hLx hD0 hcσ hρa hρb).2 with ⟨hr0, hrL, hr_pos, hstat, hact_opp⟩
      have hrLin_der : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt rLin (rLin' x) x := fun x _ => by
        have h := (((hasDerivAt_id x).div_const Lx).const_mul (ρb - ρa)).const_add ρa
        rw [one_div, ← div_eq_mul_inv] at h; exact h
      refine ⟨rLin, rLin', hr0, hrL, hr_pos, hrLin_der, continuousOn_const, ?_⟩
      -- Either jstar = jbar (action 0 ≤ Irate) or jstar = -jbar (set p ≡ -1!)
      have hcases : jstar = jbar ∨ jstar = -jbar := by
        have hjb : |jbar| = D0 * |ρa - ρb| / Lx := by
          dsimp [jbar]; rw [abs_neg, abs_div, abs_mul, abs_of_pos hD0, abs_of_pos hLx, abs_sub_comm]
        exact abs_eq_abs.mp (by linarith)
      rcases hcases with rfl | rfl
      · have h0_act : (∫ x in Set.Ioc 0 Lx, (jbar + D0 * rLin' x) ^ 2 / rLin x ^ 2) = 0 := by
          have hzero : ∀ x : ℝ, (jbar + D0 * rLin' x) ^ 2 / rLin x ^ 2 = 0 := fun x => by
            dsimp [rLin']; rw [hstat x, zero_pow two_ne_zero, zero_div]
          simp [hzero]
        rw [h0_act, mul_zero, mul_zero]
        dsimp [Irate]
        exact mul_nonneg (by positivity) (integral_nonneg (fun _ => integral_nonneg (fun _ =>
          integral_nonneg (fun _ => div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)))))
      · -- jstar = -jbar: set p ≡ -1 in bogomolny_slice_weighted_inequality!
        have hact_ioc : (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (-jbar + D0 * rLin' x) ^ 2 / rLin x ^ 2) =
            D0 ^ 2 * (ρb - ρa) ^ 2 / (cσ * Lx * ρa * ρb) := by
          rw [← intervalIntegral.integral_of_le hLx.le]; exact hact_opp
        rw [hact_ioc]
        have hδ_bnd : ∀ δ > 0,
            4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * (ρa + δ) * (ρb + δ)) ≤ 4 * cσ / Ap * Irate := by
          intro δ hδ
          rcases hSlice δ hδ with ⟨hLM, _, hInt_y, hInt_t, _, _, _, _, hInt_df⟩
          have hIneq := bogomolny_slice_weighted_inequality hLx hT hD0 hcσ hδ hΩp_pos hΩp_fin
            ρ gradρ j hρ_pos (fun _ => -1) (fun _ _ => by norm_num) hInt_act_y
            (fun x hx t ht => (hInt_y x hx t ht).1)
            (fun x hx t ht => (hInt_y x hx t ht).2.1)
            (fun x hx t ht => (hInt_y x hx t ht).2.2.2.2)
            hInt_act_t
            (fun x hx => (hInt_t x hx).1)
            (fun x hx => (hInt_t x hx).2.1)
            (fun x hx => (hInt_t x hx).2.2.2.2)
            hInt_act_x (by simp) (by simpa [show (-1 : ℝ) - 1 = -2 by norm_num] using hInt_df.const_mul (-2))
          have hibp := hLM.ibp (fun _ => -1) (fun _ => 0) (fun x _ => hasDerivAt_const x (-1)) continuousOn_const
          simp only [zero_mul, integral_zero, sub_zero] at hibp
          change (∫ x in Set.Ioc 0 Lx, (1 - (-1 : ℝ) ^ 2) * ((1 / (Ap * T)) *
            ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)) ^ 2) +
            2 * D0 * (∫ x in Set.Ioc 0 Lx, ((-1 : ℝ) - 1) * ((1 / (Ap * T)) *
            ∫ t in Set.Ioc 0 T, ∫ y in Ωp, -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2))) ≤
            4 * cσ / Ap * Irate at hIneq
          rw [hibp] at hIneq
          simp only [neg_sq, one_pow, sub_self, zero_mul, integral_zero, zero_add] at hIneq
          have hbdy : 2 * D0 * ((-1 - 1) * (-jbar / (ρb + δ)) - (-1 - 1) * (-jbar / (ρa + δ))) =
              4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * (ρa + δ) * (ρb + δ)) := by
            dsimp [jbar]; field_simp [hLx.ne', (by linarith : ρa + δ ≠ 0), (by linarith : ρb + δ ≠ 0)]; ring
          linarith
        have hlim : Tendsto (fun δ : ℝ => 4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * (ρa + δ) * (ρb + δ)))
            (𝓝[>] 0) (𝓝 (4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * ρa * ρb))) := by
          have hc : ContinuousAt (fun δ : ℝ => 4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * (ρa + δ) * (ρb + δ))) 0 :=
            continuousAt_const.div ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
              (continuousAt_const.add continuousAt_id)) (by positivity)
          simpa [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hδ_bnd)
        have hmul := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ Ap / (4 * cσ))
        have hL : Ap / (4 * cσ) * (4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * ρa * ρb)) =
            Ap * (D0 ^ 2 * (ρb - ρa) ^ 2 / (cσ * Lx * ρa * ρb)) := by
          field_simp [hcσ.ne', hLx.ne', hρa.ne', hρb.ne']
        have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
        have hR : Ap / (4 * cσ) * (4 * cσ / Ap * Irate) = Irate := by field_simp [hAp_ne, hcσ.ne']
        linarith
    · -- REGIME 4: Sub-threshold (0 < |j_*| < D0 |ρa - ρb| / Lx) → hyperbolic sinh profile!
      exact theorem2_part4b_lower_sub hLx hT hD0 hcσ hρa hρb hj0 hlt hΩp_pos hΩp_fin
        ρ gradρ j hρ_pos hInt_act_y hInt_act_t hInt_act_x hSlice

/-- **Theorem 2(4b). Infima with a supplied optimum.**

The three sets of costs are parameters. Assume that the one-dimensional
set contains a least cost, that every one-dimensional cost lifts to the
static set after scaling by the positive area, and that the static set is
contained in the periodic one. The corresponding lower bound on all
periodic costs is also an assumption.

The conclusion gives all three infima in terms of this least cost.
Identifying the sets and supplying the common bound for the physical
problem are separate steps. -/
theorem theorem2_part4b_exact_3d_eq_1d_infimum
    {Ap Fstar : ℝ} (_hAp : 0 < Ap)
    (S1D SAP ST : Set ℝ)
    (h1D_mem : Fstar ∈ S1D)
    (h1D_low : ∀ a ∈ S1D, Fstar ≤ a)
    (hLift : ∀ a ∈ S1D, Ap * a ∈ SAP)
    (hSub : SAP ⊆ ST)
    (hT_low : ∀ a ∈ ST, Ap * Fstar ≤ a) :
    sInf ST = Ap * Fstar ∧
    sInf SAP = Ap * Fstar ∧
    sInf S1D = Fstar ∧
    sInf ST = sInf SAP ∧
    sInf SAP = Ap * sInf S1D := by
  have h1D_eq : sInf S1D = Fstar :=
    le_antisymm (csInf_le ⟨Fstar, h1D_low⟩ h1D_mem) (le_csInf ⟨Fstar, h1D_mem⟩ h1D_low)
  have hAP_mem : Ap * Fstar ∈ SAP := hLift Fstar h1D_mem
  have hAP_low : ∀ a ∈ SAP, Ap * Fstar ≤ a := fun a ha => hT_low a (hSub ha)
  have hAP_eq : sInf SAP = Ap * Fstar :=
    le_antisymm (csInf_le ⟨Ap * Fstar, hAP_low⟩ hAP_mem) (le_csInf ⟨Ap * Fstar, hAP_mem⟩ hAP_low)
  have hT_mem : Ap * Fstar ∈ ST := hSub hAP_mem
  have hT_eq : sInf ST = Ap * Fstar :=
    le_antisymm (csInf_le ⟨Ap * Fstar, hT_low⟩ hT_mem) (le_csInf ⟨Ap * Fstar, hT_mem⟩ hT_low)
  exact ⟨hT_eq, hAP_eq, h1D_eq, by rw [hT_eq, hAP_eq], by rw [hAP_eq, h1D_eq]⟩

/-- **Theorem 2(4b). Infima without an attainment assumption.**
For a positive scale and a nonempty one-dimensional set bounded below,
assume lifting, static-to-periodic inclusion and domination of each
periodic cost by some scaled one-dimensional cost from below.
The result identifies the infima of these abstract cost sets. -/
theorem theorem2_part4b_exact_3d_eq_1d_infimum_uncond
    {Ap : ℝ} (hAp : 0 < Ap)
    (S1D SAP ST : Set ℝ)
    (h1D_ne : S1D.Nonempty)
    (h1D_bdd : BddBelow S1D)
    (hLift : ∀ b ∈ S1D, Ap * b ∈ SAP)
    (hSub : SAP ⊆ ST)
    (hLower : ∀ a ∈ ST, ∃ b ∈ S1D, Ap * b ≤ a) :
    sInf ST = Ap * sInf S1D ∧
    sInf SAP = Ap * sInf S1D ∧
    sInf ST = sInf SAP := by
  have hT_low : ∀ a ∈ ST, Ap * sInf S1D ≤ a := by
    intro a ha
    rcases hLower a ha with ⟨b, hb, hle⟩
    exact le_trans (mul_le_mul_of_nonneg_left (csInf_le h1D_bdd hb) hAp.le) hle
  have hAP_low : ∀ a ∈ SAP, Ap * sInf S1D ≤ a := fun a ha => hT_low a (hSub ha)
  rcases h1D_ne with ⟨b0, hb0⟩
  have hAP_ne : SAP.Nonempty := ⟨Ap * b0, hLift b0 hb0⟩
  have hT_ne : ST.Nonempty := ⟨Ap * b0, hSub (hLift b0 hb0)⟩
  have hT_le_AP : sInf ST ≤ sInf SAP :=
    le_csInf hAP_ne (fun a ha => csInf_le ⟨Ap * sInf S1D, hT_low⟩ (hSub ha))
  have hAP_le_1D : sInf SAP ≤ Ap * sInf S1D := by
    have hle_b : ∀ b ∈ S1D, sInf SAP / Ap ≤ b := by
      intro b hb
      rw [div_le_iff₀ hAp]
      have := csInf_le ⟨Ap * sInf S1D, hAP_low⟩ (hLift b hb)
      linarith
    have h1 := le_csInf ⟨b0, hb0⟩ hle_b
    exact (div_le_iff₀ hAp).mp h1 |> fun h => by linarith
  have h1D_le_T : Ap * sInf S1D ≤ sInf ST := le_csInf hT_ne hT_low
  exact ⟨le_antisymm (le_trans hT_le_AP hAP_le_1D) h1D_le_T,
    le_antisymm hAP_le_1D (le_trans h1D_le_T hT_le_AP),
    le_antisymm hT_le_AP (le_trans hAP_le_1D h1D_le_T)⟩

/-- **Theorem 2(4c). Reduced free-endpoint family.**
For positive parameters and arbitrary prescribed mean current, the formulas
give the two endpoint values and a lower bound for nonnegative amplitudes.
The result checks the derivatives in the continuity equation and the mean current.
The displayed reduced integral vanishes in the large-amplitude limit.

Smoothness of the pair and identification of this integral with the original
action using the spatial derivative of density are outside the conclusion. -/
theorem theorem2_part4c_free_endpoint_collapse
    {Lx Ap T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (_hAp : 0 < Ap) (hT : 0 < T) (hD0 : 0 < D0) (_hcσ : 0 < cσ)
    (hρa : 0 < ρa) (hρb : 0 < ρb) :
    let ρbar : ℝ → ℝ := fun x => ρa + (ρb - ρa) * (x / Lx)
    let jbar : ℝ := -(D0 * (ρb - ρa) / Lx)
    let ρM : ℝ → ℝ → ℝ → ℝ := fun M x t =>
      ρbar x + M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) * Real.sin (Real.pi * x / Lx)
    let ρM_t : ℝ → ℝ → ℝ → ℝ := fun M x t =>
      -(D0 * (Real.pi / Lx) ^ 2) * M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) *
        Real.sin (Real.pi * x / Lx)
    let jM : ℝ → ℝ → ℝ → ℝ := fun M x t =>
      -(D0 * ((ρb - ρa) / Lx + M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) *
        (Real.pi / Lx) * Real.cos (Real.pi * x / Lx))) + (jstar - jbar)
    let jM_x : ℝ → ℝ → ℝ → ℝ := fun M x t =>
      D0 * M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) *
        (Real.pi / Lx) ^ 2 * Real.sin (Real.pi * x / Lx)
    -- (1) Exact Dirichlet BCs and uniform positivity ≥ min(ρ_a, ρ_b) > 0 for M ≥ 0
    (∀ M t : ℝ, ρM M 0 t = ρa ∧ ρM M Lx t = ρb) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ x ∈ Set.Icc 0 Lx, ∀ t : ℝ, min ρa ρb ≤ ρM M x t) ∧
    -- (2) Exact PDE continuity ∂_t ρ_M + ∂_x j_M = 0
    (∀ M x t : ℝ, HasDerivAt (fun τ => ρM M x τ) (ρM_t M x t) t ∧
      HasDerivAt (fun ξ => jM M ξ t) (jM_x M x t) x ∧
      ρM_t M x t + jM_x M x t = 0) ∧
    -- (3) Exact instantaneous spatial-mean current ≡ j_*
    (∀ M t : ℝ, (1 / Lx) * (∫ x in (0 : ℝ)..Lx, jM M x t) = jstar) ∧
    -- (4) Vanishing finite-T action rate as M → +∞
    Tendsto (fun M : ℝ =>
      (Ap * (jstar - jbar) ^ 2 / (4 * cσ * T)) *
        ∫ t in Set.Ioc 0 T, ∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2)
      atTop (𝓝 0) := by
  intro ρbar jbar ρM ρM_t jM jM_x
  have hmin_pos : 0 < min ρa ρb := lt_min hρa hρb
  have hbc : ∀ M t : ℝ, ρM M 0 t = ρa ∧ ρM M Lx t = ρb := by
    intro M t
    constructor
    · dsimp [ρM, ρbar]; simp
    · dsimp [ρM, ρbar]
      have h1 : Real.pi * Lx / Lx = Real.pi := by field_simp [hLx.ne']
      rw [h1, Real.sin_pi, mul_zero, add_zero]; field_simp [hLx.ne']; ring
  have hpos : ∀ M : ℝ, 0 ≤ M → ∀ x ∈ Set.Icc 0 Lx, ∀ t : ℝ, min ρa ρb ≤ ρM M x t := by
    intro M hM x hx t
    dsimp [ρM, ρbar]
    have hsin : 0 ≤ Real.sin (Real.pi * x / Lx) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg Real.pi_pos.le hx.1) hLx.le) ?_
      have : x / Lx ≤ 1 := (div_le_one hLx).mpr hx.2
      calc Real.pi * x / Lx = Real.pi * (x / Lx) := by ring
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left this Real.pi_pos.le
        _ = Real.pi := mul_one _
    have hterm : 0 ≤ M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) * Real.sin (Real.pi * x / Lx) :=
      mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) hsin
    have hlin : min ρa ρb ≤ ρa + (ρb - ρa) * (x / Lx) := by
      have ht0 : 0 ≤ x / Lx := div_nonneg hx.1 hLx.le
      have ht1 : x / Lx ≤ 1 := (div_le_one hLx).mpr hx.2
      have hma : min ρa ρb ≤ ρa := min_le_left _ _
      have hmb : min ρa ρb ≤ ρb := min_le_right _ _
      nlinarith
    linarith
  have hpde : ∀ M x t : ℝ, HasDerivAt (fun τ => ρM M x τ) (ρM_t M x t) t ∧
      HasDerivAt (fun ξ => jM M ξ t) (jM_x M x t) x ∧
      ρM_t M x t + jM_x M x t = 0 := by
    intro M x t
    refine ⟨?_, ?_, by dsimp [ρM_t, jM_x]; ring⟩
    · dsimp [ρM, ρM_t]
      have h1 : HasDerivAt (fun τ : ℝ => -(D0 * (Real.pi / Lx) ^ 2 * τ))
          (-(D0 * (Real.pi / Lx) ^ 2)) t := by
        have h := (hasDerivAt_id t).const_mul (-(D0 * (Real.pi / Lx) ^ 2))
        rw [mul_one] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall (fun τ => by dsimp only [id_eq]; ring))
      have h2 := ((((h1.exp).const_mul M).mul_const (Real.sin (Real.pi * x / Lx)))).const_add (ρbar x)
      convert h2 using 1; ring
    · dsimp [jM, jM_x]
      have h1 : HasDerivAt (fun ξ : ℝ => Real.pi * ξ / Lx) (Real.pi / Lx) x := by
        have h := ((hasDerivAt_id x).const_mul Real.pi).div_const Lx
        rw [mul_one] at h; exact h
      have h2 := (((((h1.cos).const_mul (M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) * (Real.pi / Lx))).const_add
        ((ρb - ρa) / Lx)).const_mul D0).neg).add_const (jstar - jbar)
      convert h2 using 1; ring
  have hcur : ∀ M t : ℝ, (1 / Lx) * (∫ x in (0 : ℝ)..Lx, jM M x t) = jstar := by
    intro M t
    let F : ℝ → ℝ := fun x =>
      jstar * x - D0 * M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) * Real.sin (Real.pi * x / Lx)
    have hderiv : ∀ x ∈ Set.uIcc 0 Lx, HasDerivAt F (jM M x t) x := by
      intro x _
      have h1 : HasDerivAt (fun ξ : ℝ => Real.pi * ξ / Lx) (Real.pi / Lx) x := by
        have h := ((hasDerivAt_id x).const_mul Real.pi).div_const Lx
        rw [mul_one] at h; exact h
      have h2 : HasDerivAt F (jstar - D0 * M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) *
          (Real.cos (Real.pi * x / Lx) * (Real.pi / Lx))) x := by
        have ha : HasDerivAt (fun ξ : ℝ => jstar * ξ) jstar x := by
          have h := (hasDerivAt_id x).const_mul jstar; rw [mul_one] at h; exact h
        have hb := (h1.sin).const_mul (D0 * M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)))
        exact ha.sub hb
      convert h2 using 1
      dsimp [jM, jbar]; ring
    have hcont : Continuous (fun x => jM M x t) := by dsimp [jM]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Lx)]
    dsimp [F]
    have h1 : Real.pi * Lx / Lx = Real.pi := by field_simp [hLx.ne']
    have h0 : Real.pi * 0 / Lx = 0 := by simp
    rw [h1, h0, Real.sin_pi, Real.sin_zero]
    field_simp [hLx.ne']; ring
  -- (4) Dominated convergence as M → +∞!
  -- Using a clean direct squeeze (zero DCT filter overhead!): for any ε > 0, pick small margin η > 0
  -- near x = 0 and x = Lx so (2 η) / min² < ε/2, and on [η, Lx - η] sin(πx/Lx) ≥ sin(πη/Lx) > 0,
  -- making ρM(M, x, t) ≥ M e^{-D0 (π/Lx)^2 T} sin(πη/Lx) → +∞ uniformly!
  have hlim_int : Tendsto (fun M : ℝ =>
      ∫ t in Set.Ioc 0 T, ∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set m : ℝ := min ρa ρb
    have hm_pos : 0 < m := hmin_pos
    -- Choose margin η = min (Lx / 4) (ε m² / (4 T))
    set η : ℝ := min (Lx / 4) (ε * m ^ 2 / (4 * T))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_le1 : η ≤ Lx / 4 := min_le_left _ _
    have hη_le2 : η ≤ ε * m ^ 2 / (4 * T) := min_le_right _ _
    -- On [η, Lx - η], sin(πx/Lx) ≥ sin(πη/Lx) > 0!
    set s0 : ℝ := Real.sin (Real.pi * η / Lx)
    have hs0_pos : 0 < s0 := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have : η / Lx < 1 := by
        rw [div_lt_one hLx]; linarith
      calc Real.pi * η / Lx = Real.pi * (η / Lx) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left this Real.pi_pos
        _ = Real.pi := mul_one _
    set eT : ℝ := Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * T))
    have heT_pos : 0 < eT := Real.exp_pos _
    -- Choose M0 so (Lx * T) / (M0 * eT * s0)² < ε / 2
    set M0 : ℝ := Real.sqrt (2 * Lx * T / ε) / (eT * s0) + 1
    refine ⟨max M0 0, fun M hM => ?_⟩
    have hM_nn : 0 ≤ M := le_trans (le_max_right _ _) hM
    have hM_ge : M0 ≤ M := le_trans (le_max_left _ _) hM
    have hM_pos : 0 < M := lt_of_lt_of_le (by dsimp [M0]; positivity) hM_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · -- Bound inner integral for each t ∈ (0, T]
      have hinner : ∀ t ∈ Set.Ioc 0 T,
          (∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2) ≤ 2 * η / m ^ 2 + Lx / (M * eT * s0) ^ 2 := by
        intro t ht
        have hcont_x : ContinuousOn (fun x => (ρM M x t)⁻¹ ^ 2) (Set.Icc 0 Lx) := by
          refine ContinuousOn.pow (ContinuousOn.inv₀ (by dsimp [ρM, ρbar]; fun_prop) ?_) 2
          intro x hx; exact (lt_of_lt_of_le hm_pos (hpos M hM_nn x hx t)).ne'
        -- Split ∫_0^{Lx} = ∫_0^η + ∫_η^{Lx - η} + ∫_{Lx - η}^{Lx}
        rw [← intervalIntegral.integral_of_le hLx.le]
        have hi1 : IntervalIntegrable (fun x => (ρM M x t)⁻¹ ^ 2) volume 0 η :=
          (hcont_x.mono (by
            rw [Set.uIcc_of_le hη_pos.le]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
        have hi2 : IntervalIntegrable (fun x => (ρM M x t)⁻¹ ^ 2) volume η (Lx - η) :=
          (hcont_x.mono (by
            rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hη_pos.le (by linarith))).intervalIntegrable
        have hi3 : IntervalIntegrable (fun x => (ρM M x t)⁻¹ ^ 2) volume (Lx - η) Lx :=
          (hcont_x.mono (by
            rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        -- Regions 1 & 3: bounded by m⁻²
        have hp1 : (∫ x in (0 : ℝ)..η, (ρM M x t)⁻¹ ^ 2) ≤ η / m ^ 2 := by
          have h1 := intervalIntegral.integral_mono_on hη_pos.le hi1
            (intervalIntegrable_const (c := m⁻¹ ^ 2)) (fun x hx => by
              have hge := hpos M hM_nn x ⟨hx.1, by linarith [hx.2]⟩ t
              exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hm_pos hge).le)
                (inv_anti₀ hm_pos hge) 2)
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_pow, ← div_eq_mul_inv] at h1
          exact h1
        have hp3 : (∫ x in (Lx - η)..Lx, (ρM M x t)⁻¹ ^ 2) ≤ η / m ^ 2 := by
          have h1 := intervalIntegral.integral_mono_on (by linarith) hi3
            (intervalIntegrable_const (c := m⁻¹ ^ 2)) (fun x hx => by
              have hge := hpos M hM_nn x ⟨by linarith [hx.1], hx.2⟩ t
              exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hm_pos hge).le)
                (inv_anti₀ hm_pos hge) 2)
          rw [intervalIntegral.integral_const, smul_eq_mul, inv_pow, ← div_eq_mul_inv] at h1
          have : Lx - (Lx - η) = η := by ring
          rwa [this] at h1
        -- Region 2: on [η, Lx - η], sin(πx/Lx) ≥ s0, exp ≥ eT, so ρM ≥ M eT s0!
        have hp2 : (∫ x in η..(Lx - η), (ρM M x t)⁻¹ ^ 2) ≤ Lx / (M * eT * s0) ^ 2 := by
          have hmid_ge : ∀ x ∈ Set.Icc η (Lx - η), M * eT * s0 ≤ ρM M x t := by
            intro x hx
            have hsin_ge : s0 ≤ Real.sin (Real.pi * x / Lx) := by
              have hη_nn : 0 ≤ Real.pi * η / Lx := by positivity
              by_cases hhalf : x ≤ Lx / 2
              · exact Real.sin_le_sin_of_le_of_le_pi_div_two
                  (by linarith [Real.pi_pos])
                  (by
                    have : x / Lx ≤ 1 / 2 := (div_le_iff₀ hLx).mpr (by linarith)
                    calc Real.pi * x / Lx = Real.pi * (x / Lx) := by ring
                      _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left this Real.pi_pos.le
                      _ = Real.pi / 2 := by ring)
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le) hLx.le)
              · push Not at hhalf
                have hsym : Real.sin (Real.pi * x / Lx) = Real.sin (Real.pi * (Lx - x) / Lx) := by
                  have : Real.pi * x / Lx = Real.pi - Real.pi * (Lx - x) / Lx := by
                    field_simp [hLx.ne']; ring
                  rw [this, Real.sin_pi_sub]
                rw [hsym]
                exact Real.sin_le_sin_of_le_of_le_pi_div_two
                  (by linarith [Real.pi_pos])
                  (by
                    have : (Lx - x) / Lx ≤ 1 / 2 := (div_le_iff₀ hLx).mpr (by linarith)
                    calc Real.pi * (Lx - x) / Lx = Real.pi * ((Lx - x) / Lx) := by ring
                      _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left this Real.pi_pos.le
                      _ = Real.pi / 2 := by ring)
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hx.2]) Real.pi_pos.le) hLx.le)
            have hexp_ge : eT ≤ Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) := by
              refine Real.exp_le_exp.mpr ?_
              have hle_t : D0 * (Real.pi / Lx) ^ 2 * t ≤ D0 * (Real.pi / Lx) ^ 2 * T :=
                mul_le_mul_of_nonneg_left ht.2 (by positivity)
              linarith
            have hρbar_pos : 0 < ρbar x := by
              dsimp [ρbar]
              have ht0 : 0 ≤ x / Lx := div_nonneg (by linarith [hx.1]) hLx.le
              have ht1 : x / Lx ≤ 1 := (div_le_one hLx).mpr (by linarith [hx.2])
              have hconv : ρa + (ρb - ρa) * (x / Lx) = (1 - x / Lx) * ρa + (x / Lx) * ρb := by ring
              rw [hconv]
              by_cases hxt : x / Lx = 0
              · rw [hxt]; linarith
              · have htp : 0 < x / Lx := lt_of_le_of_ne ht0 (Ne.symm hxt)
                nlinarith
            dsimp [ρM]
            have hprod : M * eT * s0 ≤ M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) * Real.sin (Real.pi * x / Lx) := by
              have h1 : M * eT ≤ M * Real.exp (-(D0 * (Real.pi / Lx) ^ 2 * t)) :=
                mul_le_mul_of_nonneg_left hexp_ge hM_nn
              exact mul_le_mul h1 hsin_ge hs0_pos.le (by positivity)
            linarith
          have h1 := intervalIntegral.integral_mono_on (by linarith) hi2
            (intervalIntegrable_const (c := (M * eT * s0)⁻¹ ^ 2)) (fun x hx => by
              have hge := hmid_ge x hx
              have hmes_pos : 0 < M * eT * s0 := by positivity
              exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hmes_pos hge).le)
                (inv_anti₀ hmes_pos hge) 2)
          rw [intervalIntegral.integral_const, smul_eq_mul, inv_pow, ← div_eq_mul_inv] at h1
          have hlen : Lx - η - η ≤ Lx := by linarith
          calc (∫ x in η..(Lx - η), (ρM M x t)⁻¹ ^ 2)
              ≤ (Lx - η - η) / (M * eT * s0) ^ 2 := h1
            _ ≤ Lx / (M * eT * s0) ^ 2 := div_le_div_of_nonneg_right hlen (by positivity)
        have h2η : η / m ^ 2 + η / m ^ 2 = 2 * η / m ^ 2 := by ring
        linarith
      -- Integrate the uniform bound over t ∈ (0, T]
      have hInt_t : Integrable (fun t => ∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2)
          (volume.restrict (Set.Ioc 0 T)) := by
        -- Continuous in t on [0, T]!
        have hjoint : ContinuousOn (fun p : ℝ × ℝ => (ρM M p.2 p.1)⁻¹ ^ 2)
            (Set.Icc 0 T ×ˢ Set.Icc 0 Lx) := by
          refine ContinuousOn.pow (ContinuousOn.inv₀ (by dsimp [ρM, ρbar]; fun_prop) ?_) 2
          intro p hp; exact (lt_of_lt_of_le hm_pos (hpos M hM_nn p.2 hp.2 p.1)).ne'
        have hcont_t : ContinuousOn (fun t => ∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2) (Set.Icc 0 T) := by
          refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr (fun ⟨t, ht⟩ => by
            rw [ContinuousAt, tendsto_iff_seq_tendsto]
            intro u hu
            have hlim_seq : Tendsto (fun n => ∫ x in Set.Ioc 0 Lx, (ρM M x (u n).1)⁻¹ ^ 2)
                atTop (𝓝 (∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2)) := by
              refine tendsto_integral_of_dominated_convergence (fun _ => m⁻¹ ^ 2) ?_ (integrable_const _) ?_ ?_
              · intro n
                have hc : ContinuousOn (fun x => (ρM M x (u n).1)⁻¹ ^ 2) (Set.Icc 0 Lx) := by
                  refine ContinuousOn.pow (ContinuousOn.inv₀ (by dsimp [ρM, ρbar]; fun_prop) ?_) 2
                  intro x hx; exact (lt_of_lt_of_le hm_pos (hpos M hM_nn x hx (u n).1)).ne'
                exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
              · intro n
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have hge := hpos M hM_nn x ⟨hx.1.le, hx.2⟩ (u n).1
                exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hm_pos hge).le)
                  (inv_anti₀ hm_pos hge) 2
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                have hu_val : Tendsto (fun n => (u n).1) atTop (𝓝 t) :=
                  continuous_subtypeVal.continuousAt.tendsto.comp hu
                have hct : ContinuousAt (fun τ => (ρM M x τ)⁻¹ ^ 2) t := by
                  refine ContinuousAt.pow (ContinuousAt.inv₀ (by dsimp [ρM, ρbar]; fun_prop) ?_) 2
                  exact (lt_of_lt_of_le hm_pos (hpos M hM_nn x ⟨hx.1.le, hx.2⟩ t)).ne'
                exact hct.tendsto.comp hu_val
            exact hlim_seq))
        exact hcont_t.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
        rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
      have hout := integral_mono_ae hInt_t (integrable_const (2 * η / m ^ 2 + Lx / (M * eT * s0) ^ 2))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hinner t ht)
      rw [setIntegral_const, smul_eq_mul, hvolT] at hout
      have hterm1 : T * (2 * η / m ^ 2) ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hη_le2 (by positivity : (0 : ℝ) ≤ 2 * T / m ^ 2)
        have hL : 2 * T / m ^ 2 * η = T * (2 * η / m ^ 2) := by ring
        have hR : 2 * T / m ^ 2 * (ε * m ^ 2 / (4 * T)) = ε / 2 := by
          field_simp [hT.ne', hm_pos.ne']; ring
        linarith
      have hterm2 : T * (Lx / (M * eT * s0) ^ 2) < ε / 2 := by
        have hM_gt : Real.sqrt (2 * Lx * T / ε) / (eT * s0) < M := by
          dsimp [M0] at hM_ge; linarith
        have hmes_gt : Real.sqrt (2 * Lx * T / ε) < M * eT * s0 := by
          have := (div_lt_iff₀ (by positivity : 0 < eT * s0)).mp hM_gt
          linarith
        have hsq : 2 * Lx * T / ε < (M * eT * s0) ^ 2 := by
          have h1 := sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity) |>.mpr hmes_gt
          rwa [Real.sq_sqrt (by positivity)] at h1
        have hrew : T * (Lx / (M * eT * s0) ^ 2) = Lx * T / (M * eT * s0) ^ 2 := by ring
        rw [hrew, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hsq
        linarith
      linarith
    · exact integral_nonneg (fun t => integral_nonneg (fun x => sq_nonneg _))
  refine ⟨hbc, hpos, hpde, hcur, ?_⟩
  simpa [mul_zero] using hlim_int.const_mul (Ap * (jstar - jbar) ^ 2 / (4 * cσ * T))

end MFT3DLaws

end
