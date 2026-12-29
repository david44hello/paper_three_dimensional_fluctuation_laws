-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 5: Geometric–Isoperimetric Filamentation and Condenser Corollaries

These are deductions for Theorem 5.

1. The threshold comparison uses the spectral inequality and its
   equality case. The rectangle and disk eigenvalues are prescribed.
2. The capacitance and action bounds use coarea, the regularized trial
   inequality and a scalar Maxwell bound.
3. The radial integral is evaluated explicitly. The capacity, variance
   and flux comparisons use the supplied rearrangement and rigidity
   data and the shell variational bound.

See the README for the hypotheses on each domain and parameter.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-! ## Part 1: Circular-Cylinder Maximality of `j_c^{3D}` -/

/-- **Theorem 5(1) (Szegő–Weinberger circular-cylinder maximality of `j_c^{3D}`).**
For any `D₀, σ₀, σ₀'' > 0` and any connected bounded Lipschitz planar cross-section `Ω_⊥` of
area `A_⊥ > 0`, `j_c^{3D}(Ω_⊥) ≤ D₀ j'_{1,1} √(2 π σ₀ / (A_⊥ σ₀''))`, with equality if and only
if `Ω_⊥` is a circular disk. -/
theorem theorem5_part1_cylinder_maximality
    {IsConnBoundedLip2D : Set E2 → Prop}
    {lam2 : Set E2 → ℝ} {j11Prime : ℝ} {IsDisk : Set E2 → Prop}
    (hSW : SzegoWeinbergerOT4 IsConnBoundedLip2D lam2 j11Prime IsDisk)
    {Ωp : Set E2} (hDom : IsConnBoundedLip2D Ωp) (hArea : 0 < volume.real Ωp)
    {D0 σ0 σ0dd : ℝ} (hD0 : 0 < D0) (hσ0 : 0 < σ0) (hσ0dd : 0 < σ0dd) :
    jc3D D0 σ0 σ0dd (lam2 Ωp) ≤
      D0 * j11Prime * Real.sqrt (2 * Real.pi * σ0 / (volume.real Ωp * σ0dd)) ∧
    (jc3D D0 σ0 σ0dd (lam2 Ωp) =
      D0 * j11Prime * Real.sqrt (2 * Real.pi * σ0 / (volume.real Ωp * σ0dd)) ↔ IsDisk Ωp) := by
  rcases hSW with ⟨hj11, hSW_dom⟩
  rcases hSW_dom Ωp hDom hArea with ⟨hlam_pos, hlam_le, hlam_eq⟩
  have hRHS_eq :
      D0 * j11Prime * Real.sqrt (2 * Real.pi * σ0 / (volume.real Ωp * σ0dd)) =
        jc3D D0 σ0 σ0dd (j11Prime ^ 2 * Real.pi / volume.real Ωp) := by
    unfold jc3D
    have h1 : 2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd =
        j11Prime ^ 2 * (2 * Real.pi * σ0 / (volume.real Ωp * σ0dd)) := by
      field_simp [hArea.ne', hσ0dd.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg j11Prime), Real.sqrt_sq hj11.le]
    ring
  rw [hRHS_eq]
  unfold jc3D
  have hc_pos : 0 < 2 * σ0 / σ0dd := div_pos (by linarith) hσ0dd
  have harg_le : 2 * σ0 * lam2 Ωp / σ0dd ≤
      2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd := by
    have h1 : 2 * σ0 * lam2 Ωp / σ0dd = (2 * σ0 / σ0dd) * lam2 Ωp := by ring
    have h2 : 2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd =
        (2 * σ0 / σ0dd) * (j11Prime ^ 2 * Real.pi / volume.real Ωp) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hlam_le hc_pos.le
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg_le) hD0.le
  · constructor
    · intro heq
      have hsq_eq : Real.sqrt (2 * σ0 * lam2 Ωp / σ0dd) =
          Real.sqrt (2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd) :=
        mul_left_cancel₀ hD0.ne' heq
      have hnn1 : 0 ≤ 2 * σ0 * lam2 Ωp / σ0dd := by positivity
      have hnn2 : 0 ≤ 2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd := by positivity
      have harg_eq : 2 * σ0 * lam2 Ωp / σ0dd =
          2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd := by
        have := congr_arg (fun t : ℝ => t ^ 2) hsq_eq
        simpa [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] using this
      have hlam_eq' : lam2 Ωp = j11Prime ^ 2 * Real.pi / volume.real Ωp := by
        have h1 : (2 * σ0 / σ0dd) * lam2 Ωp =
            (2 * σ0 / σ0dd) * (j11Prime ^ 2 * Real.pi / volume.real Ωp) := by
          linarith [show 2 * σ0 * lam2 Ωp / σ0dd = (2 * σ0 / σ0dd) * lam2 Ωp by ring,
            show 2 * σ0 * (j11Prime ^ 2 * Real.pi / volume.real Ωp) / σ0dd =
              (2 * σ0 / σ0dd) * (j11Prime ^ 2 * Real.pi / volume.real Ωp) by ring]
        exact mul_left_cancel₀ hc_pos.ne' h1
      exact hlam_eq.mp hlam_eq'
    · intro hdisk
      rw [hlam_eq.mpr hdisk]

/-- **Theorem 5(1) Corollary (Rectangle-to-disk threshold ratio).**
For a rectangle of area `A_⊥ > 0` and aspect ratio `r ≥ 1` (sides `√(r A_⊥)` and `√(A_⊥ / r)`,
so `λ_2 = π^2 / (r A_⊥)`), `j_c^{rect} / j_c^{disk} = √(π / r) / j'_{1,1}`. -/
theorem theorem5_part1_rectangle_ratio
    {D0 σ0 σ0dd Aperp r j11Prime : ℝ}
    (hD0 : 0 < D0) (hσ0 : 0 < σ0) (hσ0dd : 0 < σ0dd)
    (hA : 0 < Aperp) (hr : 1 ≤ r) (hj11 : 0 < j11Prime) :
    jc3D D0 σ0 σ0dd (Real.pi ^ 2 / (r * Aperp)) /
      jc3D D0 σ0 σ0dd (j11Prime ^ 2 * Real.pi / Aperp) =
      Real.sqrt (Real.pi / r) / j11Prime := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold jc3D
  rw [mul_div_mul_left _ _ hD0.ne']
  have hnum_nn : 0 ≤ 2 * σ0 * (Real.pi ^ 2 / (r * Aperp)) / σ0dd := by positivity
  rw [← Real.sqrt_div hnum_nn]
  have hsimp :
      (2 * σ0 * (Real.pi ^ 2 / (r * Aperp)) / σ0dd) /
        (2 * σ0 * (j11Prime ^ 2 * Real.pi / Aperp) / σ0dd) =
      (Real.pi / r) / j11Prime ^ 2 := by
    field_simp [hσ0.ne', hσ0dd.ne', hA.ne', hr_pos.ne', hj11.ne', hpi.ne']
  rw [hsimp, Real.sqrt_div (by positivity), Real.sqrt_sq hj11.le]

/-! ## Part 2: Federer Coarea Bottleneck Action Floor -/

/-- **Theorem 5(2a) (Coarea bottleneck capacitance ceiling).**
If `f : Ω → [0, L]` satisfies the Federer coarea formula with `|∇f| ≤ 1` a.e. on finite-volume `Ω`
and slice area `A(s)` with finite positive bottleneck resistance `R_bot = ∫_0^L A(s)^{-1} ds`,
and `C(Ω)` satisfies Dirichlet's principle against each regularized trial potential `φ_ε`,
then `C(Ω) ≤ (∫_0^L A(s)^{-1} ds)^{-1}`. -/
theorem theorem5_part2_coarea_capacitance
    {Ω : Set E3} {L CΩ : ℝ} {f : E3 → ℝ} {gradF : E3 → Fin 3 → ℝ} {sliceArea : ℝ → ℝ}
    (hΩ_fin : volume Ω ≠ ⊤)
    (hCoarea : FedererCoareaOT5 Ω L f gradF sliceArea)
    (hf_meas : Measurable f)
    (hgrad_meas : Measurable (fun x : E3 => vecNormSq (gradF x)))
    (hA_meas : Measurable sliceArea)
    (hR_int : Integrable (fun s : ℝ => (sliceArea s)⁻¹) (volume.restrict (Set.Ioc 0 L)))
    (hR_pos : 0 < ∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹)
    (hA_pos_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), 0 < sliceArea s)
    (hDirichlet : ∀ ε : ℝ, 0 < ε →
      let Aε : ℝ → ℝ := fun s => max (sliceArea s) ε
      let Rε : ℝ := ∫ s in Set.Ioc 0 L, (Aε s)⁻¹
      CΩ ≤ Rε⁻¹ ^ 2 * ∫ x in Ω, (Aε (f x))⁻¹ ^ 2 * vecNormSq (gradF x)) :
    CΩ ≤ (∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹)⁻¹ := by
  rcases hCoarea with ⟨hL, hf_ae, hA_nn, hCoarea_eq⟩
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩ_fin.lt_top⟩
  -- Step 1: For every ε > 0, prove CΩ ≤ R_ε^{-1}.
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      CΩ ≤ (∫ s in Set.Ioc 0 L, (max (sliceArea s) ε)⁻¹)⁻¹ := by
    intro ε hε
    set Aε : ℝ → ℝ := fun s => max (sliceArea s) ε
    set Rε : ℝ := ∫ s in Set.Ioc 0 L, (Aε s)⁻¹
    have hAε_pos : ∀ s, 0 < Aε s := fun s => lt_of_lt_of_le hε (le_max_right _ _)
    have hAε_le : ∀ s, sliceArea s ≤ Aε s := fun s => le_max_left _ _
    have hAε_meas : Measurable Aε := hA_meas.max measurable_const
    have hg_meas : Measurable (fun s => (Aε s)⁻¹ ^ 2) := (hAε_meas.inv).pow_const 2
    have hg_nn : ∀ s, 0 ≤ (Aε s)⁻¹ ^ 2 := fun s => sq_nonneg _
    have hRε_int : Integrable (fun s => (Aε s)⁻¹) (volume.restrict (Set.Ioc 0 L)) := by
      refine hR_int.mono' (hAε_meas.inv).aestronglyMeasurable ?_
      filter_upwards [hA_pos_ae] with s hs
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hAε_pos s).le)]
      exact inv_anti₀ hs (hAε_le s)
    have hRε_pos : 0 < Rε := by
      have hvol : volume (Set.Ioc (0 : ℝ) L) ≠ 0 := by
        rw [Real.volume_Ioc]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall (fun s => inv_nonneg.mpr (hAε_pos s).le)) hRε_int).mpr (by
          have hsupp : Function.support (fun s => (Aε s)⁻¹) = Set.univ := by
            ext s; simp [(hAε_pos s).ne']
          rw [hsupp, Set.univ_inter]
          exact pos_iff_ne_zero.mpr hvol)
    have hInt_sqrt :
        Integrable (fun x : E3 => (Aε (f x))⁻¹ ^ 2 * Real.sqrt (vecNormSq (gradF x)))
          (volume.restrict Ω) := by
      refine (integrable_const (ε⁻¹ ^ 2)).mono'
        (((hg_meas.comp hf_meas).mul hgrad_meas.sqrt).aestronglyMeasurable) ?_
      filter_upwards [hf_ae] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
      have h1 : (Aε (f x))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (le_max_right _ _)
      have h2 : (Aε (f x))⁻¹ ^ 2 ≤ ε⁻¹ ^ 2 :=
        sq_le_sq' (by linarith [inv_pos.mpr (hAε_pos (f x)), inv_pos.mpr hε]) h1
      have h3 : Real.sqrt (vecNormSq (gradF x)) ≤ 1 := by
        calc Real.sqrt (vecNormSq (gradF x)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx.2.2
          _ = 1 := Real.sqrt_one
      calc (Aε (f x))⁻¹ ^ 2 * Real.sqrt (vecNormSq (gradF x))
          ≤ ε⁻¹ ^ 2 * 1 := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (sq_nonneg _)
        _ = ε⁻¹ ^ 2 := mul_one _
    have hInt_sq :
        Integrable (fun x : E3 => (Aε (f x))⁻¹ ^ 2 * vecNormSq (gradF x))
          (volume.restrict Ω) := by
      refine (integrable_const (ε⁻¹ ^ 2)).mono'
        (((hg_meas.comp hf_meas).mul hgrad_meas).aestronglyMeasurable) ?_
      filter_upwards [hf_ae] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _))]
      have h1 : (Aε (f x))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (le_max_right _ _)
      have h2 : (Aε (f x))⁻¹ ^ 2 ≤ ε⁻¹ ^ 2 :=
        sq_le_sq' (by linarith [inv_pos.mpr (hAε_pos (f x)), inv_pos.mpr hε]) h1
      calc (Aε (f x))⁻¹ ^ 2 * vecNormSq (gradF x)
          ≤ ε⁻¹ ^ 2 * 1 := mul_le_mul h2 hx.2.2 (vecNormSq_nonneg _) (sq_nonneg _)
        _ = ε⁻¹ ^ 2 := mul_one _
    have hInt_slice :
        Integrable (fun s : ℝ => (Aε s)⁻¹ ^ 2 * sliceArea s) (volume.restrict (Set.Ioc 0 L)) := by
      refine hRε_int.mono' ((hg_meas.mul hA_meas).aestronglyMeasurable) ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hA_nn s))]
      have hpos : 0 < Aε s := hAε_pos s
      calc (Aε s)⁻¹ ^ 2 * sliceArea s
          ≤ (Aε s)⁻¹ ^ 2 * Aε s := mul_le_mul_of_nonneg_left (hAε_le s) (sq_nonneg _)
        _ = (Aε s)⁻¹ := by field_simp [hpos.ne']
    have hstep1 :
        (∫ x in Ω, (Aε (f x))⁻¹ ^ 2 * vecNormSq (gradF x)) ≤
          ∫ x in Ω, (Aε (f x))⁻¹ ^ 2 * Real.sqrt (vecNormSq (gradF x)) := by
      refine MeasureTheory.integral_mono_ae hInt_sq hInt_sqrt ?_
      filter_upwards [hf_ae] with x hx
      have hnn := vecNormSq_nonneg (gradF x)
      have hle_sqrt : vecNormSq (gradF x) ≤ Real.sqrt (vecNormSq (gradF x)) := by
        have hsqrt_le : Real.sqrt (vecNormSq (gradF x)) ≤ 1 := by
          calc Real.sqrt (vecNormSq (gradF x)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx.2.2
            _ = 1 := Real.sqrt_one
        calc vecNormSq (gradF x)
            = Real.sqrt (vecNormSq (gradF x)) * Real.sqrt (vecNormSq (gradF x)) :=
              (Real.mul_self_sqrt hnn).symm
          _ ≤ 1 * Real.sqrt (vecNormSq (gradF x)) :=
              mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
          _ = Real.sqrt (vecNormSq (gradF x)) := one_mul _
      exact mul_le_mul_of_nonneg_left hle_sqrt (sq_nonneg _)
    have hstep2 :
        (∫ x in Ω, (Aε (f x))⁻¹ ^ 2 * Real.sqrt (vecNormSq (gradF x))) =
          ∫ s in Set.Ioc 0 L, (Aε s)⁻¹ ^ 2 * sliceArea s :=
      hCoarea_eq (fun s => (Aε s)⁻¹ ^ 2) hg_meas hg_nn hInt_sqrt hInt_slice
    have hstep3 :
        (∫ s in Set.Ioc 0 L, (Aε s)⁻¹ ^ 2 * sliceArea s) ≤ Rε := by
      refine MeasureTheory.integral_mono_ae hInt_slice hRε_int ?_
      filter_upwards with s
      have hpos : 0 < Aε s := hAε_pos s
      calc (Aε s)⁻¹ ^ 2 * sliceArea s
          ≤ (Aε s)⁻¹ ^ 2 * Aε s := mul_le_mul_of_nonneg_left (hAε_le s) (sq_nonneg _)
        _ = (Aε s)⁻¹ := by field_simp [hpos.ne']
    have hDir := hDirichlet ε hε
    dsimp only at hDir
    calc CΩ ≤ Rε⁻¹ ^ 2 * (∫ x in Ω, (Aε (f x))⁻¹ ^ 2 * vecNormSq (gradF x)) := hDir
      _ ≤ Rε⁻¹ ^ 2 * Rε := mul_le_mul_of_nonneg_left (le_trans hstep1 (by rw [hstep2]; exact hstep3))
            (sq_nonneg _)
      _ = Rε⁻¹ := by field_simp [hRε_pos.ne']
  -- Step 2: Send ε_n = 1 / (n + 1) → 0 via dominated convergence!
  have hTend : Tendsto (fun n : ℕ => ∫ s in Set.Ioc 0 L, (max (sliceArea s) (1 / ((n : ℝ) + 1)))⁻¹)
      atTop (𝓝 (∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun s : ℝ => (sliceArea s)⁻¹) ?_ hR_int ?_ ?_
    · intro n
      exact ((hA_meas.max measurable_const).inv).aestronglyMeasurable
    · intro n
      filter_upwards [hA_pos_ae] with s hs
      have hpos : 0 < max (sliceArea s) (1 / ((n : ℝ) + 1)) := lt_of_lt_of_le hs (le_max_left _ _)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_anti₀ hs (le_max_left _ _)
    · filter_upwards [hA_pos_ae] with s hs
      have hmax_lim : Tendsto (fun n : ℕ => max (sliceArea s) (1 / ((n : ℝ) + 1)))
          atTop (𝓝 (sliceArea s)) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := (tendsto_const_nhds (x := sliceArea s)).max h1
        simpa [max_eq_left hs.le] using h2
      exact hmax_lim.inv₀ hs.ne'
  have hInvTend : Tendsto
      (fun n : ℕ => (∫ s in Set.Ioc 0 L, (max (sliceArea s) (1 / ((n : ℝ) + 1)))⁻¹)⁻¹)
      atTop (𝓝 ((∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹)⁻¹)) :=
    hTend.inv₀ hR_pos.ne'
  exact ge_of_tendsto hInvTend (Eventually.of_forall (fun n => hbound_eps (1 / ((n : ℝ) + 1))
    (by positivity)))

/-- **Theorem 5(2b) (Coarea bottleneck trajectory-wide MFT action floor).**
Combining `C(Ω) ≤ (∫_0^L A(s)^{-1} ds)^{-1}` with the 2-terminal Maxwell lower bound
`(1/T) I_{[0,T]} ≥ (Q^{bulk} - Qbar)^2 / (4 σ_max C(Ω))` gives the bottleneck action floor
`(1/T) I_{[0,T]} ≥ ((Q^{bulk} - Qbar)^2 / (4 σ_max)) ∫_0^L A(s)^{-1} ds`. -/
theorem theorem5_part2_bottleneck_action_floor
    {CΩ Rbot σmax Qbulk Qbar Irate : ℝ}
    (hC_pos : 0 < CΩ) (_hR_pos : 0 < Rbot) (hσ_pos : 0 < σmax)
    (hCap : CΩ ≤ Rbot⁻¹)
    (hMaxwell : (Qbulk - Qbar) ^ 2 / (4 * σmax * CΩ) ≤ Irate) :
    ((Qbulk - Qbar) ^ 2 / (4 * σmax)) * Rbot ≤ Irate := by
  have hinv : Rbot ≤ CΩ⁻¹ := by
    calc Rbot = (Rbot⁻¹)⁻¹ := (inv_inv Rbot).symm
      _ ≤ CΩ⁻¹ := inv_anti₀ hC_pos hCap
  have h1 : ((Qbulk - Qbar) ^ 2 / (4 * σmax)) * Rbot ≤ (Qbulk - Qbar) ^ 2 / (4 * σmax * CΩ) := by
    have hrew : (Qbulk - Qbar) ^ 2 / (4 * σmax * CΩ) = ((Qbulk - Qbar) ^ 2 / (4 * σmax)) * CΩ⁻¹ := by
      field_simp [hσ_pos.ne', hC_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  exact le_trans h1 hMaxwell

/-! ## Part 3: Pólya–Szegő / Brothers–Ziemer Nested-Shell Minimality -/

/-- Exact 1D radial Dirichlet integral of the spherical-shell harmonic potential
`h(r) = (r_in^{-1} - r^{-1}) / (r_in^{-1} - r_out^{-1})`:
`∫_{r_in}^{r_out} 4 π r^2 (h'(r))^2 dr = 4 π / (r_in^{-1} - r_out^{-1})`. -/
theorem spherical_shell_capacitance_radial_integral {rIn rOut : ℝ}
    (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    let c : ℝ := (rIn⁻¹ - rOut⁻¹)⁻¹
    (∫ r in rIn..rOut, 4 * Real.pi * r ^ 2 * (c / r ^ 2) ^ 2) =
      4 * Real.pi / (rIn⁻¹ - rOut⁻¹) := by
  intro c
  have hrOut : 0 < rOut := lt_trans hrIn hlt
  have hdiff : 0 < rIn⁻¹ - rOut⁻¹ := sub_pos.mpr (inv_strictAnti₀ hrIn hlt)
  have hsimp : ∀ r ∈ Set.uIcc rIn rOut,
      4 * Real.pi * r ^ 2 * (c / r ^ 2) ^ 2 = (4 * Real.pi * c ^ 2) * (r ^ 2)⁻¹ := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hrIn (by rw [Set.uIcc_of_le hlt.le] at hr; exact hr.1)
    field_simp [hr_pos.ne']
  rw [intervalIntegral.integral_congr hsimp]
  have hFTC :
      (∫ r in rIn..rOut, (4 * Real.pi * c ^ 2) * (r ^ 2)⁻¹) =
        (-(4 * Real.pi * c ^ 2) * rOut⁻¹) - (-(4 * Real.pi * c ^ 2) * rIn⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(4 * Real.pi * c ^ 2) * x⁻¹) ?_ ?_
    · intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hrIn (by rw [Set.uIcc_of_le hlt.le] at hr; exact hr.1)
      have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr_pos.ne'
      have h2 := h1.const_mul (-(4 * Real.pi * c ^ 2))
      convert h2 using 1
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.inv₀ (continuousOn_pow 2) ?_
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hrIn (by rw [Set.uIcc_of_le hlt.le] at hr; exact hr.1)
      exact pow_ne_zero 2 hr_pos.ne'
  rw [hFTC]
  dsimp [c]
  field_simp [hdiff.ne']
  ring

/-- **Theorem 5(3) (Pólya–Szegő / Brothers–Ziemer nested-shell minimality).**
Deduced directly from the separated rearrangement input `PolyaSzegoRearrangementOT5` and
Dirichlet's principle on the concentric spherical shell `B_{r_out} \ cl(B_{r_in})` (whose exact
capacitance `4π / (r_in^{-1} - r_out^{-1})` is proved by `spherical_shell_capacitance_radial_integral`):
concentric spheres uniquely minimize (i) the capacitance `C(Ω) = dirichletEnergy uHarm`,
(ii) the equilibrium linearized variance `2 σ(ρ₀) C(Ω)`, and (iii) the stationary mean flux
magnitude `C(Ω) |K(ρbar₁) - K(ρbar₂)|` (when `K(ρbar₁) ≠ K(ρbar₂)`). -/
theorem theorem5_part3_nested_shell_minimality
    {Ωin Ωout : Set E3} {rIn rOut σ0 k1 k2 : ℝ}
    {IsConcentricBalls : Set E3 → Set E3 → Prop}
    {dirichletEnergy : WeakH1 Ωout → ℝ}
    {ballDirichletEnergy : WeakH1 (Metric.ball (0 : E3) rOut) → ℝ}
    (hPS : PolyaSzegoRearrangementOT5 Ωin Ωout rIn rOut IsConcentricBalls
      dirichletEnergy ballDirichletEnergy)
    -- Dirichlet's principle on the concentric spherical shell `B_{r_out} \ cl(B_{r_in})`:
    -- every `u* ∈ H¹_0(B_{r_out})` with `u* ≡ 1` on `B_{r_in}` has energy `≥ C_ball`, with
    -- equality when `Ω_in, Ω_out` are concentric balls (so `u*` is the spherical shell harmonic).
    (hShellDirichlet :
      4 * Real.pi / (rIn⁻¹ - rOut⁻¹) ≤ ballDirichletEnergy hPS.uStar ∧
      (IsConcentricBalls Ωin Ωout →
        ballDirichletEnergy hPS.uStar = 4 * Real.pi / (rIn⁻¹ - rOut⁻¹)))
    (hσ0 : 0 < σ0) :
    let CΩ : ℝ := dirichletEnergy hPS.uHarm
    let Cball : ℝ := 4 * Real.pi / (rIn⁻¹ - rOut⁻¹)
    CΩ ≥ Cball ∧
    (CΩ = Cball ↔ IsConcentricBalls Ωin Ωout) ∧
    2 * σ0 * CΩ ≥ 2 * σ0 * Cball ∧
    (2 * σ0 * CΩ = 2 * σ0 * Cball ↔ IsConcentricBalls Ωin Ωout) ∧
    CΩ * |k1 - k2| ≥ Cball * |k1 - k2| ∧
    (k1 ≠ k2 → (CΩ * |k1 - k2| = Cball * |k1 - k2| ↔ IsConcentricBalls Ωin Ωout)) := by
  intro CΩ Cball
  have hge : Cball ≤ CΩ := le_trans hShellDirichlet.1 hPS.polya_szego_le
  have heq : CΩ = Cball ↔ IsConcentricBalls Ωin Ωout := by
    constructor
    · intro hEq
      have hmid : ballDirichletEnergy hPS.uStar = dirichletEnergy hPS.uHarm :=
        le_antisymm hPS.polya_szego_le (by linarith [hShellDirichlet.1, hEq])
      exact hPS.brothers_ziemer_eq.mp hmid
    · intro hConc
      have h1 := hPS.brothers_ziemer_eq.mpr hConc
      have h2 := hShellDirichlet.2 hConc
      dsimp [CΩ, Cball]
      linarith
  refine ⟨hge, heq, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hge (by linarith)
  · constructor
    · intro h; exact heq.mp (mul_left_cancel₀ (by linarith : 2 * σ0 ≠ 0) h)
    · intro h; rw [heq.mpr h]
  · exact mul_le_mul_of_nonneg_right hge (abs_nonneg _)
  · intro hne
    have habs : |k1 - k2| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    constructor
    · intro h; exact heq.mp (mul_right_cancel₀ habs h)
    · intro h; rw [heq.mpr h]

end MFT3DLaws

end
