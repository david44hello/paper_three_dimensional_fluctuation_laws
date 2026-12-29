-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Open-Reservoir 1D `H¹` Calculus, Positivity, Uniqueness, Lifting, and Pure OT-6 Slice Derivation

Proves directly in Lean 4.37.1 (with zero custom axioms and zero assumed paper-level steps):
1. 1D `H¹(0, L_x)` chain rule and product rule via `L¹` approximation by bounded continuous functions.
2. Automatic strict positivity `r(x) ≥ c > 0` on `[0, L_x]` for every finite-action `H¹(0, L_x)`
   profile with `r > 0` a.e. (integrating-factor argument `E(x) = exp(-∫_0^x q / D_0)`).
3. Full `H¹(0, L_x)` uniqueness of the 1D KMP minimizer (removing any `C¹` or `essinf > 0` assumption).
4. Explicit piecewise-linear tent competitor in `H¹(0, L_x)` proving the exact large-current upper
   bound `Φ_{1D}(j_*) ≤ D_0 |j_*| / (c_σ ρ_{in})` for `|j_*| > D_0 |ρ_a - ρ_b| / L_x`.
5. Concrete lifting `S_{1D} → S_{AP}` and static-to-periodic inclusion `S_{AP} ⊆ S_T`.
6. Derivation of the regularized slice IBP identity, exact endpoints `j_* / (ρ_a + δ)` and
   `j_* / (ρ_b + δ)`, logarithmic endpoint identity `∫ g_δ = D_0 ln((ρ_b + δ)/(ρ_a + δ))`, and
   a.e. slice integrability from pure textbook `LionsMagenesChainRuleOT6` (Evans 2010 §5.9.2)
   and product-space admissibility.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Real
open scoped BigOperators

/-! ## 1. One-Dimensional `H¹(0, L_x)` Chain Rule and Product Rule -/

lemma h1_1d_integrable_deriv {Lx ρa ρb : ℝ} {r r' : ℝ → ℝ} (_hLx : 0 < Lx)
    (h : IsH1_1D Lx ρa ρb r r') :
    Integrable r' (volume.restrict (Set.Ioc 0 Lx)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  exact h.1.integrable one_le_two

lemma h1_1d_intervalIntegrable {Lx ρa ρb : ℝ} {r r' : ℝ → ℝ} (hLx : 0 < Lx)
    (h : IsH1_1D Lx ρa ρb r r') :
    IntervalIntegrable r' volume 0 Lx := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le]
  exact h1_1d_integrable_deriv hLx h

lemma h1_1d_at_zero {Lx ρa ρb : ℝ} {r r' : ℝ → ℝ} (hLx : 0 < Lx)
    (h : IsH1_1D Lx ρa ρb r r') : r 0 = ρa := by
  have h0 := h.2.1 0 ⟨le_rfl, hLx.le⟩
  simpa using h0

lemma integrableOn_Icc_of_Ioc {Lx : ℝ} {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Ioc 0 Lx))) :
    IntegrableOn g (Set.Icc 0 Lx) volume :=
  (integrableOn_Icc_iff_integrableOn_Ioc).mpr hg

lemma h1_1d_continuousOn {Lx ρa ρb : ℝ} {r r' : ℝ → ℝ} (hLx : 0 < Lx)
    (h : IsH1_1D Lx ρa ρb r r') : ContinuousOn r (Set.Icc 0 Lx) := by
  have hint : IntegrableOn r' (Set.uIcc 0 Lx) volume := by
    rw [Set.uIcc_of_le hLx.le]
    exact integrableOn_Icc_of_Ioc (h1_1d_integrable_deriv hLx h)
  have hc : ContinuousOn (fun x => ρa + ∫ s in (0 : ℝ)..x, r' s) (Set.Icc 0 Lx) := by
    refine continuousOn_const.add ?_
    simpa [Set.uIcc_of_le hLx.le] using intervalIntegral.continuousOn_primitive_interval hint
  exact hc.congr (fun x hx => h.2.1 x hx)

/-- Fundamental `AC` / `H¹(0, L_x)` chain rule on `(a_lo, ∞)`:
if `g ∈ L¹(0, L_x)`, `r(x) = r0 + ∫_0^x g`, `a_lo < r(x)` on `[0, L_x]`, and `F` is `C¹`
with derivative `F'` on `(a_lo, ∞)`, then for all `x ∈ [0, L_x]`,
`F(r(x)) - F(r0) = ∫_0^x F'(r(s)) * g(s) ds`. -/
theorem ac_chain_rule_Ioi {Lx r0 a_lo : ℝ} {g F F' : ℝ → ℝ} (hLx : 0 < Lx)
    (hg : Integrable g (volume.restrict (Set.Ioc 0 Lx)))
    (hgt : ∀ x ∈ Set.Icc 0 Lx, a_lo < r0 + ∫ s in (0 : ℝ)..x, g s)
    (hF_der : ∀ z, a_lo < z → HasDerivAt F (F' z) z)
    (hF'_cont : ContinuousOn F' (Set.Ioi a_lo)) :
    let r : ℝ → ℝ := fun x => r0 + ∫ s in (0 : ℝ)..x, g s
    Integrable (fun s => F' (r s) * g s) (volume.restrict (Set.Ioc 0 Lx)) ∧
    ∀ x ∈ Set.Icc 0 Lx, F (r x) - F r0 = ∫ s in (0 : ℝ)..x, F' (r s) * g s := by
  intro r
  have hg_ii : IntervalIntegrable g volume 0 Lx :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le).mpr hg
  have hg_uicc : IntegrableOn g (Set.uIcc 0 Lx) volume := by
    rw [Set.uIcc_of_le hLx.le]; exact integrableOn_Icc_of_Ioc hg
  have hr_cont : ContinuousOn r (Set.Icc 0 Lx) := by
    refine continuousOn_const.add ?_
    simpa [Set.uIcc_of_le hLx.le] using intervalIntegral.continuousOn_primitive_interval hg_uicc
  -- Compact image of r on [0, Lx] stays strictly above a_lo
  have hne_icc : (Set.Icc (0 : ℝ) Lx).Nonempty := ⟨0, le_rfl, hLx.le⟩
  rcases isCompact_Icc.exists_isMinOn hne_icc hr_cont with ⟨xmin, hxmin_mem, hxmin⟩
  rcases isCompact_Icc.exists_isMaxOn hne_icc hr_cont with ⟨xmax, hxmax_mem, hxmax⟩
  have hmin_le : ∀ s ∈ Set.Icc 0 Lx, r xmin ≤ r s := fun s hs => hxmin hs
  have hmax_ge : ∀ s ∈ Set.Icc 0 Lx, r s ≤ r xmax := fun s hs => hxmax hs
  have hmin_gt : a_lo < r xmin := hgt xmin hxmin_mem
  set δ0 : ℝ := (r xmin - a_lo) / 2
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; linarith
  set K : Set ℝ := Set.Icc (r xmin - δ0) (r xmax + δ0)
  have hK_sub : K ⊆ Set.Ioi a_lo := fun z hz => by
    have hz1 : r xmin - (r xmin - a_lo) / 2 ≤ z := hz.1
    change a_lo < z; linarith
  have hK_comp : IsCompact K := isCompact_Icc
  have hF'_K : ContinuousOn F' K := hF'_cont.mono hK_sub
  have hF_K : ContinuousOn F K := fun z hz =>
    (hF_der z (hK_sub hz)).continuousAt.continuousWithinAt
  rcases hK_comp.exists_bound_of_continuousOn hF'_K with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := by
    have hle_mm : r xmin ≤ r xmax := hmax_ge xmin hxmin_mem
    have hmem : r xmin ∈ K := ⟨by linarith, by linarith⟩
    exact le_trans (norm_nonneg _) (hM (r xmin) hmem)
  -- Integrability of F'(r(s)) * g(s) on (0, Lx]
  have hFg_int : Integrable (fun s => F' (r s) * g s) (volume.restrict (Set.Ioc 0 Lx)) := by
    have hcomp_cont : ContinuousOn (fun s => F' (r s)) (Set.Icc 0 Lx) :=
      hF'_K.comp hr_cont (fun s hs => ⟨by linarith [hmin_le s hs], by linarith [hmax_ge s hs]⟩)
    refine hg.bdd_mul (c := M)
      ((hcomp_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hM (r s) ⟨by linarith [hmin_le s ⟨hs.1.le, hs.2⟩], by linarith [hmax_ge s ⟨hs.1.le, hs.2⟩]⟩
  refine ⟨hFg_int, fun x hx => ?_⟩
  -- Prove |F(r(x)) - F(r0) - ∫_0^x F'(r) g| ≤ ε for every ε > 0 using L¹ continuous approximation
  have hFg_ii : IntervalIntegrable (fun s => F' (r s) * g s) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
    exact hFg_int.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl)
  refine eq_of_forall_dist_le (fun ε hε => ?_)
  rw [Real.dist_eq]
  -- Uniform continuity of F and F' on compact K
  have hF_uc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_K
  have hF'_uc : UniformContinuousOn F' K := hK_comp.uniformContinuousOn_of_continuous hF'_K
  set Lg : ℝ := ∫ s in Set.Ioc 0 Lx, |g s|
  have hLg_nn : 0 ≤ Lg := integral_nonneg (fun _ => abs_nonneg _)
  -- Choose η1 > 0 so |z1 - z2| < η1 (in K) ⇒ |F z1 - F z2| < ε / 3
  rcases Metric.uniformContinuousOn_iff.mp hF_uc (ε / 3) (by positivity) with ⟨η1, hη1_pos, hη1⟩
  -- Choose η2 > 0 so |z1 - z2| < η2 (in K) ⇒ |F' z1 - F' z2| < ε / (3 * (Lg + 1))
  rcases Metric.uniformContinuousOn_iff.mp hF'_uc (ε / (3 * (Lg + 1))) (by positivity) with
    ⟨η2, hη2_pos, hη2⟩
  -- Choose tolerance η > 0 smaller than δ0, η1/2, η2/2, ε / (3 * (M + 1))
  set η : ℝ := min δ0 (min (η1 / 2) (min (η2 / 2) (ε / (3 * (M + 1)))))
  have hη_pos : 0 < η := lt_min hδ0_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  -- Approximate g in L¹(Ioc 0 Lx) by a bounded continuous function h : ℝ →ᵇ ℝ
  have : (volume.restrict (Set.Ioc (0 : ℝ) Lx)).WeaklyRegular := inferInstance
  rcases hg.exists_boundedContinuous_integral_sub_le hη_pos with ⟨hbc, hh_dist, _⟩
  let h : ℝ → ℝ := fun s => hbc s
  have hh_cont : Continuous h := hbc.continuous
  let rh : ℝ → ℝ := fun t => r0 + ∫ s in (0 : ℝ)..t, h s
  -- Uniform bound |rh(t) - r(t)| ≤ η on [0, Lx]
  have hrh_dist : ∀ t ∈ Set.Icc 0 Lx, |rh t - r t| ≤ η := by
    intro t ht
    have hdiff : rh t - r t = ∫ s in (0 : ℝ)..t, (h s - g s) := by
      dsimp [rh, r]
      have hg_t : IntervalIntegrable g volume 0 t := hg_ii.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le hLx.le]; exact ht))
      rw [show (r0 + ∫ s in (0 : ℝ)..t, h s) - (r0 + ∫ s in (0 : ℝ)..t, g s) =
          (∫ s in (0 : ℝ)..t, h s) - (∫ s in (0 : ℝ)..t, g s) by ring,
        ← intervalIntegral.integral_sub (hh_cont.intervalIntegrable 0 t) hg_t]
    rw [hdiff, intervalIntegral.integral_of_le ht.1]
    have hsub_int : Integrable (fun s => ‖g s - h s‖) (volume.restrict (Set.Ioc 0 Lx)) :=
      (hg.sub (hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).norm
    calc |∫ s in Set.Ioc 0 t, (h s - g s)|
        = ‖∫ s in Set.Ioc 0 t, (h s - g s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Set.Ioc 0 t, ‖h s - g s‖ := norm_integral_le_integral_norm _
      _ = ∫ s in Set.Ioc 0 t, ‖g s - h s‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => norm_sub_rev _ _)
      _ ≤ ∫ s in Set.Ioc 0 Lx, ‖g s - h s‖ :=
          setIntegral_mono_set hsub_int (Eventually.of_forall (fun _ => norm_nonneg _))
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
      _ ≤ η := hh_dist
  -- For all t ∈ [0, Lx], rh(t) ∈ K and r(t) ∈ K
  have hrh_K : ∀ t ∈ Set.Icc 0 Lx, rh t ∈ K := fun t ht => by
    have hd := abs_le.mp (le_trans (hrh_dist t ht) (min_le_left _ _))
    exact ⟨by linarith [hmin_le t ht], by linarith [hmax_ge t ht]⟩
  have hr_K : ∀ t ∈ Set.Icc 0 Lx, r t ∈ K := fun t ht =>
    ⟨by linarith [hmin_le t ht], by linarith [hmax_ge t ht]⟩
  -- Classical FTC for F ∘ rh on [0, x]!
  have hFTC_h : F (rh x) - F r0 = ∫ s in (0 : ℝ)..x, F' (rh s) * h s := by
    have hder : ∀ s ∈ Set.uIcc 0 x, HasDerivAt (fun t => F (rh t)) (F' (rh s) * h s) s := by
      intro s hs
      rw [Set.uIcc_of_le hx.1] at hs
      have hsL : s ∈ Set.Icc 0 Lx := ⟨hs.1, le_trans hs.2 hx.2⟩
      have hrh_der : HasDerivAt rh (h s) s := by
        have h1 := intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 s)
          (hh_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hh_cont.continuousAt
        simpa [rh] using h1.const_add r0
      exact (hF_der (rh s) (hK_sub (hrh_K s hsL))).comp s hrh_der
    have hrh_cont : Continuous rh :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hh_cont.intervalIntegrable a b) 0)
    have hcont_int : ContinuousOn (fun s => F' (rh s) * h s) (Set.Icc 0 x) :=
      (hF'_K.comp (hrh_cont.continuousOn (s := Set.Icc 0 x))
        (fun s hs => hrh_K s ⟨hs.1, le_trans hs.2 hx.2⟩)).mul hh_cont.continuousOn
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont_int.intervalIntegrable_of_Icc hx.1)
    have hrh0 : rh 0 = r0 := by dsimp [rh]; simp
    rw [hrh0] at h1; exact h1.symm
  -- Triangle inequality: split |(F(r x) - F r0) - ∫_0^x F'(r) g| via F(rh x) - F r0 = ∫_0^x F'(rh) h
  have hterm1 : |F (r x) - F (rh x)| < ε / 3 := by
    have hd : dist (r x) (rh x) < η1 := by
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (hrh_dist x hx)
        (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith))
    have h1 := hη1 (r x) (hr_K x hx) (rh x) (hrh_K x hx) hd
    rwa [Real.dist_eq] at h1
  have hterm2 : |(∫ s in (0 : ℝ)..x, F' (rh s) * h s) - (∫ s in (0 : ℝ)..x, F' (r s) * g s)| ≤
      2 * ε / 3 := by
    have hrh_cont : Continuous rh :=
      continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hh_cont.intervalIntegrable a b) 0)
    have hFh_ii : IntervalIntegrable (fun s => F' (rh s) * h s) volume 0 x :=
      ((hF'_K.comp (hrh_cont.continuousOn (s := Set.Icc 0 x))
        (fun s hs => hrh_K s ⟨hs.1, le_trans hs.2 hx.2⟩)).mul
        hh_cont.continuousOn).intervalIntegrable_of_Icc hx.1
    rw [← intervalIntegral.integral_sub hFh_ii hFg_ii, intervalIntegral.integral_of_le hx.1]
    have hpt : ∀ s ∈ Set.Ioc 0 x,
        ‖F' (rh s) * h s - F' (r s) * g s‖ ≤
        M * ‖g s - h s‖ + (ε / (3 * (Lg + 1))) * |g s| := by
      intro s hs
      have hsL : s ∈ Set.Icc 0 Lx := ⟨hs.1.le, le_trans hs.2 hx.2⟩
      have hsplit : F' (rh s) * h s - F' (r s) * g s =
          F' (rh s) * (h s - g s) + (F' (rh s) - F' (r s)) * g s := by ring
      rw [hsplit]
      have h1 : ‖F' (rh s) * (h s - g s)‖ ≤ M * ‖g s - h s‖ := by
        rw [norm_mul, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (hM (rh s) (hrh_K s hsL)) (norm_nonneg _)
      have h2 : ‖(F' (rh s) - F' (r s)) * g s‖ ≤ (ε / (3 * (Lg + 1))) * |g s| := by
        rw [norm_mul, Real.norm_eq_abs (g s)]
        have hd : dist (rh s) (r s) < η2 := by
          rw [Real.dist_eq]
          exact lt_of_le_of_lt (hrh_dist s hsL)
            (lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
              (by linarith))
        have hF'd := hη2 (rh s) (hrh_K s hsL) (r s) (hr_K s hsL) hd
        rw [Real.dist_eq] at hF'd
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hF'd.le) (abs_nonneg _)
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
    have hint_diff : Integrable (fun s => ‖F' (rh s) * h s - F' (r s) * g s‖)
        (volume.restrict (Set.Ioc 0 x)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp (hFh_ii.sub hFg_ii)).norm
    have hint_gh : Integrable (fun s => ‖g s - h s‖) (volume.restrict (Set.Ioc 0 Lx)) :=
      (hg.sub (hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).norm
    have hint_gabs : Integrable (fun s => |g s|) (volume.restrict (Set.Ioc 0 Lx)) := by
      simpa [Real.norm_eq_abs] using hg.norm
    have hint_gh_x : Integrable (fun s => ‖g s - h s‖) (volume.restrict (Set.Ioc 0 x)) :=
      hint_gh.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl)
    have hint_gabs_x : Integrable (fun s => |g s|) (volume.restrict (Set.Ioc 0 x)) :=
      hint_gabs.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl)
    have hint_rhs : Integrable (fun s => M * ‖g s - h s‖ + (ε / (3 * (Lg + 1))) * |g s|)
        (volume.restrict (Set.Ioc 0 x)) :=
      (hint_gh_x.const_mul M).add (hint_gabs_x.const_mul (ε / (3 * (Lg + 1))))
    have hnorm_le : |∫ s in Set.Ioc 0 x, (F' (rh s) * h s - F' (r s) * g s)| ≤
        ∫ s in Set.Ioc 0 x, (M * ‖g s - h s‖ + (ε / (3 * (Lg + 1))) * |g s|) := by
      have hni : |∫ s in Set.Ioc 0 x, (F' (rh s) * h s - F' (r s) * g s)| ≤
          ∫ s in Set.Ioc 0 x, ‖F' (rh s) * h s - F' (r s) * g s‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun s => F' (rh s) * h s - F' (r s) * g s)
      exact le_trans hni (integral_mono_ae hint_diff hint_rhs
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hpt s hs))
    rw [integral_add (hint_gh_x.const_mul M) (hint_gabs_x.const_mul (ε / (3 * (Lg + 1)))),
      integral_const_mul, integral_const_mul] at hnorm_le
    have hsub1 : (∫ s in Set.Ioc 0 x, ‖g s - h s‖) ≤ η :=
      le_trans (setIntegral_mono_set hint_gh (Eventually.of_forall (fun _ => norm_nonneg _))
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right hx.2))) hh_dist
    have hsub2 : (∫ s in Set.Ioc 0 x, |g s|) ≤ Lg :=
      setIntegral_mono_set hint_gabs (Eventually.of_forall (fun _ => abs_nonneg _))
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right hx.2))
    have hMη : M * η ≤ ε / 3 := by
      have hη_le : η ≤ ε / (3 * (M + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      calc M * η ≤ M * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_left hη_le hM_nn
        _ ≤ (M + 1) * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 3 := by field_simp [(by linarith : M + 1 ≠ 0)]
    have hLg_bnd : (ε / (3 * (Lg + 1))) * Lg ≤ ε / 3 := by
      calc (ε / (3 * (Lg + 1))) * Lg
          ≤ (ε / (3 * (Lg + 1))) * (Lg + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 3 := by field_simp [(by linarith : Lg + 1 ≠ 0)]
    have hb1 : M * (∫ s in Set.Ioc 0 x, ‖g s - h s‖) ≤ M * η :=
      mul_le_mul_of_nonneg_left hsub1 hM_nn
    have hb2 : (ε / (3 * (Lg + 1))) * (∫ s in Set.Ioc 0 x, |g s|) ≤ (ε / (3 * (Lg + 1))) * Lg :=
      mul_le_mul_of_nonneg_left hsub2 (by positivity)
    linarith
  have htri : |(F (r x) - F r0) - ∫ s in (0 : ℝ)..x, F' (r s) * g s| ≤
      |F (r x) - F (rh x)| + |(∫ s in (0 : ℝ)..x, F' (rh s) * h s) - ∫ s in (0 : ℝ)..x, F' (r s) * g s| := by
    have heq : (F (r x) - F r0) - ∫ s in (0 : ℝ)..x, F' (r s) * g s =
        (F (r x) - F (rh x)) + ((∫ s in (0 : ℝ)..x, F' (rh s) * h s) - ∫ s in (0 : ℝ)..x, F' (r s) * g s) := by
      linarith [hFTC_h]
    rw [heq]; exact abs_add_le _ _
  linarith

/-- Global `C¹` `AC` chain rule on all of `ℝ` (corollary of `ac_chain_rule_Ioi`). -/
theorem ac_chain_rule_univ {Lx r0 : ℝ} {g F F' : ℝ → ℝ} (hLx : 0 < Lx)
    (hg : Integrable g (volume.restrict (Set.Ioc 0 Lx)))
    (hF_der : ∀ z : ℝ, HasDerivAt F (F' z) z)
    (hF'_cont : Continuous F') :
    let r : ℝ → ℝ := fun x => r0 + ∫ s in (0 : ℝ)..x, g s
    Integrable (fun s => F' (r s) * g s) (volume.restrict (Set.Ioc 0 Lx)) ∧
    ∀ x ∈ Set.Icc 0 Lx, F (r x) - F r0 = ∫ s in (0 : ℝ)..x, F' (r s) * g s := by
  intro r
  have hg_uicc : IntegrableOn g (Set.uIcc 0 Lx) volume := by
    rw [Set.uIcc_of_le hLx.le]; exact integrableOn_Icc_of_Ioc hg
  have hr_cont : ContinuousOn r (Set.Icc 0 Lx) :=
    continuousOn_const.add (by simpa [Set.uIcc_of_le hLx.le] using
      intervalIntegral.continuousOn_primitive_interval hg_uicc)
  rcases isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hLx.le⟩ hr_cont with ⟨xmin, _, hxmin⟩
  exact ac_chain_rule_Ioi (a_lo := r xmin - 1) hLx hg
    (fun x hx => by have hmin : r xmin ≤ r x := hxmin hx; dsimp only [r] at hmin ⊢; linarith)
    (fun z _ => hF_der z) hF'_cont.continuousOn

/-- Product rule for 1D `AC` / `H¹` functions via polarization from `ac_chain_rule_univ` on `z ↦ z²`. -/
theorem ac_product_rule {Lx a1 a2 : ℝ} {g1 g2 : ℝ → ℝ} (hLx : 0 < Lx)
    (hg1 : Integrable g1 (volume.restrict (Set.Ioc 0 Lx)))
    (hg2 : Integrable g2 (volume.restrict (Set.Ioc 0 Lx))) :
    let r1 : ℝ → ℝ := fun x => a1 + ∫ s in (0 : ℝ)..x, g1 s
    let r2 : ℝ → ℝ := fun x => a2 + ∫ s in (0 : ℝ)..x, g2 s
    Integrable (fun s => g1 s * r2 s + r1 s * g2 s) (volume.restrict (Set.Ioc 0 Lx)) ∧
    ∀ x ∈ Set.Icc 0 Lx, r1 x * r2 x - a1 * a2 = ∫ s in (0 : ℝ)..x, (g1 s * r2 s + r1 s * g2 s) := by
  intro r1 r2
  have hg1_ii : IntervalIntegrable g1 volume 0 Lx :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le).mpr hg1
  have hg2_ii : IntervalIntegrable g2 volume 0 Lx :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le).mpr hg2
  have hsq_der : ∀ z : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := fun z => by
    simpa using hasDerivAt_pow 2 z
  have hsq_cont : Continuous (fun z : ℝ => 2 * z) := by fun_prop
  have hplus := ac_chain_rule_univ (r0 := a1 + a2) (g := fun s => g1 s + g2 s) hLx (hg1.add hg2) hsq_der hsq_cont
  have hminus := ac_chain_rule_univ (r0 := a1 - a2) (g := fun s => g1 s - g2 s) hLx (hg1.sub hg2) hsq_der hsq_cont
  have hr_plus : ∀ x ∈ Set.Icc 0 Lx,
      (a1 + a2) + ∫ s in (0 : ℝ)..x, (g1 s + g2 s) = r1 x + r2 x := fun x hx => by
    have h1 : IntervalIntegrable g1 volume 0 x :=
      hg1_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact hx))
    have h2 : IntervalIntegrable g2 volume 0 x :=
      hg2_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact hx))
    rw [intervalIntegral.integral_add h1 h2]; dsimp [r1, r2]; ring
  have hr_minus : ∀ x ∈ Set.Icc 0 Lx,
      (a1 - a2) + ∫ s in (0 : ℝ)..x, (g1 s - g2 s) = r1 x - r2 x := fun x hx => by
    have h1 : IntervalIntegrable g1 volume 0 x :=
      hg1_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact hx))
    have h2 : IntervalIntegrable g2 volume 0 x :=
      hg2_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact hx))
    rw [intervalIntegral.integral_sub h1 h2]; dsimp [r1, r2]; ring
  have hint_prod : Integrable (fun s => g1 s * r2 s + r1 s * g2 s) (volume.restrict (Set.Ioc 0 Lx)) := by
    have hcomb := (hplus.1.sub hminus.1).const_mul (1 / 4 : ℝ)
    refine hcomb.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_icc : s ∈ Set.Icc 0 Lx := ⟨hs.1.le, hs.2⟩
    dsimp only [Pi.sub_apply]
    rw [hr_plus s hs_icc, hr_minus s hs_icc]; ring
  refine ⟨hint_prod, fun x hx => ?_⟩
  have hp := hplus.2 x hx
  have hm := hminus.2 x hx
  dsimp only at hp hm
  rw [hr_plus x hx] at hp
  rw [hr_minus x hx] at hm
  have hp_ii : IntervalIntegrable (fun s => 2 * ((a1 + a2) + ∫ u in (0 : ℝ)..s, (g1 u + g2 u)) * (g1 s + g2 s))
      volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      (hplus.1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl))
  have hm_ii : IntervalIntegrable (fun s => 2 * ((a1 - a2) + ∫ u in (0 : ℝ)..s, (g1 u - g2 u)) * (g1 s - g2 s))
      volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      (hminus.1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl))
  have hsub_eq : (1 / 4 : ℝ) * (((r1 x + r2 x) ^ 2 - (a1 + a2) ^ 2) -
      ((r1 x - r2 x) ^ 2 - (a1 - a2) ^ 2)) = r1 x * r2 x - a1 * a2 := by ring
  rw [← hsub_eq, hp, hm, ← intervalIntegral.integral_sub hp_ii hm_ii,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [Set.uIcc_of_le hx.1] at hs
  have hsL : s ∈ Set.Icc 0 Lx := ⟨hs.1, le_trans hs.2 hx.2⟩
  rw [hr_plus s hsL, hr_minus s hsL]; ring

/-! ## 2. Automatic Strict Positivity and Full `H¹(0, L_x)` Uniqueness -/

/-- **Integrating-factor strict positivity for every finite-action `H¹(0, L_x)` competitor.**
Given `r ∈ H¹(0, L_x)` with `r > 0` a.e., `r(0) = ρ_a > 0`, `r(L_x) = ρ_b > 0`, and finite 1D
KMP action `∫ (j_* + D_0 r')² / r² < ∞`, put `q = (j_* + D_0 r') / r ∈ L² ⊆ L¹` and
`E(x) = exp(-(1/D_0) ∫_0^x q)`. Then `(E r)' = -(j_*/D_0) E` a.e., so `E r` is monotone with
positive endpoints `ρ_a` and `E(L_x) ρ_b`, proving `r(x) ≥ c > 0` uniformly on `[0, L_x]`. -/
theorem open1D_admissible_strict_pos {Lx D0 ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hρa : 0 < ρa) (hρb : 0 < ρb)
    {r r' : ℝ → ℝ} (hadm : IsOpen1DAdmissible Lx D0 ρa ρb jstar r r') :
    (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.Icc 0 Lx, c ≤ r x := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hr'_int : Integrable r' (volume.restrict (Set.Ioc 0 Lx)) :=
    h1_1d_integrable_deriv hLx hadm.1
  have hr_cont : ContinuousOn r (Set.Icc 0 Lx) := h1_1d_continuousOn hLx hadm.1
  set q : ℝ → ℝ := fun x => (jstar + D0 * r' x) / r x
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Ioc 0 Lx)) := by
    have hr_meas : AEStronglyMeasurable r (volume.restrict (Set.Ioc 0 Lx)) :=
      (hr_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    exact ((aestronglyMeasurable_const.add (hadm.1.1.aestronglyMeasurable.const_mul D0)).mul
      hr_meas.aemeasurable.inv.aestronglyMeasurable).congr
      (Eventually.of_forall (fun x => by dsimp [q]; rw [div_eq_mul_inv]))
  have hq_int : Integrable q (volume.restrict (Set.Ioc 0 Lx)) := by
    -- |q| ≤ (1 + q²)/2 ∈ L¹
    have hdom : Integrable (fun x => (1 + (jstar + D0 * r' x) ^ 2 / r x ^ 2) / 2)
        (volume.restrict (Set.Ioc 0 Lx)) :=
      ((integrable_const (1 : ℝ)).add hadm.2.2).div_const 2
    refine hdom.mono' hq_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have hq2 : q x ^ 2 = (jstar + D0 * r' x) ^ 2 / r x ^ 2 := by dsimp [q]; rw [div_pow]
    have h1 : 0 ≤ (|q x| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (q x), hq2]
  -- Define integrating factor E(x) = exp(-(1/D0) * ∫_0^x q)
  set gE : ℝ → ℝ := fun x => -(1 / D0) * q x
  have hgE_int : Integrable gE (volume.restrict (Set.Ioc 0 Lx)) := hq_int.const_mul (-(1 / D0))
  let E : ℝ → ℝ := fun x => Real.exp (0 + ∫ s in (0 : ℝ)..x, gE s)
  have hE_pos : ∀ x : ℝ, 0 < E x := fun x => Real.exp_pos _
  have hE_chain := ac_chain_rule_univ (r0 := 0) hLx hgE_int Real.hasDerivAt_exp Real.continuous_exp
  have hE_int_deriv : Integrable (fun s => E s * gE s) (volume.restrict (Set.Ioc 0 Lx)) := hE_chain.1
  have hE_rep : ∀ x ∈ Set.Icc 0 Lx, E x = 1 + ∫ s in (0 : ℝ)..x, (E s * gE s) := fun x hx => by
    have h1 := hE_chain.2 x hx
    dsimp only at h1
    rw [Real.exp_zero] at h1
    dsimp [E]; linarith
  -- Product rule on E * r
  have hprod := ac_product_rule (a1 := 1) (a2 := ρa) hLx hE_int_deriv hr'_int
  have hEr_eq : ∀ x ∈ Set.Icc 0 Lx,
      E x * r x - ρa = ∫ s in (0 : ℝ)..x, (-(jstar / D0) * E s) := fun x hx => by
    have h1 := hprod.2 x hx
    dsimp only at h1
    rw [← hE_rep x hx, ← hadm.1.2.1 x hx, one_mul] at h1
    rw [h1, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl) hadm.2.1] with s hs hsr
    have hsL : s ∈ Set.Icc 0 Lx := ⟨hs.1.le, le_trans hs.2 hx.2⟩
    rw [← hE_rep s hsL, ← hadm.1.2.1 s hsL]
    dsimp [gE, q]
    field_simp [hD0.ne', hsr.ne']; ring
  -- Deduce E(x) * r(x) ≥ min(ρa, E(Lx) * ρb) > 0 for every x ∈ [0, Lx]
  have hEr_pos : ∀ x ∈ Set.Icc 0 Lx, min ρa (E Lx * ρb) ≤ E x * r x := by
    intro x hx
    have hE_uicc : IntegrableOn (fun s => E s * gE s) (Set.uIcc 0 Lx) volume := by
      rw [Set.uIcc_of_le hLx.le]; exact integrableOn_Icc_of_Ioc hE_int_deriv
    have hE_cont : ContinuousOn E (Set.Icc 0 Lx) := by
      have h1 : ContinuousOn (fun t => 1 + ∫ s in (0 : ℝ)..t, (E s * gE s)) (Set.Icc 0 Lx) :=
        continuousOn_const.add (by
          simpa [Set.uIcc_of_le hLx.le] using intervalIntegral.continuousOn_primitive_interval hE_uicc)
      exact h1.congr hE_rep
    have hE_ii : IntervalIntegrable (fun s => -(jstar / D0) * E s) volume 0 Lx :=
      (continuousOn_const.mul hE_cont).intervalIntegrable_of_Icc hLx.le
    by_cases hj : jstar ≤ 0
    · -- -(jstar/D0) * E ≥ 0 ⇒ E(x)*r(x) ≥ ρa
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, (-(jstar / D0) * E s) :=
        intervalIntegral.integral_nonneg hx.1 (fun s _ =>
          mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hj hD0.le)) (hE_pos s).le)
      have hge : ρa ≤ E x * r x := by linarith [hEr_eq x hx]
      exact le_trans (min_le_left _ _) hge
    · -- jstar > 0 ⇒ -(jstar/D0) * E ≤ 0 ⇒ E(Lx)*ρb - E(x)*r(x) = ∫_x^{Lx} (-(jstar/D0) E) ≤ 0
      push Not at hj
      have hLx_eq := hEr_eq Lx ⟨hLx.le, le_rfl⟩
      rw [hadm.1.2.2] at hLx_eq
      have hdiff : E Lx * ρb - E x * r x = ∫ s in x..Lx, (-(jstar / D0) * E s) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hE_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact hx)))
          (hE_ii.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hLx.le]; exact hx)))
        linarith [hEr_eq x hx, hLx_eq]
      have hnp : ∫ s in x..Lx, (-(jstar / D0) * E s) ≤ 0 := by
        have hneg : 0 ≤ ∫ s in x..Lx, -(-(jstar / D0) * E s) :=
          intervalIntegral.integral_nonneg hx.2 (fun s _ => by
            rw [neg_mul, neg_neg]; exact mul_nonneg (div_nonneg hj.le hD0.le) (hE_pos s).le)
        rw [intervalIntegral.integral_neg] at hneg; linarith
      have hge : E Lx * ρb ≤ E x * r x := by linarith
      exact le_trans (min_le_right _ _) hge
  have hmin_pos : 0 < min ρa (E Lx * ρb) := lt_min hρa (mul_pos (hE_pos Lx) hρb)
  have hpos_all : ∀ x ∈ Set.Icc 0 Lx, 0 < r x := fun x hx => by
    have h1 := hEr_pos x hx
    exact (mul_pos_iff_of_pos_left (hE_pos x)).mp (lt_of_lt_of_le hmin_pos h1)
  rcases isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hLx.le⟩ hr_cont with ⟨xmin, hxmin_mem, hxmin⟩
  exact ⟨hpos_all, r xmin, hpos_all xmin hxmin_mem, fun x hx => hxmin hx⟩

/-- Cross-term identity for ANY `IsOpen1DAdmissible` (`H¹(0, L_x)`) profile:
`∫_0^{L_x} (j_* + D_0 r')² / r² = ∫_0^{L_x} (j_*² / r² + D_0² (r'/r)²) + 2 D_0 j_* (ρ_a⁻¹ - ρ_b⁻¹)`. -/
lemma open1D_admissible_cross_term {Lx D0 ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hρa : 0 < ρa) (hρb : 0 < ρb)
    {r r' : ℝ → ℝ} (hadm : IsOpen1DAdmissible Lx D0 ρa ρb jstar r r') :
    Integrable (fun x => jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)) ∧
    (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
      (∫ x in Set.Ioc 0 Lx, (jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2)) +
      2 * D0 * jstar * (ρa⁻¹ - ρb⁻¹) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  rcases open1D_admissible_strict_pos hLx hD0 hρa hρb hadm with ⟨hr_pos, _, _, _⟩
  have hr'_int : Integrable r' (volume.restrict (Set.Ioc 0 Lx)) :=
    h1_1d_integrable_deriv hLx hadm.1
  -- Apply ac_chain_rule_Ioi to F(z) = -z⁻¹ on (0, ∞)
  have hinv_chain := ac_chain_rule_Ioi (a_lo := 0) (r0 := ρa) (F := fun z => -z⁻¹)
    (F' := fun z => z⁻¹ ^ 2) hLx hr'_int
    (fun x hx => by rw [← hadm.1.2.1 x hx]; exact hr_pos x hx)
    (fun z hz => by
      have h1 := (hasDerivAt_inv hz.ne').neg
      convert h1 using 1; rw [neg_neg, inv_pow])
    (ContinuousOn.pow (continuousOn_inv₀.mono (fun z (hz : z ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hz)) 2)
  have hFTC_inv : (∫ x in Set.Ioc 0 Lx, r' x / r x ^ 2) = ρa⁻¹ - ρb⁻¹ := by
    have hL := hinv_chain.2 Lx ⟨hLx.le, le_rfl⟩
    dsimp only at hL
    rw [← hadm.1.2.1 Lx ⟨hLx.le, le_rfl⟩, hadm.1.2.2, intervalIntegral.integral_of_le hLx.le] at hL
    have hcongr : (∫ x in Set.Ioc 0 Lx, (ρa + ∫ s in (0 : ℝ)..x, r' s)⁻¹ ^ 2 * r' x) =
        ∫ x in Set.Ioc 0 Lx, r' x / r x ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
      rw [← hadm.1.2.1 x ⟨hx.1.le, hx.2⟩, inv_pow, div_eq_mul_inv, mul_comm]
    rw [hcongr] at hL; linarith
  have hcross_int : Integrable (fun x => 2 * D0 * jstar * (r' x / r x ^ 2))
      (volume.restrict (Set.Ioc 0 Lx)) := by
    have h1 := hinv_chain.1.const_mul (2 * D0 * jstar)
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [← hadm.1.2.1 x ⟨hx.1.le, hx.2⟩, inv_pow, div_eq_mul_inv]; ring
  have hmain_int : Integrable (fun x => jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)) := by
    have hsub := hadm.2.2.sub hcross_int
    refine hsub.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hp := hr_pos x ⟨hx.1.le, hx.2⟩
    dsimp only [Pi.sub_apply]
    field_simp [hp.ne']; ring
  refine ⟨hmain_int, ?_⟩
  have hpt : ∀ x ∈ Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 =
      (jstar ^ 2 / r x ^ 2 + D0 ^ 2 * (r' x / r x) ^ 2) + 2 * D0 * jstar * (r' x / r x ^ 2) := by
    intro x hx; have hp := hr_pos x ⟨hx.1.le, hx.2⟩; field_simp [hp.ne']; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_add hmain_int hcross_int,
    integral_const_mul, hFTC_inv]

/-- Helper: bounded measurable factor preserves `MemLp · 2`. -/
lemma memLp_two_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {c : ℝ} (_hc : 0 ≤ c) (hf : MemLp f 2 μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bnd : ∀ᵐ x ∂μ, ‖g x‖ ≤ c) :
    MemLp (fun x => g x * f x) 2 μ := by
  have hmul_meas : AEStronglyMeasurable (fun x => g x * f x) μ :=
    hg_meas.mul hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmul_meas]
  refine (hf.integrable_sq.const_mul (c ^ 2)).mono' (hmul_meas.pow 2) ?_
  filter_upwards [hg_bnd] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  rw [Real.norm_eq_abs] at hx
  have hsq : g x ^ 2 ≤ c ^ 2 := by rw [← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Full `H¹(0, L_x)` uniqueness of the 1D open-reservoir KMP minimizer**
(no `C¹` assumption, no `essinf r > 0` assumption). -/
theorem open1D_h1_optimizer_unique {Lx D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    {r1 r1' r2 r2' : ℝ → ℝ}
    (h1_adm : IsOpen1DAdmissible Lx D0 ρa ρb jstar r1 r1')
    (h2_adm : IsOpen1DAdmissible Lx D0 ρa ρb jstar r2 r2')
    (h1_min : ∀ r r', IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' →
      open1DAction Lx D0 cσ jstar r1 r1' ≤ open1DAction Lx D0 cσ jstar r r')
    (hEq12 : open1DAction Lx D0 cσ jstar r2 r2' = open1DAction Lx D0 cσ jstar r1 r1') :
    ∀ x ∈ Set.Icc 0 Lx, r1 x = r2 x := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  rcases open1D_admissible_strict_pos hLx hD0 hρa hρb h1_adm with ⟨hr1_pos, c1, hc1_pos, hrc1⟩
  rcases open1D_admissible_strict_pos hLx hD0 hρa hρb h2_adm with ⟨hr2_pos, c2, hc2_pos, hrc2⟩
  have hr1_cont : ContinuousOn r1 (Set.Icc 0 Lx) := h1_1d_continuousOn hLx h1_adm.1
  have hr2_cont : ContinuousOn r2 (Set.Icc 0 Lx) := h1_1d_continuousOn hLx h2_adm.1
  have hr1'_int : Integrable r1' (volume.restrict (Set.Ioc 0 Lx)) := h1_1d_integrable_deriv hLx h1_adm.1
  have hr2'_int : Integrable r2' (volume.restrict (Set.Ioc 0 Lx)) := h1_1d_integrable_deriv hLx h2_adm.1
  -- Construct geometric mean competitor rm = √(r1 * r2) ∈ IsOpen1DAdmissible
  let u1' : ℝ → ℝ := fun x => r1' x / r1 x
  let u2' : ℝ → ℝ := fun x => r2' x / r2 x
  let rm : ℝ → ℝ := fun x => Real.sqrt (r1 x * r2 x)
  let rm' : ℝ → ℝ := fun x => (1 / 2) * (u1' x + u2' x) * rm x
  have hrm_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < rm x := fun x hx =>
    Real.sqrt_pos.mpr (mul_pos (hr1_pos x hx) (hr2_pos x hx))
  have hrm_cont : ContinuousOn rm (Set.Icc 0 Lx) := (hr1_cont.mul hr2_cont).sqrt
  -- u1', u2' ∈ L²(0, Lx) because r1 ≥ c1 > 0, r2 ≥ c2 > 0
  have hu1'_L2' : MemLp u1' 2 (volume.restrict (Set.Ioc 0 Lx)) := by
    have hmul := memLp_two_bdd_mul (inv_nonneg.mpr hc1_pos.le) h1_adm.1.1
      (((hr1_cont.inv₀ (fun x hx => (hr1_pos x hx).ne')).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.mpr (hr1_pos x ⟨hx.1.le, hx.2⟩))]
        exact inv_anti₀ hc1_pos (hrc1 x ⟨hx.1.le, hx.2⟩))
    exact hmul.ae_eq (Eventually.of_forall (fun x => by dsimp [u1']; ring))
  have hu2'_L2 : MemLp u2' 2 (volume.restrict (Set.Ioc 0 Lx)) := by
    have hmul := memLp_two_bdd_mul (inv_nonneg.mpr hc2_pos.le) h2_adm.1.1
      (((hr2_cont.inv₀ (fun x hx => (hr2_pos x hx).ne')).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.mpr (hr2_pos x ⟨hx.1.le, hx.2⟩))]
        exact inv_anti₀ hc2_pos (hrc2 x ⟨hx.1.le, hx.2⟩))
    exact hmul.ae_eq (Eventually.of_forall (fun x => by dsimp [u2']; ring))
  rcases isCompact_Icc.exists_bound_of_continuousOn hrm_cont with ⟨Mrm, hMrm⟩
  have hMrm_nn : 0 ≤ Mrm := le_trans (norm_nonneg _) (hMrm 0 ⟨le_rfl, hLx.le⟩)
  have hrm'_L2 : MemLp rm' 2 (volume.restrict (Set.Ioc 0 Lx)) := by
    have hsum : MemLp (fun x => (1 / 2) * (u1' x + u2' x)) 2 (volume.restrict (Set.Ioc 0 Lx)) :=
      (hu1'_L2'.add hu2'_L2).const_mul (1 / 2)
    have hmul := memLp_two_bdd_mul hMrm_nn hsum
      ((hrm_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hMrm x ⟨hx.1.le, hx.2⟩)
    exact hmul.ae_eq (Eventually.of_forall (fun x => by dsimp [rm']; ring))
  -- Prove rm(x) = ρa + ∫_0^x rm' via ac_product_rule + ac_chain_rule_Ioi for sqrt
  have hprod12 := ac_product_rule (a1 := ρa) (a2 := ρa) hLx hr1'_int hr2'_int
  have hprod_at : ∀ t ∈ Set.Icc 0 Lx,
      ρa * ρa + ∫ s in (0 : ℝ)..t,
        (r1' s * (ρa + ∫ u in (0 : ℝ)..s, r2' u) + (ρa + ∫ u in (0 : ℝ)..s, r1' u) * r2' s) =
      r1 t * r2 t := fun t ht => by
    have ht1 := hprod12.2 t ht
    dsimp only at ht1
    rw [← h1_adm.1.2.1 t ht, ← h2_adm.1.2.1 t ht] at ht1; linarith
  have hsqrt_chain := ac_chain_rule_Ioi (a_lo := 0) (r0 := ρa * ρa)
    (F := Real.sqrt) (F' := fun z => (2 * Real.sqrt z)⁻¹) hLx hprod12.1
    (fun x hx => by rw [hprod_at x hx]; exact mul_pos (hr1_pos x hx) (hr2_pos x hx))
    (fun z hz => by
      have h1 := Real.hasDerivAt_sqrt hz.ne'
      convert h1 using 1; ring)
    ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).inv₀
      (fun z (hz : 0 < z) => (mul_pos two_pos (Real.sqrt_pos.mpr hz)).ne'))
  have hrm_rep : ∀ x ∈ Set.Icc 0 Lx, rm x = ρa + ∫ s in (0 : ℝ)..x, rm' s := by
    intro x hx
    have h1 := hsqrt_chain.2 x hx
    dsimp only at h1
    rw [hprod_at x hx, Real.sqrt_mul_self hρa.le] at h1
    have hcongr : (∫ s in (0 : ℝ)..x, (2 * Real.sqrt (ρa * ρa + ∫ u in (0 : ℝ)..s,
        (r1' u * (ρa + ∫ v in (0 : ℝ)..u, r2' v) + (ρa + ∫ v in (0 : ℝ)..u, r1' v) * r2' u)))⁻¹ *
        (r1' s * (ρa + ∫ u in (0 : ℝ)..s, r2' u) + (ρa + ∫ u in (0 : ℝ)..s, r1' u) * r2' s)) =
        ∫ s in (0 : ℝ)..x, rm' s := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le hx.1] at hs
      have hsL : s ∈ Set.Icc 0 Lx := ⟨hs.1, le_trans hs.2 hx.2⟩
      rw [hprod_at s hsL, ← h1_adm.1.2.1 s hsL, ← h2_adm.1.2.1 s hsL]
      dsimp [rm', u1', u2', rm]
      have hp1 := hr1_pos s hsL; have hp2 := hr2_pos s hsL
      have hsq : Real.sqrt (r1 s * r2 s) ^ 2 = r1 s * r2 s := Real.sq_sqrt (mul_pos hp1 hp2).le
      have hsp : 0 < Real.sqrt (r1 s * r2 s) := Real.sqrt_pos.mpr (mul_pos hp1 hp2)
      field_simp [hp1.ne', hp2.ne', hsp.ne']; rw [hsq]
    rw [hcongr] at h1; dsimp [rm]; linarith
  have hrm_L : rm Lx = ρb := by
    dsimp [rm]; rw [h1_adm.1.2.2, h2_adm.1.2.2, Real.sqrt_mul_self hρb.le]
  have hrm_h1 : IsH1_1D Lx ρa ρb rm rm' := ⟨hrm'_L2, hrm_rep, hrm_L⟩
  have hrm_int_act : Integrable (fun x => (jstar + D0 * rm' x) ^ 2 / rm x ^ 2)
      (volume.restrict (Set.Ioc 0 Lx)) := by
    -- rm ≥ √(c1 c2) > 0, jstar + D0 rm' ∈ L² ⇒ (jstar + D0 rm')² / rm² ∈ L¹
    have hnum_L2 : MemLp (fun x => jstar + D0 * rm' x) 2 (volume.restrict (Set.Ioc 0 Lx)) :=
      (memLp_const jstar).add (hrm'_L2.const_mul D0)
    have hnum_sq : Integrable (fun x => (jstar + D0 * rm' x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) :=
      hnum_L2.integrable_sq
    have hrm_inv_cont : ContinuousOn (fun x => (rm x ^ 2)⁻¹) (Set.Icc 0 Lx) :=
      (hrm_cont.pow 2).inv₀ (fun x hx => (sq_pos_of_pos (hrm_pos x hx)).ne')
    have hmul := hnum_sq.bdd_mul (c := (c1 * c2)⁻¹)
      ((hrm_inv_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have h1 := hrc1 x ⟨hx.1.le, hx.2⟩; have h2 := hrc2 x ⟨hx.1.le, hx.2⟩
        have hsq : rm x ^ 2 = r1 x * r2 x := Real.sq_sqrt (mul_pos (hr1_pos x ⟨hx.1.le, hx.2⟩)
          (hr2_pos x ⟨hx.1.le, hx.2⟩)).le
        rw [hsq, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos (hr1_pos x ⟨hx.1.le, hx.2⟩)
          (hr2_pos x ⟨hx.1.le, hx.2⟩)))]
        exact inv_anti₀ (mul_pos hc1_pos hc2_pos) (mul_le_mul h1 h2 hc2_pos.le (hr1_pos x ⟨hx.1.le, hx.2⟩).le))
    exact hmul.congr (Eventually.of_forall (fun x => by ring))
  have hrm_adm : IsOpen1DAdmissible Lx D0 ρa ρb jstar rm rm' :=
    ⟨hrm_h1, by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hrm_pos x ⟨hx.1.le, hx.2⟩,
      hrm_int_act⟩
  -- Midpoint strict convexity on the split integrals!
  rcases open1D_admissible_cross_term hLx hD0 hρa hρb h1_adm with ⟨hi1, hsp1⟩
  rcases open1D_admissible_cross_term hLx hD0 hρa hρb h2_adm with ⟨hi2, hsp2⟩
  rcases open1D_admissible_cross_term hLx hD0 hρa hρb hrm_adm with ⟨him, hspm⟩
  have hiu_sq : Integrable (fun x => (u1' x - u2' x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) :=
    (hu1'_L2'.sub hu2'_L2).integrable_sq
  have hmid_pt : ∀ x ∈ Set.Ioc 0 Lx,
      (jstar ^ 2 / rm x ^ 2 + D0 ^ 2 * (rm' x / rm x) ^ 2) + (D0 ^ 2 / 4) * (u1' x - u2' x) ^ 2 ≤
      (1 / 2) * (jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2) +
      (1 / 2) * (jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2) := by
    intro x hx
    have h1 := hr1_pos x ⟨hx.1.le, hx.2⟩; have h2 := hr2_pos x ⟨hx.1.le, hx.2⟩
    have hm := hrm_pos x ⟨hx.1.le, hx.2⟩
    have hrm_sq : rm x ^ 2 = r1 x * r2 x := Real.sq_sqrt (mul_pos h1 h2).le
    have hrm_rat : rm' x / rm x = (1 / 2) * (u1' x + u2' x) := by dsimp [rm']; field_simp [hm.ne']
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
  have hint_le := integral_mono_ae
    (show Integrable (fun x => (jstar ^ 2 / rm x ^ 2 + D0 ^ 2 * (rm' x / rm x) ^ 2) +
      (D0 ^ 2 / 4) * (u1' x - u2' x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) from
      him.add (hiu_sq.const_mul (D0 ^ 2 / 4)))
    (show Integrable (fun x => (1 / 2) * (jstar ^ 2 / r1 x ^ 2 + D0 ^ 2 * (r1' x / r1 x) ^ 2) +
      (1 / 2) * (jstar ^ 2 / r2 x ^ 2 + D0 ^ 2 * (r2' x / r2 x) ^ 2)) (volume.restrict (Set.Ioc 0 Lx)) from
      (hi1.const_mul (1 / 2)).add (hi2.const_mul (1 / 2)))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hmid_pt x hx)
  rw [integral_add him (hiu_sq.const_mul (D0 ^ 2 / 4)),
    integral_add (hi1.const_mul (1 / 2)) (hi2.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have hmin_m := h1_min rm rm' hrm_adm
  dsimp [open1DAction] at hmin_m hEq12
  have hc_pos : 0 < 1 / (4 * cσ) := by positivity
  have hmin_m' : (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) ≤
      (∫ x in Set.Ioc 0 Lx, (jstar + D0 * rm' x) ^ 2 / rm x ^ 2) := by nlinarith
  have hEq12' : (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r2' x) ^ 2 / r2 x ^ 2) =
      (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) := by nlinarith
  rw [hsp1, hspm] at hmin_m'
  rw [hsp2, hsp1] at hEq12'
  have hint_u0 : (∫ x in Set.Ioc 0 Lx, (u1' x - u2' x) ^ 2) = 0 := by
    have hle0 : (D0 ^ 2 / 4) * (∫ x in Set.Ioc 0 Lx, (u1' x - u2' x) ^ 2) ≤ 0 := by linarith
    have hge0 : 0 ≤ ∫ x in Set.Ioc 0 Lx, (u1' x - u2' x) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
    have hD2 : 0 < D0 ^ 2 / 4 := by positivity
    nlinarith
  have hae0 : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Lx), u1' x = u2' x := by
    have hsq0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _)) hiu_sq).mp hint_u0
    filter_upwards [hsq0] with x hx
    linarith [sq_eq_zero_iff.mp hx]
  -- Apply ac_chain_rule_Ioi for log to r1 and r2: log(r1 x) = log ρa + ∫_0^x u1' = log ρa + ∫_0^x u2' = log(r2 x)
  have hlog1 := ac_chain_rule_Ioi (a_lo := 0) (r0 := ρa) (F := Real.log) (F' := fun z => z⁻¹) hLx hr1'_int
    (fun x hx => by rw [← h1_adm.1.2.1 x hx]; exact hr1_pos x hx)
    (fun z hz => Real.hasDerivAt_log hz.ne')
    (continuousOn_inv₀.mono (fun z (hz : 0 < z) => hz.ne'))
  have hlog2 := ac_chain_rule_Ioi (a_lo := 0) (r0 := ρa) (F := Real.log) (F' := fun z => z⁻¹) hLx hr2'_int
    (fun x hx => by rw [← h2_adm.1.2.1 x hx]; exact hr2_pos x hx)
    (fun z hz => Real.hasDerivAt_log hz.ne')
    (continuousOn_inv₀.mono (fun z (hz : 0 < z) => hz.ne'))
  intro x hx
  have hl1 := hlog1.2 x hx
  have hl2 := hlog2.2 x hx
  dsimp only at hl1 hl2
  rw [← h1_adm.1.2.1 x hx, intervalIntegral.integral_of_le hx.1] at hl1
  rw [← h2_adm.1.2.1 x hx, intervalIntegral.integral_of_le hx.1] at hl2
  have heq_int : (∫ s in Set.Ioc 0 x, (ρa + ∫ u in (0 : ℝ)..s, r1' u)⁻¹ * r1' s) =
      ∫ s in Set.Ioc 0 x, (ρa + ∫ u in (0 : ℝ)..s, r2' u)⁻¹ * r2' s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hx.2) le_rfl) hae0] with s hs hsu
    have hsL : s ∈ Set.Icc 0 Lx := ⟨hs.1.le, le_trans hs.2 hx.2⟩
    rw [← h1_adm.1.2.1 s hsL, ← h2_adm.1.2.1 s hsL]
    dsimp [u1', u2'] at hsu
    rw [mul_comm, ← div_eq_mul_inv, mul_comm, ← div_eq_mul_inv, hsu]
  have hlog_eq : Real.log (r1 x) = Real.log (r2 x) := by linarith
  have hexp := congrArg Real.exp hlog_eq
  rwa [Real.exp_log (hr1_pos x hx), Real.exp_log (hr2_pos x hx)] at hexp

/-! ## 3. Piecewise-Linear Tent Competitor in `H¹(0, L_x)` (Large-Current Upper Bound) -/

/-- For every super-threshold current `|j_*| > D_0 |ρ_a - ρ_b| / L_x`, the explicit
piecewise-linear 1D tent profile `r_tent ∈ H¹(0, L_x)` gives an admissible competitor with
`open1DAction r_tent r_tent' = (D_0 |j_*| / c_σ) (ρ_in⁻¹ - ρ_m⁻¹) < D_0 |j_*| / (c_σ ρ_in)`. -/
theorem open1D_superthreshold_tent_upper {Lx D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hj_gt : D0 * |ρa - ρb| / Lx < |jstar|) :
    let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
    let ρm : ℝ := (ρa + ρb) / 2 + |jstar| * Lx / (2 * D0)
    ∃ r r' : ℝ → ℝ,
      IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' ∧
      open1DAction Lx D0 cσ jstar r r' = (D0 * |jstar| / cσ) * (ρin⁻¹ - ρm⁻¹) ∧
      open1DAction Lx D0 cσ jstar r r' < D0 * |jstar| / (cσ * ρin) := by
  intro ρin ρm
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hj_pos : 0 < |jstar| := lt_of_le_of_lt (by positivity) hj_gt
  have hρm_pos : 0 < ρm := by dsimp [ρm]; positivity
  have hρin_pos : 0 < ρin := by dsimp [ρin]; split_ifs <;> assumption
  set s : ℝ := |jstar| / D0
  have hs_pos : 0 < s := div_pos hj_pos hD0
  set xm : ℝ := (Lx + (ρb - ρa) / s) / 2
  have hxm_abs : |ρb - ρa| / s < Lx := by
    dsimp [s]; rw [div_div_eq_mul_div, div_lt_iff₀ hj_pos, abs_sub_comm]
    have h2 := (div_lt_iff₀ hLx).mp hj_gt; nlinarith
  have hxm_gt0 : 0 < xm := by
    have h2 : -((ρb - ρa) / s) ≤ |ρb - ρa| / s := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) hs_pos.le
    dsimp [xm]; linarith
  have hxm_ltL : xm < Lx := by
    have h2 : (ρb - ρa) / s ≤ |ρb - ρa| / s :=
      div_le_div_of_nonneg_right (le_abs_self _) hs_pos.le
    dsimp [xm]; linarith
  have hmatch : ρa + s * xm = ρb + s * (Lx - xm) := by
    dsimp [xm]; field_simp [hs_pos.ne']; ring
  have hval_m : ρa + s * xm = ρm := by
    dsimp [xm, ρm, s]; field_simp [hj_pos.ne', hD0.ne']; ring
  let r : ℝ → ℝ := fun x => if x ≤ xm then ρa + s * x else ρb + s * (Lx - x)
  let r' : ℝ → ℝ := fun x => if x ≤ xm then s else -s
  have hr_pos : ∀ x ∈ Set.Icc 0 Lx, min ρa ρb ≤ r x := fun x hx => by
    dsimp [r]; split_ifs
    · have : 0 ≤ s * x := mul_nonneg hs_pos.le hx.1
      linarith [min_le_left ρa ρb]
    · have : 0 ≤ s * (Lx - x) := mul_nonneg hs_pos.le (by linarith [hx.2])
      linarith [min_le_right ρa ρb]
  have hr_gt0 : ∀ x ∈ Set.Icc 0 Lx, 0 < r x := fun x hx =>
    lt_of_lt_of_le (lt_min hρa hρb) (hr_pos x hx)
  have hr'_meas : AEStronglyMeasurable r' (volume.restrict (Set.Ioc 0 Lx)) :=
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
  have hr'_L2 : MemLp r' 2 (volume.restrict (Set.Ioc 0 Lx)) := by
    rw [memLp_two_iff_integrable_sq hr'_meas]
    have hsq : ∀ x, r' x ^ 2 = s ^ 2 := fun x => by dsimp [r']; split_ifs <;> ring
    simp_rw [hsq]; exact integrable_const _
  have hr'_int : Integrable r' (volume.restrict (Set.Ioc 0 Lx)) := hr'_L2.integrable one_le_two
  have hr'_ii : IntervalIntegrable r' volume 0 Lx :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le).mpr hr'_int
  have hr_rep : ∀ x ∈ Set.Icc 0 Lx, r x = ρa + ∫ u in (0 : ℝ)..x, r' u := by
    intro x hx
    by_cases hle : x ≤ xm
    · have hcongr : (∫ u in (0 : ℝ)..x, r' u) = ∫ u in (0 : ℝ)..x, s := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [Set.uIcc_of_le hx.1] at hu
        dsimp [r']; simp only [le_trans hu.2 hle, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [r]; simp only [hle, ↓reduceIte]; ring
    · push Not at hle
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hr'_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact ⟨hxm_gt0.le, hxm_ltL.le⟩)))
        (hr'_ii.mono_set (by
          rw [Set.uIcc_of_le hLx.le, Set.uIcc_of_le hle.le]
          exact fun t ht => ⟨le_trans hxm_gt0.le ht.1, le_trans ht.2 hx.2⟩))
      have hpart1 : (∫ u in (0 : ℝ)..xm, r' u) = s * xm := by
        have hc : (∫ u in (0 : ℝ)..xm, r' u) = ∫ u in (0 : ℝ)..xm, s :=
          intervalIntegral.integral_congr (fun u hu => by
            rw [Set.uIcc_of_le hxm_gt0.le] at hu; dsimp [r']; simp only [hu.2, ↓reduceIte])
        rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      have hpart2 : (∫ u in xm..x, r' u) = (-s) * (x - xm) := by
        rw [intervalIntegral.integral_of_le hle.le]
        have hc : (∫ u in Set.Ioc xm x, r' u) = ∫ u in Set.Ioc xm x, (-s) :=
          setIntegral_congr_fun measurableSet_Ioc (fun u hu => by
            dsimp [r']; simp only [not_le.mpr hu.1, ↓reduceIte])
        rw [hc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring
      rw [← h1, hpart1, hpart2]
      dsimp [r]; simp only [not_le.mpr hle, ↓reduceIte]
      linarith [hmatch]
  have hr_L : r Lx = ρb := by
    dsimp [r]; simp only [not_le.mpr hxm_ltL, ↓reduceIte]; ring
  -- Compute exact action of the tent competitor by splitting at xm
  have hact_int_L : IntervalIntegrable (fun x => (jstar + D0 * r' x) ^ 2 / r x ^ 2) volume 0 Lx := by
    have hnum_L2 : MemLp (fun x => jstar + D0 * r' x) 2 (volume.restrict (Set.Ioc 0 Lx)) :=
      (memLp_const jstar).add (hr'_L2.const_mul D0)
    have hnum_sq : Integrable (fun x => (jstar + D0 * r' x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) :=
      hnum_L2.integrable_sq
    have hr_cont : ContinuousOn r (Set.Icc 0 Lx) := h1_1d_continuousOn hLx ⟨hr'_L2, hr_rep, hr_L⟩
    have hm_pos : 0 < min ρa ρb := lt_min hρa hρb
    have hinv_cont : ContinuousOn (fun x => (r x ^ 2)⁻¹) (Set.Icc 0 Lx) :=
      (hr_cont.pow 2).inv₀ (fun x hx => (sq_pos_of_pos (hr_gt0 x hx)).ne')
    have hmul := hnum_sq.bdd_mul (c := ((min ρa ρb) ^ 2)⁻¹)
      ((hinv_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hge := hr_pos x ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (hr_gt0 x ⟨hx.1.le, hx.2⟩)))]
        exact inv_anti₀ (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le hge 2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le]
    exact hmul.congr (Eventually.of_forall (fun x => by ring))
  have hadm : IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' :=
    ⟨⟨hr'_L2, hr_rep, hr_L⟩,
     by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hr_gt0 x ⟨hx.1.le, hx.2⟩,
     (intervalIntegrable_iff_integrableOn_Ioc_of_le hLx.le).mp hact_int_L⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hact_int_L.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hLx.le]; exact ⟨hxm_gt0.le, hxm_ltL.le⟩)))
    (hact_int_L.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hLx.le]; exact ⟨hxm_gt0.le, hxm_ltL.le⟩)))
  have hact_val : (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
      4 * D0 * |jstar| * (ρin⁻¹ - ρm⁻¹) := by
    rw [← intervalIntegral.integral_of_le hLx.le, ← hsplit]
    by_cases hj : 0 ≤ jstar
    · -- jstar > 0: on [0, xm], jstar + D0 s = 2 jstar; on (xm, Lx], jstar - D0 s = 0
      have hj_p : 0 < jstar := lt_of_le_of_ne hj (fun h0 => by rw [← h0, abs_zero] at hj_pos; exact lt_irrefl 0 hj_pos)
      have hρin_eq : ρin = ρa := by dsimp [ρin]; simp only [hj, ↓reduceIte]
      have hD0s : D0 * s = jstar := by dsimp [s]; rw [abs_of_nonneg hj]; field_simp [hD0.ne']
      have hp2 : (∫ x in xm..Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) = 0 := by
        rw [intervalIntegral.integral_of_le hxm_ltL.le]
        have hz : ∀ x ∈ Set.Ioc xm Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 = 0 := fun x hx => by
          dsimp [r']; simp only [not_le.mpr hx.1, ↓reduceIte, mul_neg, hD0s, add_neg_cancel,
            zero_pow two_ne_zero, zero_div]
        rw [setIntegral_congr_fun measurableSet_Ioc hz, integral_zero]
      have hp1 : (∫ x in (0 : ℝ)..xm, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
          4 * D0 * jstar * (ρa⁻¹ - ρm⁻¹) := by
        have hc : (∫ x in (0 : ℝ)..xm, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
            ∫ x in (0 : ℝ)..xm, 4 * jstar ^ 2 / (ρa + s * x) ^ 2 := by
          refine intervalIntegral.integral_congr (fun x hx => ?_)
          rw [Set.uIcc_of_le hxm_gt0.le] at hx
          dsimp [r, r']; simp only [hx.2, ↓reduceIte, hD0s]; ring
        rw [hc]
        let F1 : ℝ → ℝ := fun x => -(4 * D0 * jstar) * (ρa + s * x)⁻¹
        have hder : ∀ x ∈ Set.uIcc 0 xm, HasDerivAt F1 (4 * jstar ^ 2 / (ρa + s * x) ^ 2) x := by
          intro x hx; rw [Set.uIcc_of_le hxm_gt0.le] at hx
          have hp : 0 < ρa + s * x := by nlinarith [mul_nonneg hs_pos.le hx.1]
          have hl : HasDerivAt (fun t => ρa + s * t) s x := by
            simpa using ((hasDerivAt_id x).const_mul s).const_add ρa
          have h1 := (hl.inv hp.ne').const_mul (-(4 * D0 * jstar))
          convert h1 using 1
          dsimp [s]; rw [abs_of_nonneg hj]; field_simp [hD0.ne', hp.ne']
        have hcont : ContinuousOn (fun x => 4 * jstar ^ 2 / (ρa + s * x) ^ 2) (Set.Icc 0 xm) := by
          refine continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) ?_
          intro x hx; exact (sq_pos_of_pos (by nlinarith [mul_nonneg hs_pos.le hx.1])).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc hxm_gt0.le)]
        dsimp [F1]; rw [mul_zero, add_zero, hval_m]; ring
      rw [hp1, hp2, add_zero, hρin_eq, abs_of_nonneg hj]
    · -- jstar < 0: on [0, xm], jstar + D0 s = 0; on (xm, Lx], jstar - D0 s = 2 jstar
      push Not at hj
      have hρin_eq : ρin = ρb := by dsimp [ρin]; simp only [not_le.mpr hj, ↓reduceIte]
      have hD0s : D0 * s = -jstar := by dsimp [s]; rw [abs_of_neg hj]; field_simp [hD0.ne']
      have hp1 : (∫ x in (0 : ℝ)..xm, (jstar + D0 * r' x) ^ 2 / r x ^ 2) = 0 := by
        have hc : (∫ x in (0 : ℝ)..xm, (jstar + D0 * r' x) ^ 2 / r x ^ 2) = ∫ _ in (0 : ℝ)..xm, (0 : ℝ) :=
          intervalIntegral.integral_congr (fun x hx => by
            rw [Set.uIcc_of_le hxm_gt0.le] at hx
            dsimp [r']; simp only [hx.2, ↓reduceIte, hD0s, add_neg_cancel, zero_pow two_ne_zero, zero_div])
        rw [hc, intervalIntegral.integral_zero]
      have hp2 : (∫ x in xm..Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
          4 * D0 * (-jstar) * (ρb⁻¹ - ρm⁻¹) := by
        rw [intervalIntegral.integral_of_le hxm_ltL.le]
        have hc : (∫ x in Set.Ioc xm Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) =
            ∫ x in Set.Ioc xm Lx, 4 * jstar ^ 2 / (ρb + s * (Lx - x)) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
          dsimp [r, r']; simp only [not_le.mpr hx.1, ↓reduceIte, mul_neg, hD0s]; ring
        rw [hc, ← intervalIntegral.integral_of_le hxm_ltL.le]
        let F2 : ℝ → ℝ := fun x => (4 * D0 * (-jstar)) * (ρb + s * (Lx - x))⁻¹
        have hder : ∀ x ∈ Set.uIcc xm Lx, HasDerivAt F2 (4 * jstar ^ 2 / (ρb + s * (Lx - x)) ^ 2) x := by
          intro x hx; rw [Set.uIcc_of_le hxm_ltL.le] at hx
          have hp : 0 < ρb + s * (Lx - x) := by nlinarith [mul_nonneg hs_pos.le (by linarith [hx.2] : 0 ≤ Lx - x)]
          have hl : HasDerivAt (fun t => ρb + s * (Lx - t)) (-s) x := by
            have h1 := (((hasDerivAt_id x).const_sub Lx).const_mul s).const_add ρb
            simpa [mul_neg, mul_one] using h1
          have h1 := (hl.inv hp.ne').const_mul (4 * D0 * (-jstar))
          convert h1 using 1
          dsimp [s]; rw [abs_of_neg hj]; field_simp [hD0.ne', hp.ne']
        have hcont : ContinuousOn (fun x => 4 * jstar ^ 2 / (ρb + s * (Lx - x)) ^ 2) (Set.Icc xm Lx) := by
          refine continuousOn_const.div
            ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).pow 2) ?_
          intro x hx
          exact (sq_pos_of_pos (by nlinarith [mul_nonneg hs_pos.le (by linarith [hx.2] : 0 ≤ Lx - x)])).ne'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable_of_Icc hxm_ltL.le)]
        dsimp [F2]; rw [sub_self, mul_zero, add_zero, ← hmatch, hval_m]; ring
      rw [hp1, hp2, zero_add, hρin_eq, abs_of_neg hj]
  refine ⟨r, r', hadm, ?_, ?_⟩
  · dsimp [open1DAction]; rw [hact_val]; field_simp [hcσ.ne']
  · dsimp [open1DAction]; rw [hact_val]
    have h1 : (1 / (4 * cσ)) * (4 * D0 * |jstar| * (ρin⁻¹ - ρm⁻¹)) =
        D0 * |jstar| / (cσ * ρin) - D0 * |jstar| / (cσ * ρm) := by
      field_simp [hcσ.ne', hρin_pos.ne', hρm_pos.ne']
    have h2 : 0 < D0 * |jstar| / (cσ * ρm) := by positivity
    linarith

end MFT3DLaws

end
