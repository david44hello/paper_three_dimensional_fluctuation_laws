-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.OpenReservoirH1
public import MFT3DLaws.Theorem2Dynamic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Open-Reservoir 3D Lifting, Pure OT-6 Slice Derivation, and Complete Theorem 2(4a–4b)

This file closes all four remaining gaps in Theorem 2(4a–4b) (`s107_thm2_part4_open_reservoir_restoration`)
with **zero assumed own-paper steps**:

1. **1D → 3D static lifting (`open1D_lift_to_static`)**: every `IsOpen1DAdmissible` profile `(r, r')`
   lifts to `IsOpenStaticAdmissible` with genuine 3D distributional weak gradient `HasOpenWeakGrad3D`
   (all 3 components `∂_x, ∂_{y₁}, ∂_{y₂}`) and weak no-wall-flux divergence-free current against
   `IsOpenSpatialTest`, scaling the KMP action by `A_⊥ = volume.real Ωp`.
2. **3D static → `T`-periodic inclusion (`openStatic_to_periodic`)**: every `IsOpenStaticAdmissible`
   triple embeds constantly in `t` into `IsOpenPeriodicAdmissible` (proving weak `T`-periodic
   continuity against `IsOpenPeriodicTest`) with identical action rate.
3. **Pure OT-6 slice & logarithmic bridge (`openPeriodic_null_slice_bridge`)**: from
   `IsOpenPeriodicBase` + `LionsMagenesChainRuleOT6` (Brézis 1973 Lemma 3.3 / Lions–Magenes
   nonlinear chain rule), constructs a `δ`-independent null-modified curried triple `(ρ̃, g̃, j̃)`
   agreeing with `(ρ, gradρ, j)` a.e., and **proves** (never assumes):
   - `LionsMagenesSliceOT6` for every `δ > 0` by plugging `Hr(x, r) = (p(x) - 1)/(r + δ) - ℓ(x)`
     into `LionsMagenesChainRuleOT6` and using the space-time mean axial current `L_x A_⊥ j_*`;
   - `∫_0^{L_x} g_δ(x) dx = D_0 log((ρ_b + δ)/(ρ_a + δ))` from a.e. `IsH1_1D` fibers +
     `ac_chain_rule_Ioi` + Fubini;
   - every `y`-, `t`-, and `x`-slice integrability hypothesis of `Theorem2Dynamic`.
4. **Complete Theorem 2(4a–4b) (`theorem2_part4_open_reservoir_complete`)**:
   - Trajectory-wide `-O(1)` floor (Part 4a) for every `IsOpenPeriodicBase` + `LionsMagenesChainRuleOT6`;
   - Exact rate equality `openPeriodicRate T = openStaticRate = A_⊥ * open1DRate`, `T → ∞` limit,
     attainment by the explicit smooth strictly positive 1D optimizer across all 4 regimes, and
     full `H¹(0, L_x)` uniqueness (`open1D_h1_optimizer_unique`);
   - General transverse-BC rate equality for any `(AdmS, AdmP)` sandwiched between 1D lifts and
     `IsOpenPeriodicBase` + `LionsMagenesChainRuleOT6` (simultaneously covering BOTH insulating
     Neumann walls AND flat-torus `𝕋²` cross-sections);
   - Two-sided super-threshold bounds (from `open1D_superthreshold_tent_upper` + Part 4a floor) and
     exact asymptotic slopes `D_0 A_⊥ / (c_σ ρ_a)` and `D_0 A_⊥ / (c_σ ρ_b)` for the concrete
     `openStaticRate`.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff

/-! ## Part 1: Product-Measure Helpers, Compact-Support Divergence, and Smooth 1D Admissibility -/

/-- Measure-preserving permutation `(x, (t, y)) ↦ (t, (x, y))` between
`openSpaceTimeMeasure Lx T Ωp` and `(volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)`. -/
def openSpaceTimeSwapEquiv : ℝ × ℝ × E2 ≃ᵐ ℝ × (ℝ × E2) :=
  (MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl E2)).trans
      MeasurableEquiv.prodAssoc)

lemma openSpaceTimeSwapEquiv_apply (p : ℝ × ℝ × E2) :
    openSpaceTimeSwapEquiv p = (p.2.1, (p.1, p.2.2)) := rfl

lemma openSpaceTimeSwapEquiv_symm_apply (q : ℝ × (ℝ × E2)) :
    openSpaceTimeSwapEquiv.symm q = (q.2.1, q.1, q.2.2) := rfl

lemma measurePreserving_openSpaceTimeSwap (Lx T : ℝ) (Ωp : Set E2)
    (hΩp_fin : volume Ωp ≠ ⊤) :
    MeasurePreserving openSpaceTimeSwapEquiv
      (openSpaceTimeMeasure Lx T Ωp)
      ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure (volume.restrict Ωp) := ⟨by simp [hΩp_fin.lt_top]⟩
  have h1 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) Lx))
    (volume.restrict (Set.Ioc (0 : ℝ) T)) (volume.restrict Ωp)
  have h2 := (Measure.measurePreserving_swap (μ := volume.restrict (Set.Ioc (0 : ℝ) Lx))
    (ν := volume.restrict (Set.Ioc (0 : ℝ) T))).prod (MeasurePreserving.id (volume.restrict Ωp))
  have h3 := MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) T))
    (volume.restrict (Set.Ioc (0 : ℝ) Lx)) (volume.restrict Ωp)
  exact h3.comp (h2.comp h1.symm)

/-- A continuous function on `[0, Lx]` that is strictly positive a.e. on `(0, Lx]` is
nonnegative everywhere on `[0, Lx]`. -/
lemma continuousOn_nonneg_of_ae_pos_Ioc {Lx : ℝ} (hLx : 0 < Lx) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 Lx))
    (hpos : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Lx), 0 < f x) :
    ∀ x ∈ Set.Icc 0 Lx, 0 ≤ f x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 (f x) := Iio_mem_nhds hlt
  have hnhds : f ⁻¹' Set.Iio 0 ∈ 𝓝[Set.Icc 0 Lx] x := hcont x hx hmem
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨ε, hε, hsub⟩
  set a : ℝ := max 0 (x - ε / 2)
  set b : ℝ := min Lx (x + ε / 2)
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hLx, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
  have hIoo_sub : Set.Ioo a b ⊆ Set.Ioc 0 Lx := fun t ht =>
    ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, le_of_lt (lt_of_lt_of_le ht.2 (min_le_left _ _))⟩
  have hIoo_neg : ∀ t ∈ Set.Ioo a b, f t < 0 := fun t ht => by
    have ht_icc : t ∈ Set.Icc 0 Lx := ⟨(hIoo_sub ht).1.le, (hIoo_sub ht).2⟩
    have ht_ball : t ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : x - ε / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      have h2 : t < x + ε / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
      constructor <;> linarith
    exact hsub ⟨ht_ball, ht_icc⟩
  have hnull : volume (Set.Ioo a b) = 0 := by
    have hmeas0 : (volume.restrict (Set.Ioc 0 Lx)) {t | ¬ (0 < f t)} = 0 := ae_iff.mp hpos
    rw [Measure.restrict_apply' measurableSet_Ioc] at hmeas0
    have hle : volume (Set.Ioo a b) ≤ volume ({t | ¬ (0 < f t)} ∩ Set.Ioc 0 Lx) :=
      measure_mono (fun t ht => ⟨not_lt.mpr (hIoo_neg t ht).le, hIoo_sub ht⟩)
    exact le_antisymm (hle.trans (le_of_eq hmeas0)) bot_le
  rw [Real.volume_Ioo] at hnull
  have hpos_vol : (0 : ℝ≥0∞) < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hpos_vol.ne' hnull

/-- Every positive `C¹([0, L_x])` profile with Dirichlet endpoints `(ρ_a, ρ_b)` belongs to
`IsOpen1DAdmissible`. -/
lemma smooth_1d_isOpen1DAdmissible {Lx D0 ρa ρb jstar : ℝ} (_hLx : 0 < Lx)
    {r r' : ℝ → ℝ}
    (hr0 : r 0 = ρa) (hrL : r Lx = ρb)
    (hr_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < r x)
    (hr_der : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x)
    (hr'_cont : ContinuousOn r' (Set.Icc 0 Lx)) :
    IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) := ⟨by simp [Real.volume_Ioc]⟩
  have hr_cont : ContinuousOn r (Set.Icc 0 Lx) := fun x hx =>
    (hr_der x hx).continuousAt.continuousWithinAt
  have hr'_L2 : MemLp r' 2 (volume.restrict (Set.Ioc 0 Lx)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hr'_cont with ⟨M, hM⟩
    refine MemLp.of_bound
      ((hr'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hM x ⟨hx.1.le, hx.2⟩
  have hr_rep : ∀ x ∈ Set.Icc 0 Lx, r x = ρa + ∫ s in (0 : ℝ)..x, r' s := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hr_der t (by
        rw [Set.uIcc_of_le hx.1] at ht; exact ⟨ht.1, le_trans ht.2 hx.2⟩))
      ((hr'_cont.mono (by
        rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
    linarith [hftc, hr0]
  have hact_cont : ContinuousOn (fun x => (jstar + D0 * r' x) ^ 2 / r x ^ 2) (Set.Icc 0 Lx) := by
    refine ContinuousOn.div ((continuousOn_const.add (continuousOn_const.mul hr'_cont)).pow 2)
      (hr_cont.pow 2) ?_
    intro x hx; exact (sq_pos_of_pos (hr_pos x hx)).ne'
  refine ⟨⟨hr'_L2, hr_rep, hrL⟩, ?_, hact_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hr_pos x ⟨hx.1.le, hx.2⟩

/-- Integral of a directional derivative of a compactly supported `C¹` function on `E2` is `0`. -/
lemma integral_fderiv_compact_eq_zero_E2 {ψ : E2 → ℝ}
    (hψ_diff : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) (k : Fin 2) :
    (∫ y : E2, fderiv ℝ ψ y (EuclideanSpace.single k 1)) = 0 := by
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E2)) (f := fun _ : E2 => (1 : ℝ)) (g := ψ)
    (v := EuclideanSpace.single k 1)
    (by simp [fderiv_const_apply])
    (by
      have hcont : Continuous (fun y : E2 => fderiv ℝ ψ y (EuclideanSpace.single k 1)) :=
        (hψ_diff.continuous_fderiv (by simp)).clm_apply continuous_const
      have hsupp : HasCompactSupport (fun y : E2 => fderiv ℝ ψ y (EuclideanSpace.single k 1)) :=
        (hψ_supp.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) rfl
      simpa only [one_mul] using hcont.integrable_of_hasCompactSupport hsupp)
    (by simpa only [one_mul] using hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp)
    (fun _ _ => differentiableAt_const 1)
    (fun y _ => hψ_diff.differentiable (by simp) y)
  simp at h1
  exact h1

/-! ## Part 2: 1D → 3D Static Lifting (`open1D_lift_to_static`) -/

/-- **1D → 3D static open-reservoir lifting.**
Every `IsOpen1DAdmissible` profile `(r, r')` lifts to `IsOpenStaticAdmissible`
`(ρ(x, y) = r x, gradρ = (r' x, 0, 0), j = (j_*, 0, 0))` with genuine 3D distributional weak
gradient `HasOpenWeakGrad3D` (binding all 3 components) and weak divergence-free no-wall-flux
condition against `IsOpenSpatialTest`, with exact static action `A_⊥ * open1DAction`. -/
theorem open1D_lift_to_static {Ωp : Set E2} {Lx D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hΩp_meas : MeasurableSet Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    {r r' : ℝ → ℝ} (hr : IsOpen1DAdmissible Lx D0 ρa ρb jstar r r') :
    let ρ : ℝ × E2 → ℝ := fun p => r p.1
    let gradρ : ℝ × E2 → Fin 3 → ℝ := fun p i => if i = 0 then r' p.1 else 0
    let j : ℝ × E2 → Fin 3 → ℝ := fun _ i => if i = 0 then jstar else 0
    IsOpenStaticAdmissible Ωp Lx D0 ρa ρb jstar ρ gradρ j ∧
    openStaticAction Ωp Lx D0 cσ ρ gradρ j =
      volume.real Ωp * open1DAction Lx D0 cσ jstar r r' := by
  intro ρ gradρ j
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure (volume.restrict Ωp) := ⟨by simp [hΩp_fin.lt_top]⟩
  have : IsFiniteMeasure (openSpaceMeasure Lx Ωp) := by
    unfold openSpaceMeasure; infer_instance
  rcases hr with ⟨hr_h1, hr_pos, hr_act⟩
  have hr_cont : ContinuousOn r (Set.Icc 0 Lx) := h1_1d_continuousOn hLx hr_h1
  have hr_L2_1d : MemLp r 2 (volume.restrict (Set.Ioc 0 Lx)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hr_cont with ⟨M, hM⟩
    refine MemLp.of_bound
      ((hr_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hM x ⟨hx.1.le, hx.2⟩
  have hr'_int : Integrable r' (volume.restrict (Set.Ioc 0 Lx)) := h1_1d_integrable_deriv hLx hr_h1
  -- (1) a.e. positivity on product
  have h1_pos : ∀ᵐ p ∂openSpaceMeasure Lx Ωp, 0 < ρ p :=
    Measure.quasiMeasurePreserving_fst.ae hr_pos
  -- Helper: lift MemLp 2 from 1D x-measure to openSpaceMeasure
  have hLiftL2 : ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Set.Ioc 0 Lx)) →
      MemLp (fun p : ℝ × E2 => f p.1) 2 (openSpaceMeasure Lx Ωp) := by
    intro f hf
    have hmeas : AEStronglyMeasurable (fun p : ℝ × E2 => f p.1) (openSpaceMeasure Lx Ωp) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    rw [memLp_two_iff_integrable_sq hmeas]
    have hmul : Integrable (fun p : ℝ × E2 => f p.1 ^ 2 * (1 : ℝ)) (openSpaceMeasure Lx Ωp) :=
      (hf.integrable_sq).mul_prod (integrable_const (1 : ℝ))
    simpa only [mul_one] using hmul
  -- (2) MemLp ρ 2
  have h2_ρ : MemLp ρ 2 (openSpaceMeasure Lx Ωp) := hLiftL2 r hr_L2_1d
  -- (3) MemLp gradρ 2
  have h3_grad : ∀ i : Fin 3, MemLp (fun p => gradρ p i) 2 (openSpaceMeasure Lx Ωp) := by
    intro i; fin_cases i
    · simpa [gradρ] using hLiftL2 r' hr_h1.1
    · simp [gradρ]
    · simp [gradρ]
  -- (4) Genuine 3D distributional weak gradient HasOpenWeakGrad3D
  have h4_wgrad : HasOpenWeakGrad3D Ωp Lx ρ gradρ := by
    intro φ hφ_diff hφ_supp hφ_sub
    have hφ_bdy : ∀ y : E2, φ (0, y) = 0 ∧ φ (Lx, y) = 0 := by
      intro y
      constructor
      · by_contra hne
        have hmem := hφ_sub (subset_tsupport φ hne)
        exact lt_irrefl 0 hmem.1.1
      · by_contra hne
        have hmem := hφ_sub (subset_tsupport φ hne)
        exact lt_irrefl Lx hmem.1.2
    have hφ_cont : Continuous φ := hφ_diff.continuous
    have hφ_dx_cont : Continuous (fun p : ℝ × E2 => fderiv ℝ φ p (1, 0)) :=
      (hφ_diff.continuous_fderiv (by simp)).clm_apply continuous_const
    rcases hφ_supp.exists_bound_of_continuous hφ_cont with ⟨Mφ, hMφ⟩
    have hφ_dx_supp : HasCompactSupport (fun p : ℝ × E2 => fderiv ℝ φ p (1, 0)) :=
      (hφ_supp.fderiv ℝ).comp_left (g := fun L : (ℝ × E2) →L[ℝ] ℝ => L ((1 : ℝ), (0 : E2))) rfl
    rcases hφ_dx_supp.exists_bound_of_continuous hφ_dx_cont with ⟨Mdx, hMdx⟩
    constructor
    · -- Component 0 (∂_x): Fubini + 1D ac_product_rule!
      have hint_L : Integrable (fun p : ℝ × E2 => ρ p * fderiv ℝ φ p (1, 0)) (openSpaceMeasure Lx Ωp) := by
        have h1 : Integrable ρ (openSpaceMeasure Lx Ωp) := h2_ρ.integrable one_le_two
        exact (h1.bdd_mul (c := Mdx) hφ_dx_cont.aestronglyMeasurable
          (Eventually.of_forall (fun p => hMdx p))).congr (Eventually.of_forall (fun p => mul_comm _ _))
      have hint_R : Integrable (fun p : ℝ × E2 => gradρ p 0 * φ p) (openSpaceMeasure Lx Ωp) := by
        have h1 : Integrable (fun p => gradρ p 0) (openSpaceMeasure Lx Ωp) :=
          (h3_grad 0).integrable one_le_two
        exact (h1.bdd_mul (c := Mφ) hφ_cont.aestronglyMeasurable
          (Eventually.of_forall (fun p => hMφ p))).congr (Eventually.of_forall (fun p => mul_comm _ _))
      unfold openSpaceMeasure
      rw [integral_prod_symm _ hint_L, integral_prod_symm _ hint_R, ← integral_neg]
      refine setIntegral_congr_fun hΩp_meas (fun y _ => ?_)
      -- Fix y; apply ac_product_rule to r and ξ ↦ φ(ξ, y)
      let g2 : ℝ → ℝ := fun x => fderiv ℝ φ (x, y) (1, 0)
      have hg2_cont : Continuous g2 :=
        hφ_dx_cont.comp (continuous_id.prodMk continuous_const)
      have hφ_der : ∀ x : ℝ, HasDerivAt (fun ξ => φ (ξ, y)) (g2 x) x := fun x => by
        have h1 : HasDerivAt (fun ξ : ℝ => (ξ, y)) ((1 : ℝ), (0 : E2)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        exact (hφ_diff.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x h1
      have hφ_rep : ∀ x ∈ Set.Icc 0 Lx, φ (x, y) = 0 + ∫ s in (0 : ℝ)..x, g2 s := fun x hx => by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hφ_der s) (hg2_cont.intervalIntegrable 0 x)
        linarith [hftc, (hφ_bdy y).1]
      have hprod := (ac_product_rule (a1 := ρa) (a2 := 0) hLx hr'_int
        (hg2_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).2 Lx ⟨hLx.le, le_rfl⟩
      dsimp only at hprod
      have hrL_eq : ρa + ∫ s in (0 : ℝ)..Lx, r' s = r Lx := (hr_h1.2.1 Lx ⟨hLx.le, le_rfl⟩).symm
      have hφL_eq : 0 + ∫ s in (0 : ℝ)..Lx, g2 s = φ (Lx, y) := (hφ_rep Lx ⟨hLx.le, le_rfl⟩).symm
      rw [hrL_eq, hφL_eq, (hφ_bdy y).2, mul_zero, mul_zero, sub_self,
        intervalIntegral.integral_of_le hLx.le] at hprod
      have hcongr : (∫ s in Set.Ioc 0 Lx,
          (r' s * (0 + ∫ u in (0 : ℝ)..s, g2 u) + (ρa + ∫ u in (0 : ℝ)..s, r' u) * g2 s)) =
          ∫ s in Set.Ioc 0 Lx, (r' s * φ (s, y) + r s * g2 s) :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => by
          rw [← hφ_rep s ⟨hs.1.le, hs.2⟩, ← hr_h1.2.1 s ⟨hs.1.le, hs.2⟩])
      rw [hcongr] at hprod
      have hi1 : Integrable (fun s => r' s * φ (s, y)) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hr'_int.bdd_mul (c := Mφ) (hφ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (Eventually.of_forall (fun s => hMφ (s, y)))).congr (Eventually.of_forall (fun s => mul_comm _ _))
      have hi2 : Integrable (fun s => r s * g2 s) (volume.restrict (Set.Ioc 0 Lx)) :=
        ((hr_L2_1d.integrable one_le_two).bdd_mul (c := Mdx) hg2_cont.aestronglyMeasurable
          (Eventually.of_forall (fun s => hMdx (s, y)))).congr (Eventually.of_forall (fun s => mul_comm _ _))
      rw [integral_add hi1 hi2] at hprod
      change (∫ x in Set.Ioc 0 Lx, r x * g2 x) = -(∫ x in Set.Ioc 0 Lx, r' x * φ (x, y))
      linarith
    · -- Components k : Fin 2 (∂_{y_k}): Fubini + integral_fderiv_compact_eq_zero_E2!
      intro k
      have hφ_dy_cont : Continuous (fun p : ℝ × E2 => fderiv ℝ φ p (0, EuclideanSpace.single k 1)) :=
        (hφ_diff.continuous_fderiv (by simp)).clm_apply continuous_const
      have hφ_dy_supp : HasCompactSupport (fun p : ℝ × E2 => fderiv ℝ φ p (0, EuclideanSpace.single k 1)) :=
        (hφ_supp.fderiv ℝ).comp_left
          (g := fun L : (ℝ × E2) →L[ℝ] ℝ => L ((0 : ℝ), EuclideanSpace.single k 1)) rfl
      rcases hφ_dy_supp.exists_bound_of_continuous hφ_dy_cont with ⟨Mdy, hMdy⟩
      have hint_L : Integrable (fun p : ℝ × E2 => ρ p * fderiv ℝ φ p (0, EuclideanSpace.single k 1))
          (openSpaceMeasure Lx Ωp) := by
        have h1 : Integrable ρ (openSpaceMeasure Lx Ωp) := h2_ρ.integrable one_le_two
        exact (h1.bdd_mul (c := Mdy) hφ_dy_cont.aestronglyMeasurable
          (Eventually.of_forall (fun p => hMdy p))).congr (Eventually.of_forall (fun p => mul_comm _ _))
      have hR0 : -(∫ p, gradρ p k.succ * φ p ∂openSpaceMeasure Lx Ωp) = 0 := by
        have hz : ∀ p : ℝ × E2, gradρ p k.succ * φ p = 0 := fun p => by
          dsimp [gradρ]; simp
        simp [hz]
      rw [hR0]
      unfold openSpaceMeasure
      rw [integral_prod _ hint_L]
      have hinner : ∀ x : ℝ,
          (∫ y in Ωp, ρ (x, y) * fderiv ℝ φ (x, y) (0, EuclideanSpace.single k 1)) = 0 := by
        intro x
        change (∫ y in Ωp, r x * fderiv ℝ φ (x, y) (0, EuclideanSpace.single k 1)) = 0
        rw [integral_const_mul]
        let ψ : E2 → ℝ := fun y => φ (x, y)
        have hψ_diff : ContDiff ℝ ∞ ψ := hφ_diff.comp (contDiff_const.prodMk contDiff_id)
        have hψ_supp : HasCompactSupport ψ := by
          have hcl : IsClosed (tsupport ψ) := isClosed_tsupport ψ
          have hsub_K : tsupport ψ ⊆ Prod.snd '' tsupport φ := by
            refine closure_minimal (fun y hy => ⟨(x, y), subset_tsupport φ hy, rfl⟩) ?_
            exact (hφ_supp.isCompact.image continuous_snd).isClosed
          exact (hφ_supp.isCompact.image continuous_snd).of_isClosed_subset hcl hsub_K
        have hderiv_eq : ∀ y : E2,
            fderiv ℝ φ (x, y) (0, EuclideanSpace.single k 1) =
              fderiv ℝ ψ y (EuclideanSpace.single k 1) := by
          intro y
          have h1 : HasFDerivAt (fun z : E2 => (x, z)) (ContinuousLinearMap.inr ℝ ℝ E2) y :=
            (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
          have h2 := (hφ_diff.differentiable (by simp) (x, y)).hasFDerivAt.comp y h1
          have h3 := h2.fderiv
          change (fderiv ℝ φ (x, y)) (0, EuclideanSpace.single k 1) =
            (fderiv ℝ (φ ∘ Prod.mk x) y) (EuclideanSpace.single k 1)
          rw [h3]; rfl
        simp_rw [hderiv_eq]
        have hzero_compl : ∀ y ∉ Ωp, fderiv ℝ ψ y (EuclideanSpace.single k 1) = 0 := by
          intro y hy
          by_contra hne
          have h1 : y ∈ tsupport (fderiv ℝ ψ) := by
            apply subset_tsupport
            intro h0; exact hne (by simp [h0])
          have h2 : y ∈ tsupport ψ := tsupport_fderiv_subset ℝ h1
          have hmem_phi : (x, y) ∈ tsupport φ := by
            by_contra hnot
            rw [notMem_tsupport_iff_eventuallyEq] at hnot
            have hnot2 : y ∉ tsupport ψ :=
              notMem_tsupport_iff_eventuallyEq.mpr
                (hnot.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt.tendsto))
            exact hnot2 h2
          exact hy (hφ_sub hmem_phi).2
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl,
          integral_fderiv_compact_eq_zero_E2 hψ_diff hψ_supp k, mul_zero]
      simp [hinner]
  -- (5) MemLp j 2
  have h5_j : ∀ i : Fin 3, MemLp (fun p => j p i) 2 (openSpaceMeasure Lx Ωp) := fun i => by
    dsimp [j]; split_ifs <;> exact memLp_const _
  -- (6) Action integrability and exact scaling
  have hact_eq : ∀ p : ℝ × E2,
      vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2 =
        ((jstar + D0 * r' p.1) ^ 2 / r p.1 ^ 2) * (1 : ℝ) := by
    intro p; unfold vecNormSq vecDot
    simp only [Fin.sum_univ_three, j, gradρ, ρ, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      mul_zero, add_zero, mul_one]; ring
  have h6_act : Integrable (fun p => vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2)
      (openSpaceMeasure Lx Ωp) := by
    simp_rw [hact_eq]
    exact hr_act.mul_prod (integrable_const (1 : ℝ))
  have hact_val : openStaticAction Ωp Lx D0 cσ ρ gradρ j =
      volume.real Ωp * open1DAction Lx D0 cσ jstar r r' := by
    dsimp [openStaticAction, open1DAction]
    simp_rw [hact_eq]
    unfold openSpaceMeasure
    rw [integral_prod_mul (f := fun x => (jstar + D0 * r' x) ^ 2 / r x ^ 2) (g := fun _ : E2 => (1 : ℝ))]
    rw [setIntegral_const, smul_eq_mul, mul_one]; ring
  -- (7) a.e. axial H¹ fibers
  have h7_fib : ∀ᵐ y ∂volume.restrict Ωp,
      IsH1_1D Lx ρa ρb (fun x => ρ (x, y)) (fun x => gradρ (x, y) 0) :=
    Eventually.of_forall (fun _ => by simpa [ρ, gradρ] using hr_h1)
  -- (8) Mean axial flux
  have h8_flux : (∫ p, j p 0 ∂openSpaceMeasure Lx Ωp) = Lx * volume.real Ωp * jstar := by
    have hj0 : ∀ p : ℝ × E2, j p 0 = jstar := fun _ => by simp [j]
    simp_rw [hj0, integral_const, smul_eq_mul]
    have hvol : (openSpaceMeasure Lx Ωp).real Set.univ = Lx * volume.real Ωp := by
      unfold openSpaceMeasure
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hLx.le]
      rfl
    rw [hvol]
  -- (9) Weak divergence-free no-wall-flux against IsOpenSpatialTest
  have h9_div : ∀ φ gradφ, IsOpenSpatialTest Ωp Lx φ gradφ →
      (∫ p, vecDot (j p) (gradφ p) ∂openSpaceMeasure Lx Ωp) = 0 := by
    intro φ gradφ htest
    rcases htest with ⟨hφ_bdy, hφ_der, hφ_cont, hφ_L2⟩
    have hdot : ∀ p : ℝ × E2, vecDot (j p) (gradφ p) = jstar * gradφ p 0 := fun p => by
      unfold vecDot; simp [j]
    simp_rw [hdot, integral_const_mul]
    have hInt0 : Integrable (fun p => gradφ p 0) (openSpaceMeasure Lx Ωp) :=
      (hφ_L2 0).integrable one_le_two
    unfold openSpaceMeasure
    rw [integral_prod_symm _ hInt0]
    have hinner : ∀ y ∈ Ωp, (∫ x in Set.Ioc 0 Lx, gradφ (x, y) 0) = 0 := by
      intro y hy
      rw [← intervalIntegral.integral_of_le hLx.le]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => (hφ_der x (by rwa [Set.uIcc_of_le hLx.le] at hx) y hy).1)
        ((hφ_cont y hy).intervalIntegrable_of_Icc hLx.le)]
      rw [(hφ_bdy y hy).1, (hφ_bdy y hy).2, sub_self]
    have hzero : (∫ y in Ωp, ∫ x in Set.Ioc 0 Lx, gradφ (x, y) 0) = 0 := by
      calc (∫ y in Ωp, ∫ x in Set.Ioc 0 Lx, gradφ (x, y) 0)
          = ∫ y in Ωp, (0 : ℝ) := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem hΩp_meas] with y hy using hinner y hy
        _ = 0 := integral_zero E2 ℝ
    rw [hzero, mul_zero]
  exact ⟨⟨h1_pos, h2_ρ, h3_grad, h4_wgrad, h5_j, h6_act, h7_fib, h8_flux, h9_div⟩, hact_val⟩

/-! ## Part 3: 3D Static → `T`-Periodic Inclusion (`openStatic_to_periodic`) -/

/-- **3D static → `T`-periodic open-reservoir inclusion.**
Every `IsOpenStaticAdmissible` triple `(ρ, gradρ, j)` embeds constantly in `t` into
`IsOpenPeriodicAdmissible` (proving weak `T`-periodic continuity against `IsOpenPeriodicTest`)
with identical action rate `openPeriodicAction = openStaticAction`. -/
theorem openStatic_to_periodic {Ωp : Set E2} {Lx T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hT : 0 < T) (hΩp_meas : MeasurableSet Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    {ρ : ℝ × E2 → ℝ} {gradρ j : ℝ × E2 → Fin 3 → ℝ}
    (hs : IsOpenStaticAdmissible Ωp Lx D0 ρa ρb jstar ρ gradρ j) :
    let ρP : ℝ × ℝ × E2 → ℝ := fun p => ρ (p.1, p.2.2)
    let gradρP : ℝ × ℝ × E2 → Fin 3 → ℝ := fun p => gradρ (p.1, p.2.2)
    let jP : ℝ × ℝ × E2 → Fin 3 → ℝ := fun p => j (p.1, p.2.2)
    IsOpenPeriodicAdmissible Ωp Lx T D0 ρa ρb jstar ρP gradρP jP ∧
    openPeriodicAction Ωp Lx T D0 cσ ρP gradρP jP =
      openStaticAction Ωp Lx D0 cσ ρ gradρ j := by
  intro ρP gradρP jP
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure (volume.restrict Ωp) := ⟨by simp [hΩp_fin.lt_top]⟩
  have : IsFiniteMeasure (openSpaceMeasure Lx Ωp) := by unfold openSpaceMeasure; infer_instance
  have : IsFiniteMeasure (openSpaceTimeMeasure Lx T Ωp) := by
    unfold openSpaceTimeMeasure; infer_instance
  rcases hs with ⟨hs_pos, hs_ρ, hs_grad, hs_wgrad, hs_j, hs_act, hs_fib, hs_flux, hs_div⟩
  have hmp := measurePreserving_openSpaceTimeSwap Lx T Ωp hΩp_fin
  have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  -- Helper: lift MemLp 2 from openSpaceMeasure to openSpaceTimeMeasure
  have hLiftL2 : ∀ f : ℝ × E2 → ℝ, MemLp f 2 (openSpaceMeasure Lx Ωp) →
      MemLp (fun p : ℝ × ℝ × E2 => f (p.1, p.2.2)) 2 (openSpaceTimeMeasure Lx T Ωp) := by
    intro f hf
    have hf_prod : MemLp (fun q : ℝ × (ℝ × E2) => f q.2) 2
        ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) := by
      have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × E2) => f q.2)
          ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      rw [memLp_two_iff_integrable_sq hmeas]
      have hmul : Integrable (fun q : ℝ × (ℝ × E2) => (1 : ℝ) * f q.2 ^ 2)
          ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) :=
        (integrable_const (1 : ℝ)).mul_prod hf.integrable_sq
      simpa only [one_mul] using hmul
    exact hf_prod.comp_measurePreserving hmp
  -- Helper: lift Integrable + integral value from openSpaceMeasure to openSpaceTimeMeasure
  have hLiftInt : ∀ f : ℝ × E2 → ℝ, Integrable f (openSpaceMeasure Lx Ωp) →
      Integrable (fun p : ℝ × ℝ × E2 => f (p.1, p.2.2)) (openSpaceTimeMeasure Lx T Ωp) ∧
      (∫ p, f (p.1, p.2.2) ∂openSpaceTimeMeasure Lx T Ωp) = T * ∫ xy, f xy ∂openSpaceMeasure Lx Ωp := by
    intro f hf
    have hf_prod : Integrable (fun q : ℝ × (ℝ × E2) => f q.2)
        ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) := by
      simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hf
    have hcomp : Integrable (fun p : ℝ × ℝ × E2 => f (p.1, p.2.2)) (openSpaceTimeMeasure Lx T Ωp) :=
      (hmp.integrable_comp_emb openSpaceTimeSwapEquiv.measurableEmbedding).mpr hf_prod
    have hval : (∫ p, f (p.1, p.2.2) ∂openSpaceTimeMeasure Lx T Ωp) =
        T * ∫ xy, f xy ∂openSpaceMeasure Lx Ωp := by
      have heq := hmp.integral_comp' (g := fun q : ℝ × (ℝ × E2) => f q.2)
      change (∫ p, f (p.1, p.2.2) ∂openSpaceTimeMeasure Lx T Ωp) =
        ∫ q, f q.2 ∂((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) at heq
      rw [heq]
      have hpm := integral_prod_mul (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
        (ν := openSpaceMeasure Lx Ωp) (fun _ : ℝ => (1 : ℝ)) f
      simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, hvolT] at hpm
      exact hpm
    exact ⟨hcomp, hval⟩
  -- (1)-(8) IsOpenPeriodicBase
  have h1_pos : ∀ᵐ p ∂openSpaceTimeMeasure Lx T Ωp, 0 < ρP p :=
    hmp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hs_pos)
  have h2_ρ : MemLp ρP 2 (openSpaceTimeMeasure Lx T Ωp) := hLiftL2 ρ hs_ρ
  have h3_grad : ∀ i : Fin 3, MemLp (fun p => gradρP p i) 2 (openSpaceTimeMeasure Lx T Ωp) :=
    fun i => hLiftL2 (fun xy => gradρ xy i) (hs_grad i)
  have h4_wgrad : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      HasOpenWeakGrad3D Ωp Lx (fun xy => ρP (xy.1, t, xy.2)) (fun xy => gradρP (xy.1, t, xy.2)) :=
    Eventually.of_forall (fun _ => hs_wgrad)
  have h5_j : ∀ i : Fin 3, MemLp (fun p => jP p i) 2 (openSpaceTimeMeasure Lx T Ωp) :=
    fun i => hLiftL2 (fun xy => j xy i) (hs_j i)
  have h6_act_pair := hLiftInt
    (fun xy => vecNormSq (fun i => j xy i + D0 * gradρ xy i) / (ρ xy) ^ 2) hs_act
  have h7_fib : ∀ᵐ ty ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ωp)),
      IsH1_1D Lx ρa ρb (fun x => ρP (x, ty)) (fun x => gradρP (x, ty) 0) :=
    Measure.quasiMeasurePreserving_snd.ae hs_fib
  have h8_flux : (1 / T) * (∫ p, jP p 0 ∂openSpaceTimeMeasure Lx T Ωp) =
      Lx * volume.real Ωp * jstar := by
    have hj0_pair := hLiftInt (fun xy => j xy 0) ((hs_j 0).integrable one_le_two)
    rw [hj0_pair.2, hs_flux]; field_simp [hT.ne']
  -- (9) Weak T-periodic continuity against IsOpenPeriodicTest
  have h9_weak : ∀ φ φt gradφ, IsOpenPeriodicTest Ωp Lx T φ φt gradφ →
      (∫ p, (ρP p * φt p + vecDot (jP p) (gradφ p)) ∂openSpaceTimeMeasure Lx T Ωp) = 0 := by
    intro φ φt gradφ htest
    rcases htest with ⟨hφ_per, hφ_der, hφ_cont, hφt_L2, hφ_sp, hφ_grad_L2⟩
    have hint1 : Integrable (fun p => ρP p * φt p) (openSpaceTimeMeasure Lx T Ωp) :=
      h2_ρ.integrable_mul hφt_L2
    have hint2 : Integrable (fun p => vecDot (jP p) (gradφ p)) (openSpaceTimeMeasure Lx T Ωp) := by
      unfold vecDot
      exact integrable_finset_sum Finset.univ (fun i _ => (h5_j i).integrable_mul (hφ_grad_L2 i))
    rw [integral_add hint1 hint2]
    -- Part A: ∫ ρP * φt = 0 by T-periodicity and FTC in t
    have hA : (∫ p, ρP p * φt p ∂openSpaceTimeMeasure Lx T Ωp) = 0 := by
      have hswap := hmp.integral_comp' (g := fun q : ℝ × (ℝ × E2) => ρ q.2 * φt (q.2.1, q.1, q.2.2))
      change (∫ p, ρP p * φt p ∂openSpaceTimeMeasure Lx T Ωp) =
        ∫ q, ρ q.2 * φt (q.2.1, q.1, q.2.2)
          ∂((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) at hswap
      have hint1_prod : Integrable (fun q : ℝ × (ℝ × E2) => ρ q.2 * φt (q.2.1, q.1, q.2.2))
          ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) :=
        (hmp.integrable_comp_emb openSpaceTimeSwapEquiv.measurableEmbedding).mp hint1
      rw [hswap, integral_prod_symm _ hint1_prod]
      have hinner_ae : ∀ᵐ xy ∂openSpaceMeasure Lx Ωp,
          (∫ t in Set.Ioc 0 T, ρ xy * φt (xy.1, t, xy.2)) = 0 := by
        have hmem_ae : ∀ᵐ xy ∂openSpaceMeasure Lx Ωp, xy.1 ∈ Set.Ioc 0 Lx ∧ xy.2 ∈ Ωp := by
          unfold openSpaceMeasure
          exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hΩp_meas))
        filter_upwards [hmem_ae] with xy ⟨hx, hy⟩
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht => hφ_der xy.1 ⟨hx.1.le, hx.2⟩ t (by rwa [Set.uIcc_of_le hT.le] at ht) xy.2 hy)
            ((hφ_cont xy.1 ⟨hx.1.le, hx.2⟩ xy.2 hy).intervalIntegrable_of_Icc hT.le),
          hφ_per xy.1 ⟨hx.1.le, hx.2⟩ xy.2 hy, sub_self, mul_zero]
      rw [integral_congr_ae hinner_ae, integral_zero]
    -- Part B: ∫ jP · gradφ = 0 by static divergence-free condition at each t ∈ (0, T]
    have hB : (∫ p, vecDot (jP p) (gradφ p) ∂openSpaceTimeMeasure Lx T Ωp) = 0 := by
      have hswap := hmp.integral_comp' (g := fun q : ℝ × (ℝ × E2) =>
        vecDot (j q.2) (gradφ (q.2.1, q.1, q.2.2)))
      change (∫ p, vecDot (jP p) (gradφ p) ∂openSpaceTimeMeasure Lx T Ωp) =
        ∫ q, vecDot (j q.2) (gradφ (q.2.1, q.1, q.2.2))
          ∂((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) at hswap
      have hint2_prod : Integrable (fun q : ℝ × (ℝ × E2) =>
          vecDot (j q.2) (gradφ (q.2.1, q.1, q.2.2)))
          ((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) :=
        (hmp.integrable_comp_emb openSpaceTimeSwapEquiv.measurableEmbedding).mp hint2
      rw [hswap, integral_prod _ hint2_prod]
      have hinner_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
          (∫ xy, vecDot (j xy) (gradφ (xy.1, t, xy.2)) ∂openSpaceMeasure Lx Ωp) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hs_div (fun xy => φ (xy.1, t, xy.2)) (fun xy => gradφ (xy.1, t, xy.2)) (hφ_sp t ht)
      rw [integral_congr_ae hinner_ae, integral_zero]
    rw [hA, hB, add_zero]
  have hact_eq : openPeriodicAction Ωp Lx T D0 cσ ρP gradρP jP =
      openStaticAction Ωp Lx D0 cσ ρ gradρ j := by
    dsimp [openPeriodicAction, openStaticAction]
    rw [h6_act_pair.2]
    field_simp [hT.ne']
  exact ⟨⟨⟨h1_pos, h2_ρ, h3_grad, h4_wgrad, h5_j, h6_act_pair.1, h7_fib, h8_flux⟩, h9_weak⟩, hact_eq⟩

/-! ## Part 4: Pure OT-6 Slice & Logarithmic Derivation + Null-Slice Bridge -/

/-- **Pure OT-6 slice & logarithmic bridge (zero assumed own-paper steps).**
Given ANY `IsOpenPeriodicBase` trajectory `(ρ, gradρ, j)` satisfying `LionsMagenesChainRuleOT6`
(covering BOTH insulating walls and flat torus `𝕋²`), constructs a `δ`-independent curried
representative `(ρc, gc, jc)` modified only on a product-null set of exceptional `x` and `(x, t)`
slices, with identical KMP action rate, and **proves** every single hypothesis required by
`theorem2_part4a_open_reservoir_floor` and `theorem2_part4b_3d_lower_bound_all_regimes` —
including `LionsMagenesSliceOT6`, the exact Dirichlet logarithmic integral
`∫ g_δ = D_0 log((ρ_b + δ)/(ρ_a + δ))`, and all `y`-, `t`-, and `x`-slice integrability! -/
theorem openPeriodic_null_slice_bridge {Ωp : Set E2} {Lx T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hT : 0 < T) (hD0 : 0 < D0) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    {ρ : ℝ × ℝ × E2 → ℝ} {gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ}
    (hBase : IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j)
    (hOT6 : LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j) :
    ∃ (ρc : ℝ → ℝ → E2 → ℝ) (gc jc : ℝ → ℝ → E2 → Fin 3 → ℝ),
      (∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T, ∀ᵐ y ∂volume.restrict Ωp, 0 < ρc t x y) ∧
      (∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
        Integrable (fun y => vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2)
          (volume.restrict Ωp)) ∧
      (∀ x ∈ Set.Ioc 0 Lx,
        Integrable (fun t => ∫ y in Ωp, vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2)
          (volume.restrict (Set.Ioc 0 T))) ∧
      Integrable (fun x =>
        ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2)
        (volume.restrict (Set.Ioc 0 Lx)) ∧
      ((1 / (4 * cσ * T)) * ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2) =
        openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j ∧
      (∀ δ > 0,
        let Ap : ℝ := volume.real Ωp
        let fδ : ℝ → ℝ := fun x =>
          (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, jc t x y 0 / (ρc t x y + δ)
        let dfδ : ℝ → ℝ := fun x =>
          (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
            -(vecDot (jc t x y) (gc t x y) / (ρc t x y + δ) ^ 2)
        let gδ : ℝ → ℝ := fun x =>
          (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gc t x y 0 / (ρc t x y + δ)
        LionsMagenesSliceOT6 Lx Ap T ρa ρb jstar δ fδ dfδ ∧
        (∫ x in Set.Ioc 0 Lx, gδ x) = D0 * Real.log ((ρb + δ) / (ρa + δ)) ∧
        (∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
          Integrable (fun y => jc t x y 0 / (ρc t x y + δ)) (volume.restrict Ωp) ∧
          Integrable (fun y => (jc t x y 0 / (ρc t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
          Integrable (fun y => D0 * gc t x y 0 / (ρc t x y + δ)) (volume.restrict Ωp) ∧
          Integrable (fun y => (D0 * gc t x y 0 / (ρc t x y + δ)) ^ 2) (volume.restrict Ωp) ∧
          Integrable (fun y => -(vecDot (jc t x y) (gc t x y) / (ρc t x y + δ) ^ 2)) (volume.restrict Ωp)) ∧
        (∀ x ∈ Set.Ioc 0 Lx,
          Integrable (fun t => ∫ y in Ωp, jc t x y 0 / (ρc t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
          Integrable (fun t => ∫ y in Ωp, (jc t x y 0 / (ρc t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
          Integrable (fun t => ∫ y in Ωp, D0 * gc t x y 0 / (ρc t x y + δ)) (volume.restrict (Set.Ioc 0 T)) ∧
          Integrable (fun t => ∫ y in Ωp, (D0 * gc t x y 0 / (ρc t x y + δ)) ^ 2) (volume.restrict (Set.Ioc 0 T)) ∧
          Integrable (fun t => ∫ y in Ωp, -(vecDot (jc t x y) (gc t x y) / (ρc t x y + δ) ^ 2))
            (volume.restrict (Set.Ioc 0 T))) ∧
        Integrable (fun x => fδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
        Integrable fδ (volume.restrict (Set.Ioc 0 Lx)) ∧
        Integrable gδ (volume.restrict (Set.Ioc 0 Lx)) ∧
        Integrable (fun x => gδ x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) ∧
        Integrable dfδ (volume.restrict (Set.Ioc 0 Lx))) := by
  classical
  set μx : Measure ℝ := volume.restrict (Set.Ioc 0 Lx)
  set μt : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  set μy : Measure E2 := volume.restrict Ωp
  set μty : Measure (ℝ × E2) := μt.prod μy
  set μ : Measure (ℝ × ℝ × E2) := openSpaceTimeMeasure Lx T Ωp
  have : IsFiniteMeasure μx := ⟨by simp [μx, Real.volume_Ioc]⟩
  have : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioc]⟩
  have : IsFiniteMeasure μy := ⟨by simp [μy, hΩp_fin.lt_top]⟩
  have : IsFiniteMeasure μty := by dsimp [μty]; infer_instance
  have : IsFiniteMeasure μ := by dsimp [μ]; unfold openSpaceTimeMeasure; infer_instance
  rcases hBase with ⟨hρ_pos, hρ_L2, hgrad_L2, _, hj_L2, hact_int, hfib_ae, hflux⟩
  let act : ℝ × ℝ × E2 → ℝ := fun p =>
    vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2
  -- Helper: MemLp 2 on a product measure slices a.e. to MemLp 2 on the right factor
  have hSliceL2 : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      {ν1 : Measure α} {ν2 : Measure β} [IsFiniteMeasure ν1] [IsFiniteMeasure ν2]
      {f : α × β → ℝ}, MemLp f 2 (ν1.prod ν2) →
      ∀ᵐ a ∂ν1, MemLp (fun b => f (a, b)) 2 ν2 := by
    intro α β _ _ ν1 ν2 _ _ f hf
    have h1 := (hf.integrable one_le_two).prod_right_ae
    have h2 := hf.integrable_sq.prod_right_ae
    filter_upwards [h1, h2] with a ha1 ha2
    exact (memLp_two_iff_integrable_sq ha1.aestronglyMeasurable).mpr ha2
  -- Helper: bounded-inverse integrability of the 5 δ-quantities on ANY finite measure ν
  have hDeltaInt : ∀ {γ : Type} [MeasurableSpace γ] {ν : Measure γ} [IsFiniteMeasure ν]
      {δ : ℝ} (_ : 0 < δ)
      {r : γ → ℝ} {g v : γ → Fin 3 → ℝ},
      (∀ᵐ z ∂ν, 0 < r z) → MemLp r 2 ν →
      (∀ i : Fin 3, MemLp (fun z => g z i) 2 ν) →
      (∀ i : Fin 3, MemLp (fun z => v z i) 2 ν) →
      Integrable (fun z => v z 0 / (r z + δ)) ν ∧
      Integrable (fun z => (v z 0 / (r z + δ)) ^ 2) ν ∧
      Integrable (fun z => D0 * g z 0 / (r z + δ)) ν ∧
      Integrable (fun z => (D0 * g z 0 / (r z + δ)) ^ 2) ν ∧
      Integrable (fun z => -(vecDot (v z) (g z) / (r z + δ) ^ 2)) ν := by
    intro γ _ ν _ δ hδ r g v hr_pos hr_L2 hg_L2 hv_L2
    have hinv_meas : AEStronglyMeasurable (fun z => (r z + δ)⁻¹) ν :=
      (hr_L2.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.inv.aestronglyMeasurable
    have hinv_bnd : ∀ᵐ z ∂ν, ‖(r z + δ)⁻¹‖ ≤ δ⁻¹ := by
      filter_upwards [hr_pos] with z hz
      have hp : 0 < r z + δ := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact inv_anti₀ hδ (by linarith)
    have hinv2_meas : AEStronglyMeasurable (fun z => ((r z + δ) ^ 2)⁻¹) ν :=
      ((hr_L2.aestronglyMeasurable.add aestronglyMeasurable_const).pow 2).aemeasurable.inv.aestronglyMeasurable
    have hinv2_bnd : ∀ᵐ z ∂ν, ‖((r z + δ) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := by
      filter_upwards [hr_pos] with z hz
      have hp : 0 < r z + δ := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp))]
      exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (by linarith) 2)
    have h1 : Integrable (fun z => v z 0 / (r z + δ)) ν :=
      (((hv_L2 0).integrable one_le_two).bdd_mul (c := δ⁻¹) hinv_meas hinv_bnd).congr
        (Eventually.of_forall (fun z => by ring))
    have h2 : Integrable (fun z => (v z 0 / (r z + δ)) ^ 2) ν :=
      ((hv_L2 0).integrable_sq.bdd_mul (c := (δ ^ 2)⁻¹) hinv2_meas hinv2_bnd).congr
        (Eventually.of_forall (fun z => by dsimp only; rw [div_pow, div_eq_mul_inv, mul_comm]))
    have h3 : Integrable (fun z => D0 * g z 0 / (r z + δ)) ν :=
      ((((hg_L2 0).integrable one_le_two).const_mul D0).bdd_mul (c := δ⁻¹) hinv_meas hinv_bnd).congr
        (Eventually.of_forall (fun z => by ring))
    have h4 : Integrable (fun z => (D0 * g z 0 / (r z + δ)) ^ 2) ν :=
      ((((hg_L2 0).const_mul D0).integrable_sq).bdd_mul (c := (δ ^ 2)⁻¹) hinv2_meas hinv2_bnd).congr
        (Eventually.of_forall (fun z => by dsimp only; rw [div_pow, div_eq_mul_inv, mul_comm]))
    have hdot_int : Integrable (fun z => vecDot (v z) (g z)) ν := by
      unfold vecDot
      exact integrable_finset_sum Finset.univ (fun i _ => (hv_L2 i).integrable_mul (hg_L2 i))
    have h5 : Integrable (fun z => -(vecDot (v z) (g z) / (r z + δ) ^ 2)) ν :=
      ((hdot_int.bdd_mul (c := (δ ^ 2)⁻¹) hinv2_meas hinv2_bnd).congr
        (Eventually.of_forall (fun z => by rw [div_eq_mul_inv, mul_comm]))).neg
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Define δ-independent GoodT and GoodX predicates
  let GoodT : ℝ → ℝ → Prop := fun x t =>
    (∀ᵐ y ∂μy, 0 < ρ (x, t, y)) ∧
    MemLp (fun y => ρ (x, t, y)) 2 μy ∧
    Integrable (fun y => act (x, t, y)) μy ∧
    (∀ i : Fin 3, MemLp (fun y => j (x, t, y) i) 2 μy) ∧
    (∀ i : Fin 3, MemLp (fun y => gradρ (x, t, y) i) 2 μy)
  let GoodX : ℝ → Prop := fun x =>
    (∀ᵐ ty ∂μty, 0 < ρ (x, ty)) ∧
    MemLp (fun ty => ρ (x, ty)) 2 μty ∧
    Integrable (fun ty => act (x, ty)) μty ∧
    (∀ i : Fin 3, MemLp (fun ty => j (x, ty) i) 2 μty) ∧
    (∀ i : Fin 3, MemLp (fun ty => gradρ (x, ty) i) 2 μty) ∧
    (∀ᵐ t ∂μt, GoodT x t)
  -- Prove ∀ᵐ x ∂μx, GoodX x via Fubini
  have hGoodX_ae : ∀ᵐ x ∂μx, GoodX x := by
    have h1 : ∀ᵐ x ∂μx, ∀ᵐ ty ∂μty, 0 < ρ (x, ty) := Measure.ae_ae_of_ae_prod hρ_pos
    have h2 : ∀ᵐ x ∂μx, MemLp (fun ty => ρ (x, ty)) 2 μty := hSliceL2 hρ_L2
    have h3 : ∀ᵐ x ∂μx, Integrable (fun ty => act (x, ty)) μty := hact_int.prod_right_ae
    have h4 : ∀ᵐ x ∂μx, ∀ i : Fin 3, MemLp (fun ty => j (x, ty) i) 2 μty := by
      rw [ae_all_iff]; intro i; exact hSliceL2 (hj_L2 i)
    have h5 : ∀ᵐ x ∂μx, ∀ i : Fin 3, MemLp (fun ty => gradρ (x, ty) i) 2 μty := by
      rw [ae_all_iff]; intro i; exact hSliceL2 (hgrad_L2 i)
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    refine ⟨hx1, hx2, hx3, hx4, hx5, ?_⟩
    have ht1 : ∀ᵐ t ∂μt, ∀ᵐ y ∂μy, 0 < ρ (x, t, y) := Measure.ae_ae_of_ae_prod hx1
    have ht2 : ∀ᵐ t ∂μt, MemLp (fun y => ρ (x, t, y)) 2 μy := hSliceL2 hx2
    have ht3 : ∀ᵐ t ∂μt, Integrable (fun y => act (x, t, y)) μy := hx3.prod_right_ae
    have ht4 : ∀ᵐ t ∂μt, ∀ i : Fin 3, MemLp (fun y => j (x, t, y) i) 2 μy := by
      rw [ae_all_iff]; intro i; exact hSliceL2 (hx4 i)
    have ht5 : ∀ᵐ t ∂μt, ∀ i : Fin 3, MemLp (fun y => gradρ (x, t, y) i) 2 μy := by
      rw [ae_all_iff]; intro i; exact hSliceL2 (hx5 i)
    filter_upwards [ht1, ht2, ht3, ht4, ht5] with t h1' h2' h3' h4' h5'
    exact ⟨h1', h2', h3', h4', h5'⟩
  -- Define the δ-independent modified curried representative (ρc, gc, jc)
  let ρc : ℝ → ℝ → E2 → ℝ := fun t x y => if GoodX x ∧ GoodT x t then ρ (x, t, y) else 1
  let gc : ℝ → ℝ → E2 → Fin 3 → ℝ := fun t x y => if GoodX x ∧ GoodT x t then gradρ (x, t, y) else 0
  let jc : ℝ → ℝ → E2 → Fin 3 → ℝ := fun t x y => if GoodX x ∧ GoodT x t then j (x, t, y) else 0
  refine ⟨ρc, gc, jc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Every (x, t) has a.e. positive ρc
    intro x _ t _
    by_cases hgt : GoodX x ∧ GoodT x t
    · simp only [ρc, hgt]; exact hgt.2.1
    · simp only [ρc, hgt, ↓reduceIte]; exact Eventually.of_forall (fun _ => zero_lt_one)
  · -- (2) Every (x, t) has y-integrable action
    intro x _ t _
    by_cases hgt : GoodX x ∧ GoodT x t
    · simp only [ρc, gc, jc, hgt]; exact hgt.2.2.2.1
    · refine (integrable_zero E2 ℝ μy).congr (Eventually.of_forall (fun y => ?_))
      simp only [ρc, gc, jc, hgt, ↓reduceIte]; unfold vecNormSq vecDot; simp
  · -- (3) Every x has t-integrable action slice
    intro x _
    by_cases hgx : GoodX x
    · have hae : (fun t => ∫ y in Ωp, vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2) =ᵐ[μt]
          (fun t => ∫ y in Ωp, act (x, t, y)) := by
        filter_upwards [hgx.2.2.2.2.2] with t ht
        refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
        simp only [ρc, gc, jc, hgx, ht, and_self, ↓reduceIte, act]
      exact (hgx.2.2.1.integral_prod_left).congr hae.symm
    · refine (integrable_zero ℝ ℝ μt).congr (Eventually.of_forall (fun t => ?_))
      have h0 : ∀ y : E2, vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2 = 0 := by
        intro y; simp only [ρc, gc, jc, hgx, false_and, ↓reduceIte]; unfold vecNormSq vecDot; simp
      exact ((integral_congr_ae (Eventually.of_forall h0)).trans (integral_zero E2 ℝ)).symm
  · -- (4) x-integrability of double action slice
    have hae : (fun x => ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2) =ᵐ[μx]
        (fun x => ∫ ty, act (x, ty) ∂μty) := by
      filter_upwards [hGoodX_ae] with x hgx
      change (∫ t, (∫ y, vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2 ∂μy) ∂μt) =
        ∫ ty, act (x, ty) ∂(μt.prod μy)
      rw [integral_prod _ hgx.2.2.1]
      refine integral_congr_ae ?_
      filter_upwards [hgx.2.2.2.2.2] with t ht
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      simp only [ρc, gc, jc, hgx, ht, and_self, ↓reduceIte, act]
    exact (hact_int.integral_prod_left).congr hae.symm
  · -- (5) Exact equality of KMP action rate
    dsimp [openPeriodicAction]
    congr 1
    have hae : (fun x => ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
          vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2) =ᵐ[μx]
        (fun x => ∫ ty, act (x, ty) ∂μty) := by
      filter_upwards [hGoodX_ae] with x hgx
      change (∫ t, (∫ y, vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2 ∂μy) ∂μt) =
        ∫ ty, act (x, ty) ∂(μt.prod μy)
      rw [integral_prod _ hgx.2.2.1]
      refine integral_congr_ae ?_
      filter_upwards [hgx.2.2.2.2.2] with t ht
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      simp only [ρc, gc, jc, hgx, ht, and_self, ↓reduceIte, act]
    change (∫ x, (∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => jc t x y i + D0 * gc t x y i) / (ρc t x y) ^ 2) ∂μx) =
      ∫ p, act p ∂(μx.prod μty)
    rw [integral_congr_ae hae, ← integral_prod _ hact_int]
  · -- (6) For every δ > 0: LionsMagenesSliceOT6 + log integral + all slice integrabilities
    intro δ hδ Ap fδ dfδ gδ
    have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
    have hvolTy : μty.real Set.univ = T * Ap := by
      dsimp [μty, μt, μy, Ap]
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le]
      rfl
    -- Global μ-integrability of the 5 δ-quantities
    rcases hDeltaInt (ν := μ) hδ hρ_pos hρ_L2 hgrad_L2 hj_L2 with
      ⟨hG1, hG2, hG3, hG4, hG5⟩
    -- a.e. identification of fδ, gδ, dfδ with Fubini x-slices of the original fields
    have hfδ_ae : fδ =ᵐ[μx] fun x => (1 / (Ap * T)) * ∫ ty, j (x, ty) 0 / (ρ (x, ty) + δ) ∂μty := by
      filter_upwards [hGoodX_ae] with x hgx
      have hty := (hDeltaInt (ν := μty) hδ hgx.1 hgx.2.1 hgx.2.2.2.2.1 hgx.2.2.2.1).1
      dsimp [fδ]; congr 1
      rw [integral_prod _ hty]
      refine integral_congr_ae ?_
      filter_upwards [hgx.2.2.2.2.2] with t ht
      simp only [ρc, jc, hgx, ht, and_self, ↓reduceIte]
    have hgδ_ae : gδ =ᵐ[μx] fun x => (1 / (Ap * T)) * ∫ ty, D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ) ∂μty := by
      filter_upwards [hGoodX_ae] with x hgx
      have hty := (hDeltaInt (ν := μty) hδ hgx.1 hgx.2.1 hgx.2.2.2.2.1 hgx.2.2.2.1).2.2.1
      dsimp [gδ]; congr 1
      rw [integral_prod _ hty]
      refine integral_congr_ae ?_
      filter_upwards [hgx.2.2.2.2.2] with t ht
      simp only [ρc, gc, hgx, ht, and_self, ↓reduceIte]
    have hdfδ_ae : dfδ =ᵐ[μx] fun x => (1 / (Ap * T)) * ∫ ty, -(vecDot (j (x, ty)) (gradρ (x, ty)) / (ρ (x, ty) + δ) ^ 2) ∂μty := by
      filter_upwards [hGoodX_ae] with x hgx
      have hty := (hDeltaInt (ν := μty) hδ hgx.1 hgx.2.1 hgx.2.2.2.2.1 hgx.2.2.2.1).2.2.2.2
      dsimp [dfδ]; congr 1
      rw [integral_prod _ hty]
      refine integral_congr_ae ?_
      filter_upwards [hgx.2.2.2.2.2] with t ht
      simp only [ρc, gc, jc, hgx, ht, and_self, ↓reduceIte]
    -- Integrability of fδ, gδ, dfδ on μx
    have hfδ_int : Integrable fδ μx := (hG1.integral_prod_left.const_mul (1 / (Ap * T))).congr hfδ_ae.symm
    have hgδ_int : Integrable gδ μx := (hG3.integral_prod_left.const_mul (1 / (Ap * T))).congr hgδ_ae.symm
    have hdfδ_int : Integrable dfδ μx := (hG5.integral_prod_left.const_mul (1 / (Ap * T))).congr hdfδ_ae.symm
    -- Integrability of fδ^2 and gδ^2 on μx via Cauchy–Schwarz on μty
    have hfδ2_int : Integrable (fun x => fδ x ^ 2) μx := by
      have hdom : Integrable (fun x => (1 / (Ap * T)) * ∫ ty, (j (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2 ∂μty) μx :=
        hG2.integral_prod_left.const_mul (1 / (Ap * T))
      refine hdom.mono' (hfδ_int.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hGoodX_ae, hfδ_ae] with x hgx hfx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfx]
      rcases hDeltaInt (ν := μty) hδ hgx.1 hgx.2.1 hgx.2.2.2.2.1 hgx.2.2.2.1 with ⟨h1, h2, _, _, _⟩
      have hcs := integral_sq_le_mul_integral
        (μ := μty) (f := fun _ => (1 : ℝ))
        (g := fun ty => (j (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2)
        (h := fun ty => j (x, ty) 0 / (ρ (x, ty) + δ))
        (integrable_const 1) h2 h1
        (Eventually.of_forall (fun _ => zero_le_one))
        (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall (fun _ => by rw [one_mul]))
      rw [integral_const, smul_eq_mul, mul_one, hvolTy] at hcs
      rw [mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (mul_pos hΩp_pos hT))]
      have hrew : (Ap * T) ^ 2 * ((Ap * T)⁻¹ * ∫ ty, (j (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2 ∂μty) =
          T * Ap * ∫ ty, (j (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2 ∂μty := by
        field_simp [hΩp_pos.ne', hT.ne']
      rw [hrew]; exact hcs
    have hgδ2_int : Integrable (fun x => gδ x ^ 2) μx := by
      have hdom : Integrable (fun x => (1 / (Ap * T)) * ∫ ty, (D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2 ∂μty) μx :=
        hG4.integral_prod_left.const_mul (1 / (Ap * T))
      refine hdom.mono' (hgδ_int.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hGoodX_ae, hgδ_ae] with x hgx hgx_eq
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hgx_eq]
      rcases hDeltaInt (ν := μty) hδ hgx.1 hgx.2.1 hgx.2.2.2.2.1 hgx.2.2.2.1 with ⟨_, _, h3, h4, _⟩
      have hcs := integral_sq_le_mul_integral
        (μ := μty) (f := fun _ => (1 : ℝ))
        (g := fun ty => (D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2)
        (h := fun ty => D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ))
        (integrable_const 1) h4 h3
        (Eventually.of_forall (fun _ => zero_le_one))
        (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall (fun _ => by rw [one_mul]))
      rw [integral_const, smul_eq_mul, mul_one, hvolTy] at hcs
      rw [mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (mul_pos hΩp_pos hT))]
      have hrew : (Ap * T) ^ 2 * ((Ap * T)⁻¹ * ∫ ty, (D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2 ∂μty) =
          T * Ap * ∫ ty, (D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ)) ^ 2 ∂μty := by
        field_simp [hΩp_pos.ne', hT.ne']
      rw [hrew]; exact hcs
    -- (a) PROVE LionsMagenesSliceOT6 from pure LionsMagenesChainRuleOT6!
    have hLM : LionsMagenesSliceOT6 Lx Ap T ρa ρb jstar δ fδ dfδ := by
      refine ⟨hLx, hΩp_pos, hT, hρa, hρb, hδ, ?_⟩
      intro p p' hp_der hp'_cont
      have hp_cont : ContinuousOn p (Set.Icc 0 Lx) := fun x hx =>
        (hp_der x hx).continuousAt.continuousWithinAt
      set ca : ℝ := (p 0 - 1) / (ρa + δ)
      set cb : ℝ := (p Lx - 1) / (ρb + δ)
      let Hr : ℝ → ℝ → ℝ := fun x r => (p x - 1) / (r + δ) - (ca + (cb - ca) * (x / Lx))
      let Hxr : ℝ → ℝ → ℝ := fun x r => p' x / (r + δ) - (cb - ca) / Lx
      let Hrr : ℝ → ℝ → ℝ := fun x r => -((p x - 1) / (r + δ) ^ 2)
      have hHr0 : Hr 0 ρa = 0 := by dsimp [Hr, ca]; simp
      have hHrL : Hr Lx ρb = 0 := by
        dsimp [Hr, ca, cb]; rw [div_self hLx.ne', mul_one]; ring
      have hHxr_der : ∀ x ∈ Set.Icc 0 Lx, ∀ r ≥ 0, HasDerivAt (fun ξ => Hr ξ r) (Hxr x r) x := by
        intro x hx r _
        have h1 : HasDerivAt (fun ξ => (p ξ - 1) / (r + δ)) (p' x / (r + δ)) x :=
          ((hp_der x hx).sub_const 1).div_const (r + δ)
        have h2 : HasDerivAt (fun ξ => ca + (cb - ca) * (ξ / Lx)) ((cb - ca) / Lx) x := by
          have h := (((hasDerivAt_id x).div_const Lx).const_mul (cb - ca)).const_add ca
          rw [one_div, ← div_eq_mul_inv] at h; exact h
        exact h1.sub h2
      have hHrr_der : ∀ x ∈ Set.Icc 0 Lx, ∀ r ≥ 0, HasDerivAt (fun s => Hr x s) (Hrr x r) r := by
        intro x _ r hr
        have hpos : 0 < r + δ := by linarith
        have h1 : HasDerivAt (fun s => (p x - 1) * (s + δ)⁻¹)
            ((p x - 1) * (-(1 / (r + δ) ^ 2))) r := by
          have hi := ((hasDerivAt_id r).add_const δ).inv hpos.ne'
          convert hi.const_mul (p x - 1) using 1
          · funext s; rfl
          · simp only [id_eq]; ring
        have h2 := h1.sub_const (ca + (cb - ca) * (x / Lx))
        convert h2 using 1
        · funext s; dsimp [Hr]; ring
        · dsimp [Hrr]; ring
      have hHxr_cont : ContinuousOn (fun q : ℝ × ℝ => Hxr q.1 q.2) (Set.Icc 0 Lx ×ˢ Set.Ici 0) := by
        refine (ContinuousOn.div
          (hp'_cont.comp continuousOn_fst (fun q (hq : q ∈ Set.Icc 0 Lx ×ˢ Set.Ici 0) => hq.1))
          (continuousOn_snd.add continuousOn_const) ?_).sub continuousOn_const
        intro q (hq : q ∈ Set.Icc 0 Lx ×ˢ Set.Ici 0)
        have hq2 : 0 ≤ q.2 := hq.2
        exact (by linarith : 0 < q.2 + δ).ne'
      have hHrr_cont : ContinuousOn (fun q : ℝ × ℝ => Hrr q.1 q.2) (Set.Icc 0 Lx ×ˢ Set.Ici 0) := by
        refine (ContinuousOn.div
          ((hp_cont.comp continuousOn_fst (fun q (hq : q ∈ Set.Icc 0 Lx ×ˢ Set.Ici 0) => hq.1)).sub continuousOn_const)
          ((continuousOn_snd.add continuousOn_const).pow 2) ?_).neg
        intro q (hq : q ∈ Set.Icc 0 Lx ×ˢ Set.Ici 0)
        have hq2 : 0 ≤ q.2 := hq.2
        exact (sq_pos_of_pos (by linarith : 0 < q.2 + δ)).ne'
      rcases isCompact_Icc.exists_bound_of_continuousOn hp'_cont with ⟨Mp', hMp'⟩
      rcases isCompact_Icc.exists_bound_of_continuousOn (hp_cont.sub continuousOn_const) with ⟨Mp, hMp⟩
      have hBnd : ∃ M : ℝ, ∀ x ∈ Set.Icc 0 Lx, ∀ r ≥ 0, |Hxr x r| ≤ M ∧ |Hrr x r| ≤ M := by
        refine ⟨max (Mp' / δ + |cb - ca| / Lx) (Mp / δ ^ 2), fun x hx r hr => ?_⟩
        have hrδ : δ ≤ r + δ := by linarith
        have hrδ_pos : 0 < r + δ := by linarith
        have h1 : |Hxr x r| ≤ Mp' / δ + |cb - ca| / Lx := by
          dsimp [Hxr]
          calc |p' x / (r + δ) - (cb - ca) / Lx|
              ≤ |p' x / (r + δ)| + |(cb - ca) / Lx| := abs_sub _ _
            _ = |p' x| / (r + δ) + |cb - ca| / Lx := by
              rw [abs_div, abs_of_pos hrδ_pos, abs_div, abs_of_pos hLx]
            _ ≤ Mp' / δ + |cb - ca| / Lx := by
              have ha : |p' x| / (r + δ) ≤ Mp' / δ := by
                have hmp_le : |p' x| ≤ Mp' := by simpa [Real.norm_eq_abs] using hMp' x hx
                have hmp_nn : 0 ≤ Mp' := le_trans (abs_nonneg _) hmp_le
                exact div_le_div₀ hmp_nn hmp_le hδ hrδ
              linarith
        have h2 : |Hrr x r| ≤ Mp / δ ^ 2 := by
          dsimp [Hrr]
          rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hrδ_pos)]
          have hmp_le : |p x - 1| ≤ Mp := by simpa [Real.norm_eq_abs] using hMp x hx
          have hmp_nn : 0 ≤ Mp := le_trans (abs_nonneg _) hmp_le
          exact div_le_div₀ hmp_nn hmp_le (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hrδ 2)
        exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_right _ _)⟩
      have hzero := hOT6 Hr Hxr Hrr hHr0 hHrL hHxr_der hHrr_der hHxr_cont hHrr_cont hBnd
      -- Split the OT-6 integral into three μ-integrable pieces
      have hT1_int : Integrable (fun q : ℝ × ℝ × E2 => p' q.1 * (j q 0 / (ρ q + δ))) μ := by
        have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ × E2 => p' q.1) μ :=
          ((hp'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        refine hG1.bdd_mul (c := Mp') hmeas ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with q hq
        exact hMp' q.1 ⟨hq.1.le, hq.2⟩
      have hT2_int : Integrable (fun q : ℝ × ℝ × E2 => ((cb - ca) / Lx) * j q 0) μ :=
        ((hj_L2 0).integrable one_le_two).const_mul ((cb - ca) / Lx)
      have hT3_int : Integrable (fun q : ℝ × ℝ × E2 =>
          (p q.1 - 1) * -(vecDot (j q) (gradρ q) / (ρ q + δ) ^ 2)) μ := by
        have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ × E2 => p q.1 - 1) μ :=
          (((hp_cont.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        refine hG5.bdd_mul (c := Mp) hmeas ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with q hq
        exact hMp q.1 ⟨hq.1.le, hq.2⟩
      have hrew : (fun q : ℝ × ℝ × E2 => j q 0 * Hxr q.1 (ρ q) + Hrr q.1 (ρ q) * vecDot (j q) (gradρ q)) =
          (fun q => (p' q.1 * (j q 0 / (ρ q + δ)) - ((cb - ca) / Lx) * j q 0) +
            (p q.1 - 1) * -(vecDot (j q) (gradρ q) / (ρ q + δ) ^ 2)) := by
        funext q; dsimp [Hxr, Hrr]; ring
      change (∫ q, (j q 0 * Hxr q.1 (ρ q) + Hrr q.1 (ρ q) * vecDot (j q) (gradρ q)) ∂μ) = 0 at hzero
      rw [hrew] at hzero
      have hsub_int : Integrable (fun q : ℝ × ℝ × E2 =>
          p' q.1 * (j q 0 / (ρ q + δ)) - ((cb - ca) / Lx) * j q 0) μ := hT1_int.sub hT2_int
      rw [integral_add hsub_int hT3_int, integral_sub hT1_int hT2_int,
        integral_const_mul] at hzero
      -- Relate the first and third integrals to ∫ p' fδ and ∫ (p - 1) dfδ via Fubini
      have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
      have hI1 : (∫ q, p' q.1 * (j q 0 / (ρ q + δ)) ∂μ) = (Ap * T) * ∫ x in Set.Ioc 0 Lx, p' x * fδ x := by
        change (∫ q, p' q.1 * (j q 0 / (ρ q + δ)) ∂(μx.prod μty)) = (Ap * T) * ∫ x, p' x * fδ x ∂μx
        rw [integral_prod _ hT1_int]
        have hae : (fun x => ∫ ty, p' x * (j (x, ty) 0 / (ρ (x, ty) + δ)) ∂μty) =ᵐ[μx]
            (fun x => (Ap * T) * (p' x * fδ x)) := by
          filter_upwards [hfδ_ae] with x hfx
          rw [integral_const_mul, hfx]; field_simp [hAp_ne, hT.ne']
        rw [integral_congr_ae hae, integral_const_mul]
      have hI3 : (∫ q, (p q.1 - 1) * -(vecDot (j q) (gradρ q) / (ρ q + δ) ^ 2) ∂μ) =
          (Ap * T) * ∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x := by
        change (∫ q, (p q.1 - 1) * -(vecDot (j q) (gradρ q) / (ρ q + δ) ^ 2) ∂(μx.prod μty)) =
          (Ap * T) * ∫ x, (p x - 1) * dfδ x ∂μx
        rw [integral_prod _ hT3_int]
        have hae : (fun x => ∫ ty, (p x - 1) * -(vecDot (j (x, ty)) (gradρ (x, ty)) / (ρ (x, ty) + δ) ^ 2) ∂μty) =ᵐ[μx]
            (fun x => (Ap * T) * ((p x - 1) * dfδ x)) := by
          filter_upwards [hdfδ_ae] with x hfx
          rw [integral_const_mul, hfx]; field_simp [hAp_ne, hT.ne']
        rw [integral_congr_ae hae, integral_const_mul]
      have hI2 : ((cb - ca) / Lx) * (∫ q, j q 0 ∂μ) =
          (Ap * T) * ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) := by
        have hfl : (∫ q, j q 0 ∂μ) = Lx * Ap * T * jstar := by
          have h1 := congr_arg (fun z => T * z) hflux
          dsimp [μ, Ap] at h1 ⊢
          field_simp [hT.ne'] at h1 ⊢; linarith
        rw [hfl]; dsimp [ca, cb]
        field_simp [hLx.ne', (by linarith : ρa + δ ≠ 0), (by linarith : ρb + δ ≠ 0)]
      rw [hI1, hI2, hI3] at hzero
      have hApT_ne : Ap * T ≠ 0 := (mul_pos hΩp_pos hT).ne'
      have hmul : (Ap * T) * ((∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) -
          (((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
            ∫ x in Set.Ioc 0 Lx, p' x * fδ x)) = 0 := by linarith
      have hsub0 : (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) -
          (((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
            ∫ x in Set.Ioc 0 Lx, p' x * fδ x) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hApT_ne
      linarith
    -- (b) PROVE ∫ gδ = D0 * log ((ρb + δ) / (ρa + δ)) from a.e. IsH1_1D fibers + ac_chain_rule_Ioi!
    have hlog_eq : (∫ x in Set.Ioc 0 Lx, gδ x) = D0 * Real.log ((ρb + δ) / (ρa + δ)) := by
      have hstep1 : (∫ x in Set.Ioc 0 Lx, gδ x) =
          (1 / (Ap * T)) * ∫ q, D0 * gradρ q 0 / (ρ q + δ) ∂(μx.prod μty) := by
        change (∫ x, gδ x ∂μx) = (1 / (Ap * T)) * ∫ q, D0 * gradρ q 0 / (ρ q + δ) ∂(μx.prod μty)
        rw [integral_congr_ae hgδ_ae, integral_const_mul, ← integral_prod _ hG3]
      rw [hstep1, integral_prod_symm _ hG3]
      have hpos_x_ae : ∀ᵐ ty ∂μty, ∀ᵐ x ∂μx, 0 < ρ (x, ty) := by
        have hswap := (Measure.measurePreserving_swap (μ := μty) (ν := μx)).quasiMeasurePreserving.ae hρ_pos
        exact Measure.ae_ae_of_ae_prod hswap
      have hfib_int : ∀ᵐ ty ∂μty,
          (∫ x in Set.Ioc 0 Lx, D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ)) =
            D0 * Real.log ((ρb + δ) / (ρa + δ)) := by
        filter_upwards [hfib_ae, hpos_x_ae] with ty hfib hpos_x
        have hcont : ContinuousOn (fun x => ρ (x, ty)) (Set.Icc 0 Lx) := h1_1d_continuousOn hLx hfib
        have hnn : ∀ x ∈ Set.Icc 0 Lx, 0 ≤ ρ (x, ty) :=
          continuousOn_nonneg_of_ae_pos_Ioc hLx hcont hpos_x
        have hgt : ∀ x ∈ Set.Icc 0 Lx, -δ < ρa + ∫ s in (0 : ℝ)..x, gradρ (s, ty) 0 := by
          intro x hx; rw [← hfib.2.1 x hx]; linarith [hnn x hx]
        have hchain := (ac_chain_rule_Ioi (r0 := ρa) (a_lo := -δ)
          (g := fun x => gradρ (x, ty) 0) (F := fun z => Real.log (z + δ))
          (F' := fun z => (z + δ)⁻¹) hLx (h1_1d_integrable_deriv hLx hfib) hgt
          (fun z hz => by
            have hzp : 0 < z + δ := by linarith
            simpa using ((hasDerivAt_id z).add_const δ).log hzp.ne')
          (continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const)
            (fun z hz => by
              simp only [Set.mem_Ioi] at hz
              exact (by linarith : 0 < z + δ).ne'))).2 Lx ⟨hLx.le, le_rfl⟩
        dsimp only at hchain
        have hL_eq : ρa + ∫ s in (0 : ℝ)..Lx, gradρ (s, ty) 0 = ρb := by
          rw [← hfib.2.1 Lx ⟨hLx.le, le_rfl⟩, hfib.2.2]
        rw [hL_eq, intervalIntegral.integral_of_le hLx.le] at hchain
        have hcongr : (∫ s in Set.Ioc 0 Lx, ((ρa + ∫ u in (0 : ℝ)..s, gradρ (u, ty) 0) + δ)⁻¹ * gradρ (s, ty) 0) =
            ∫ x in Set.Ioc 0 Lx, gradρ (x, ty) 0 / (ρ (x, ty) + δ) :=
          setIntegral_congr_fun measurableSet_Ioc (fun s hs => by
            rw [← hfib.2.1 s ⟨hs.1.le, hs.2⟩]; ring)
        rw [hcongr] at hchain
        have hrew : (fun x => D0 * gradρ (x, ty) 0 / (ρ (x, ty) + δ)) =
            (fun x => D0 * (gradρ (x, ty) 0 / (ρ (x, ty) + δ))) := by funext x; ring
        rw [hrew, integral_const_mul, ← hchain, Real.log_div (by linarith) (by linarith)]
      have hAp_ne : Ap ≠ 0 := hΩp_pos.ne'
      rw [integral_congr_ae hfib_int, integral_const, smul_eq_mul, hvolTy]
      field_simp [hAp_ne, hT.ne']
    -- (c) Slicewise y-integrability for EVERY (x, t)
    have hIy : ∀ x ∈ Set.Ioc 0 Lx, ∀ t ∈ Set.Ioc 0 T,
        Integrable (fun y => jc t x y 0 / (ρc t x y + δ)) μy ∧
        Integrable (fun y => (jc t x y 0 / (ρc t x y + δ)) ^ 2) μy ∧
        Integrable (fun y => D0 * gc t x y 0 / (ρc t x y + δ)) μy ∧
        Integrable (fun y => (D0 * gc t x y 0 / (ρc t x y + δ)) ^ 2) μy ∧
        Integrable (fun y => -(vecDot (jc t x y) (gc t x y) / (ρc t x y + δ) ^ 2)) μy := by
      intro x _ t _
      by_cases hgt : GoodX x ∧ GoodT x t
      · simp only [ρc, gc, jc, hgt]
        exact hDeltaInt (ν := μy) hδ hgt.2.1 hgt.2.2.1 hgt.2.2.2.2.2 hgt.2.2.2.2.1
      · refine ⟨(integrable_zero E2 ℝ μy).congr (Eventually.of_forall (fun y => by simp [ρc, jc, hgt])),
          (integrable_zero E2 ℝ μy).congr (Eventually.of_forall (fun y => by simp [ρc, jc, hgt])),
          (integrable_zero E2 ℝ μy).congr (Eventually.of_forall (fun y => by simp [ρc, gc, hgt])),
          (integrable_zero E2 ℝ μy).congr (Eventually.of_forall (fun y => by simp [ρc, gc, hgt])),
          (integrable_zero E2 ℝ μy).congr (Eventually.of_forall (fun y => by
            simp only [ρc, gc, jc, hgt, ↓reduceIte]; unfold vecDot; simp))⟩
    -- (d) Slicewise t-integrability for EVERY x
    have hIt : ∀ x ∈ Set.Ioc 0 Lx,
        Integrable (fun t => ∫ y in Ωp, jc t x y 0 / (ρc t x y + δ)) μt ∧
        Integrable (fun t => ∫ y in Ωp, (jc t x y 0 / (ρc t x y + δ)) ^ 2) μt ∧
        Integrable (fun t => ∫ y in Ωp, D0 * gc t x y 0 / (ρc t x y + δ)) μt ∧
        Integrable (fun t => ∫ y in Ωp, (D0 * gc t x y 0 / (ρc t x y + δ)) ^ 2) μt ∧
        Integrable (fun t => ∫ y in Ωp, -(vecDot (jc t x y) (gc t x y) / (ρc t x y + δ) ^ 2)) μt := by
      intro x _
      by_cases hgx : GoodX x
      · rcases hDeltaInt (ν := μty) hδ hgx.1 hgx.2.1 hgx.2.2.2.2.1 hgx.2.2.2.1 with
          ⟨ht1, ht2, ht3, ht4, ht5⟩
        refine ⟨ht1.integral_prod_left.congr ?_, ht2.integral_prod_left.congr ?_,
          ht3.integral_prod_left.congr ?_, ht4.integral_prod_left.congr ?_,
          ht5.integral_prod_left.congr ?_⟩
        · filter_upwards [hgx.2.2.2.2.2] with t ht
          exact integral_congr_ae (Eventually.of_forall (fun y => by simp only [ρc, jc, hgx, ht, and_self, ↓reduceIte]))
        · filter_upwards [hgx.2.2.2.2.2] with t ht
          exact integral_congr_ae (Eventually.of_forall (fun y => by simp only [ρc, jc, hgx, ht, and_self, ↓reduceIte]))
        · filter_upwards [hgx.2.2.2.2.2] with t ht
          exact integral_congr_ae (Eventually.of_forall (fun y => by simp only [ρc, gc, hgx, ht, and_self, ↓reduceIte]))
        · filter_upwards [hgx.2.2.2.2.2] with t ht
          exact integral_congr_ae (Eventually.of_forall (fun y => by simp only [ρc, gc, hgx, ht, and_self, ↓reduceIte]))
        · filter_upwards [hgx.2.2.2.2.2] with t ht
          exact integral_congr_ae (Eventually.of_forall (fun y => by simp only [ρc, gc, jc, hgx, ht, and_self, ↓reduceIte]))
      · refine ⟨(integrable_zero ℝ ℝ μt).congr (Eventually.of_forall (fun t => by
            exact ((integral_congr_ae (Eventually.of_forall (fun y => by simp [ρc, jc, hgx]))).trans (integral_zero E2 ℝ)).symm)),
          (integrable_zero ℝ ℝ μt).congr (Eventually.of_forall (fun t => by
            exact ((integral_congr_ae (Eventually.of_forall (fun y => by simp [ρc, jc, hgx]))).trans (integral_zero E2 ℝ)).symm)),
          (integrable_zero ℝ ℝ μt).congr (Eventually.of_forall (fun t => by
            exact ((integral_congr_ae (Eventually.of_forall (fun y => by simp [ρc, gc, hgx]))).trans (integral_zero E2 ℝ)).symm)),
          (integrable_zero ℝ ℝ μt).congr (Eventually.of_forall (fun t => by
            exact ((integral_congr_ae (Eventually.of_forall (fun y => by simp [ρc, gc, hgx]))).trans (integral_zero E2 ℝ)).symm)),
          (integrable_zero ℝ ℝ μt).congr (Eventually.of_forall (fun t => by
            exact ((integral_congr_ae (Eventually.of_forall (fun y => by
              simp only [ρc, gc, jc, hgx, false_and, ↓reduceIte]; unfold vecDot; simp))).trans (integral_zero E2 ℝ)).symm))⟩
    exact ⟨hLM, hlog_eq, hIy, hIt, hfδ2_int, hfδ_int, hgδ_int, hgδ2_int, hdfδ_int⟩

/-! ## Part 4b: Exact Smooth 1D Minimizer Existence & Attainment Across All 4 Regimes -/

/-- Exact 1D Bogomolny lower bound + attainment: for EVERY `jstar : ℝ`, there exists an explicit
smooth strictly positive `C¹([0, L_x])` profile `(r_*, r_*')` (exponential / sine / linear /
hyperbolic `sinh` across the 4 exhaustive regimes) that belongs to `IsOpen1DAdmissible` and
achieves `open1DAction r_* r_*' ≤ open1DAction r r'` for EVERY `IsOpen1DAdmissible` `(r, r')`
(hence `open1DAction r_* r_*' = open1DRate`)! -/
theorem open1D_smooth_minimizer_exists {Lx D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb) :
    ∃ r r' : ℝ → ℝ,
      r 0 = ρa ∧ r Lx = ρb ∧
      (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
      ContinuousOn r' (Set.Icc 0 Lx) ∧
      IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' ∧
      ∀ (u u' : ℝ → ℝ), IsOpen1DAdmissible Lx D0 ρa ρb jstar u u' →
        open1DAction Lx D0 cσ jstar r r' ≤ open1DAction Lx D0 cσ jstar u u' := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) := ⟨by simp [Real.volume_Ioc]⟩
  have hvolL : volume.real (Set.Ioc (0 : ℝ) Lx) = Lx := by
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hLx.le]
  -- Core 1D identities for ANY IsOpen1DAdmissible (u, u'):
  -- (a) f = jstar / u ∈ L², g = D0 * u' / u ∈ L², ∫ g = D0 * log(ρb / ρa)
  -- (b) For any C¹([0, Lx]) p:
  --     ∫ (1 - p) * f * g = D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) - D0 * ∫ p' * f
  have h1d_tools : ∀ (u u' : ℝ → ℝ), IsOpen1DAdmissible Lx D0 ρa ρb jstar u u' →
      let f : ℝ → ℝ := fun x => jstar / u x
      let g : ℝ → ℝ := fun x => D0 * u' x / u x
      MemLp f 2 (volume.restrict (Set.Ioc 0 Lx)) ∧
      MemLp g 2 (volume.restrict (Set.Ioc 0 Lx)) ∧
      (∫ x in Set.Ioc 0 Lx, g x) = D0 * Real.log (ρb / ρa) ∧
      (∀ (p p' : ℝ → ℝ), (∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x) →
        ContinuousOn p' (Set.Icc 0 Lx) →
        (∫ x in Set.Ioc 0 Lx, (1 - p x) * (f x * g x)) =
          D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) -
            D0 * ∫ x in Set.Ioc 0 Lx, p' x * f x) := by
    intro u u' hu f g
    rcases open1D_admissible_strict_pos hLx hD0 hρa hρb hu with ⟨hu_pos, c, hc_pos, huc⟩
    have hu_cont : ContinuousOn u (Set.Icc 0 Lx) := h1_1d_continuousOn hLx hu.1
    have hu'_int : Integrable u' (volume.restrict (Set.Ioc 0 Lx)) := h1_1d_integrable_deriv hLx hu.1
    have hu_inv_cont : ContinuousOn (fun x => (u x)⁻¹) (Set.Icc 0 Lx) :=
      hu_cont.inv₀ (fun x hx => (hu_pos x hx).ne')
    have hf_cont : ContinuousOn f (Set.Icc 0 Lx) := continuousOn_const.mul hu_inv_cont
    have hf_L2 : MemLp f 2 (volume.restrict (Set.Ioc 0 Lx)) := by
      rcases isCompact_Icc.exists_bound_of_continuousOn hf_cont with ⟨M, hM⟩
      refine MemLp.of_bound
        ((hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hM x ⟨hx.1.le, hx.2⟩
    have hg_L2 : MemLp g 2 (volume.restrict (Set.Ioc 0 Lx)) := by
      have h1 := memLp_two_bdd_mul (c := c⁻¹) (inv_nonneg.mpr hc_pos.le) (hu.1.1.const_mul D0)
        ((hu_inv_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hu_pos x ⟨hx.1.le, hx.2⟩))]
          exact inv_anti₀ hc_pos (huc x ⟨hx.1.le, hx.2⟩))
      exact h1.ae_eq (Eventually.of_forall (fun x => by dsimp [g]; ring))
    -- ∫ g = D0 * log(ρb / ρa) via ac_chain_rule_Ioi
    have hg_int : (∫ x in Set.Ioc 0 Lx, g x) = D0 * Real.log (ρb / ρa) := by
      have hgt : ∀ x ∈ Set.Icc 0 Lx, (0 : ℝ) < ρa + ∫ s in (0 : ℝ)..x, u' s := fun x hx => by
        rw [← hu.1.2.1 x hx]; exact hu_pos x hx
      have hch := (ac_chain_rule_Ioi (r0 := ρa) (a_lo := 0) (g := u')
        (F := Real.log) (F' := fun z => z⁻¹) hLx hu'_int hgt
        (fun z hz => Real.hasDerivAt_log hz.ne')
        (continuousOn_inv₀.mono (fun z hz => (Set.mem_Ioi.mp hz).ne'))).2 Lx ⟨hLx.le, le_rfl⟩
      dsimp only at hch
      have hL_eq : ρa + ∫ s in (0 : ℝ)..Lx, u' s = ρb := by
        rw [← hu.1.2.1 Lx ⟨hLx.le, le_rfl⟩, hu.1.2.2]
      rw [hL_eq, intervalIntegral.integral_of_le hLx.le] at hch
      have hcongr : (∫ s in Set.Ioc 0 Lx, (ρa + ∫ t in (0 : ℝ)..s, u' t)⁻¹ * u' s) =
          ∫ x in Set.Ioc 0 Lx, u' x / u x :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => by
          rw [← hu.1.2.1 s ⟨hs.1.le, hs.2⟩]; ring)
      rw [hcongr] at hch
      have hrew : (fun x => g x) = (fun x => D0 * (u' x / u x)) := by funext x; dsimp [g]; ring
      rw [hrew, integral_const_mul, ← hch, Real.log_div hρb.ne' hρa.ne']
    -- 1D IBP identity via ac_chain_rule_Ioi (z ↦ z⁻¹) + ac_product_rule
    have hibp : ∀ (p p' : ℝ → ℝ), (∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x) →
        ContinuousOn p' (Set.Icc 0 Lx) →
        (∫ x in Set.Ioc 0 Lx, (1 - p x) * (f x * g x)) =
          D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) -
            D0 * ∫ x in Set.Ioc 0 Lx, p' x * f x := by
      intro p p' hp_der hp'_cont
      have hgt : ∀ x ∈ Set.Icc 0 Lx, (0 : ℝ) < ρa + ∫ s in (0 : ℝ)..x, u' s := fun x hx => by
        rw [← hu.1.2.1 x hx]; exact hu_pos x hx
      have hinv_ch := ac_chain_rule_Ioi (r0 := ρa) (a_lo := 0) (g := u')
        (F := fun z => z⁻¹) (F' := fun z => -(z ^ 2)⁻¹) hLx hu'_int hgt
        (fun z hz => by
          convert (hasDerivAt_id z).inv hz.ne' using 1
          · funext s; rfl
          · simp only [id_eq]; ring)
        ((continuousOn_inv₀.comp (continuousOn_id.pow 2)
          (fun z hz => (sq_pos_of_pos (Set.mem_Ioi.mp hz)).ne')).neg)
      let v' : ℝ → ℝ := fun s => -(u s ^ 2)⁻¹ * u' s
      have hv'_int : Integrable v' (volume.restrict (Set.Ioc 0 Lx)) := by
        refine hinv_ch.1.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp [v']; rw [← hu.1.2.1 s ⟨hs.1.le, hs.2⟩]
      have hv_rep : ∀ x ∈ Set.Icc 0 Lx, (u x)⁻¹ = ρa⁻¹ + ∫ s in (0 : ℝ)..x, v' s := by
        intro x hx
        have h1 := hinv_ch.2 x hx
        dsimp only at h1
        rw [← hu.1.2.1 x hx] at h1
        have hcongr : (∫ s in (0 : ℝ)..x, -((ρa + ∫ t in (0 : ℝ)..s, u' t) ^ 2)⁻¹ * u' s) =
            ∫ s in (0 : ℝ)..x, v' s :=
          intervalIntegral.integral_congr (fun s hs => by
            rw [Set.uIcc_of_le hx.1] at hs
            dsimp [v']; rw [← hu.1.2.1 s ⟨hs.1, le_trans hs.2 hx.2⟩])
        rw [hcongr] at h1; linarith
      have hp_rep : ∀ x ∈ Set.Icc 0 Lx, p x - 1 = (p 0 - 1) + ∫ s in (0 : ℝ)..x, p' s := by
        intro x hx
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hp_der t (by
            rw [Set.uIcc_of_le hx.1] at ht; exact ⟨ht.1, le_trans ht.2 hx.2⟩))
          ((hp'_cont.mono (by
            rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        linarith
      have hprod := (ac_product_rule (a1 := p 0 - 1) (a2 := ρa⁻¹) hLx
        (hp'_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hv'_int).2 Lx ⟨hLx.le, le_rfl⟩
      dsimp only at hprod
      have hL1 : (p 0 - 1) + ∫ s in (0 : ℝ)..Lx, p' s = p Lx - 1 := (hp_rep Lx ⟨hLx.le, le_rfl⟩).symm
      have hL2 : ρa⁻¹ + ∫ s in (0 : ℝ)..Lx, v' s = ρb⁻¹ := by
        rw [← hv_rep Lx ⟨hLx.le, le_rfl⟩, hu.1.2.2]
      rw [hL1, hL2, intervalIntegral.integral_of_le hLx.le] at hprod
      have hcongr : (∫ s in Set.Ioc 0 Lx,
          (p' s * (ρa⁻¹ + ∫ t in (0 : ℝ)..s, v' t) + ((p 0 - 1) + ∫ t in (0 : ℝ)..s, p' t) * v' s)) =
          ∫ s in Set.Ioc 0 Lx, (p' s * (u s)⁻¹ + (p s - 1) * v' s) :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => by
          rw [← hv_rep s ⟨hs.1.le, hs.2⟩, ← hp_rep s ⟨hs.1.le, hs.2⟩])
      rw [hcongr] at hprod
      have hi1 : Integrable (fun s => p' s * (u s)⁻¹) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hp'_cont.mul hu_inv_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hp_cont : ContinuousOn (fun s => p s - 1) (Set.Icc 0 Lx) :=
        (show ContinuousOn p (Set.Icc 0 Lx) from
          fun x hx => (hp_der x hx).continuousAt.continuousWithinAt).sub continuousOn_const
      rcases isCompact_Icc.exists_bound_of_continuousOn hp_cont with ⟨Mp, hMp⟩
      have hi2 : Integrable (fun s => (p s - 1) * v' s) (volume.restrict (Set.Ioc 0 Lx)) :=
        hv'_int.bdd_mul (c := Mp)
          ((hp_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hMp s ⟨hs.1.le, hs.2⟩)
      rw [integral_add hi1 hi2] at hprod
      -- Multiply by D0 * jstar and rearrange!
      have hmul := congr_arg (fun z => D0 * jstar * z) hprod
      have hL_rew : (∫ x in Set.Ioc 0 Lx, (1 - p x) * (f x * g x)) =
          D0 * jstar * ∫ s in Set.Ioc 0 Lx, (p s - 1) * v' s := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
        dsimp [f, g, v']; ring
      have hP_rew : D0 * ∫ x in Set.Ioc 0 Lx, p' x * f x =
          D0 * jstar * ∫ s in Set.Ioc 0 Lx, p' s * (u s)⁻¹ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
        dsimp [f]; ring
      have hB_rew : D0 * ((p Lx - 1) * (jstar / ρb) - (p 0 - 1) * (jstar / ρa)) =
          D0 * jstar * ((p Lx - 1) * ρb⁻¹ - (p 0 - 1) * ρa⁻¹) := by ring
      rw [hL_rew, hP_rew, hB_rew]; linarith
    exact ⟨hf_L2, hg_L2, hg_int, hibp⟩
  -- Split into the 4 exhaustive regimes of jstar!
  by_cases hj0 : jstar = 0
  · -- REGIME 1: jstar = 0 → exponential profile
    subst hj0
    let rExp : ℝ → ℝ := fun x => ρa * Real.exp (Real.log (ρb / ρa) * (x / Lx))
    let rExp' : ℝ → ℝ := fun x => (Real.log (ρb / ρa) / Lx) * rExp x
    rcases (theorem2_part4b_zero_and_threshold hLx hD0 hcσ hρa hρb).1 with ⟨hr0, hrL, hrder, hact⟩
    have hr_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < rExp x := fun _ _ => by dsimp [rExp]; positivity
    have hr'_cont : ContinuousOn rExp' (Set.Icc 0 Lx) := by dsimp [rExp', rExp]; fun_prop
    refine ⟨rExp, rExp', hr0, hrL, hr_pos, fun x _ => hrder x, hr'_cont,
      smooth_1d_isOpen1DAdmissible hLx hr0 hrL hr_pos (fun x _ => hrder x) hr'_cont, ?_⟩
    intro u u' hu
    have hact_r : open1DAction Lx D0 cσ 0 rExp rExp' = D0 ^ 2 * Real.log (ρb / ρa) ^ 2 / (4 * cσ * Lx) := by
      dsimp [open1DAction]; simp_rw [zero_add]
      rw [← intervalIntegral.integral_of_le hLx.le]; exact hact
    rw [hact_r]
    rcases h1d_tools u u' hu with ⟨_, hg_L2, hg_int, _⟩
    have hcs := integral_sq_le_mul_integral
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun x => (D0 * u' x / u x) ^ 2)
      (h := fun x => D0 * u' x / u x)
      (integrable_const 1) hg_L2.integrable_sq (hg_L2.integrable one_le_two)
      (Eventually.of_forall (fun _ => zero_le_one))
      (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall (fun _ => by rw [one_mul]))
    rw [setIntegral_const, smul_eq_mul, mul_one, hvolL, hg_int, mul_pow] at hcs
    have hdiv := div_le_div_of_nonneg_right hcs hLx.le
    rw [mul_div_cancel_left₀ _ hLx.ne'] at hdiv
    dsimp [open1DAction]
    have hcongr : (∫ x in Set.Ioc 0 Lx, (0 + D0 * u' x) ^ 2 / u x ^ 2) =
        ∫ x in Set.Ioc 0 Lx, (D0 * u' x / u x) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc (fun x _ => by ring)
    rw [hcongr]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 1 / (4 * cσ))
    have hL : 1 / (4 * cσ) * (D0 ^ 2 * Real.log (ρb / ρa) ^ 2 / Lx) =
        D0 ^ 2 * Real.log (ρb / ρa) ^ 2 / (4 * cσ * Lx) := by ring
    linarith
  · rcases lt_trichotomy (D0 * |ρa - ρb| / Lx) |jstar| with hgt | heq | hlt
    · -- REGIME 2: Super-threshold (|j_*| > D0 |ρa - ρb| / Lx) → sine profile
      rcases (theorem2_part4b_superthreshold_sine hLx hD0 hρa hρb hgt).1 with
        ⟨k, hk_pos, hk_lt, hr0, hrL, hr_pos, hr_der, hp_der, _, hp_lt1, h1mp2, _, hident⟩
      let r : ℝ → ℝ := fun x => (ρa * Real.sin (k * (Lx - x)) + ρb * Real.sin (k * x)) / Real.sin (k * Lx)
      let r' : ℝ → ℝ := fun x => k * (-(ρa * Real.cos (k * (Lx - x))) + ρb * Real.cos (k * x)) / Real.sin (k * Lx)
      let p : ℝ → ℝ := fun x => -(D0 * r' x / jstar)
      let p' : ℝ → ℝ := fun x => D0 * k ^ 2 * r x / jstar
      have hr'_cont : ContinuousOn r' (Set.Icc 0 Lx) := by dsimp [r']; fun_prop
      have hp_cont : ContinuousOn p (Set.Icc 0 Lx) := by dsimp [p, r']; fun_prop
      have hp'_cont : ContinuousOn p' (Set.Icc 0 Lx) := by dsimp [p', r]; fun_prop
      refine ⟨r, r', hr0, hrL, hr_pos, hr_der, hr'_cont,
        smooth_1d_isOpen1DAdmissible hLx hr0 hrL hr_pos hr_der hr'_cont, ?_⟩
      intro u u' hu
      rcases h1d_tools u u' hu with ⟨hf_L2, hg_L2, _, hibp⟩
      set f : ℝ → ℝ := fun x => jstar / u x
      set g : ℝ → ℝ := fun x => D0 * u' x / u x
      have hInt_f2 : Integrable (fun x => (1 - p x ^ 2) * f x ^ 2) (volume.restrict (Set.Ioc 0 Lx)) := by
        refine hf_L2.integrable_sq.bdd_mul (c := 1)
          (((continuousOn_const.sub (hp_cont.pow 2)).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hp1 := (hp_lt1 x ⟨hx.1.le, hx.2⟩).le
        have hsq : p x ^ 2 ≤ 1 := by rw [← sq_abs (p x)]; nlinarith [abs_nonneg (p x)]
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith [sq_nonneg (p x)]
      have hInt_fg : Integrable (fun x => 2 * ((1 - p x) * (f x * g x))) (volume.restrict (Set.Ioc 0 Lx)) := by
        have hfg : Integrable (fun x => f x * g x) (volume.restrict (Set.Ioc 0 Lx)) :=
          hf_L2.integrable_mul hg_L2
        refine (hfg.bdd_mul (c := 2)
          (((continuousOn_const.sub hp_cont).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) ?_).const_mul 2
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        calc |1 - p x| ≤ |1| + |p x| := abs_sub _ _
          _ ≤ 1 + 1 := by norm_num; linarith [(hp_lt1 x ⟨hx.1.le, hx.2⟩).le]
          _ = 2 := by norm_num
      have hact_u_int : Integrable (fun x => (f x + g x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hf_L2.add hg_L2).integrable_sq
      have hpt : ∀ x ∈ Set.Ioc 0 Lx,
          (1 - p x ^ 2) * f x ^ 2 + 2 * ((1 - p x) * (f x * g x)) ≤ (f x + g x) ^ 2 := fun x _ => by
        nlinarith [sq_nonneg (g x + p x * f x)]
      have hmono := integral_mono_ae (hInt_f2.add hInt_fg) hact_u_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hpt x hx)
      change (∫ x in Set.Ioc 0 Lx, ((1 - p x ^ 2) * f x ^ 2 + 2 * ((1 - p x) * (f x * g x)))) ≤
        ∫ x in Set.Ioc 0 Lx, (f x + g x) ^ 2 at hmono
      rw [integral_add hInt_f2 hInt_fg, integral_const_mul, hibp p p' hp_der hp'_cont] at hmono
      -- Complete the square: (1 - p^2) f^2 - 2 D0 p' f ≥ -D0^2 p'^2 / (1 - p^2)
      rcases isCompact_Icc.exists_bound_of_continuousOn hp'_cont with ⟨Mp', hMp'⟩
      have hInt_p'f : Integrable (fun x => p' x * f x) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hf_L2.integrable one_le_two).bdd_mul (c := Mp')
          ((hp'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hMp' x ⟨hx.1.le, hx.2⟩)
      have hcont_p : ContinuousOn (fun x => D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2)) (Set.Icc 0 Lx) := by
        refine ContinuousOn.div (continuousOn_const.mul (hp'_cont.pow 2))
          (continuousOn_const.sub (hp_cont.pow 2)) ?_
        intro x hx; rw [h1mp2 x hx]; have := hr_pos x hx; have := sq_pos_of_ne_zero hj0; positivity
      have hcomp := integral_mono_ae
        ((hcont_p.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).neg)
        (hInt_f2.sub (hInt_p'f.const_mul (2 * D0)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          dsimp only [Pi.neg_apply, Pi.sub_apply]
          have h1mp_pos : 0 < 1 - p x ^ 2 := by
            rw [h1mp2 x ⟨hx.1.le, hx.2⟩]; have := hr_pos x ⟨hx.1.le, hx.2⟩
            have := sq_pos_of_ne_zero hj0; positivity
          have hid : (1 - p x ^ 2) * f x ^ 2 - 2 * D0 * (p' x * f x) + D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2) =
              (1 - p x ^ 2) * (f x - D0 * p' x / (1 - p x ^ 2)) ^ 2 := by
            field_simp [h1mp_pos.ne']; ring
          have hnn : 0 ≤ (1 - p x ^ 2) * (f x - D0 * p' x / (1 - p x ^ 2)) ^ 2 :=
            mul_nonneg h1mp_pos.le (sq_nonneg _)
          linarith)
      change (∫ x in Set.Ioc 0 Lx, -(D0 ^ 2 * p' x ^ 2 / (1 - p x ^ 2))) ≤
        ∫ x in Set.Ioc 0 Lx, ((1 - p x ^ 2) * f x ^ 2 - 2 * D0 * (p' x * f x)) at hcomp
      rw [integral_neg, integral_sub hInt_f2 (hInt_p'f.const_mul (2 * D0)), integral_const_mul] at hcomp
      have hcongr_u : (∫ x in Set.Ioc 0 Lx, (f x + g x) ^ 2) =
          ∫ x in Set.Ioc 0 Lx, (jstar + D0 * u' x) ^ 2 / u x ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc (fun x _ => by dsimp [f, g]; ring)
      rw [hcongr_u] at hmono
      dsimp [open1DAction]
      exact mul_le_mul_of_nonneg_left (by linarith [hident, hmono, hcomp]) (by positivity)
    · -- REGIME 3: Threshold (|j_*| = D0 |ρa - ρb| / Lx) → linear profile
      let rLin : ℝ → ℝ := fun x => ρa + (ρb - ρa) * (x / Lx)
      let rLin' : ℝ → ℝ := fun _ => (ρb - ρa) / Lx
      let jbar : ℝ := -(D0 * (ρb - ρa) / Lx)
      rcases (theorem2_part4b_zero_and_threshold hLx hD0 hcσ hρa hρb).2 with ⟨hr0, hrL, hr_pos, hstat, hact_opp⟩
      have hr_der : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt rLin (rLin' x) x := fun x _ => by
        have h := (((hasDerivAt_id x).div_const Lx).const_mul (ρb - ρa)).const_add ρa
        rw [one_div, ← div_eq_mul_inv] at h; exact h
      refine ⟨rLin, rLin', hr0, hrL, hr_pos, hr_der, continuousOn_const,
        smooth_1d_isOpen1DAdmissible hLx hr0 hrL hr_pos hr_der continuousOn_const, ?_⟩
      intro u u' hu
      have hcases : jstar = jbar ∨ jstar = -jbar := by
        have hjb : |jbar| = D0 * |ρa - ρb| / Lx := by
          dsimp [jbar]; rw [abs_neg, abs_div, abs_mul, abs_of_pos hD0, abs_of_pos hLx, abs_sub_comm]
        exact abs_eq_abs.mp (by linarith)
      rcases hcases with rfl | rfl
      · dsimp [open1DAction]
        have hz : ∀ x : ℝ, (jbar + D0 * rLin' x) ^ 2 / rLin x ^ 2 = 0 := fun x => by
          dsimp [rLin']; rw [hstat x, zero_pow two_ne_zero, zero_div]
        simp only [hz, integral_zero, mul_zero]
        exact mul_nonneg (by positivity) (integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
      · have hact_r : open1DAction Lx D0 cσ (-jbar) rLin rLin' =
            D0 ^ 2 * (ρb - ρa) ^ 2 / (cσ * Lx * ρa * ρb) := by
          dsimp [open1DAction]; rw [← intervalIntegral.integral_of_le hLx.le]; exact hact_opp
        rw [hact_r]
        rcases h1d_tools u u' hu with ⟨hf_L2, hg_L2, _, hibp⟩
        set f : ℝ → ℝ := fun x => (-jbar) / u x
        set g : ℝ → ℝ := fun x => D0 * u' x / u x
        have h1 := hibp (fun _ => -1) (fun _ => 0) (fun x _ => hasDerivAt_const x (-1)) continuousOn_const
        simp only [zero_mul, integral_zero, sub_zero, mul_zero] at h1
        have hmono := integral_mono_ae
          ((hf_L2.integrable_mul hg_L2).const_mul 4)
          ((hf_L2.add hg_L2).integrable_sq)
          (Eventually.of_forall (fun x => by
            dsimp only [Pi.add_apply, Pi.mul_apply]; nlinarith [sq_nonneg (f x - g x)]))
        change (∫ x in Set.Ioc 0 Lx, 4 * (f x * g x)) ≤ ∫ x in Set.Ioc 0 Lx, (f x + g x) ^ 2 at hmono
        rw [integral_const_mul] at hmono
        have h2 : (∫ x in Set.Ioc 0 Lx, (1 - (-1 : ℝ)) * (f x * g x)) =
            2 * ∫ x in Set.Ioc 0 Lx, f x * g x := by
          rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, integral_const_mul]
        rw [h2] at h1
        have hbdy : 2 * (D0 * ((-1 - 1) * (-jbar / ρb) - (-1 - 1) * (-jbar / ρa))) =
            4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * ρa * ρb) := by
          dsimp [jbar]; field_simp [hLx.ne', hρa.ne', hρb.ne']; ring
        have hcongr_u : (∫ x in Set.Ioc 0 Lx, (f x + g x) ^ 2) =
            ∫ x in Set.Ioc 0 Lx, (-jbar + D0 * u' x) ^ 2 / u x ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioc (fun x _ => by dsimp [f, g]; ring)
        rw [hcongr_u] at hmono
        dsimp [open1DAction]
        have h4 : 4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * ρa * ρb) ≤
            ∫ x in Set.Ioc 0 Lx, (-jbar + D0 * u' x) ^ 2 / u x ^ 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 / (4 * cσ))
        have hL : 1 / (4 * cσ) * (4 * D0 ^ 2 * (ρb - ρa) ^ 2 / (Lx * ρa * ρb)) =
            D0 ^ 2 * (ρb - ρa) ^ 2 / (cσ * Lx * ρa * ρb) := by
          field_simp [hcσ.ne', hLx.ne', hρa.ne', hρb.ne']
        linarith
    · -- REGIME 4: Sub-threshold (0 < |j_*| < D0 |ρa - ρb| / Lx) → hyperbolic sinh profile
      have hne : ρa ≠ ρb := by
        intro heq_ab; subst heq_ab; simp only [sub_self, abs_zero, mul_zero, zero_div] at hlt
        exact not_lt_of_ge (abs_nonneg jstar) hlt
      rcases (theorem2_part4b_subthreshold_hyperbolic hLx hD0 hρa hρb hne hj0 hlt).2 with
        ⟨k, hk_pos, _, hr0, hrL, hr_pos, hr_der, hp_der, _, _, hp_lt1, hgpf, hfpg⟩
      set σres : ℝ := if ρa < ρb then 1 else -1
      set C : ℝ := D0 * k * σres
      let r : ℝ → ℝ := fun x => (ρa * Real.sinh (k * (Lx - x)) + ρb * Real.sinh (k * x)) / Real.sinh (k * Lx)
      let r' : ℝ → ℝ := fun x => k * (-(ρa * Real.cosh (k * (Lx - x))) + ρb * Real.cosh (k * x)) / Real.sinh (k * Lx)
      let p : ℝ → ℝ := fun x => (C * r x - D0 * r' x) / jstar
      let p' : ℝ → ℝ := fun x => (C * r' x - D0 * k ^ 2 * r x) / jstar
      let fr : ℝ → ℝ := fun x => jstar / r x
      let gr : ℝ → ℝ := fun x => D0 * r' x / r x
      have hr'_cont : ContinuousOn r' (Set.Icc 0 Lx) := by dsimp [r']; fun_prop
      have hp_cont : ContinuousOn p (Set.Icc 0 Lx) := by dsimp [p, r, r']; fun_prop
      have hp'_cont : ContinuousOn p' (Set.Icc 0 Lx) := by dsimp [p', r, r']; fun_prop
      have hr_adm := smooth_1d_isOpen1DAdmissible (D0 := D0) (jstar := jstar) hLx hr0 hrL hr_pos hr_der hr'_cont
      refine ⟨r, r', hr0, hrL, hr_pos, hr_der, hr'_cont, hr_adm, ?_⟩
      intro u u' hu
      rcases h1d_tools r r' hr_adm with ⟨hfr_L2, hgr_L2, hgr_int, hibp_r⟩
      rcases h1d_tools u u' hu with ⟨hfu_L2, hgu_L2, hgu_int, hibp_u⟩
      set fu : ℝ → ℝ := fun x => jstar / u x
      set gu : ℝ → ℝ := fun x => D0 * u' x / u x
      -- Pointwise quadratic convexity: (fu - fr)^2 + (gu - gr)^2 + 2 p (fu - fr)(gu - gr) ≥ 0 (since |p| < 1!)
      -- Rearranging with gr + p fr = C and fr + p gr = D0 p':
      -- (fu + gu)^2 - (fr + gr)^2 ≥ 2 (1 - p)(fu gu - fr gr) + 2 D0 p' (fu - fr) + 2 C (gu - gr)
      have hInt_diff_u : Integrable (fun x => (fu x + gu x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hfu_L2.add hgu_L2).integrable_sq
      have hInt_diff_r : Integrable (fun x => (fr x + gr x) ^ 2) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hfr_L2.add hgr_L2).integrable_sq
      have h1mp_cont : ContinuousOn (fun x => 1 - p x) (Set.Icc 0 Lx) := continuousOn_const.sub hp_cont
      have hInt_1mp_u : Integrable (fun x => (1 - p x) * (fu x * gu x)) (volume.restrict (Set.Ioc 0 Lx)) := by
        refine (hfu_L2.integrable_mul hgu_L2).bdd_mul (c := 2)
          ((h1mp_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        calc |1 - p x| ≤ |1| + |p x| := abs_sub _ _
          _ ≤ 1 + 1 := by norm_num; linarith [(hp_lt1 x ⟨hx.1.le, hx.2⟩).le]
          _ = 2 := by norm_num
      have hInt_1mp_r : Integrable (fun x => (1 - p x) * (fr x * gr x)) (volume.restrict (Set.Ioc 0 Lx)) := by
        refine (hfr_L2.integrable_mul hgr_L2).bdd_mul (c := 2)
          ((h1mp_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        calc |1 - p x| ≤ |1| + |p x| := abs_sub _ _
          _ ≤ 1 + 1 := by norm_num; linarith [(hp_lt1 x ⟨hx.1.le, hx.2⟩).le]
          _ = 2 := by norm_num
      rcases isCompact_Icc.exists_bound_of_continuousOn hp'_cont with ⟨Mp', hMp'⟩
      have hInt_p'u : Integrable (fun x => p' x * fu x) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hfu_L2.integrable one_le_two).bdd_mul (c := Mp')
          ((hp'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hMp' x ⟨hx.1.le, hx.2⟩)
      have hInt_p'r : Integrable (fun x => p' x * fr x) (volume.restrict (Set.Ioc 0 Lx)) :=
        (hfr_L2.integrable one_le_two).bdd_mul (c := Mp')
          ((hp'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hMp' x ⟨hx.1.le, hx.2⟩)
      have hInt_gu : Integrable gu (volume.restrict (Set.Ioc 0 Lx)) := hgu_L2.integrable one_le_two
      have hInt_gr : Integrable gr (volume.restrict (Set.Ioc 0 Lx)) := hgr_L2.integrable one_le_two
      have hRHS_int : Integrable (fun x =>
          2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x)) +
          2 * D0 * (p' x * fu x) - 2 * D0 * (p' x * fr x) +
          2 * C * gu x - 2 * C * gr x) (volume.restrict (Set.Ioc 0 Lx)) :=
        ((((((hInt_1mp_u.const_mul 2).sub (hInt_1mp_r.const_mul 2)).add
          (hInt_p'u.const_mul (2 * D0))).sub (hInt_p'r.const_mul (2 * D0))).add
          (hInt_gu.const_mul (2 * C))).sub (hInt_gr.const_mul (2 * C)))
      have hmono := integral_mono_ae hRHS_int (hInt_diff_u.sub hInt_diff_r) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        dsimp only [Pi.sub_apply]
        have hp1 := (hp_lt1 x ⟨hx.1.le, hx.2⟩).le
        have h1mp2_nn : 0 ≤ 1 - p x ^ 2 := by
          have : p x ^ 2 ≤ 1 := by rw [← sq_abs (p x)]; nlinarith [abs_nonneg (p x)]
          linarith
        have hquad : 0 ≤ (fu x - fr x) ^ 2 + (gu x - gr x) ^ 2 + 2 * p x * (fu x - fr x) * (gu x - gr x) := by
          have hid : (fu x - fr x) ^ 2 + (gu x - gr x) ^ 2 + 2 * p x * (fu x - fr x) * (gu x - gr x) =
              ((gu x - gr x) + p x * (fu x - fr x)) ^ 2 + (1 - p x ^ 2) * (fu x - fr x) ^ 2 := by ring
          rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg h1mp2_nn (sq_nonneg _))
        have h1 := hgpf x ⟨hx.1.le, hx.2⟩
        have h2 := hfpg x ⟨hx.1.le, hx.2⟩
        change gr x + p x * fr x = C at h1
        change fr x + p x * gr x = D0 * p' x at h2
        have hid2 : ((fu x + gu x) ^ 2 - (fr x + gr x) ^ 2) -
            (2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x)) +
             2 * D0 * (p' x * fu x) - 2 * D0 * (p' x * fr x) +
             2 * C * gu x - 2 * C * gr x) =
            ((fu x - fr x) ^ 2 + (gu x - gr x) ^ 2 + 2 * p x * (fu x - fr x) * (gu x - gr x)) +
            2 * (fr x + p x * gr x - D0 * p' x) * (fu x - fr x) +
            2 * (gr x + p x * fr x - C) * (gu x - gr x) := by ring
        rw [h1, h2, sub_self, sub_self] at hid2
        linarith)
      change (∫ x in Set.Ioc 0 Lx,
          (((((2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x))) +
          2 * D0 * (p' x * fu x)) - 2 * D0 * (p' x * fr x)) +
          2 * C * gu x) - 2 * C * gr x)) ≤
        ∫ x in Set.Ioc 0 Lx, ((fu x + gu x) ^ 2 - (fr x + gr x) ^ 2) at hmono
      rw [integral_sub hInt_diff_u hInt_diff_r] at hmono
      have hLHS_eq : (∫ x in Set.Ioc 0 Lx,
          (((((2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x))) +
          2 * D0 * (p' x * fu x)) - 2 * D0 * (p' x * fr x)) +
          2 * C * gu x) - 2 * C * gr x)) = 0 := by
        have hA : Integrable (fun x => 2 * ((1 - p x) * (fu x * gu x))) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_1mp_u.const_mul 2
        have hB : Integrable (fun x => 2 * ((1 - p x) * (fr x * gr x))) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_1mp_r.const_mul 2
        have hC : Integrable (fun x => 2 * D0 * (p' x * fu x)) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_p'u.const_mul (2 * D0)
        have hD : Integrable (fun x => 2 * D0 * (p' x * fr x)) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_p'r.const_mul (2 * D0)
        have hE : Integrable (fun x => 2 * C * gu x) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_gu.const_mul (2 * C)
        have hF : Integrable (fun x => 2 * C * gr x) (volume.restrict (Set.Ioc 0 Lx)) :=
          hInt_gr.const_mul (2 * C)
        have h1 : Integrable (fun x => 2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x)))
            (volume.restrict (Set.Ioc 0 Lx)) := hA.sub hB
        have h2 : Integrable (fun x => (2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x))) +
            2 * D0 * (p' x * fu x)) (volume.restrict (Set.Ioc 0 Lx)) := h1.add hC
        have h3 : Integrable (fun x => ((2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x))) +
            2 * D0 * (p' x * fu x)) - 2 * D0 * (p' x * fr x)) (volume.restrict (Set.Ioc 0 Lx)) := h2.sub hD
        have h4 : Integrable (fun x => (((2 * ((1 - p x) * (fu x * gu x)) - 2 * ((1 - p x) * (fr x * gr x))) +
            2 * D0 * (p' x * fu x)) - 2 * D0 * (p' x * fr x)) + 2 * C * gu x)
            (volume.restrict (Set.Ioc 0 Lx)) := h3.add hE
        rw [integral_sub h4 hF, integral_add h3 hE, integral_sub h2 hD, integral_add h1 hC,
          integral_sub hA hB,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul,
          hibp_u p p' hp_der hp'_cont, hibp_r p p' hp_der hp'_cont, hgu_int, hgr_int]
        ring
      rw [hLHS_eq] at hmono
      have hcongr_u : (∫ x in Set.Ioc 0 Lx, (fu x + gu x) ^ 2) =
          ∫ x in Set.Ioc 0 Lx, (jstar + D0 * u' x) ^ 2 / u x ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc (fun x _ => by
          dsimp only [fu, gu]; rw [← add_div, div_pow])
      have hcongr_r : (∫ x in Set.Ioc 0 Lx, (fr x + gr x) ^ 2) =
          ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc (fun x _ => by
          dsimp only [fr, gr]; rw [← add_div, div_pow])
      rw [hcongr_u, hcongr_r] at hmono
      dsimp [open1DAction]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## Part 5: Complete Zero-Own-Step Master Theorem 2(4a–4b) -/

/-- **Complete Theorem 2(4a–4b) (Open-Reservoir 3D KMP Restoration of the Additivity Principle).**
Zero assumed own-paper steps: takes ONLY positive parameters `(Lx, D0, cσ, ρa, ρb > 0)`,
measurable finite positive-area cross-section `Ωp`, and the pure cited Brézis Lemma 3.3 /
Lions–Magenes nonlinear chain rule `LionsMagenesChainRuleOT6` (with zero paper-specific slice
functions, flux endpoints, or log identities assumed).

Proves simultaneously:
1. **Part 4(a) (Non-asymptotic `-O(1)` floor, eq. (4.7))**: holds for EVERY `T > 0`, `j_* ∈ ℝ`,
   and EVERY competitor in `IsOpenPeriodicBase` satisfying `LionsMagenesChainRuleOT6` (covering
   both insulating walls and flat torus `𝕋²`).
2. **Part 4(b) (Exact 3D = AP = `A_⊥` · 1D rate equality, `T → ∞` limit, smooth attainment,
   full `H¹(0, L_x)` uniqueness, and general transverse-BC coverage)**:
   - For concrete insulating-wall rates: `openPeriodicRate T = openStaticRate = A_⊥ * open1DRate`
     for every `T > 0`, `j_* ∈ ℝ`, and `Tendsto (openPeriodicRate ·) atTop (𝓝 (A_⊥ * open1DRate))`.
   - Exact attainment of `open1DRate` by an explicit smooth strictly positive 1D optimizer `r_*`
     (exponential / hyperbolic `sinh` / linear / trigonometric `sin` across all 4 regimes).
   - Full `H¹(0, L_x)` uniqueness (NO `C¹` or `essinf > 0` restriction!).
   - General transverse-BC rate equality for ANY `(AdmS, AdmP)` between 1D lifts and
     `IsOpenPeriodicBase + LionsMagenesChainRuleOT6` (covering flat torus `𝕋²` and insulating walls).
3. **Part 4(b) (Two-sided super-threshold bounds & exact asymptotic slopes)**:
   - Explicit piecewise-linear tent upper bound `< D_0 A_⊥ |j_*| / (c_σ ρ_in)` matching the `-O(1)`
     floor for `|j_*| > D_0 |ρ_a - ρ_b| / L_x`;
   - Exact asymptotic slopes `D_0 A_⊥ / (c_σ ρ_a)` (`j_* → +∞`) and `D_0 A_⊥ / (c_σ ρ_b)`
     (`j_* → -∞`) for the concrete `openStaticRate`. -/
theorem theorem2_part4_open_reservoir_complete
    {Ωp : Set E2} {Lx D0 cσ ρa ρb : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hΩp_meas : MeasurableSet Ωp) (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    (hOT6_wall : ∀ T > 0, ∀ jstar : ℝ, ∀ ρ gradρ j,
      IsOpenPeriodicAdmissible Ωp Lx T D0 ρa ρb jstar ρ gradρ j →
      LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j) :
    let Ap : ℝ := volume.real Ωp
    -- (1) Part 4(a): Trajectory-wide -O(1) floor for every T > 0, j_* ∈ ℝ, and every competitor
    -- satisfying IsOpenPeriodicBase + LionsMagenesChainRuleOT6 (insulating walls AND flat torus 𝕋²)
    (∀ T > 0, ∀ jstar : ℝ, ∀ ρ gradρ j,
      IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j →
      LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j →
      let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
      D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤
        openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j) ∧
    -- (2) Part 4(b): Exact 3D = AP = A_⊥ · 1D rate equality, T → ∞ limit, smooth exact attainment,
    -- full H¹(0, L_x) uniqueness, and general transverse-BC rate equality (walls AND flat torus 𝕋²)
    (∀ jstar : ℝ,
      (∀ T > 0,
        openPeriodicRate Ωp Lx T D0 cσ ρa ρb jstar = Ap * open1DRate Lx D0 cσ ρa ρb jstar ∧
        openPeriodicRate Ωp Lx T D0 cσ ρa ρb jstar = openStaticRate Ωp Lx D0 cσ ρa ρb jstar) ∧
      openStaticRate Ωp Lx D0 cσ ρa ρb jstar = Ap * open1DRate Lx D0 cσ ρa ρb jstar ∧
      Tendsto (fun T : ℝ => openPeriodicRate Ωp Lx T D0 cσ ρa ρb jstar) atTop
        (𝓝 (Ap * open1DRate Lx D0 cσ ρa ρb jstar)) ∧
      (∃ r r' : ℝ → ℝ,
        r 0 = ρa ∧ r Lx = ρb ∧
        (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
        (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
        ContinuousOn r' (Set.Icc 0 Lx) ∧
        IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' ∧
        open1DAction Lx D0 cσ jstar r r' = open1DRate Lx D0 cσ ρa ρb jstar) ∧
      (∀ r1 r1' r2 r2' : ℝ → ℝ,
        IsOpen1DAdmissible Lx D0 ρa ρb jstar r1 r1' →
        IsOpen1DAdmissible Lx D0 ρa ρb jstar r2 r2' →
        open1DAction Lx D0 cσ jstar r1 r1' = open1DRate Lx D0 cσ ρa ρb jstar →
        open1DAction Lx D0 cσ jstar r2 r2' = open1DRate Lx D0 cσ ρa ρb jstar →
        ∀ x ∈ Set.Icc 0 Lx, r1 x = r2 x) ∧
      (∀ T > 0,
        ∀ (AdmS : (ℝ × E2 → ℝ) → (ℝ × E2 → Fin 3 → ℝ) → (ℝ × E2 → Fin 3 → ℝ) → Prop)
          (AdmP : (ℝ × ℝ × E2 → ℝ) → (ℝ × ℝ × E2 → Fin 3 → ℝ) → (ℝ × ℝ × E2 → Fin 3 → ℝ) → Prop),
        (∀ r r', IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' →
          AdmS (fun p => r p.1) (fun p i => if i = 0 then r' p.1 else 0)
            (fun _ i => if i = 0 then jstar else 0)) →
        (∀ ρ gradρ j, AdmS ρ gradρ j →
          AdmP (fun p => ρ (p.1, p.2.2)) (fun p => gradρ (p.1, p.2.2)) (fun p => j (p.1, p.2.2))) →
        (∀ ρ gradρ j, AdmP ρ gradρ j →
          IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j ∧
          LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j) →
        sInf {a : ℝ | ∃ ρ gradρ j, AdmP ρ gradρ j ∧ a = openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j} =
          Ap * open1DRate Lx D0 cσ ρa ρb jstar ∧
        sInf {a : ℝ | ∃ ρ gradρ j, AdmS ρ gradρ j ∧ a = openStaticAction Ωp Lx D0 cσ ρ gradρ j} =
          Ap * open1DRate Lx D0 cσ ρa ρb jstar)) ∧
    -- (3) Part 4(b): Two-sided super-threshold bounds (via piecewise-linear tent) and exact
    -- asymptotic slopes for the concrete openStaticRate
    (∀ jstar : ℝ, D0 * |ρa - ρb| / Lx < |jstar| →
      let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
      let ρm : ℝ := (ρa + ρb) / 2 + |jstar| * Lx / (2 * D0)
      D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤
        openStaticRate Ωp Lx D0 cσ ρa ρb jstar ∧
      openStaticRate Ωp Lx D0 cσ ρa ρb jstar ≤
        Ap * ((D0 * |jstar| / cσ) * (ρin⁻¹ - ρm⁻¹)) ∧
      openStaticRate Ωp Lx D0 cσ ρa ρb jstar < D0 * Ap * |jstar| / (cσ * ρin)) ∧
    Tendsto (fun j' : ℝ => openStaticRate Ωp Lx D0 cσ ρa ρb j' / j') atTop
      (𝓝 (D0 * Ap / (cσ * ρa))) ∧
    Tendsto (fun j' : ℝ => openStaticRate Ωp Lx D0 cσ ρa ρb j' / |j'|) atBot
      (𝓝 (D0 * Ap / (cσ * ρb))) := by
  intro Ap
  -- Core 4a floor for any IsOpenPeriodicBase + LionsMagenesChainRuleOT6
  have hPart4a : ∀ T > 0, ∀ jstar : ℝ, ∀ ρ gradρ j,
      IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j →
      LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j →
      let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
      D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤
        openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j := by
    intro T hT jstar ρ gradρ j hBase hOT6 ρin
    rcases openPeriodic_null_slice_bridge (cσ := cσ) hLx hT hD0 hρa hρb hΩp_pos hΩp_fin hBase hOT6 with
      ⟨ρc, gc, jc, h1, h2, h3, h4, hact_eq, hSl⟩
    rw [← hact_eq]
    exact theorem2_part4a_open_reservoir_floor hLx hT hD0 hcσ hρa hρb hΩp_pos hΩp_fin
      ρc gc jc h1 h2 h3 h4 (fun δ hδ => by
        rcases hSl δ hδ with ⟨hLM, _, hIy, hIt, hf2, hf, _, _, hdf⟩
        exact ⟨hLM, fun x hx t ht => ⟨(hIy x hx t ht).1, (hIy x hx t ht).2.1, (hIy x hx t ht).2.2.2.2⟩,
          fun x hx => ⟨(hIt x hx).1, (hIt x hx).2.1, (hIt x hx).2.2.2.2⟩, hf2, hf, hdf⟩)
  -- Core 4b 3D ≥ 1D smooth lower bound for any IsOpenPeriodicBase + LionsMagenesChainRuleOT6
  have hPart4b_low : ∀ T > 0, ∀ jstar : ℝ, ∀ ρ gradρ j,
      IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j →
      LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j →
      ∃ r r' : ℝ → ℝ,
        r 0 = ρa ∧ r Lx = ρb ∧
        (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
        (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
        ContinuousOn r' (Set.Icc 0 Lx) ∧
        IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' ∧
        Ap * open1DAction Lx D0 cσ jstar r r' ≤ openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j := by
    intro T hT jstar ρ gradρ j hBase hOT6
    rcases openPeriodic_null_slice_bridge (cσ := cσ) hLx hT hD0 hρa hρb hΩp_pos hΩp_fin hBase hOT6 with
      ⟨ρc, gc, jc, h1, h2, h3, h4, hact_eq, hSl⟩
    rcases theorem2_part4b_3d_lower_bound_all_regimes hLx hT hD0 hcσ hρa hρb hΩp_pos hΩp_fin
      ρc gc jc h1 h2 h3 h4 hSl with ⟨r, r', hr0, hrL, hr_pos, hr_der, hr'_cont, hle⟩
    rw [hact_eq] at hle
    exact ⟨r, r', hr0, hrL, hr_pos, hr_der, hr'_cont,
      smooth_1d_isOpen1DAdmissible hLx hr0 hrL hr_pos hr_der hr'_cont, hle⟩
  -- For any jstar, the linear profile is always in open1DCostSet (so it is nonempty and bounded below by 0)
  have h1D_ne : ∀ jstar : ℝ, (open1DCostSet Lx D0 cσ ρa ρb jstar).Nonempty := by
    intro jstar
    let rLin : ℝ → ℝ := fun x => ρa + (ρb - ρa) * (x / Lx)
    let rLin' : ℝ → ℝ := fun _ => (ρb - ρa) / Lx
    have hr0 : rLin 0 = ρa := by dsimp [rLin]; simp
    have hrL : rLin Lx = ρb := by dsimp [rLin]; field_simp [hLx.ne']; ring
    have hr_pos : ∀ x ∈ Set.Icc 0 Lx, 0 < rLin x := fun x hx => by
      dsimp [rLin]
      have ht0 : 0 ≤ x / Lx := div_nonneg hx.1 hLx.le
      have ht1 : x / Lx ≤ 1 := (div_le_one hLx).mpr hx.2
      have hconv : ρa + (ρb - ρa) * (x / Lx) = (1 - x / Lx) * ρa + (x / Lx) * ρb := by ring
      rw [hconv]
      by_cases hxt : x / Lx = 0
      · rw [hxt]; linarith
      · have htp : 0 < x / Lx := lt_of_le_of_ne ht0 (Ne.symm hxt)
        nlinarith
    have hr_der : ∀ x ∈ Set.Icc 0 Lx, HasDerivAt rLin (rLin' x) x := fun x _ => by
      have h := (((hasDerivAt_id x).div_const Lx).const_mul (ρb - ρa)).const_add ρa
      rw [one_div, ← div_eq_mul_inv] at h; exact h
    exact ⟨open1DAction Lx D0 cσ jstar rLin rLin', rLin, rLin',
      smooth_1d_isOpen1DAdmissible hLx hr0 hrL hr_pos hr_der continuousOn_const, rfl⟩
  have h1D_bdd : ∀ jstar : ℝ, BddBelow (open1DCostSet Lx D0 cσ ρa ρb jstar) := by
    intro jstar
    refine ⟨0, fun a ha => ?_⟩
    rcases ha with ⟨r, r', _, rfl⟩
    dsimp [open1DAction]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
  -- General sandwiched-class equality (used for BOTH insulating walls and flat torus 𝕋²)
  have hGenBC : ∀ jstar : ℝ, ∀ T > 0,
      ∀ (AdmS : (ℝ × E2 → ℝ) → (ℝ × E2 → Fin 3 → ℝ) → (ℝ × E2 → Fin 3 → ℝ) → Prop)
        (AdmP : (ℝ × ℝ × E2 → ℝ) → (ℝ × ℝ × E2 → Fin 3 → ℝ) → (ℝ × ℝ × E2 → Fin 3 → ℝ) → Prop),
      (∀ r r', IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' →
        AdmS (fun p => r p.1) (fun p i => if i = 0 then r' p.1 else 0)
          (fun _ i => if i = 0 then jstar else 0)) →
      (∀ ρ gradρ j, AdmS ρ gradρ j →
        AdmP (fun p => ρ (p.1, p.2.2)) (fun p => gradρ (p.1, p.2.2)) (fun p => j (p.1, p.2.2))) →
      (∀ ρ gradρ j, AdmP ρ gradρ j →
        IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j ∧
        LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j) →
      sInf {a : ℝ | ∃ ρ gradρ j, AdmP ρ gradρ j ∧ a = openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j} =
        Ap * open1DRate Lx D0 cσ ρa ρb jstar ∧
      sInf {a : ℝ | ∃ ρ gradρ j, AdmS ρ gradρ j ∧ a = openStaticAction Ωp Lx D0 cσ ρ gradρ j} =
        Ap * open1DRate Lx D0 cσ ρa ρb jstar := by
    intro jstar T hT AdmS AdmP hLiftS hEmbedP hBaseP
    set S1D := open1DCostSet Lx D0 cσ ρa ρb jstar
    set SAP := {a : ℝ | ∃ ρ gradρ j, AdmS ρ gradρ j ∧ a = openStaticAction Ωp Lx D0 cσ ρ gradρ j}
    set ST := {a : ℝ | ∃ ρ gradρ j, AdmP ρ gradρ j ∧ a = openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j}
    have hLift : ∀ b ∈ S1D, Ap * b ∈ SAP := by
      intro b hb
      rcases hb with ⟨r, r', hr, rfl⟩
      have hact := (open1D_lift_to_static (cσ := cσ) hLx hΩp_meas hΩp_fin hr).2
      exact ⟨_, _, _, hLiftS r r' hr, hact.symm⟩
    have hSub : SAP ⊆ ST := by
      intro a ha
      rcases ha with ⟨ρ, gradρ, j, hs, rfl⟩
      have hmp := measurePreserving_openSpaceTimeSwap Lx T Ωp hΩp_fin
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Lx)) := ⟨by simp [Real.volume_Ioc]⟩
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
      have : IsFiniteMeasure (volume.restrict Ωp) := ⟨by simp [hΩp_fin.lt_top]⟩
      have : IsFiniteMeasure (openSpaceMeasure Lx Ωp) := by unfold openSpaceMeasure; infer_instance
      have hvolT : volume.real (Set.Ioc (0 : ℝ) T) = T := by
        rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
      have hact_eq : openPeriodicAction Ωp Lx T D0 cσ
          (fun p => ρ (p.1, p.2.2)) (fun p => gradρ (p.1, p.2.2)) (fun p => j (p.1, p.2.2)) =
          openStaticAction Ωp Lx D0 cσ ρ gradρ j := by
        dsimp [openPeriodicAction, openStaticAction]
        have heq := hmp.integral_comp' (g := fun q : ℝ × (ℝ × E2) =>
          vecNormSq (fun i => j q.2 i + D0 * gradρ q.2 i) / (ρ q.2) ^ 2)
        change (∫ p, vecNormSq (fun i => j (p.1, p.2.2) i + D0 * gradρ (p.1, p.2.2) i) /
            (ρ (p.1, p.2.2)) ^ 2 ∂openSpaceTimeMeasure Lx T Ωp) =
          ∫ q, vecNormSq (fun i => j q.2 i + D0 * gradρ q.2 i) / (ρ q.2) ^ 2
            ∂((volume.restrict (Set.Ioc 0 T)).prod (openSpaceMeasure Lx Ωp)) at heq
        rw [heq]
        have hpm := integral_prod_mul (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
          (ν := openSpaceMeasure Lx Ωp) (fun _ : ℝ => (1 : ℝ))
          (fun xy => vecNormSq (fun i => j xy i + D0 * gradρ xy i) / (ρ xy) ^ 2)
        simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, hvolT] at hpm
        rw [hpm]; field_simp [hT.ne']
      exact ⟨_, _, _, hEmbedP ρ gradρ j hs, hact_eq.symm⟩
    have hLow : ∀ a ∈ ST, ∃ b ∈ S1D, Ap * b ≤ a := by
      intro a ha
      rcases ha with ⟨ρ, gradρ, j, hp, rfl⟩
      rcases hBaseP ρ gradρ j hp with ⟨hb, ho⟩
      rcases hPart4b_low T hT jstar ρ gradρ j hb ho with ⟨r, r', _, _, _, _, _, hadm, hle⟩
      exact ⟨open1DAction Lx D0 cσ jstar r r', ⟨r, r', hadm, rfl⟩, hle⟩
    have hinf := theorem2_part4b_exact_3d_eq_1d_infimum_uncond hΩp_pos S1D SAP ST
      (h1D_ne jstar) (h1D_bdd jstar) hLift hSub hLow
    exact ⟨hinf.1, hinf.2.1⟩
  -- Insulating-wall rate equality for all jstar and T > 0
  have hWallEq : ∀ jstar : ℝ, ∀ T > 0,
      openPeriodicRate Ωp Lx T D0 cσ ρa ρb jstar = Ap * open1DRate Lx D0 cσ ρa ρb jstar ∧
      openStaticRate Ωp Lx D0 cσ ρa ρb jstar = Ap * open1DRate Lx D0 cσ ρa ρb jstar := by
    intro jstar T hT
    exact hGenBC jstar T hT
      (IsOpenStaticAdmissible Ωp Lx D0 ρa ρb jstar)
      (IsOpenPeriodicAdmissible Ωp Lx T D0 ρa ρb jstar)
      (fun r r' hr => (open1D_lift_to_static (cσ := cσ) hLx hΩp_meas hΩp_fin hr).1)
      (fun ρ gradρ j hs => (openStatic_to_periodic (cσ := cσ) hLx hT hΩp_meas hΩp_fin hs).1)
      (fun ρ gradρ j hp => ⟨hp.1, hOT6_wall T hT jstar ρ gradρ j hp⟩)
  -- Smooth exact attainment of open1DRate for every jstar via open1D_smooth_minimizer_exists
  have hAttain : ∀ jstar : ℝ,
      ∃ r r' : ℝ → ℝ,
        r 0 = ρa ∧ r Lx = ρb ∧
        (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
        (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧
        ContinuousOn r' (Set.Icc 0 Lx) ∧
        IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' ∧
        open1DAction Lx D0 cσ jstar r r' = open1DRate Lx D0 cσ ρa ρb jstar := by
    intro jstar
    rcases open1D_smooth_minimizer_exists (jstar := jstar) hLx hD0 hcσ hρa hρb with
      ⟨r, r', hr0, hrL, hr_pos, hr_der, hr'_cont, hr_adm, hr_min⟩
    have hEq : open1DAction Lx D0 cσ jstar r r' = open1DRate Lx D0 cσ ρa ρb jstar := by
      refine le_antisymm ?_ (csInf_le (h1D_bdd jstar) ⟨r, r', hr_adm, rfl⟩)
      refine le_csInf (h1D_ne jstar) ?_
      rintro a ⟨u, u', hu, rfl⟩
      exact hr_min u u' hu
    exact ⟨r, r', hr0, hrL, hr_pos, hr_der, hr'_cont, hr_adm, hEq⟩
  -- Full H¹(0, L_x) uniqueness
  have hUniq : ∀ jstar : ℝ, ∀ r1 r1' r2 r2' : ℝ → ℝ,
      IsOpen1DAdmissible Lx D0 ρa ρb jstar r1 r1' →
      IsOpen1DAdmissible Lx D0 ρa ρb jstar r2 r2' →
      open1DAction Lx D0 cσ jstar r1 r1' = open1DRate Lx D0 cσ ρa ρb jstar →
      open1DAction Lx D0 cσ jstar r2 r2' = open1DRate Lx D0 cσ ρa ρb jstar →
      ∀ x ∈ Set.Icc 0 Lx, r1 x = r2 x := by
    intro jstar r1 r1' r2 r2' h1 h2 heq1 heq2
    refine open1D_h1_optimizer_unique hLx hD0 hcσ hρa hρb h1 h2 ?_ (by linarith)
    intro r r' hr
    rw [heq1]
    exact csInf_le (h1D_bdd jstar) ⟨r, r', hr, rfl⟩
  -- Two-sided super-threshold bounds for openStaticRate
  have hSuper : ∀ jstar : ℝ, D0 * |ρa - ρb| / Lx < |jstar| →
      let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
      let ρm : ℝ := (ρa + ρb) / 2 + |jstar| * Lx / (2 * D0)
      D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤
        openStaticRate Ωp Lx D0 cσ ρa ρb jstar ∧
      openStaticRate Ωp Lx D0 cσ ρa ρb jstar ≤
        Ap * ((D0 * |jstar| / cσ) * (ρin⁻¹ - ρm⁻¹)) ∧
      openStaticRate Ωp Lx D0 cσ ρa ρb jstar < D0 * Ap * |jstar| / (cσ * ρin) := by
    intro jstar hj_gt ρin ρm
    have hst_eq := (hWallEq jstar 1 zero_lt_one).2
    have hper_eq := (hWallEq jstar 1 zero_lt_one).1
    -- Lower bound: from hPart4a on every T=1 periodic competitor ⇒ ≤ openPeriodicRate 1 = openStaticRate
    have hlow : D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤
        openStaticRate Ωp Lx D0 cσ ρa ρb jstar := by
      rw [hst_eq, ← hper_eq]
      refine le_csInf ?_ ?_
      · rcases h1D_ne jstar with ⟨b0, r0, r0', hr0, rfl⟩
        have hlift := open1D_lift_to_static (cσ := cσ) hLx hΩp_meas hΩp_fin hr0
        have hper := openStatic_to_periodic (cσ := cσ) hLx zero_lt_one hΩp_meas hΩp_fin hlift.1
        exact ⟨_, _, _, _, hper.1, rfl⟩
      · intro a ha
        rcases ha with ⟨ρ, gradρ, j, hp, rfl⟩
        exact hPart4a 1 zero_lt_one jstar ρ gradρ j hp.1 (hOT6_wall 1 zero_lt_one jstar ρ gradρ j hp)
    -- Upper bound: from open1D_superthreshold_tent_upper!
    rcases open1D_superthreshold_tent_upper hLx hD0 hcσ hρa hρb hj_gt with ⟨rt, rt', hrt, hrt_eq, hrt_lt⟩
    have h1d_le : open1DRate Lx D0 cσ ρa ρb jstar ≤ open1DAction Lx D0 cσ jstar rt rt' :=
      csInf_le (h1D_bdd jstar) ⟨rt, rt', hrt, rfl⟩
    have hup1 : openStaticRate Ωp Lx D0 cσ ρa ρb jstar ≤ Ap * ((D0 * |jstar| / cσ) * (ρin⁻¹ - ρm⁻¹)) := by
      rw [hst_eq, ← hrt_eq]
      exact mul_le_mul_of_nonneg_left h1d_le hΩp_pos.le
    have hup2 : openStaticRate Ωp Lx D0 cσ ρa ρb jstar < D0 * Ap * |jstar| / (cσ * ρin) := by
      have h1 : openStaticRate Ωp Lx D0 cσ ρa ρb jstar < Ap * (D0 * |jstar| / (cσ * ρin)) := by
        rw [hst_eq]
        exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h1d_le hrt_lt) hΩp_pos
      have h2 : Ap * (D0 * |jstar| / (cσ * ρin)) = D0 * Ap * |jstar| / (cσ * ρin) := by ring
      linarith
    exact ⟨hlow, hup1, hup2⟩
  -- Asymptotic slopes for concrete openStaticRate
  have hSlopes := theorem2_part4b_asymptotic_slopes hLx hΩp_pos hD0 hcσ hρa hρb
    (fun j' => openStaticRate Ωp Lx D0 cσ ρa ρb j')
    (fun j' hj' => ⟨(hSuper j' hj').1, (hSuper j' hj').2.2.le⟩)
  refine ⟨hPart4a, fun jstar => ?_, hSuper, hSlopes.1, hSlopes.2⟩
  have hst := (hWallEq jstar 1 zero_lt_one).2
  refine ⟨fun T hT => ⟨(hWallEq jstar T hT).1, by rw [(hWallEq jstar T hT).1, hst]⟩,
    hst, ?_, hAttain jstar, hUniq jstar, hGenBC jstar⟩
  -- Tendsto (fun T => openPeriodicRate T) atTop (𝓝 (Ap * open1DRate))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact ((hWallEq jstar T hT).1).symm

end MFT3DLaws

end