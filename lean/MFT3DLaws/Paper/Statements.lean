-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MFT3DLaws.LinearAlgebra
import MFT3DLaws.Theorem1
import MFT3DLaws.Theorem2Static
import MFT3DLaws.Theorem2Dynamic
import MFT3DLaws.Theorem3
import MFT3DLaws.Theorem4
import MFT3DLaws.Theorem5

/-!
# Headline Paper Statements for Three-Dimensional Macroscopic Fluctuation Theory

These 17 statements cover parts of Theorems 1–5 of
*Bodineau and Derrida's (2004) Additivity Principle Holds for 3D KMP Heat Flow Between
Reservoirs but Fails in Periodic Tubes* (version 1).

The reduced family in Theorem 2(4c) uses only positive parameters. Of the sixteen conditional
statements, fifteen assume steps from the paper. See the README for these hypotheses and the
cited inputs in OT-1 through OT-6. No custom axioms are added.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff

/-! ## Theorem 1: Multi-Terminal 3D Nonlinear MFT Enclosures and Foliation Breakdown -/

/-- **Theorem 1(1).** Zero-sum conservation of `qBulkTraj` (`T > 0`),
conductance symmetry/PSD/kernel/range, and stationary Kirchhoff-field
bounds (given ordered `kBar` bounds) and flux `Qbar = -C_A kBar`
(does not prove stationary-density uniqueness or weak-flux
agreement). Inputs include OT-1 (`MultiTerminalEllipticOT1` on
measurable positive finite-volume `Ω` with uniformly elliptic
measurable `A`, including basis partition, gradient-sum, and
representation identities), spatial `L²` current at every real time,
time-integrable harmonic projections, ordered `kBar` bounds. -/
theorem s107_thm1_part1_conservation_and_stationary {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax T : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax) (hT : 0 < T) (j : ℝ → E3 → Fin 3 → ℝ)
    (hj_space : ∀ t : ℝ, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hj_time : ∀ a : Fin M,
      Integrable (fun t : ℝ => ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x))
        (volume.restrict (Set.Ioc 0 T)))
    (kBar : Fin M → ℝ) (kMin kMax : ℝ) (hk_bounds : ∀ a : Fin M, kMin ≤ kBar a ∧ kBar a ≤ kMax) :
    let CA := conductanceMatrix Ω A E.hBasis
    let KbarVal : E3 → ℝ := fun x => ∑ a : Fin M, kBar a * (E.hBasis a).val x
    let KbarGrad : E3 → Fin 3 → ℝ := fun x i => ∑ a : Fin M, kBar a * (E.hBasis a).grad x i
    let Jbar : E3 → Fin 3 → ℝ := fun x i => -(matMulVec (A x) (KbarGrad x) i)
    let Qbar : Fin M → ℝ := qBulkStatic Ω E.hBasis Jbar
    IsZeroSum (qBulkTraj T Ω E.hBasis j) ∧
    (∀ a b : Fin M, CA a b = CA b a) ∧ (∀ α : Fin M → ℝ, 0 ≤ matNormSq CA α) ∧
    (∀ α : Fin M → ℝ, CA.mulVec α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c) ∧
    (∀ q : Fin M → ℝ, (∃ α : Fin M → ℝ, CA.mulVec α = q) ↔ IsZeroSum q) ∧
    (∀ᵐ x ∂volume.restrict Ω, kMin ≤ KbarVal x ∧ KbarVal x ≤ kMax) ∧
    (∀ a : Fin M, Qbar a = -(CA.mulVec kBar a)) ∧ IsZeroSum Qbar := by
  intro CA KbarVal KbarGrad Jbar Qbar
  have hC := theorem1_conductance_properties E
  have h1 := theorem1_part1_conservation_and_stationary E j hj_space hj_time kBar kMin kMax hk_bounds
  exact ⟨h1.1, hC.1, hC.2.1, hC.2.2.2.1, hC.2.2.2.2, h1.2.1, h1.2.2.1, h1.2.2.2⟩

/-- **Theorem 1(2).** Trajectory-wide Kirchhoff–Maxwell lower
bound for bounded positive mobility `0 < σ(ρ) ≤ σmax` on `(0, T]`
(`T > 0`). Inputs include OT-1 (`MultiTerminalEllipticOT1` on
measurable positive finite-volume `Ω` with uniformly elliptic
measurable `A`), port traces, slicewise `L²` current, time-integrable
harmonic projections, and finite integrable action. -/
theorem s107_thm1_part2_maxwell_lower_bound {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax T σmax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax) (hT : 0 < T) (hσmax : 0 < σmax)
    (σ : ℝ → ℝ) (kBar : Fin M → ℝ) (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ)
    (hσ_bnd : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x) ∧ σ (ρ t x) ≤ σmax)
    (hj_space : ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hj_time : ∀ a : Fin M,
      Integrable (fun t : ℝ => ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x))
        (volume.restrict (Set.Ioc 0 T)))
    (hK_bc : ∀ t ∈ Set.Ioc 0 T, E.HasPortTrace (Kρ t) kBar)
    (hAct_space : ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun x : E3 =>
        (σ (ρ t x))⁻¹ * matNormSq (A x)⁻¹ (fun i => j t x i + matMulVec (A x) ((Kρ t).grad x) i))
        (volume.restrict Ω))
    (hAct_time :
      Integrable (fun t : ℝ => ∫ x in Ω,
        (σ (ρ t x))⁻¹ * matNormSq (A x)⁻¹ (fun i => j t x i + matMulVec (A x) ((Kρ t).grad x) i))
        (volume.restrict (Set.Ioc 0 T))) :
    let CA := conductanceMatrix Ω A E.hBasis
    let Qbar : Fin M → ℝ := fun a => -(CA.mulVec kBar a)
    let Qbulk : Fin M → ℝ := qBulkTraj T Ω E.hBasis j
    (1 / (4 * σmax)) * matNormSq (symmPinv CA) (fun a => Qbulk a - Qbar a) ≤
      mftActionRate T Ω σ A ρ Kρ j := by
  have hKbar_tr : E.HasPortTrace (weakH1LinearComb E.hBasis kBar) kBar := by
    have htr := E.HasPortTrace_linearComb E.hBasis (fun a => stdBasis a) kBar
      (weakH1LinearComb E.hBasis kBar) E.hBasis_trace
      (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun _ _ => rfl))
    have hEq : (fun b : Fin M => ∑ a : Fin M, kBar a * stdBasis a b) = kBar := by
      funext b; simp [stdBasis]
    rwa [hEq] at htr
  have hK_zero : ∀ t ∈ Set.Ioc 0 T, E.H1Zero (weakH1Sub (Kρ t) (weakH1LinearComb E.hBasis kBar)) :=
    fun t ht => E.HasPortTrace_diff_zero (Kρ t) (weakH1LinearComb E.hBasis kBar)
      (weakH1Sub (Kρ t) (weakH1LinearComb E.hBasis kBar)) kBar (hK_bc t ht) hKbar_tr
      (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun _ _ => rfl))
  exact theorem1_part2_maxwell_lower_bound E hT hσmax σ kBar ρ Kρ j hσ_bnd hj_space hj_time
    hK_zero hAct_space hAct_time

/-- **Theorem 1(3).** Stationary-mobility trial action,
conditional `EReal` SCGF lower bound, conditional symmetric-Hessian
covariance floor/enclosure (for `μ` agreeing locally with
`scgfV0`), and transverse positivity for nonzero `v ∈ V_0 ∩ Qbar^⊥`
(`M ≥ 3`). The rank-1 TUR interpretation requires `Qbar ≠ 0`.
The affinity null direction and physical rate-envelope
definition are omitted. Inputs include OT-1 (`MultiTerminalEllipticOT1`
on measurable positive finite-volume `Ω` with uniformly
elliptic measurable `A` and `WeightedHarmonicBasisOT1`
with uniformly elliptic measurable `B`), `B = σ(ρbar) A`
a.e., assumed rate upper/lower bounds on arbitrary `Φ`,
and centered directional expansion `HasHessianAtZero`. -/
theorem s107_thm1_part3_upper_and_cov_floor {M : ℕ} {Ω : Set E3}
    {A B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax bMin bMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (WB : WeightedHarmonicBasisOT1 E B bMin bMax)
    (σ : ℝ → ℝ) (ρbar : E3 → ℝ) (kBar : Fin M → ℝ)
    (hB_def : ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρbar x) ∧ B x = σ (ρbar x) • A x) :
    let CA := conductanceMatrix Ω A E.hBasis
    let CB := conductanceMatrix Ω B WB.ψBasis
    let KbarGrad : E3 → Fin 3 → ℝ := fun x i => ∑ a : Fin M, kBar a * (E.hBasis a).grad x i
    let Jbar : E3 → Fin 3 → ℝ := fun x i => -(matMulVec (A x) (KbarGrad x) i)
    let Qbar : Fin M → ℝ := fun a => -(CA.mulVec kBar a)
    let epSS : ℝ := ∫ x in Ω, matNormSq (B x)⁻¹ (Jbar x)
    (∀ Q : Fin M → ℝ, IsZeroSum Q →
      let β : Fin M → ℝ := (symmPinv CB).mulVec (fun a => Q a - Qbar a)
      let jTrial : E3 → Fin 3 → ℝ := fun x i =>
        Jbar x i + matMulVec (B x) (fun l => ∑ a : Fin M, β a * (WB.ψBasis a).grad x l) i
      IsWeakDivFreeNoFlux Ω E.H1Zero jTrial ∧
      (∀ a : Fin M, qBulkStatic Ω E.hBasis jTrial a = Q a) ∧
      (1 / 4) * (∫ x in Ω, (σ (ρbar x))⁻¹ *
        matNormSq (A x)⁻¹ (fun i => jTrial x i + matMulVec (A x) (KbarGrad x) i)) =
        (1 / 4) * matNormSq (symmPinv CB) (fun a => Q a - Qbar a)) ∧
    (∀ (Φ : (Fin M → ℝ) → ℝ),
      (∀ Q : Fin M → ℝ, IsZeroSum Q → Φ Q ≤ (1 / 4) * matNormSq (symmPinv CB) (fun a => Q a - Qbar a)) →
      (∀ lam : Fin M → ℝ, ((vecDot lam Qbar + matNormSq CB lam : ℝ) : EReal) ≤ scgfV0 Φ lam) ∧
      (∀ (μ : (Fin M → ℝ) → ℝ) (CovQ : Matrix (Fin M) (Fin M) ℝ),
        HasHessianAtZero μ Qbar CovQ →
        (∀ᶠ lam in 𝓝 (0 : Fin M → ℝ), scgfV0 Φ lam = (μ lam : EReal)) →
        LoewnerLe ((2 : ℝ) • CB) CovQ ∧
        (∀ σmax : ℝ, 0 < σmax →
          (∀ Q : Fin M → ℝ, IsZeroSum Q →
            (1 / (4 * σmax)) * matNormSq (symmPinv CA) (fun a => Q a - Qbar a) ≤ Φ Q) →
          LoewnerLe CovQ ((2 * σmax) • CA)))) ∧
    (0 ≤ epSS) ∧
    (∀ β : Fin M → ℝ, (vecDot β Qbar) ^ 2 ≤ matNormSq CB β * epSS) ∧
    (∀ v : Fin M → ℝ, IsZeroSum v → v ≠ 0 → vecDot v Qbar = 0 → 0 < matNormSq ((2 : ℝ) • CB) v) ∧
    (3 ≤ M → ∃ v : Fin M → ℝ, IsZeroSum v ∧ v ≠ 0 ∧ vecDot v Qbar = 0) := by
  intro CA CB KbarGrad Jbar Qbar epSS
  have hCA := theorem1_conductance_properties E
  have hCB := theorem1_weighted_conductance_properties E WB
  have hQbar_zs : IsZeroSum Qbar := by
    have h1 := (hCA.2.2.2.2 (CA.mulVec kBar)).mp ⟨kBar, rfl⟩
    unfold IsZeroSum at h1 ⊢
    simp [Qbar, Finset.sum_neg_distrib, h1]
  have htur := theorem1_part3_tur_domination E WB kBar
  refine ⟨fun Q hQ => theorem1_part3_stationary_trial E WB σ ρbar kBar hB_def Q hQ, ?_,
    htur.1, htur.2.1, htur.2.2.1, htur.2.2.2⟩
  intro Φ hΦ_up
  have hscgf_low : ∀ lam : Fin M → ℝ,
      ((vecDot lam Qbar + matNormSq CB lam : ℝ) : EReal) ≤ scgfV0 Φ lam :=
    scgfV0_ge_quadratic hCB.1 hCB.2.1 hCB.2.2.1 hQbar_zs hΦ_up
  refine ⟨hscgf_low, fun μ CovQ hHess hμ_eq => ?_⟩
  have hlow_ev : ∀ᶠ lam : Fin M → ℝ in 𝓝 (0 : Fin M → ℝ),
      vecDot lam Qbar + matNormSq CB lam ≤ μ lam := by
    filter_upwards [hμ_eq] with lam hlam
    have h1 := hscgf_low lam
    rw [hlam] at h1
    exact EReal.coe_le_coe_iff.mp h1
  refine ⟨hessian_ge_two_mul_of_scgf_lower hHess hlow_ev, fun σmax hσmax hΦ_low => ?_⟩
  have hscgf_up : ∀ lam : Fin M → ℝ,
      scgfV0 Φ lam ≤ ((vecDot lam Qbar + σmax * matNormSq CA lam : ℝ) : EReal) :=
    scgfV0_le_quadratic hσmax hCA.1 hCA.2.1 hCA.2.2.1 hQbar_zs hΦ_low
  have hup_ev : ∀ᶠ lam : Fin M → ℝ in 𝓝 (0 : Fin M → ℝ),
      μ lam ≤ vecDot lam Qbar + σmax * matNormSq CA lam := by
    filter_upwards [hμ_eq] with lam hlam
    have h1 := hscgf_up lam
    rw [hlam] at h1
    exact EReal.coe_le_coe_iff.mp h1
  exact hessian_le_two_mul_of_scgf_upper hHess hup_ev

/-- **Theorem 1(4).** Stationary-foliation flux identity, conditional
`A`-harmonic foliation obstruction (`c ≠ 0`, matching port traces,
values in `I_ρ`, global monotonicity/antitonicity needed for
the ordered-triple clause), and one explicit `M ≥ 3` witness
(omits open-dense assertion). Inputs include OT-1
(`MultiTerminalEllipticOT1` on measurable positive finite-volume `Ω`
with uniformly elliptic measurable `A`, including trace-composition
identity), Kirchhoff injectivity and composition continuity. -/
theorem s107_thm1_part4_foliation_breakdown {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax) :
    let CA := conductanceMatrix Ω A E.hBasis
    (∀ (kBar : Fin M → ℝ) (c : ℝ) (a : Fin M),
      let KbarGrad : E3 → Fin 3 → ℝ := fun x i => ∑ b : Fin M, kBar b * (E.hBasis b).grad x i
      qBulkStatic Ω E.hBasis (fun x i => c * matMulVec (A x) (KbarGrad x) i) a =
        (-c) * (-(CA.mulVec kBar a))) ∧
    (∀ (c : ℝ) (_ : c ≠ 0) (φ KFφ : WeakH1 Ω) (Iρ : Set ℝ) (K F : ℝ → ℝ) (α ρbar Q : Fin M → ℝ),
      Set.InjOn K Iρ → (∀ a : Fin M, ρbar a ∈ Iρ) → (∀ a : Fin M, F (α a) ∈ Iρ) →
      IsWeakAHarmonic Ω E.H1Zero A φ → E.HasPortTrace φ α →
      E.HasPortTrace KFφ (fun a => K (ρbar a)) →
      (∀ᵐ x ∂volume.restrict Ω, KFφ.val x = K (F (φ.val x))) →
      (∀ a : Fin M, ContinuousAt (fun s => K (F s)) (α a)) →
      (∀ a : Fin M, qBulkStatic Ω E.hBasis (fun x i => c * matMulVec (A x) (φ.grad x) i) a = Q a) →
      let αQ : Fin M → ℝ := (symmPinv CA).mulVec Q
      (∀ a : Fin M, F (α a) = ρbar a) ∧
      (∃ cbar : ℝ, ∀ a : Fin M, α a = cbar + c⁻¹ * αQ a) ∧
      (∀ a b : Fin M, αQ a = αQ b → ρbar a = ρbar b) ∧
      ((Monotone F ∨ Antitone F) → ∀ a b d : Fin M, ρbar a < ρbar b → ρbar b < ρbar d →
        min (αQ a) (αQ d) < αQ b ∧ αQ b < max (αQ a) (αQ d))) ∧
    (∀ hM : 3 ≤ M, ∃ Q : Fin M → ℝ, IsZeroSum Q ∧
      (symmPinv CA).mulVec Q ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM⟩ <
        min ((symmPinv CA).mulVec Q ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM⟩)
          ((symmPinv CA).mulVec Q ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM⟩)) :=
  ⟨fun kBar c a => theorem1_part4a_stationary_foliation E kBar c a,
   fun _ hc φ KFφ Iρ K F α ρbar Q hK hρ hF hφ hφt hKFt hKFv hKFc hfl =>
     theorem1_part4b_general_foliation_obstruction E hc φ KFφ Iρ K F α ρbar Q hK hρ hF hφ hφt hKFt hKFv hKFc hfl,
   fun hM => theorem1_part4b_witness hM E⟩

/-! ## Theorem 2: Transverse Filamentation, Onofri–Cianchi Law, UV Droplets, and Open-Reservoir Restoration -/

/-- **Theorem 2(1).** Abstract orthogonal-projection minimization of the
prescribed quadratic form `secVar`, and stability inequalities for the
prescribed mode formula `hessianModeEig` for `D_0, σ_0, λ_2, L_x > 0`.
Concave/linear `σ''_0 ≤ 0` requires `λ ≥ 0, k² + λ > 0`. Convex `σ''_0 > 0`
gives the transverse threshold and positivity on admissible modes
`(λ = 0 ∧ k ≠ 0) ∨ λ ≥ λ_2` for current magnitude strictly below `j_c^{3D}` when
`σ_0 σ''_0 ≤ 2 (σ'_0)²`, and on discrete longitudinal/transverse modes
`(λ = 0 ∧ n ≠ 0) ∨ λ ≥ λ_2` below `min(j_c^{3D}, j_long)` in the longitudinal
regime `2 (σ'_0)² < σ_0 σ''_0`. The derivation from the MFT action Hessian is
omitted. Inputs include measurable `Ω`, abstract projector and subspace hypotheses
(including `∫ q · ∇η = 0`, which the reduced minimization leaves unused). -/
theorem s107_thm2_part1_filamentation_dichotomy
    {D0 σ0 dσ ddσ lam2 Lx : ℝ} (hD0 : 0 < D0) (hσ0 : 0 < σ0) (hlam2 : 0 < lam2) (hLx : 0 < Lx) :
    (∀ {Ω : Set E3} (_ : MeasurableSet Ω) (jstar : ℝ) (η : WeakH1 Ω)
      (P : (E3 → Fin 3 → ℝ) → (E3 → Fin 3 → ℝ)) (Hdiv0 : (E3 → Fin 3 → ℝ) → Prop),
      (∀ u, (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) → Hdiv0 (P u)) →
      (∀ u q, (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) → Hdiv0 q →
        (∫ x in Ω, vecDot (q x) (fun i => u x i - P u x i)) = 0) →
      (∀ q, Hdiv0 q → ∀ i : Fin 3, MemLp (fun x => q x i) 2 (volume.restrict Ω)) →
      (∀ q1 q2, Hdiv0 q1 → Hdiv0 q2 → Hdiv0 (fun x i => q1 x i - q2 x i)) →
      (∀ (c : ℝ) q, Hdiv0 q → Hdiv0 (fun x i => c * q x i)) →
      (∀ q, Hdiv0 q → (∫ x in Ω, vecDot (q x) (η.grad x)) = 0) →
      let u : E3 → Fin 3 → ℝ := fun x i => η.val x * stdBasis (0 : Fin 3) i
      let α : ℝ := jstar * (dσ / σ0)
      let qStar : E3 → Fin 3 → ℝ := fun x i => α * P u x i
      let secVar : (E3 → Fin 3 → ℝ) → ℝ := fun q =>
        (4 * σ0)⁻¹ * ∫ x in Ω, (D0 ^ 2 * vecNormSq (η.grad x) +
          vecNormSq (fun i => q x i - α * u x i) - jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)
      let projSecVar : ℝ :=
        (4 * σ0)⁻¹ * ∫ x in Ω, (D0 ^ 2 * vecNormSq (η.grad x) +
          jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * vecNormSq (fun i => u x i - P u x i) -
          jstar ^ 2 * ddσ / (2 * σ0) * (η.val x) ^ 2)
      Hdiv0 qStar ∧ secVar qStar = projSecVar ∧ ∀ q, Hdiv0 q → projSecVar ≤ secVar q) ∧
    ((∀ k : ℝ, k ≠ 0 → ∀ jstar : ℝ, 0 < hessianModeEig D0 σ0 dσ ddσ k 0 jstar) ↔
      σ0 * ddσ ≤ 2 * dσ ^ 2) ∧
    (∀ cσ α ρ0 : ℝ, 0 < cσ → 0 < α → 0 < ρ0 →
      (cσ * ρ0 ^ α) * (cσ * α * (α - 1) * ρ0 ^ (α - 2)) - 2 * (cσ * α * ρ0 ^ (α - 1)) ^ 2 < 0) ∧
    (∀ cσ β ρ0 : ℝ, 0 < cσ →
      (cσ * Real.exp (β * ρ0)) * (cσ * β ^ 2 * Real.exp (β * ρ0)) -
        2 * (cσ * β * Real.exp (β * ρ0)) ^ 2 ≤ 0) ∧
    (ddσ ≤ 0 → ∀ k lam jstar : ℝ, 0 ≤ lam → 0 < k ^ 2 + lam →
      0 < hessianModeEig D0 σ0 dσ ddσ k lam jstar) ∧
    (0 < ddσ →
      (∀ jstar : ℝ, hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar = 0 ↔ |jstar| = jc3D D0 σ0 ddσ lam2) ∧
      (∀ jstar : ℝ, 0 < hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar ↔ |jstar| < jc3D D0 σ0 ddσ lam2) ∧
      (∀ k lam jstar : ℝ, lam2 ≤ lam →
        hessianModeEig D0 σ0 dσ ddσ 0 lam2 jstar ≤ hessianModeEig D0 σ0 dσ ddσ k lam jstar) ∧
      (σ0 * ddσ ≤ 2 * dσ ^ 2 →
        ∀ (k lam jstar : ℝ), (lam = 0 ∧ k ≠ 0 ∨ lam2 ≤ lam) → |jstar| < jc3D D0 σ0 ddσ lam2 →
          0 < hessianModeEig D0 σ0 dσ ddσ k lam jstar) ∧
      (2 * dσ ^ 2 < σ0 * ddσ →
        let jLong : ℝ := D0 * (2 * Real.pi / Lx) * Real.sqrt (2 * σ0 ^ 2 / (σ0 * ddσ - 2 * dσ ^ 2))
        ∀ (n : ℤ) (lam jstar : ℝ), (lam = 0 ∧ n ≠ 0 ∨ lam2 ≤ lam) →
          |jstar| < min (jc3D D0 σ0 ddσ lam2) jLong →
          0 < hessianModeEig D0 σ0 dσ ddσ (2 * Real.pi * (n : ℝ) / Lx) lam jstar)) ∧
    (∀ cσ α ρ0 : ℝ, 0 < cσ → 1 < α → 0 < ρ0 →
      jc3D D0 (cσ * ρ0 ^ α) (cσ * α * (α - 1) * ρ0 ^ (α - 2)) lam2 =
        D0 * ρ0 * Real.sqrt (2 * lam2 / (α * (α - 1))) ∧
      jc3D D0 (cσ * ρ0 ^ (2 : ℝ)) (cσ * 2 * (2 - 1) * ρ0 ^ ((2 : ℝ) - 2)) lam2 =
        D0 * ρ0 * Real.sqrt lam2) := by
  have hd := theorem2_part1_dichotomy (dσ := dσ) (ddσ := ddσ) hD0 hσ0 hlam2 hLx
  exact ⟨fun {Ω} _ jstar η P Hdiv0 h1 h2 h3 h4 h5 h6 =>
      theorem2_part1_helmholtz_leray_min hσ0 η P Hdiv0 h1 h2 h3 h4 h5 h6,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2,
    fun cσ α ρ0 hcσ hα hρ0 => theorem2_part1_powerlaw_kmp_jc3D hD0 hcσ hα hρ0 hlam2⟩

/-- **Theorem 2(2).** Conditional strict positivity floor (eq. (4.4),
p. 10), conditional `+O(1)` logarithmic lower bound (eq. (4.5), p.
10) for `j_* ≠ 0`, and radial bubble profile integrals for
`S ≥ 2, K ≥ 0, R, γ > 0` (physical upper bound on `Φ` is absent). Inputs
include positive `L_x, A_⊥, D_0, c_σ, ρ_0, θ_min` and `hShift` (a
separate shifted slice Moser–Trudinger–Onofri estimate with normalized
positive slice means, `X_δ ≥ 1`, `G_δ ≥ 0`, integrable means, logarithms,
and reduced cost, and reduced action bound for every `δ > 0`). -/
theorem s107_thm2_part2_onofri_log_law
    {Lx Ap D0 cσ ρ0 θmin COnofri jstar Φ : ℝ}
    (hLx : 0 < Lx) (hAp : 0 < Ap) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρ0 : 0 < ρ0) (hθ : 0 < θmin)
    (hShift : ∀ δ : ℝ, 0 < δ → ∃ (mδ Gδ Xδ : ℝ → ℝ),
      Integrable mδ (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => Real.log (mδ x)) (volume.restrict (Set.Ioc 0 Lx)) ∧
      Integrable (fun x => D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x))
        (volume.restrict (Set.Ioc 0 Lx)) ∧
      (∀ x ∈ Set.Ioc 0 Lx, 0 < mδ x ∧ 1 ≤ Xδ x ∧ 0 ≤ Gδ x ∧
        2 * θmin * (Real.log (Xδ x) - COnofri) ≤ Gδ x) ∧
      (∫ x in Set.Ioc 0 Lx, mδ x) = Lx * (ρ0 + δ) ∧
      (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx,
        (D0 ^ 2 * Gδ x + Ap * jstar ^ 2 / (mδ x ^ 2 * Xδ x))) ≤ Φ) :
    (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) ≤ Φ ∧
    (jstar ≠ 0 →
      0 < (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) ∧
      (θmin * Lx * D0 ^ 2 / cσ) * Real.log |jstar| +
        (θmin * Lx * D0 ^ 2 / (2 * cσ)) *
          (Real.log (Ap / (2 * θmin * D0 ^ 2 * ρ0 ^ 2)) + 1 - COnofri) ≤ Φ) ∧
    (∀ S K R γ : ℝ, 2 ≤ S → 0 ≤ K → 0 < R → 0 < γ →
      let u' : ℝ → ℝ := fun t => if t ≤ S / 2 then 2 - 2 / (1 + t) else 2 + 2 / (1 + S - t)
      (∫ t in (0 : ℝ)..S, (1 + min t (S - t))⁻¹ ^ 2) = 2 * (1 - (1 + S / 2)⁻¹) ∧
      1 ≤ 2 * (1 - (1 + S / 2)⁻¹) ∧ 2 * (1 - (1 + S / 2)⁻¹) ≤ 2 ∧
      (∫ t in (0 : ℝ)..S, (u' t) ^ 2) = 4 * S + 8 * (1 - (1 + S / 2)⁻¹) ∧
      4 * S + 8 * (1 - (1 + S / 2)⁻¹) ≤ 4 * S + 8 ∧
      (∫ t in (0 : ℝ)..S, K * R ^ γ * Real.exp (-(γ * t)) * (u' t) ^ 2) ≤ 16 * K * R ^ γ / γ) := by
  have hpos := theorem2_part2_onofri_strict_positivity hLx hAp hD0 hcσ hρ0 hθ
    (fun δ hδ => by
      rcases hShift δ hδ with ⟨mδ, Gδ, Xδ, h1, _, h3, h4, h5, h6⟩
      exact ⟨mδ, Gδ, Xδ, h1, h3, h4, h5, h6⟩)
  refine ⟨hpos.1, fun hj => ⟨hpos.2 hj, theorem2_part2_onofri_log_lower_bound hLx hAp hD0 hcσ hρ0 hθ hj
    (fun δ hδ => by
      rcases hShift δ hδ with ⟨mδ, Gδ, Xδ, h1, h2, h3, h4, h5, h6⟩
      exact ⟨mδ, Gδ, Xδ, h1, h2, h3, fun x hx => ⟨(h4 x hx).1, (h4 x hx).2.1, (h4 x hx).2.2.2⟩, h5, h6⟩)⟩,
    fun S K R γ hS hK hR hγ => by
      have hb := theorem2_part2_radial_bubble_integrals hS hK hR hγ
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2⟩⟩

/-- **Theorem 2(3a).** Conditional `sInf S = 0` (whose proof uses a separately proved
rescaled droplet decay estimate `O(ℓ^{2β - 3}) → 0`), separate non-attainment (`> 0`)
for finite-integrable trajectories with `j_* ≠ 0`, and conditional separation
`sInf S < Φap` for `j_* ≠ 0` (does not construct moving 3D droplets in the tube PDE
or link `S` to the trajectory class). Inputs include nonnegative `S`, positive `k, ℓ_0`,
zero membership at `j_* = 0`, `hDroplet` (assumed competitor in `S` costing at most
the rescaled droplet integral on small winding radii). For non-attainment, measurable
positive-volume `Ω`, positive mobility `σ(ρ) > 0` a.e. on every slice, zero
integrated axial gradient, and flux/integrability hypotheses. For strict separation,
`j_* ≠ 0`, positive `A_⊥, θ_min`, and separate assumed static floor on `Φap`. -/
theorem s107_thm2_part3_uv_droplet_collapse
    {V Lx D0 cσ ρ0 α k T ℓ0 jstar : ℝ}
    (hV : 0 < V) (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρ0 : 0 < ρ0)
    (hα : 3 / 2 < α) (hk : 0 < k) (hT : 0 < T) (hℓ0 : 0 < ℓ0)
    (S : Set ℝ) (hS_nn : ∀ a ∈ S, 0 ≤ a) (hZero : jstar = 0 → (0 : ℝ) ∈ S)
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
    sInf S = 0 ∧
    (jstar ≠ 0 → ∀ (Ω : Set E3) (_ : MeasurableSet Ω) (_ : 0 < volume.real Ω)
      (σ : ℝ → ℝ) (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ),
      (∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x)) →
      (∀ t ∈ Set.Ioc 0 T, Integrable (fun x => j t x 0) (volume.restrict Ω)) →
      Integrable (fun t => ∫ x in Ω, j t x 0) (volume.restrict (Set.Ioc 0 T)) →
      (∀ t ∈ Set.Ioc 0 T, (∫ x in Ω, (Kρ t).grad x 0) = 0) →
      ((1 / T) * (∫ t in Set.Ioc 0 T, ∫ x in Ω, j t x 0) = volume.real Ω * jstar) →
      (∀ t ∈ Set.Ioc 0 T, Integrable (fun x => (σ (ρ t x))⁻¹ *
        vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict Ω)) →
      Integrable (fun t => ∫ x in Ω, (σ (ρ t x))⁻¹ *
        vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict (Set.Ioc 0 T)) →
      0 < (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
        ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) ∧
    (jstar ≠ 0 → ∀ (Ap θmin COnofri Φap : ℝ), 0 < Ap → 0 < θmin →
      (Lx / (8 * cσ)) * min (2 * θmin * D0 ^ 2)
        (Ap * jstar ^ 2 / (4 * ρ0 ^ 2 * Real.exp (COnofri + 1))) ≤ Φap →
      sInf S < Φap) := by
  have h0 : sInf S = 0 := theorem2_part3_fixed_period_infimum_zero hV hLx hD0 hcσ hρ0 hα hk hT hℓ0 S hS_nn hZero hDroplet
  exact ⟨h0,
    fun hj Ω _ hΩ σ ρ Kρ j h1 _ _ h2 h3 h4 h5 =>
      theorem2_part3_zero_action_nonattainment hT hΩ hj σ ρ Kρ j h1 h2 h3 h4 h5,
    fun hj Ap θmin COnofri Φap hAp hθ hAP =>
      (theorem2_part3_strict_ap_breakdown hLx hAp hD0 hcσ hρ0 hθ hj h0 hAP).2⟩

/-- **Theorem 2(3b).** Trajectory-wide bounded-mobility protection floor
`V j_*² / (4 σmax)` on measurable finite positive-volume `Ω`. Inputs include
assumed zero integrated axial gradient `∫_Ω ∂_x K(ρ) = 0`, slicewise `L²`
current, time-integrable mean flux `V j_*`, and finite integrable action. -/
theorem s107_thm2_part3_bounded_mobility_floor
    {Ω : Set E3} {T σmax jstar : ℝ} (hT : 0 < T) (hσmax : 0 < σmax)
    (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume.real Ω) (hΩ_fin : volume Ω ≠ ⊤)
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
        ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) :=
  theorem2_part3_bounded_mobility_floor hT hσmax hΩ_pos hΩ_fin σ ρ Kρ j hσ_bnd hj_space
    hper_grad hj_time hflux hAct_space hAct_time

/-- **Theorem 2(4a–4b).** Conditional non-asymptotic `-O(1)` floor
(eq. (4.7), p. 10), all-`j_*` 3D ≥ 1D lower bound across all four
regimes, abstract infimum equality `sInf ST = sInf SAP = A_⊥ sInf S1D`
(for nonempty, bounded-below `S1D`), asymptotic slopes, and
uniqueness among positive `C¹([0, L_x])` 1D minimizers (attainment
and physical-set realization are absent). Inputs include measurable
`Ωp` of positive finite area, positive slicewise density, integrable
unshifted action in space and time, `hSlice` (OT-6a `LionsMagenesSliceOT6`
plus endpoint logarithmic integral identity and slice
integrability), assumed 1D lifting, static-to-periodic inclusion
(`SAP ⊆ ST`), and 3D domination for abstract sets `S1D, SAP, ST`,
and assumed two-sided large-current bounds on `Φ`. -/
theorem s107_thm2_part4_open_reservoir_restoration
    {Ωp : Set E2} {Lx T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hT : 0 < T) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hΩp_meas : MeasurableSet Ωp) (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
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
    (hSlice : ∀ δ : ℝ, 0 < δ →
      let Ap : ℝ := volume.real Ωp
      let fδ : ℝ → ℝ := fun x => (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, j t x y 0 / (ρ t x y + δ)
      let dfδ : ℝ → ℝ := fun x => (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        -(vecDot (j t x y) (gradρ t x y) / (ρ t x y + δ) ^ 2)
      let gδ : ℝ → ℝ := fun x => (1 / (Ap * T)) * ∫ t in Set.Ioc 0 T, ∫ y in Ωp, D0 * gradρ t x y 0 / (ρ t x y + δ)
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
    let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
    let Irate : ℝ := (1 / (4 * cσ * T)) *
      ∫ x in Set.Ioc 0 Lx, ∫ t in Set.Ioc 0 T, ∫ y in Ωp,
        vecNormSq (fun i => j t x y i + D0 * gradρ t x y i) / (ρ t x y) ^ 2
    (D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤ Irate) ∧
    (∃ (r r' : ℝ → ℝ), r 0 = ρa ∧ r Lx = ρb ∧ (∀ x ∈ Set.Icc 0 Lx, 0 < r x) ∧
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) ∧ ContinuousOn r' (Set.Icc 0 Lx) ∧
      Ap * ((1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2) ≤ Irate) ∧
    (∀ (S1D SAP ST : Set ℝ), S1D.Nonempty → BddBelow S1D →
      (∀ b ∈ S1D, Ap * b ∈ SAP) → SAP ⊆ ST → (∀ a ∈ ST, ∃ b ∈ S1D, Ap * b ≤ a) →
      sInf ST = Ap * sInf S1D ∧ sInf SAP = Ap * sInf S1D ∧ sInf ST = sInf SAP) ∧
    (∀ Φ : ℝ → ℝ, (∀ j' : ℝ, D0 * |ρa - ρb| / Lx < |j'| →
        let ρin' : ℝ := if 0 ≤ j' then ρa else ρb
        D0 * Ap * |j'| / (cσ * ρin') - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤ Φ j' ∧
        Φ j' ≤ D0 * Ap * |j'| / (cσ * ρin')) →
      Tendsto (fun j' : ℝ => Φ j' / j') atTop (𝓝 (D0 * Ap / (cσ * ρa))) ∧
      Tendsto (fun j' : ℝ => Φ j' / |j'|) atBot (𝓝 (D0 * Ap / (cσ * ρb)))) ∧
    (∀ (r1 r1' r2 r2' : ℝ → ℝ),
      r1 0 = ρa → r1 Lx = ρb → r2 0 = ρa → r2 Lx = ρb →
      (∀ x ∈ Set.Icc 0 Lx, 0 < r1 x) → (∀ x ∈ Set.Icc 0 Lx, 0 < r2 x) →
      (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r1 (r1' x) x) → (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r2 (r2' x) x) →
      ContinuousOn r1' (Set.Icc 0 Lx) → ContinuousOn r2' (Set.Icc 0 Lx) →
      (∀ (r r' : ℝ → ℝ), r 0 = ρa → r Lx = ρb → (∀ x ∈ Set.Icc 0 Lx, 0 < r x) →
        (∀ x ∈ Set.Icc 0 Lx, HasDerivAt r (r' x) x) → ContinuousOn r' (Set.Icc 0 Lx) →
        (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) ≤
          (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2)) →
      (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r2' x) ^ 2 / r2 x ^ 2) =
        (1 / (4 * cσ)) * (∫ x in Set.Ioc 0 Lx, (jstar + D0 * r1' x) ^ 2 / r1 x ^ 2) →
      ∀ x ∈ Set.Icc 0 Lx, r1 x = r2 x) := by
  intro Ap ρin Irate
  exact ⟨theorem2_part4a_open_reservoir_floor hLx hT hD0 hcσ hρa hρb hΩp_pos hΩp_fin
      ρ gradρ j hρ_pos hInt_act_y hInt_act_t hInt_act_x (fun δ hδ => by
        rcases hSlice δ hδ with ⟨hLM, _, hIy, hIt, hf2, hf, _, _, hdf⟩
        exact ⟨hLM, fun x hx t ht => ⟨(hIy x hx t ht).1, (hIy x hx t ht).2.1, (hIy x hx t ht).2.2.2.2⟩,
          fun x hx => ⟨(hIt x hx).1, (hIt x hx).2.1, (hIt x hx).2.2.2.2⟩, hf2, hf, hdf⟩),
    theorem2_part4b_3d_lower_bound_all_regimes hLx hT hD0 hcσ hρa hρb hΩp_pos hΩp_fin
      ρ gradρ j hρ_pos hInt_act_y hInt_act_t hInt_act_x hSlice,
    fun S1D SAP ST h1 h2 h3 h4 h5 =>
      theorem2_part4b_exact_3d_eq_1d_infimum_uncond hΩp_pos S1D SAP ST h1 h2 h3 h4 h5,
    fun Φ hTS => theorem2_part4b_asymptotic_slopes hLx hΩp_pos hD0 hcσ hρa hρb Φ hTS,
    fun r1 r1' r2 r2' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      theorem2_part4b_1d_optimizer_unique hLx hD0 hcσ hρa hρb r1 r1' r2 r2'
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩

/-- **Theorem 2(4c).** Explicit 1D family `(ρ_M, j_M)` with boundary, lower-bound
(for `M ≥ 0`), continuity-derivative, instantaneous mean-current, and
reduced-integral vanishing checks (does not establish smoothness or identify
the reduced integral with the original action via spatial density derivative).
This uses only positive parameters `Lx, Ap, T, D0, cσ, ρa, ρb > 0`. -/
theorem s107_thm2_part4c_free_endpoint_collapse
    {Lx Ap T D0 cσ ρa ρb jstar : ℝ}
    (hLx : 0 < Lx) (hAp : 0 < Ap) (hT : 0 < T) (hD0 : 0 < D0) (hcσ : 0 < cσ)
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
    (∀ M t : ℝ, ρM M 0 t = ρa ∧ ρM M Lx t = ρb) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ x ∈ Set.Icc 0 Lx, ∀ t : ℝ, min ρa ρb ≤ ρM M x t) ∧
    (∀ M x t : ℝ, HasDerivAt (fun τ => ρM M x τ) (ρM_t M x t) t ∧
      HasDerivAt (fun ξ => jM M ξ t) (jM_x M x t) x ∧ ρM_t M x t + jM_x M x t = 0) ∧
    (∀ M t : ℝ, (1 / Lx) * (∫ x in (0 : ℝ)..Lx, jM M x t) = jstar) ∧
    Tendsto (fun M : ℝ =>
      (Ap * (jstar - jbar) ^ 2 / (4 * cσ * T)) *
        ∫ t in Set.Ioc 0 T, ∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2) atTop (𝓝 0) :=
  theorem2_part4c_free_endpoint_collapse hLx hAp hT hD0 hcσ hρa hρb

/-! ## Theorem 3: Curled-Drive Hodge Splitting and Current Dipole Moment Law -/

/-- **Theorem 3(1).** Conditional weighted dissipation splitting `Σ̇_ss = Qbarᵀ C_B⁺ Qbar + Σ̇_sol`
and clamped-trial action identities (strict reduction requires `0 < Σ̇_sol`). The statement
omits physical rate-envelope inequalities. Inputs include OT-2 (`WeightedHodgeOT2` with
cited weighted projection, plus the paper's assumed divergence-free decomposition and
compact-curl membership applications) and divergence-free no-wall-flux `Jbar`. -/
theorem s107_thm3_part1_hodge_splitting {M : ℕ} {Ω : Set E3}
    {B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {bMin bMax : ℝ}
    (H : WeightedHodgeOT2 M Ω B bMin bMax) (Jbar : E3 → Fin 3 → ℝ)
    (hJbar : IsWeakDivFreeNoFlux Ω H.H1Zero Jbar) :
    let CB := conductanceMatrix Ω B H.ψBasis
    let Qbar : Fin M → ℝ := fun a => ∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jbar x)
    let Jsol : E3 → Fin 3 → ℝ := H.projSol Jbar
    let epSS : ℝ := ∫ x in Ω, matNormSq (B x)⁻¹ (Jbar x)
    let epSol : ℝ := ∫ x in Ω, matNormSq (B x)⁻¹ (Jsol x)
    let actClamped : ℝ := (1 / 4) * ∫ x in Ω, matNormSq (B x)⁻¹ (fun i => Jsol x i - Jbar x i)
    IsSolenoidalZeroFlux Ω H.H1Zero H.ψBasis Jsol ∧
    (0 ≤ epSol) ∧ (epSS = matNormSq (symmPinv CB) Qbar + epSol) ∧
    (actClamped = (1 / 4) * matNormSq (symmPinv CB) Qbar) ∧
    (actClamped = (1 / 4) * (epSS - epSol)) ∧
    (0 < epSol → actClamped < (1 / 4) * epSS) ∧ (Qbar = 0 → actClamped = 0) :=
  theorem3_part1_hodge_splitting_and_savings H Jbar hJbar

/-- **Theorem 3(2).** Dipole trial action and conditional susceptibility
strict positivity, `EReal` SCGF lower bound, and symmetric-Hessian
covariance floor `Σ_m ⪰ 2 M_sol` (for `μ` agreeing locally with
`scgfVec`). The statement omits physical marginal-rate envelope
definition. Inputs include OT-2 (`WeightedHodgeOT2`, including the
paper's assumed divergence-free decomposition and compact-curl membership
applications), divergence-free no-wall-flux `Jbar`, `L²` dipole
weights, positive-integral compact smooth bump `ξ` with assumed
coordinate IBP (`hξ_ibp`) and coordinate-product integrability, assumed
marginal rate bound on arbitrary `Φ`, and `HasHessianAtZero`. -/
theorem s107_thm3_part2_dipole_law {M : ℕ} {Ω : Set E3}
    {B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {bMin bMax : ℝ}
    (H : WeightedHodgeOT2 M Ω B bMin bMax) (x0 : E3) (Jbar : E3 → Fin 3 → ℝ)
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
    (∀ k l : Fin 3, Msol k l = Msol l k) ∧ (∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < matNormSq Msol c) ∧
    IsUnit Msol.det ∧
    (∀ m : Fin 3 → ℝ,
      let γ : Fin 3 → ℝ := Msol⁻¹.mulVec (fun k => m k - mbar k)
      let jTrial : E3 → Fin 3 → ℝ := fun x i => Jbar x i + ∑ l : Fin 3, γ l * uSol l x i
      IsWeakDivFreeNoFlux Ω H.H1Zero jTrial ∧
      (∀ a : Fin M, (∫ x in Ω, vecDot ((H.ψBasis a).grad x) (jTrial x)) =
        ∫ x in Ω, vecDot ((H.ψBasis a).grad x) (Jbar x)) ∧
      (∀ k : Fin 3, dipoleMomentStatic Ω x0 jTrial k = m k) ∧
      (1 / 4) * (∫ x in Ω, matNormSq (B x)⁻¹ (fun i => jTrial x i - Jbar x i)) =
        (1 / 4) * matNormSq Msol⁻¹ (fun k => m k - mbar k)) ∧
    (∀ (Φ : (Fin 3 → ℝ) → ℝ),
      (∀ m : Fin 3 → ℝ, Φ m ≤ (1 / 4) * matNormSq Msol⁻¹ (fun k => m k - mbar k)) →
      (∀ h : Fin 3 → ℝ, ((vecDot h mbar + matNormSq Msol h : ℝ) : EReal) ≤ scgfVec Φ h) ∧
      (∀ (μ : (Fin 3 → ℝ) → ℝ) (CovM : Matrix (Fin 3) (Fin 3) ℝ),
        HasHessianAtZero μ mbar CovM →
        (∀ᶠ h in 𝓝 (0 : Fin 3 → ℝ), scgfVec Φ h = (μ h : EReal)) →
        LoewnerLe ((2 : ℝ) • Msol) CovM)) := by
  intro Bw uSol Msol mbar
  have h2 := theorem3_part2_dipole_law H x0 Jbar hJbar hw_memLp ξ hξ_cd hξ_cs hξ_sub hξ_pos hξ_ibp hξ_int
  refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, fun Φ hΦ => ?_⟩
  have hM_inv : Msol⁻¹ * Msol = 1 := Matrix.nonsing_inv_mul Msol h2.2.2.1
  have hscgf : ∀ h : Fin 3 → ℝ, ((vecDot h mbar + matNormSq Msol h : ℝ) : EReal) ≤ scgfVec Φ h := by
    intro h
    set δm : Fin 3 → ℝ := fun k => 2 * Msol.mulVec h k
    set m : Fin 3 → ℝ := fun k => mbar k + δm k
    have hle_sup : ((vecDot h m - Φ m : ℝ) : EReal) ≤ scgfVec Φ h :=
      le_iSup (fun m' : Fin 3 → ℝ => ((vecDot h m' - Φ m' : ℝ) : EReal)) m
    have hΦm : Φ m ≤ (1 / 4) * matNormSq Msol⁻¹ δm := by
      have : (fun k => m k - mbar k) = δm := by funext k; simp [m]
      rw [← this]; exact hΦ m
    have hnorm : (1 / 4) * matNormSq Msol⁻¹ δm = matNormSq Msol h := by
      have h1 : matNormSq Msol⁻¹ δm = 4 * matNormSq Msol⁻¹ (Msol.mulVec h) := by
        unfold matNormSq
        have : δm = fun k => 2 * Msol.mulVec h k := rfl
        rw [this, matInner_smul_left, matInner_smul_right]; ring
      have h2' : matNormSq Msol⁻¹ (Msol.mulVec h) = matNormSq Msol h := by
        rw [matNormSq_eq_dotProduct, matNormSq_eq_dotProduct, Matrix.mulVec_mulVec, hM_inv,
          Matrix.one_mulVec, dotProduct_comm]
      rw [h1, h2']; ring
    have hdot : vecDot h m = vecDot h mbar + 2 * matNormSq Msol h := by
      have : vecDot h m = vecDot h mbar + vecDot h δm := by
        unfold vecDot; simp [m, mul_add, Finset.sum_add_distrib]
      rw [this]
      have hdot_δ : vecDot h δm = 2 * matNormSq Msol h := by
        rw [matNormSq_eq_dotProduct]; unfold vecDot dotProduct; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by simp [δm]; ring)
      rw [hdot_δ]
    exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hle_sup
  refine ⟨hscgf, fun μ CovM hHess hμ_eq => hessian_ge_two_mul_of_scgf_lower hHess ?_⟩
  filter_upwards [hμ_eq] with h hh
  have h1 := hscgf h; rw [hh] at h1; exact EReal.coe_le_coe_iff.mp h1

/-- **Theorem 3(3).** Conditional closed-box trajectory lower bound, exact 3D ball dipole Gram
integral `(2π R⁵ / 15) δ_{kl}` (`R > 0`), and algebraic sphere pinch `Φbox(m) = (15 / (8π σmax R⁵)) vecNormSq m`
(`R > 0`). The statement omits Leray-projection identification and both covariance formulas.
Inputs include measurable `Ω`, `T > 0`, `0 < σ(ρ) ≤ σmax` a.e., spatial `L²` currents,
assumed `hv_divFree`, Gram positivity `hGv_pos`, `H1Space (Kρ t)` on every slice,
time-integrable dipole projections, space- and time-integrable action, `R > 0` for the
ball formulas, and both lower and upper quadratic bounds assumed on arbitrary `Φbox`. -/
theorem s107_thm3_part3_closed_box_and_sphere_pinch
    {Ω : Set E3} {T σmax : ℝ} (hΩ_meas : MeasurableSet Ω) (hT : 0 < T) (hσmax : 0 < σmax)
    (v : Fin 3 → E3 → Fin 3 → ℝ)
    (hv_memLp : ∀ k i : Fin 3, MemLp (fun x => v k x i) 2 (volume.restrict Ω))
    (H1Space : WeakH1 Ω → Prop) (hv_divFree : ∀ k : Fin 3, IsWeakDivFreeNoFlux Ω H1Space (v k))
    (σ : ℝ → ℝ) (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ)
    (hK_mem : ∀ t ∈ Set.Ioc 0 T, H1Space (Kρ t))
    (hσ_bnd : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x) ∧ σ (ρ t x) ≤ σmax)
    (hj_space : ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hj_time : ∀ k : Fin 3,
      Integrable (fun t : ℝ => ∫ x in Ω, vecDot (v k x) (j t x)) (volume.restrict (Set.Ioc 0 T)))
    (hAct_space : ∀ t ∈ Set.Ioc 0 T,
      Integrable (fun x : E3 => (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i))
        (volume.restrict Ω))
    (hAct_time : Integrable (fun t : ℝ => ∫ x in Ω,
      (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i)) (volume.restrict (Set.Ioc 0 T)))
    (hGv_pos : ∀ α : Fin 3 → ℝ, α ≠ 0 → 0 < matNormSq (dipoleGramMatrix Ω v) α) :
    ((1 / (4 * σmax)) * matNormSq (dipoleGramMatrix Ω v)⁻¹ (dipoleMomentTraj T Ω v j) ≤
      (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
        (∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i))) ∧
    (∀ (x0 : E3) (R : ℝ), 0 < R → ∀ k l : Fin 3,
      (∫ x in Metric.ball x0 R, vecDot (dipoleWeight x0 k x) (dipoleWeight x0 l x)) =
        (2 * Real.pi * R ^ 5 / 15) * (if k = l then (1 : ℝ) else 0)) ∧
    (∀ (R : ℝ), 0 < R → ∀ Φbox : (Fin 3 → ℝ) → ℝ,
      (∀ m : Fin 3 → ℝ,
        (1 / (4 * σmax)) * matNormSq (((2 * Real.pi * R ^ 5 / 15) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) m ≤ Φbox m) →
      (∀ m : Fin 3 → ℝ,
        Φbox m ≤ (1 / 4) * matNormSq (((σmax * (2 * Real.pi * R ^ 5 / 15)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) m) →
      ∀ m : Fin 3 → ℝ, Φbox m = (15 / (8 * Real.pi * σmax * R ^ 5)) * vecNormSq m) :=
  ⟨theorem3_part3_closed_box_and_sphere_pinch hT hσmax v hv_memLp H1Space hv_divFree
      σ ρ Kρ j hK_mem hσ_bnd hj_space hj_time hAct_space hAct_time hGv_pos,
   fun x0 _ hR k l => ball_dipole_gram_integral x0 hR k l,
   fun _ hR _ hL hU => theorem3_part3_sphere_pinch hR hσmax hL hU⟩

/-! ## Theorem 4: Anisotropic Non-Proportional Breakdown and Primal–Dual Enclosures -/

/-- **Theorem 4(1).** Pointwise per-field action enclosure, conditional `EReal`
SCGF duality (eq. (6.2), p. 14), lifted-action identity, conditional coarea
lower bound, and abstract infimum equality `sInf SAP = C_D sInf S1D` (for
nonempty `S1D`). The link to physical cost sets remains open. Inputs include
measurable `Ω`, uniformly elliptic `A_D, A_σ`, positive mobility `σ(ρ) > 0`
a.e., positive Loewner sandwich and action integrability, assumed primal
rate enclosure for duality, supplied lifted fields/continuity/positivity/chain-rule/test
hypotheses (`0 < C_D`, `h ∈ [0,1]` a.e., `HasDerivAt k1D k1D'`), coarea
premises (divergence-free no-wall-flux current `j`, prescribed flux
`∫ ∇h · j = Q`, mobility identification `σ(ρ) = σ̃(K(ρ)) > 0` a.e.), OT-6b
(`CoareaDisintegrationOT6` + zero-trace test lift + `0 < σ̃(kbar)`), and
assumed lift/lower-bound comparisons on abstract sets `S1D, SAP`. -/
theorem s107_thm4_part1_enclosures_and_coarea
    {Ω : Set E3} {A_D A_σ : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {dMin dMax sMin sMax γMinus γPlus : ℝ}
    (hΩ_meas : MeasurableSet Ω)
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax) (hAσ : IsUniformlyEllipticField Ω A_σ sMin sMax)
    (hγm : 0 < γMinus) (hγle : γMinus ≤ γPlus)
    (hLoewner : ∀ᵐ x ∂volume.restrict Ω,
      LoewnerLe (γMinus • A_D x) (A_σ x) ∧ LoewnerLe (A_σ x) (γPlus • A_D x)) :
    (∀ (σ : ℝ → ℝ) (ρ : E3 → ℝ) (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ),
      (∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ x)) →
      Integrable (fun x : E3 => (σ (ρ x))⁻¹ *
        matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)) (volume.restrict Ω) →
      Integrable (fun x : E3 => (σ (ρ x))⁻¹ *
        matNormSq (A_σ x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)) (volume.restrict Ω) →
      γPlus⁻¹ * mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j ≤ mftActionAnisoStatic Ω σ A_D A_σ ρ Kρ j ∧
      mftActionAnisoStatic Ω σ A_D A_σ ρ Kρ j ≤ γMinus⁻¹ * mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j) ∧
    (∀ (Φ_prop Φ_aniso : ℝ → ℝ),
      (∀ Q : ℝ, γPlus⁻¹ * Φ_prop Q ≤ Φ_aniso Q ∧ Φ_aniso Q ≤ γMinus⁻¹ * Φ_prop Q) →
      ∀ lam : ℝ,
        ((γMinus⁻¹ : ℝ) : EReal) * scgfScalar Φ_prop (γMinus * lam) ≤ scgfScalar Φ_aniso lam ∧
        scgfScalar Φ_aniso lam ≤ ((γPlus⁻¹ : ℝ) : EReal) * scgfScalar Φ_prop (γPlus * lam)) ∧
    (∀ (H1Zero : WeakH1 Ω → Prop) (h Kρ Gh φ : WeakH1 Ω) (σ σtilde : ℝ → ℝ) (ρ : E3 → ℝ)
      (j : E3 → Fin 3 → ℝ) (k1D k1D' G : ℝ → ℝ) (Q : ℝ),
      IsWeakAHarmonic Ω H1Zero A_D h →
      (0 < ∫ x in Ω, matNormSq (A_D x) (h.grad x)) →
      (∀ᵐ x ∂volume.restrict Ω, h.val x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt k1D (k1D' s) s) →
      ContinuousOn k1D (Set.Icc 0 1) →
      ContinuousOn k1D' (Set.Icc 0 1) → ContinuousOn σtilde (k1D '' Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < σtilde (k1D s)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G
        ((Q / (∫ x in Ω, matNormSq (A_D x) (h.grad x)) + k1D' s) ^ 2 / σtilde (k1D s)) s) →
      (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, Gh.grad x i =
        ((Q / (∫ x in Ω, matNormSq (A_D x) (h.grad x)) + k1D' (h.val x)) ^ 2 /
          σtilde (k1D (h.val x))) * h.grad x i) →
      H1Zero φ → (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = Gh.grad x i - (G 1 - G 0) * h.grad x i) →
      (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, Kρ.grad x i = k1D' (h.val x) * h.grad x i) →
      (∀ᵐ x ∂volume.restrict Ω, σ (ρ x) = σtilde (k1D (h.val x))) →
      (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
        j x i = (Q / (∫ x in Ω, matNormSq (A_D x) (h.grad x))) * matMulVec (A_D x) (h.grad x) i) →
      let CD : ℝ := ∫ x in Ω, matNormSq (A_D x) (h.grad x)
      mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j =
        CD * ((1 / 4) * ∫ s in (0 : ℝ)..1, (Q / CD + k1D' s) ^ 2 / σtilde (k1D s))) ∧
    (∀ (H1Zero : WeakH1 Ω → Prop) (h : WeakH1 Ω) (σ σtilde : ℝ → ℝ) (ρ : E3 → ℝ)
      (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ) (CD Q : ℝ),
      IsWeakDivFreeNoFlux Ω H1Zero j → (∫ x in Ω, vecDot (h.grad x) (j x)) = Q →
      (∀ᵐ x ∂volume.restrict Ω, σ (ρ x) = σtilde (Kρ.val x) ∧ 0 < σtilde (Kρ.val x)) →
      ∀ (hDis : CoareaDisintegrationOT6 Ω CD σtilde h.val Kρ.val
        (fun x => if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x))
        (fun x => if matNormSq (A_D x) (h.grad x) = 0 then 0 else
          vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x))
        (fun x => matNormSq (A_D x) (h.grad x))),
      (∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
        ∃ φ : WeakH1 Ω, H1Zero φ ∧ ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
          φ.grad x i = (ψ (h.val x) - ∫ s in (0 : ℝ)..1, ψ s) * h.grad x i) →
      (∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 < σtilde (hDis.kbar s)) →
      Integrable (fun x : E3 => (σ (ρ x))⁻¹ *
        matNormSq (A_D x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)) (volume.restrict Ω) →
      Integrable (fun x : E3 =>
        ((if matNormSq (A_D x) (h.grad x) = 0 then 0 else vecDot (j x) (h.grad x) / matNormSq (A_D x) (h.grad x)) +
         (if matNormSq (A_D x) (h.grad x) = 0 then 0 else
            vecDot (fun i => matMulVec (A_D x) (Kρ.grad x) i) (h.grad x) / matNormSq (A_D x) (h.grad x))) ^ 2 /
          σtilde (Kρ.val x) * matNormSq (A_D x) (h.grad x)) (volume.restrict Ω) →
      (CD / 4) * (∫ s in Set.Ioc (0 : ℝ) 1, (Q / CD + hDis.akbar s) ^ 2 / σtilde (hDis.kbar s)) ≤
        mftActionAnisoStatic Ω σ A_D A_D ρ Kρ j) ∧
    (∀ (CD : ℝ), 0 < CD → ∀ (S1D SAP : Set ℝ), S1D.Nonempty →
      (∀ a ∈ SAP, CD * sInf S1D ≤ a) → (∀ b ∈ S1D, CD * b ∈ SAP) →
      sInf SAP = CD * sInf S1D) :=
  ⟨fun σ ρ Kρ j hσ h1 h2 => theorem4_part1_action_enclosure hAD hAσ hγm hγle hLoewner σ ρ Kρ j hσ h1 h2,
   fun _ _ hR lam => theorem4_part1_scgf_enclosure hγm hγle hR lam,
   fun H1Z h Kρ Gh φ σ σt ρ j k1D k1D' G _ hh _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
     theorem4_part1_lifted_upper_bound hAD H1Z h Kρ Gh φ hh σ σt ρ j k1D k1D' G h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
   fun H1Z h σ σt ρ Kρ j _ _ hd hf hσ hDis hT hp hI1 hI2 =>
     theorem4_part1_coarea_lower_bound hAD H1Z h σ σt ρ Kρ j hd hf hσ hDis hT hp hI1 hI2,
   fun _ hCD S1D SAP hne hL hU => theorem4_part1_infimum_equality hCD S1D SAP hne hL hU⟩

/-- **Theorem 4(2) and Remark 6.1.** Exact iff Thomson criterion
`Δ_Th = 0 ↔ ∃ c, A_D ∇h = c B ∇ψ_B` a.e., algebraic 2-layer composite slab
identity (eq. (6.4), p. 14), and off-diagonal slab identity (Remark 6.1, p. 14).
The statement omits smooth simply connected curl/tangential-trace reformulation
and variance-improvement deduction. Inputs include measurable `Ω`, uniformly
elliptic `A_D, B`, positive conductances `C_D, C_B`, assumed cross-pairing
`hPair`, and positive slab parameters / positive off-diagonal determinant. -/
theorem s107_thm4_part2_thomson_and_slab
    {Ω : Set E3} {A_D B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {dMin dMax bMin bMax : ℝ}
    (hΩ_meas : MeasurableSet Ω)
    (hAD : IsUniformlyEllipticField Ω A_D dMin dMax) (hB : IsUniformlyEllipticField Ω B bMin bMax)
    (h ψB : WeakH1 Ω)
    (hCD_pos : 0 < ∫ x in Ω, matNormSq (A_D x) (h.grad x))
    (hCB_pos : 0 < ∫ x in Ω, matNormSq (B x) (ψB.grad x))
    (hPair : (∫ x in Ω, vecDot (ψB.grad x) (fun i => matMulVec (A_D x) (h.grad x) i)) =
      ∫ x in Ω, matNormSq (A_D x) (h.grad x)) :
    let CD : ℝ := ∫ x in Ω, matNormSq (A_D x) (h.grad x)
    let CB : ℝ := ∫ x in Ω, matNormSq (B x) (ψB.grad x)
    let Rfol : ℝ := CD⁻¹ ^ 2 * ∫ x in Ω, matNormSq (B x)⁻¹ (fun i => matMulVec (A_D x) (h.grad x) i)
    (CB⁻¹ ≤ Rfol ∧ 0 ≤ CB * Rfol - 1 ∧
      (CB * Rfol - 1 = 0 ↔ ∃ c : ℝ, ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
        matMulVec (A_D x) (h.grad x) i = c * matMulVec (B x) (ψB.grad x) i)) ∧
    (∀ L A f1 f2 D1 D2 σ1 σ2 : ℝ,
      0 < L → 0 < A → 0 < f1 → 0 < f2 → 0 < D1 → 0 < D2 → 0 < σ1 → 0 < σ2 →
      let CB2 : ℝ := (A / L) * (f1 * σ1 + f2 * σ2)
      let Rfol2 : ℝ := (L / A) * (f1 * D1 ^ 2 / σ1 + f2 * D2 ^ 2 / σ2) / (f1 * D1 + f2 * D2) ^ 2
      Rfol2 - CB2⁻¹ = (L / A) * (f1 * f2 * (D1 * σ2 - D2 * σ1) ^ 2) /
        (σ1 * σ2 * (f1 * D1 + f2 * D2) ^ 2 * (f1 * σ1 + f2 * σ2)) ∧
      (0 < Rfol2 - CB2⁻¹ ↔ D1 / σ1 ≠ D2 / σ2)) ∧
    (∀ L A axx ayy axy : ℝ, 0 < L → 0 < A → 0 < axx → 0 < axx * ayy - axy ^ 2 →
      let CBo : ℝ := (A / L) * axx
      let Rfolo : ℝ := (L / A) * (ayy / (axx * ayy - axy ^ 2))
      Rfolo - CBo⁻¹ = (L / A) * (axy ^ 2 / (axx * (axx * ayy - axy ^ 2))) ∧
      (0 < Rfolo - CBo⁻¹ ↔ axy ≠ 0)) :=
  ⟨theorem4_part2_thomson_iff_criterion hAD hB h ψB hCD_pos hCB_pos hPair,
   fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 => theorem4_part2_two_layer_slab h1 h2 h3 h4 h5 h6 h7 h8,
   fun _ _ _ _ _ h1 h2 h3 h4 => theorem4_remark_offdiag_slab_gap h1 h2 h3 h4⟩

/-! ## Theorem 5: Geometric–Isoperimetric Filamentation and Bottleneck Transport Laws -/

/-- **Theorem 5(1–2).** Spectral threshold inequality (`σ''_0 > 0`), algebraic ratio for prescribed rectangle (`r ≥ 1`)
and disk eigenvalues, and bottleneck capacitance and action bounds (omits stationary-flux formula and derives bounds
from supplied inequalities). Inputs include measurable `Ωp` with `IsConnBoundedLip2D Ωp` and positive area (`r ≥ 1`
for the rectangle ratio), measurable finite-volume `Ω`, OT-4 (`SzegoWeinbergerOT4` abstract spectral predicate), OT-5a
(`FedererCoareaOT5` with measurable foliation data, positive slice area a.e., integrable reciprocal area, positive
resistance/capacitance), assumed regularized `ε`-trial Dirichlet inequality, and assumed scalar Maxwell bound. -/
theorem s107_thm5_part1_and_part2_isoperimetric
    {IsConnBoundedLip2D : Set E2 → Prop} {lam2 : Set E2 → ℝ} {j11Prime : ℝ} {IsDisk : Set E2 → Prop}
    (hSW : SzegoWeinbergerOT4 IsConnBoundedLip2D lam2 j11Prime IsDisk)
    {Ωp : Set E2} (hΩp_meas : MeasurableSet Ωp) (hDom : IsConnBoundedLip2D Ωp) (hArea : 0 < volume.real Ωp)
    {D0 σ0 σ0dd : ℝ} (hD0 : 0 < D0) (hσ0 : 0 < σ0) (hσ0dd : 0 < σ0dd) :
    (jc3D D0 σ0 σ0dd (lam2 Ωp) ≤
      D0 * j11Prime * Real.sqrt (2 * Real.pi * σ0 / (volume.real Ωp * σ0dd)) ∧
      (jc3D D0 σ0 σ0dd (lam2 Ωp) =
        D0 * j11Prime * Real.sqrt (2 * Real.pi * σ0 / (volume.real Ωp * σ0dd)) ↔ IsDisk Ωp)) ∧
    (∀ (Aperp r : ℝ), 0 < Aperp → 1 ≤ r →
      jc3D D0 σ0 σ0dd (Real.pi ^ 2 / (r * Aperp)) /
        jc3D D0 σ0 σ0dd (j11Prime ^ 2 * Real.pi / Aperp) = Real.sqrt (Real.pi / r) / j11Prime) ∧
    (∀ {Ω : Set E3} {L CΩ : ℝ} {f : E3 → ℝ} {gradF : E3 → Fin 3 → ℝ} {sliceArea : ℝ → ℝ},
      MeasurableSet Ω → volume Ω ≠ ⊤ → FedererCoareaOT5 Ω L f gradF sliceArea → Measurable f →
      Measurable (fun x : E3 => vecNormSq (gradF x)) → Measurable sliceArea →
      Integrable (fun s : ℝ => (sliceArea s)⁻¹) (volume.restrict (Set.Ioc 0 L)) →
      (0 < ∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹) →
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 L), 0 < sliceArea s) →
      (∀ ε : ℝ, 0 < ε →
        let Aε : ℝ → ℝ := fun s => max (sliceArea s) ε
        let Rε : ℝ := ∫ s in Set.Ioc 0 L, (Aε s)⁻¹
        CΩ ≤ Rε⁻¹ ^ 2 * ∫ x in Ω, (Aε (f x))⁻¹ ^ 2 * vecNormSq (gradF x)) →
      CΩ ≤ (∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹)⁻¹ ∧
      (∀ (σmax Qbulk Qbar Irate : ℝ), 0 < CΩ → 0 < σmax →
        (Qbulk - Qbar) ^ 2 / (4 * σmax * CΩ) ≤ Irate →
        ((Qbulk - Qbar) ^ 2 / (4 * σmax)) * (∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹) ≤ Irate)) :=
  ⟨theorem5_part1_cylinder_maximality hSW hDom hArea hD0 hσ0 hσ0dd,
   fun _ _ hA hr => theorem5_part1_rectangle_ratio hD0 hσ0 hσ0dd hA hr hSW.1,
   fun _ hΩ hC hf hg hA hRi hRp hAp hD =>
     let hCap := theorem5_part2_coarea_capacitance hΩ hC hf hg hA hRi hRp hAp hD
     ⟨hCap, fun _ _ _ _ hCp hσ hM =>
       theorem5_part2_bottleneck_action_floor hCp hRp hσ hCap hM⟩⟩

/-- **Theorem 5(3).** Exact spherical-shell radial Dirichlet integral `4π / (r_in⁻¹ - r_out⁻¹)`
and conditional capacitance, equilibrium-variance, and stationary-flux (for
`k_1 ≠ k_2`) comparisons. Inputs include measurable `Ωin, Ωout`, `0 < rIn < rOut`,
`σ_0 > 0`, OT-5b (`PolyaSzegoRearrangementOT5`, leaving energies and concentricity
predicate free and supplying rigidity), and assumed `hShellDirichlet`. -/
theorem s107_thm5_part3_nested_shell_minimality
    {Ωin Ωout : Set E3} {rIn rOut σ0 k1 k2 : ℝ}
    {IsConcentricBalls : Set E3 → Set E3 → Prop}
    {dirichletEnergy : WeakH1 Ωout → ℝ}
    {ballDirichletEnergy : WeakH1 (Metric.ball (0 : E3) rOut) → ℝ}
    (hΩin_meas : MeasurableSet Ωin) (hΩout_meas : MeasurableSet Ωout)
    (hPS : PolyaSzegoRearrangementOT5 Ωin Ωout rIn rOut IsConcentricBalls
      dirichletEnergy ballDirichletEnergy)
    (hShellDirichlet :
      4 * Real.pi / (rIn⁻¹ - rOut⁻¹) ≤ ballDirichletEnergy hPS.uStar ∧
      (IsConcentricBalls Ωin Ωout →
        ballDirichletEnergy hPS.uStar = 4 * Real.pi / (rIn⁻¹ - rOut⁻¹)))
    (hσ0 : 0 < σ0) :
    let c : ℝ := (rIn⁻¹ - rOut⁻¹)⁻¹
    let CΩ : ℝ := dirichletEnergy hPS.uHarm
    let Cball : ℝ := 4 * Real.pi / (rIn⁻¹ - rOut⁻¹)
    (∫ r in rIn..rOut, 4 * Real.pi * r ^ 2 * (c / r ^ 2) ^ 2) = Cball ∧
    CΩ ≥ Cball ∧ (CΩ = Cball ↔ IsConcentricBalls Ωin Ωout) ∧
    2 * σ0 * CΩ ≥ 2 * σ0 * Cball ∧
    (2 * σ0 * CΩ = 2 * σ0 * Cball ↔ IsConcentricBalls Ωin Ωout) ∧
    CΩ * |k1 - k2| ≥ Cball * |k1 - k2| ∧
    (k1 ≠ k2 → (CΩ * |k1 - k2| = Cball * |k1 - k2| ↔ IsConcentricBalls Ωin Ωout)) :=
  ⟨spherical_shell_capacitance_radial_integral hPS.hrIn hPS.hlt,
   theorem5_part3_nested_shell_minimality hPS hShellDirichlet hσ0⟩

end MFT3DLaws

end
