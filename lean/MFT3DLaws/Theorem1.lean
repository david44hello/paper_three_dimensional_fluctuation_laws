-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Theorem 1: Multi-Terminal 3D Nonlinear MFT Enclosures and Foliation Breakdown

This file proves parts of Theorem 1 given the harmonic and trace data in OT-1.

1. Conservation for bulk flux, the conductance matrix properties and the
   stationary flux identity for the harmonic combination of port data.
2. The trajectory lower bound for positive bounded mobility under the
   stated trace and integrability conditions.
3. A stationary trial with a weighted harmonic basis, plus positivity
   on the transverse subspace. The generating-function and covariance
   deductions in Paper/Statements use explicit rate and Hessian hypotheses.
4. A restriction on flux for stationary foliations and conditional
   obstructions to a potential representation, with an example for
   three or more terminals.

The density uniqueness, identification with weak boundary flux and
open-dense failure claims lie outside these conclusions.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology Matrix
open scoped BigOperators ContDiff

/-! ## 1. Sobolev Linear Combinations and Measure-Theoretic Cauchy–Schwarz -/

lemma memLp_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integrable_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- General integral Cauchy–Schwarz for nonnegative integrable upper bounds:
if `f, g, h` are integrable on `μ`, `0 ≤ f`, `0 ≤ g`, and `(h x)^2 ≤ f x * g x` a.e.,
then `(∫ h ∂μ)^2 ≤ (∫ f ∂μ) * (∫ g ∂μ)`. -/
lemma integral_sq_le_mul_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hcs : ∀ᵐ x ∂μ, (h x) ^ 2 ≤ f x * g x) :
    (∫ x, h x ∂μ) ^ 2 ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ∂μ) + 2 * t * (∫ x, h x ∂μ) + (∫ x, g x ∂μ) := by
    intro t
    have hpt : ∀ᵐ x ∂μ, 0 ≤ t ^ 2 * f x + 2 * t * h x + g x := by
      filter_upwards [hf_nn, hg_nn, hcs] with x hfx hgx hcsx
      by_cases hfx0 : f x = 0
      · have hh0 : h x = 0 := by
          rw [hfx0, zero_mul] at hcsx
          exact sq_eq_zero_iff.mp (le_antisymm hcsx (sq_nonneg _))
        rw [hfx0, hh0]; linarith
      · have hfxp : 0 < f x := lt_of_le_of_ne hfx (Ne.symm hfx0)
        have h1 : 0 ≤ (t * f x + h x) ^ 2 := sq_nonneg _
        have h2 : f x * (t ^ 2 * f x + 2 * t * h x + g x) =
            (t * f x + h x) ^ 2 + (f x * g x - (h x) ^ 2) := by ring
        have h3 : 0 ≤ f x * (t ^ 2 * f x + 2 * t * h x + g x) := by linarith
        exact nonneg_of_mul_nonneg_right h3 hfxp
    have h0 := integral_nonneg_of_ae hpt
    have hcalc : (∫ x, t ^ 2 * f x + 2 * t * h x + g x ∂μ) =
        t ^ 2 * (∫ x, f x ∂μ) + 2 * t * (∫ x, h x ∂μ) + (∫ x, g x ∂μ) := by
      have h12 : Integrable (fun x => t ^ 2 * f x + 2 * t * h x) μ :=
        (hf.const_mul (t ^ 2)).add (hh.const_mul (2 * t))
      have hA := integral_add h12 hg
      have hB := integral_add (hf.const_mul (t ^ 2)) (hh.const_mul (2 * t))
      rw [hA, hB, integral_const_mul, integral_const_mul]
    linarith
  have hIf_nn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hf_nn
  have hIg_nn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg_of_ae hg_nn
  by_cases hIf0 : (∫ x, f x ∂μ) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (∫ x, h x ∂μ) + (∫ x, g x ∂μ) := by
      intro t; have := hquad t; rw [hIf0] at this; linarith
    have hIh0 : (∫ x, h x ∂μ) = 0 := by
      by_contra hne
      have h1 := hlin (-((∫ x, g x ∂μ) + 1) / (2 * (∫ x, h x ∂μ)))
      have h2 : 2 * (-((∫ x, g x ∂μ) + 1) / (2 * (∫ x, h x ∂μ))) * (∫ x, h x ∂μ) =
          -((∫ x, g x ∂μ) + 1) := by field_simp [hne]
      linarith
    rw [hIh0, hIf0]; norm_num
  · have hIfp : 0 < ∫ x, f x ∂μ := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
    have hmin := hquad (-(∫ x, h x ∂μ) / (∫ x, f x ∂μ))
    have hcalc : (-(∫ x, h x ∂μ) / (∫ x, f x ∂μ)) ^ 2 * (∫ x, f x ∂μ) +
        2 * (-(∫ x, h x ∂μ) / (∫ x, f x ∂μ)) * (∫ x, h x ∂μ) + (∫ x, g x ∂μ) =
        ((∫ x, f x ∂μ) * (∫ x, g x ∂μ) - (∫ x, h x ∂μ) ^ 2) / (∫ x, f x ∂μ) := by
      field_simp [hIfp.ne']; ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) - (∫ x, h x ∂μ) ^ 2 :=
      (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hIfp))
    linarith

/-- Finite linear combination of `WeakH1` functions. -/
def weakH1LinearComb {d M : ℕ} {Ω : Set (Ed d)} (u : Fin M → WeakH1 Ω) (c : Fin M → ℝ) :
    WeakH1 Ω where
  val := fun x => ∑ a : Fin M, c a * (u a).val x
  grad := fun x i => ∑ a : Fin M, c a * (u a).grad x i
  memLp_val := by
    have h1 : (fun x => ∑ a : Fin M, c a * (u a).val x) =
        ∑ a : Fin M, (fun x => c a * (u a).val x) := by funext x; simp
    rw [h1]
    exact memLp_finset_sum Finset.univ (fun a _ => (u a).memLp_val.const_mul (c a))
  memLp_grad := fun i => by
    have h1 : (fun x => ∑ a : Fin M, c a * (u a).grad x i) =
        ∑ a : Fin M, (fun x => c a * (u a).grad x i) := by funext x; simp
    rw [h1]
    exact memLp_finset_sum Finset.univ (fun a _ => ((u a).memLp_grad i).const_mul (c a))
  hasGrad := by
    intro i φ hφ_cd hφ_cs hφ_sub
    have hφ_int : ∀ a : Fin M,
        Integrable (fun x => c a * ((u a).val x * fderiv ℝ φ x (EuclideanSpace.single i 1)))
          (volume.restrict Ω) := by
      intro a
      have hmem2 : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
          (volume.restrict Ω) := by
        have hcont : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
          ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
        have hcs' : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
          (hφ_cs.fderiv ℝ).comp_left (g := fun L : Ed d →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
            (by simp)
        exact (hcont.memLp_of_hasCompactSupport hcs').restrict Ω
      exact ((u a).memLp_val.integrable_mul hmem2).const_mul (c a)
    have hφ_int2 : ∀ a : Fin M,
        Integrable (fun x => c a * ((u a).grad x i * φ x)) (volume.restrict Ω) := by
      intro a
      have hmem2 : MemLp φ 2 (volume.restrict Ω) :=
        (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).restrict Ω
      exact (((u a).memLp_grad i).integrable_mul hmem2).const_mul (c a)
    have hLHS : (∫ x in Ω, (∑ a : Fin M, c a * (u a).val x) *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∑ a : Fin M, c a * (∫ x in Ω, (u a).val x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      have hrew : (fun x => (∑ a : Fin M, c a * (u a).val x) *
            fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          fun x => ∑ a : Fin M, c a * ((u a).val x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
        funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hrew, integral_finset_sum Finset.univ (fun a _ => hφ_int a)]
      refine Finset.sum_congr rfl (fun a _ => integral_const_mul _ _)
    have hRHS : (∫ x in Ω, (∑ a : Fin M, c a * (u a).grad x i) * φ x) =
        ∑ a : Fin M, c a * (∫ x in Ω, (u a).grad x i * φ x) := by
      have hrew : (fun x => (∑ a : Fin M, c a * (u a).grad x i) * φ x) =
          fun x => ∑ a : Fin M, c a * ((u a).grad x i * φ x) := by
        funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hrew, integral_finset_sum Finset.univ (fun a _ => hφ_int2 a)]
      refine Finset.sum_congr rfl (fun a _ => integral_const_mul _ _)
    rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [(u a).hasGrad i φ hφ_cd hφ_cs hφ_sub]
    ring

/-- Difference of two `WeakH1` functions. -/
def weakH1Sub {d : ℕ} {Ω : Set (Ed d)} (u v : WeakH1 Ω) : WeakH1 Ω where
  val := fun x => u.val x - v.val x
  grad := fun x i => u.grad x i - v.grad x i
  memLp_val := u.memLp_val.sub v.memLp_val
  memLp_grad := fun i => (u.memLp_grad i).sub (v.memLp_grad i)
  hasGrad := by
    intro i φ hφ_cd hφ_cs hφ_sub
    have hmem_d : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) := by
      have hcont : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcs' : HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
        (hφ_cs.fderiv ℝ).comp_left (g := fun L : Ed d →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
          (by simp)
      exact (hcont.memLp_of_hasCompactSupport hcs').restrict Ω
    have hmem_φ : MemLp φ 2 (volume.restrict Ω) :=
      (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).restrict Ω
    have hL : (∫ x in Ω, (u.val x - v.val x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        (∫ x in Ω, u.val x * fderiv ℝ φ x (EuclideanSpace.single i 1)) -
        (∫ x in Ω, v.val x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      have hrew : (fun x => (u.val x - v.val x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          fun x => u.val x * fderiv ℝ φ x (EuclideanSpace.single i 1) -
            v.val x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by funext x; ring
      rw [hrew]
      exact integral_sub (u.memLp_val.integrable_mul hmem_d) (v.memLp_val.integrable_mul hmem_d)
    have hR : (∫ x in Ω, (u.grad x i - v.grad x i) * φ x) =
        (∫ x in Ω, u.grad x i * φ x) - (∫ x in Ω, v.grad x i * φ x) := by
      have hrew : (fun x => (u.grad x i - v.grad x i) * φ x) =
          fun x => u.grad x i * φ x - v.grad x i * φ x := by funext x; ring
      rw [hrew]
      exact integral_sub ((u.memLp_grad i).integrable_mul hmem_φ)
        ((v.memLp_grad i).integrable_mul hmem_φ)
    rw [hL, hR, u.hasGrad i φ hφ_cd hφ_cs hφ_sub, v.hasGrad i φ hφ_cd hφ_cs hφ_sub]
    ring

lemma memLp_matMulVec_of_elliptic {Ω : Set E3} {A : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {lamMin lamMax : ℝ} (hA : IsUniformlyEllipticField Ω A lamMin lamMax)
    {u : E3 → Fin 3 → ℝ}
    (hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict Ω)) (i : Fin 3) :
    MemLp (fun x : E3 => matMulVec (A x) (u x) i) 2 (volume.restrict Ω) := by
  rcases hA with ⟨hmin, hle, hAmeas, hAae⟩
  have hmax : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hterm : ∀ j : Fin 3, MemLp (fun x : E3 => A x i j * u x j) 2 (volume.restrict Ω) := by
    intro j
    refine ((hu j).const_mul lamMax).mono ?_ ?_
    · exact (hAmeas i j).aestronglyMeasurable.mul (hu j).aestronglyMeasurable
    · filter_upwards [hAae] with x hx
      have hAij : |A x i j| ≤ lamMax := by
        have hcs := matInner_cauchy_schwarz hx.2.2.1
          (fun ξ => le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg ξ)) (hx.2.2.2 ξ).1)
          (stdBasis i) (stdBasis j)
        have h1 : matInner (A x) (stdBasis i) (stdBasis j) = A x i j := by
          unfold matInner stdBasis; simp
        have h2 : matNormSq (A x) (stdBasis i) ≤ lamMax := by
          have := (hx.2.2.2 (stdBasis i)).2
          have hnorm : vecNormSq (stdBasis i) = 1 := by unfold vecNormSq vecDot stdBasis; simp
          rw [hnorm, mul_one] at this; exact this
        have h3 : matNormSq (A x) (stdBasis j) ≤ lamMax := by
          have := (hx.2.2.2 (stdBasis j)).2
          have hnorm : vecNormSq (stdBasis j) = 1 := by unfold vecNormSq vecDot stdBasis; simp
          rw [hnorm, mul_one] at this; exact this
        rw [h1] at hcs
        have h2nn : 0 ≤ matNormSq (A x) (stdBasis i) :=
          le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
        have h3nn : 0 ≤ matNormSq (A x) (stdBasis j) :=
          le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
        exact abs_le_of_sq_le_sq (by nlinarith) hmax.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hmax]
      exact mul_le_mul_of_nonneg_right hAij (abs_nonneg _)
  have hsum : (fun x : E3 => matMulVec (A x) (u x) i) =
      ∑ j : Fin 3, (fun x : E3 => A x i j * u x j) := by funext x; unfold matMulVec; simp
  rw [hsum]
  exact memLp_finset_sum Finset.univ (fun j _ => hterm j)

lemma integrable_matInner_of_elliptic {Ω : Set E3} {A : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    {lamMin lamMax : ℝ} (hA : IsUniformlyEllipticField Ω A lamMin lamMax)
    {u v : E3 → Fin 3 → ℝ}
    (hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict Ω))
    (hv : ∀ i : Fin 3, MemLp (fun x => v x i) 2 (volume.restrict Ω)) :
    Integrable (fun x : E3 => matInner (A x) (u x) (v x)) (volume.restrict Ω) := by
  have hAv := memLp_matMulVec_of_elliptic hA hv
  have heq : (fun x : E3 => matInner (A x) (u x) (v x)) =
      fun x : E3 => vecDot (u x) (fun i => matMulVec (A x) (v x) i) := by
    funext x; unfold matInner vecDot matMulVec
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [heq]
  unfold vecDot
  exact integrable_finset_sum Finset.univ (fun i _ => (hu i).integrable_mul (hAv i))

lemma integrable_vecDot_of_memLp {Ω : Set E3} {u v : E3 → Fin 3 → ℝ}
    (hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict Ω))
    (hv : ∀ i : Fin 3, MemLp (fun x => v x i) 2 (volume.restrict Ω)) :
    Integrable (fun x : E3 => vecDot (u x) (v x)) (volume.restrict Ω) := by
  unfold vecDot
  exact integrable_finset_sum Finset.univ (fun i _ => (hu i).integrable_mul (hv i))

/-! ## 2. Theorem 1(1): Conductance Matrix Properties, Zero-Sum Conservation, Stationary Flux -/

/-- Conductance matrix quadratic form identity:
`αᵀ C_A α = ∫_Ω ∇φ_α · A ∇φ_α d³x` where `φ_α = ∑ α_a h_a`. -/
lemma conductanceMatrix_quadForm {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (hA : IsUniformlyEllipticField Ω A lamMin lamMax)
    (h : Fin M → WeakH1 Ω) (α : Fin M → ℝ) :
    matNormSq (conductanceMatrix Ω A h) α =
      ∫ x in Ω, matNormSq (A x) ((weakH1LinearComb h α).grad x) := by
  unfold matNormSq matInner conductanceMatrix
  have hterm : ∀ a b : Fin M,
      α a * (∫ x in Ω, matInner (A x) ((h a).grad x) ((h b).grad x)) * α b =
      ∫ x in Ω, α a * matInner (A x) ((h a).grad x) ((h b).grad x) * α b := by
    intro a b
    calc α a * (∫ x in Ω, matInner (A x) ((h a).grad x) ((h b).grad x)) * α b
        = (α a * α b) * ∫ x in Ω, matInner (A x) ((h a).grad x) ((h b).grad x) := by ring
      _ = ∫ x in Ω, (α a * α b) * matInner (A x) ((h a).grad x) ((h b).grad x) :=
          (integral_const_mul _ _).symm
      _ = ∫ x in Ω, α a * matInner (A x) ((h a).grad x) ((h b).grad x) * α b := by
          congr 1; funext x; ring
  have hint : ∀ a b : Fin M,
      Integrable (fun x => α a * matInner (A x) ((h a).grad x) ((h b).grad x) * α b)
        (volume.restrict Ω) := fun a b =>
    ((integrable_matInner_of_elliptic hA (h a).memLp_grad (h b).memLp_grad).const_mul (α a)).mul_const (α b)
  calc ∑ a : Fin M, ∑ b : Fin M,
          α a * (∫ x in Ω, matInner (A x) ((h a).grad x) ((h b).grad x)) * α b
      = ∑ a : Fin M, ∑ b : Fin M,
          ∫ x in Ω, α a * matInner (A x) ((h a).grad x) ((h b).grad x) * α b := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))
    _ = ∑ a : Fin M, ∫ x in Ω, ∑ b : Fin M,
          α a * matInner (A x) ((h a).grad x) ((h b).grad x) * α b := by
        refine Finset.sum_congr rfl (fun a _ =>
          (integral_finset_sum Finset.univ (fun b _ => hint a b)).symm)
    _ = ∫ x in Ω, ∑ a : Fin M, ∑ b : Fin M,
          α a * matInner (A x) ((h a).grad x) ((h b).grad x) * α b :=
        (integral_finset_sum Finset.univ (fun a _ =>
          integrable_finset_sum Finset.univ (fun b _ => hint a b))).symm
    _ = ∫ x in Ω, matInner (A x) ((weakH1LinearComb h α).grad x) ((weakH1LinearComb h α).grad x) := by
        congr 1; funext x
        unfold matInner weakH1LinearComb
        calc ∑ a : Fin M, ∑ b : Fin M,
                α a * (∑ i : Fin 3, ∑ j : Fin 3, (h a).grad x i * A x i j * (h b).grad x j) * α b
            = ∑ a : Fin M, ∑ i : Fin 3, ∑ b : Fin M, ∑ j : Fin 3,
                (α a * (h a).grad x i) * A x i j * (α b * (h b).grad x j) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = ∑ i : Fin 3, ∑ a : Fin M, ∑ j : Fin 3, ∑ b : Fin M,
                (α a * (h a).grad x i) * A x i j * (α b * (h b).grad x j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
          _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin M, ∑ b : Fin M,
                (α a * (h a).grad x i) * A x i j * (α b * (h b).grad x j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = ∑ i : Fin 3, ∑ j : Fin 3,
                (∑ a : Fin M, α a * (h a).grad x i) * A x i j *
                (∑ b : Fin M, α b * (h b).grad x j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]

/-- Stationary flux identity `∫_Ω ∇h_a · (-A ∇(∑ kBar_b h_b)) = -(C_A kBar)_a`. -/
lemma stationary_flux_eq_neg_mulVec {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (hA : IsUniformlyEllipticField Ω A lamMin lamMax)
    (h : Fin M → WeakH1 Ω) (kBar : Fin M → ℝ) (a : Fin M) :
    let Kbar := weakH1LinearComb h kBar
    qBulkStatic Ω h (fun x i => -(matMulVec (A x) (Kbar.grad x) i)) a =
      -((conductanceMatrix Ω A h).mulVec kBar a) := by
  intro Kbar
  unfold qBulkStatic conductanceMatrix Matrix.mulVec dotProduct
  have hpt : ∀ x : E3,
      vecDot ((h a).grad x) (fun i => -(matMulVec (A x) (Kbar.grad x) i)) =
      -(∑ b : Fin M, kBar b * matInner (A x) ((h a).grad x) ((h b).grad x)) := by
    intro x
    unfold vecDot matMulVec matInner Kbar weakH1LinearComb
    simp only [mul_neg, Finset.sum_neg_distrib]
    congr 1
    calc ∑ i : Fin 3, (h a).grad x i *
            ∑ j : Fin 3, A x i j * ∑ b : Fin M, kBar b * (h b).grad x j
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin M,
            kBar b * ((h a).grad x i * A x i j * (h b).grad x j) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
      _ = ∑ i : Fin 3, ∑ b : Fin M, ∑ j : Fin 3,
            kBar b * ((h a).grad x i * A x i j * (h b).grad x j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ b : Fin M, ∑ i : Fin 3, ∑ j : Fin 3,
            kBar b * ((h a).grad x i * A x i j * (h b).grad x j) := Finset.sum_comm
      _ = ∑ b : Fin M, kBar b *
            ∑ i : Fin 3, ∑ j : Fin 3, (h a).grad x i * A x i j * (h b).grad x j := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  simp_rw [hpt, integral_neg]
  congr 1
  rw [integral_finset_sum Finset.univ (fun b _ =>
    (integrable_matInner_of_elliptic hA (h a).memLp_grad (h b).memLp_grad).const_mul (kBar b))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, Matrix.of_apply]; ring

/-- Symmetry, positive semidefiniteness, kernel `span{1}`, and range `V_0` of `C_A` (Theorem 1(1)). -/
theorem theorem1_conductance_properties {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax) :
    let CA := conductanceMatrix Ω A E.hBasis
    (∀ a b : Fin M, CA a b = CA b a) ∧
    (∀ α : Fin M → ℝ, 0 ≤ matNormSq CA α) ∧
    (∀ α : Fin M → ℝ, matNormSq CA α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c) ∧
    (∀ α : Fin M → ℝ, CA.mulVec α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c) ∧
    (∀ q : Fin M → ℝ, (∃ α : Fin M → ℝ, CA.mulVec α = q) ↔ IsZeroSum q) := by
  intro CA
  have hSym : ∀ a b : Fin M, CA a b = CA b a := by
    intro a b
    unfold CA conductanceMatrix
    refine integral_congr_ae ?_
    filter_upwards [E.hA.2.2.2] with x hx
    exact matInner_symm hx.2.2.1 _ _
  have hPos : ∀ α : Fin M → ℝ, 0 ≤ matNormSq CA α := by
    intro α
    rw [conductanceMatrix_quadForm E.hA E.hBasis α]
    refine integral_nonneg_of_ae ?_
    filter_upwards [E.hA.2.2.2] with x hx
    exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
  have hKer : ∀ α : Fin M → ℝ, matNormSq CA α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c := by
    intro α
    rw [conductanceMatrix_quadForm E.hA E.hBasis α]
    constructor
    · intro hzero
      set φ := weakH1LinearComb E.hBasis α
      have hint_quad : Integrable (fun x => matNormSq (A x) (φ.grad x)) (volume.restrict Ω) :=
        integrable_matInner_of_elliptic E.hA φ.memLp_grad φ.memLp_grad
      have hnn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ matNormSq (A x) (φ.grad x) := by
        filter_upwards [E.hA.2.2.2] with x hx
        exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
      have hae0 : ∀ᵐ x ∂volume.restrict Ω, matNormSq (A x) (φ.grad x) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn hint_quad).mp hzero
      have hgrad0 : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = 0 := by
        filter_upwards [hae0, E.hA.2.2.2] with x hx0 hxA
        have h1 : lamMin * vecNormSq (φ.grad x) ≤ 0 := by linarith [(hxA.2.2.2 (φ.grad x)).1]
        have h2 : vecNormSq (φ.grad x) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right h1 E.hA.1) (vecNormSq_nonneg _)
        have h3 := (vecNormSq_eq_zero_iff (φ.grad x)).mp h2
        intro i; exact congr_fun h3 i
      have htr : E.HasPortTrace φ α := by
        have hlin := E.HasPortTrace_linearComb E.hBasis stdBasis α φ E.hBasis_trace
          (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun _ _ => rfl))
        have hα_eq : (fun b : Fin M => ∑ a : Fin M, α a * stdBasis a b) = α := by
          funext b; unfold stdBasis; simp
        rwa [hα_eq] at hlin
      exact E.connected_const_trace φ α htr hgrad0
    · rintro ⟨c, hc⟩
      have hgrad0 : ∀ᵐ x ∂volume.restrict Ω,
          matNormSq (A x) ((weakH1LinearComb E.hBasis α).grad x) = 0 := by
        filter_upwards [E.hBasis_grad_sum_zero] with x hx
        have hzero_vec : (weakH1LinearComb E.hBasis α).grad x = 0 := by
          funext i
          dsimp [weakH1LinearComb]
          have h1 : (∑ a : Fin M, α a * (E.hBasis a).grad x i) =
              c * (∑ a : Fin M, (E.hBasis a).grad x i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => by rw [hc a])
          rw [h1, hx i, mul_zero]
        rw [hzero_vec]
        unfold matNormSq matInner; simp
      exact integral_eq_zero_of_ae hgrad0
  have hKR := ker_eq_span_ones_range_eq_V0 hSym hPos hKer
  exact ⟨hSym, hPos, hKer, hKR.1, hKR.2⟩

/-- Same properties for the weighted stationary-mobility conductance matrix `C_{σ(ρbar)}`. -/
theorem theorem1_weighted_conductance_properties {M : ℕ} {Ω : Set E3}
    {A B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax bMin bMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (WB : WeightedHarmonicBasisOT1 E B bMin bMax) :
    let CB := conductanceMatrix Ω B WB.ψBasis
    (∀ a b : Fin M, CB a b = CB b a) ∧
    (∀ α : Fin M → ℝ, 0 ≤ matNormSq CB α) ∧
    (∀ α : Fin M → ℝ, matNormSq CB α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c) ∧
    (∀ α : Fin M → ℝ, CB.mulVec α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c) ∧
    (∀ q : Fin M → ℝ, (∃ α : Fin M → ℝ, CB.mulVec α = q) ↔ IsZeroSum q) := by
  intro CB
  have hSym : ∀ a b : Fin M, CB a b = CB b a := by
    intro a b
    unfold CB conductanceMatrix
    refine integral_congr_ae ?_
    filter_upwards [WB.hB.2.2.2] with x hx
    exact matInner_symm hx.2.2.1 _ _
  have hPos : ∀ α : Fin M → ℝ, 0 ≤ matNormSq CB α := by
    intro α
    rw [conductanceMatrix_quadForm WB.hB WB.ψBasis α]
    refine integral_nonneg_of_ae ?_
    filter_upwards [WB.hB.2.2.2] with x hx
    exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
  have hKer : ∀ α : Fin M → ℝ, matNormSq CB α = 0 ↔ ∃ c : ℝ, ∀ a : Fin M, α a = c := by
    intro α
    rw [conductanceMatrix_quadForm WB.hB WB.ψBasis α]
    constructor
    · intro hzero
      set φ := weakH1LinearComb WB.ψBasis α
      have hint_quad : Integrable (fun x => matNormSq (B x) (φ.grad x)) (volume.restrict Ω) :=
        integrable_matInner_of_elliptic WB.hB φ.memLp_grad φ.memLp_grad
      have hnn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ matNormSq (B x) (φ.grad x) := by
        filter_upwards [WB.hB.2.2.2] with x hx
        exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
      have hae0 : ∀ᵐ x ∂volume.restrict Ω, matNormSq (B x) (φ.grad x) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn hint_quad).mp hzero
      have hgrad0 : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = 0 := by
        filter_upwards [hae0, WB.hB.2.2.2] with x hx0 hxB
        have h1 : bMin * vecNormSq (φ.grad x) ≤ 0 := by linarith [(hxB.2.2.2 (φ.grad x)).1]
        have h2 : vecNormSq (φ.grad x) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right h1 WB.hB.1) (vecNormSq_nonneg _)
        have h3 := (vecNormSq_eq_zero_iff (φ.grad x)).mp h2
        intro i; exact congr_fun h3 i
      have htr : E.HasPortTrace φ α := by
        have hlin := E.HasPortTrace_linearComb WB.ψBasis stdBasis α φ WB.ψBasis_trace
          (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun _ _ => rfl))
        have hα_eq : (fun b : Fin M => ∑ a : Fin M, α a * stdBasis a b) = α := by
          funext b; unfold stdBasis; simp
        rwa [hα_eq] at hlin
      exact E.connected_const_trace φ α htr hgrad0
    · rintro ⟨c, hc⟩
      have hgrad0 : ∀ᵐ x ∂volume.restrict Ω,
          matNormSq (B x) ((weakH1LinearComb WB.ψBasis α).grad x) = 0 := by
        filter_upwards [WB.ψBasis_grad_sum_zero] with x hx
        have hzero_vec : (weakH1LinearComb WB.ψBasis α).grad x = 0 := by
          funext i
          dsimp [weakH1LinearComb]
          have h1 : (∑ a : Fin M, α a * (WB.ψBasis a).grad x i) =
              c * (∑ a : Fin M, (WB.ψBasis a).grad x i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => by rw [hc a])
          rw [h1, hx i, mul_zero]
        rw [hzero_vec]
        unfold matNormSq matInner; simp
      exact integral_eq_zero_of_ae hgrad0
  have hKR := ker_eq_span_ones_range_eq_V0 hSym hPos hKer
  exact ⟨hSym, hPos, hKer, hKR.1, hKR.2⟩

/-- **Theorem 1(1) (Zero-sum conservation, stationary profile range, and exact stationary flux).** -/
theorem theorem1_part1_conservation_and_stationary {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax T : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (j : ℝ → E3 → Fin 3 → ℝ)
    (hj_space : ∀ t : ℝ, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hj_time : ∀ a : Fin M,
      Integrable (fun t : ℝ => ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x))
        (volume.restrict (Set.Ioc 0 T)))
    (kBar : Fin M → ℝ) (kMin kMax : ℝ)
    (hk_bounds : ∀ a : Fin M, kMin ≤ kBar a ∧ kBar a ≤ kMax) :
    let Kbar := weakH1LinearComb E.hBasis kBar
    let Jbar : E3 → Fin 3 → ℝ := fun x i => -(matMulVec (A x) (Kbar.grad x) i)
    let Qbar : Fin M → ℝ := qBulkStatic Ω E.hBasis Jbar
    IsZeroSum (qBulkTraj T Ω E.hBasis j) ∧
    (∀ᵐ x ∂volume.restrict Ω, kMin ≤ Kbar.val x ∧ Kbar.val x ≤ kMax) ∧
    (∀ a : Fin M, Qbar a = -((conductanceMatrix Ω A E.hBasis).mulVec kBar a)) ∧
    IsZeroSum Qbar := by
  intro Kbar Jbar Qbar
  have hQbulk_zero : IsZeroSum (qBulkTraj T Ω E.hBasis j) := by
    unfold IsZeroSum qBulkTraj
    rw [← Finset.mul_sum, ← integral_finset_sum Finset.univ (fun a _ => hj_time a)]
    have hinner0 : ∀ t : ℝ, (∑ a : Fin M, ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) = 0 := by
      intro t
      rw [← integral_finset_sum Finset.univ (fun a _ =>
        integrable_vecDot_of_memLp (E.hBasis a).memLp_grad (hj_space t))]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [E.hBasis_grad_sum_zero] with x hx
      unfold vecDot
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [← Finset.sum_mul, hx i, zero_mul]
    simp [hinner0]
  have hKbar_bounds : ∀ᵐ x ∂volume.restrict Ω, kMin ≤ Kbar.val x ∧ Kbar.val x ≤ kMax := by
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ a : Fin M, 0 ≤ (E.hBasis a).val x :=
      ae_all_iff.mpr (fun a => (E.hBasis_bounds a).mono (fun _ h => h.1))
    filter_upwards [hall, E.hBasis_sum_one] with x hnn hsum
    dsimp [Kbar, weakH1LinearComb]
    constructor
    · calc kMin = kMin * (∑ a : Fin M, (E.hBasis a).val x) := by rw [hsum, mul_one]
        _ = ∑ a : Fin M, kMin * (E.hBasis a).val x := Finset.mul_sum _ _ _
        _ ≤ ∑ a : Fin M, kBar a * (E.hBasis a).val x :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hk_bounds a).1 (hnn a))
    · calc ∑ a : Fin M, kBar a * (E.hBasis a).val x
          ≤ ∑ a : Fin M, kMax * (E.hBasis a).val x :=
            Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hk_bounds a).2 (hnn a))
        _ = kMax * (∑ a : Fin M, (E.hBasis a).val x) := (Finset.mul_sum _ _ _).symm
        _ = kMax := by rw [hsum, mul_one]
  have hQbar_eq : ∀ a : Fin M, Qbar a = -((conductanceMatrix Ω A E.hBasis).mulVec kBar a) :=
    fun a => stationary_flux_eq_neg_mulVec E.hA E.hBasis kBar a
  have hQbar_V0 : IsZeroSum Qbar := by
    have hRan := (theorem1_conductance_properties E).2.2.2.2
    refine (hRan Qbar).mp ⟨fun b => -kBar b, ?_⟩
    funext a
    rw [hQbar_eq a]
    unfold Matrix.mulVec dotProduct
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  exact ⟨hQbulk_zero, hKbar_bounds, hQbar_eq, hQbar_V0⟩

/-! ## 3. Theorem 1(2): Trajectory-Wide Kirchhoff–Maxwell Lower Bound -/

/-- **Theorem 1(2) (Trajectory-wide Kirchhoff–Maxwell lower bound, bounded mobility `σ ≤ σ_max`).**
For any `T > 0`, bounded mobility `0 < σ(ρ) ≤ σ_max`, and admissible trajectory `(ρ, Kρ, j)`
with `Kρ(t) - Kbar ∈ H¹_{Γ_D}(Ω)` for every `t ∈ (0, T]`,
`(1/(4 σ_max)) (Q^{bulk} - Qbar)ᵀ C_A⁺ (Q^{bulk} - Qbar) ≤ mftActionRate T Ω σ A ρ Kρ j`. -/
theorem theorem1_part2_maxwell_lower_bound {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax T σmax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (hT : 0 < T) (hσmax : 0 < σmax)
    (σ : ℝ → ℝ) (kBar : Fin M → ℝ)
    (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ)
    (hσ_bnd : ∀ t ∈ Set.Ioc 0 T, ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρ t x) ∧ σ (ρ t x) ≤ σmax)
    (hj_space : ∀ t ∈ Set.Ioc 0 T, ∀ i : Fin 3, MemLp (fun x => j t x i) 2 (volume.restrict Ω))
    (hj_time : ∀ a : Fin M,
      Integrable (fun t : ℝ => ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x))
        (volume.restrict (Set.Ioc 0 T)))
    (hK_bc : ∀ t ∈ Set.Ioc 0 T, E.H1Zero (weakH1Sub (Kρ t) (weakH1LinearComb E.hBasis kBar)))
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
  intro CA Qbar Qbulk
  have hC := theorem1_conductance_properties E
  have hSym := hC.1
  have hPos := hC.2.1
  have hKer := hC.2.2.1
  have hRan := hC.2.2.2.2
  have hH : CA.IsHermitian := isHermitian_of_symm hSym
  set Kbar := weakH1LinearComb E.hBasis kBar
  -- Step 1: Nonlinear bulk-drift cancellation for every α and t ∈ (0, T]
  have hdrift_cancel : ∀ (α : Fin M → ℝ) (t : ℝ), t ∈ Set.Ioc 0 T →
      (∫ x in Ω, vecDot ((weakH1LinearComb E.hBasis α).grad x)
        (fun i => matMulVec (A x) ((Kρ t).grad x) i - matMulVec (A x) (Kbar.grad x) i)) = 0 := by
    intro α t ht
    set w := weakH1Sub (Kρ t) Kbar
    have hw : E.H1Zero w := hK_bc t ht
    have hpt : ∀ x : E3,
        vecDot ((weakH1LinearComb E.hBasis α).grad x)
          (fun i => matMulVec (A x) ((Kρ t).grad x) i - matMulVec (A x) (Kbar.grad x) i) =
        ∑ a : Fin M, α a * matInner (A x) ((E.hBasis a).grad x) (w.grad x) := by
      intro x
      unfold vecDot matMulVec matInner weakH1LinearComb w weakH1Sub
      calc ∑ i : Fin 3, (∑ a : Fin M, α a * (E.hBasis a).grad x i) *
              ((∑ j : Fin 3, A x i j * (Kρ t).grad x j) - (∑ j : Fin 3, A x i j * Kbar.grad x j))
          = ∑ i : Fin 3, ∑ a : Fin M, ∑ j : Fin 3,
              α a * ((E.hBasis a).grad x i * A x i j * ((Kρ t).grad x j - Kbar.grad x j)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ a : Fin M, α a * ∑ i : Fin 3, ∑ j : Fin 3,
              (E.hBasis a).grad x i * A x i j * ((Kρ t).grad x j - Kbar.grad x j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    simp_rw [hpt]
    rw [integral_finset_sum Finset.univ (fun a _ =>
      (integrable_matInner_of_elliptic E.hA (E.hBasis a).memLp_grad w.memLp_grad).const_mul (α a))]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [integral_const_mul]
    have hsym_eq : (∫ x in Ω, matInner (A x) ((E.hBasis a).grad x) (w.grad x)) =
        ∫ x in Ω, matInner (A x) (w.grad x) ((E.hBasis a).grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [E.hA.2.2.2] with x hx
      exact matInner_symm hx.2.2.1 _ _
    rw [hsym_eq, E.hBasis_harmonic a w hw, mul_zero]
  -- Step 2: Spatial slice Cauchy–Schwarz at each t ∈ (0, T] for any α
  have hslice_cs : ∀ (α : Fin M → ℝ) (t : ℝ), t ∈ Set.Ioc 0 T →
      ((∑ a : Fin M, α a * ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) - vecDot α Qbar) ^ 2 ≤
        σmax * matNormSq CA α *
          (∫ x in Ω, (σ (ρ t x))⁻¹ *
            matNormSq (A x)⁻¹ (fun i => j t x i + matMulVec (A x) ((Kρ t).grad x) i)) := by
    intro α t ht
    set φα := weakH1LinearComb E.hBasis α
    set R : E3 → Fin 3 → ℝ := fun x i => j t x i + matMulVec (A x) ((Kρ t).grad x) i
    have hmem_AKρ : ∀ i : Fin 3, MemLp (fun x => matMulVec (A x) ((Kρ t).grad x) i) 2 (volume.restrict Ω) :=
      memLp_matMulVec_of_elliptic E.hA (Kρ t).memLp_grad
    have hmem_AKbar : ∀ i : Fin 3, MemLp (fun x => matMulVec (A x) (Kbar.grad x) i) 2 (volume.restrict Ω) :=
      memLp_matMulVec_of_elliptic E.hA Kbar.memLp_grad
    have hmem_R : ∀ i : Fin 3, MemLp (fun x => R x i) 2 (volume.restrict Ω) :=
      fun i => (hj_space t ht i).add (hmem_AKρ i)
    have hsum_j : (∑ a : Fin M, α a * ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) =
        ∫ x in Ω, vecDot (φα.grad x) (j t x) := by
      have h1 : ∀ a : Fin M,
          α a * (∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) =
          ∫ x in Ω, α a * vecDot ((E.hBasis a).grad x) (j t x) :=
        fun a => (integral_const_mul _ _).symm
      simp_rw [h1]
      rw [← integral_finset_sum Finset.univ (fun a _ =>
        (integrable_vecDot_of_memLp (E.hBasis a).memLp_grad (hj_space t ht)).const_mul (α a))]
      congr 1; funext x
      unfold vecDot φα weakH1LinearComb
      calc ∑ a : Fin M, α a * ∑ i : Fin 3, (E.hBasis a).grad x i * j t x i
          = ∑ a : Fin M, ∑ i : Fin 3, (α a * (E.hBasis a).grad x i) * j t x i := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin 3, ∑ a : Fin M, (α a * (E.hBasis a).grad x i) * j t x i := Finset.sum_comm
        _ = ∑ i : Fin 3, (∑ a : Fin M, α a * (E.hBasis a).grad x i) * j t x i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    have hQbar_int : vecDot α Qbar =
        -(∫ x in Ω, vecDot (φα.grad x) (fun i => matMulVec (A x) (Kbar.grad x) i)) := by
      have h1 : ∀ a : Fin M, α a * Qbar a =
          -(∫ x in Ω, α a * vecDot ((E.hBasis a).grad x) (fun i => matMulVec (A x) (Kbar.grad x) i)) := by
        intro a
        have hst := stationary_flux_eq_neg_mulVec E.hA E.hBasis kBar a
        dsimp [Qbar]
        rw [← hst]
        unfold qBulkStatic
        have hneg : (fun x => vecDot ((E.hBasis a).grad x) (fun i => -(matMulVec (A x) (Kbar.grad x) i))) =
            fun x => -(vecDot ((E.hBasis a).grad x) (fun i => matMulVec (A x) (Kbar.grad x) i)) := by
          funext x; unfold vecDot; simp [mul_neg, Finset.sum_neg_distrib]
        rw [hneg, integral_neg, mul_neg, ← integral_const_mul]
      unfold vecDot
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      rw [← integral_finset_sum Finset.univ (fun a _ =>
        (integrable_vecDot_of_memLp (E.hBasis a).memLp_grad hmem_AKbar).const_mul (α a))]
      congr 1; funext x
      unfold vecDot φα weakH1LinearComb
      calc ∑ a : Fin M, α a * ∑ i : Fin 3, (E.hBasis a).grad x i * matMulVec (A x) (Kbar.grad x) i
          = ∑ a : Fin M, ∑ i : Fin 3,
              (α a * (E.hBasis a).grad x i) * matMulVec (A x) (Kbar.grad x) i := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin 3, ∑ a : Fin M,
              (α a * (E.hBasis a).grad x i) * matMulVec (A x) (Kbar.grad x) i := Finset.sum_comm
        _ = ∑ i : Fin 3, (∑ a : Fin M, α a * (E.hBasis a).grad x i) *
              matMulVec (A x) (Kbar.grad x) i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    have hLHS_eq :
        (∑ a : Fin M, α a * ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) - vecDot α Qbar =
        ∫ x in Ω, vecDot (φα.grad x) (R x) := by
      rw [hsum_j, hQbar_int, sub_neg_eq_add]
      have h0 := hdrift_cancel α t ht
      have hadd1 :
          (∫ x in Ω, vecDot (φα.grad x) (j t x)) +
          (∫ x in Ω, vecDot (φα.grad x) (fun i => matMulVec (A x) (Kbar.grad x) i)) +
          (∫ x in Ω, vecDot (φα.grad x)
            (fun i => matMulVec (A x) ((Kρ t).grad x) i - matMulVec (A x) (Kbar.grad x) i)) =
          ∫ x in Ω, vecDot (φα.grad x) (R x) := by
        have hint1 := integrable_vecDot_of_memLp φα.memLp_grad (hj_space t ht)
        have hint2 := integrable_vecDot_of_memLp φα.memLp_grad hmem_AKbar
        have hint3 : Integrable (fun x => vecDot (φα.grad x)
            (fun i => matMulVec (A x) ((Kρ t).grad x) i - matMulVec (A x) (Kbar.grad x) i))
            (volume.restrict Ω) :=
          integrable_vecDot_of_memLp φα.memLp_grad (fun i => (hmem_AKρ i).sub (hmem_AKbar i))
        have hint12 : Integrable (fun x => vecDot (φα.grad x) (j t x) +
            vecDot (φα.grad x) (matMulVec (A x) (Kbar.grad x))) (volume.restrict Ω) :=
          hint1.add hint2
        rw [← integral_add hint1 hint2, ← integral_add hint12 hint3]
        congr 1; funext x
        unfold vecDot R
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      linarith
    rw [hLHS_eq]
    have hcs_space := integral_sq_le_mul_integral
      (f := fun x => σmax * matNormSq (A x) (φα.grad x))
      (g := fun x => (σ (ρ t x))⁻¹ * matNormSq (A x)⁻¹ (R x))
      (h := fun x => vecDot (φα.grad x) (R x))
      ((integrable_matInner_of_elliptic E.hA φα.memLp_grad φα.memLp_grad).const_mul σmax)
      (hAct_space t ht)
      (integrable_vecDot_of_memLp φα.memLp_grad hmem_R)
      (by
        filter_upwards [E.hA.2.2.2] with x hx
        exact mul_nonneg hσmax.le (le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1))
      (by
        filter_upwards [E.hA.2.2.2, hσ_bnd t ht] with x hxA hxσ
        have hinv := hxA.inv_elliptic
        exact mul_nonneg (inv_nonneg.mpr hxσ.1.le)
          (le_trans (mul_nonneg hinv.1.le (vecNormSq_nonneg _)) (hinv.2.2.2 _).1))
      (by
        filter_upwards [E.hA.2.2.2, hσ_bnd t ht] with x hxA hxσ
        have hpt := dot_sq_le_matNormSq_mul_inv hxA (φα.grad x) (R x)
        have hratio : 1 ≤ σmax * (σ (ρ t x))⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hxσ.1]; exact hxσ.2
        have hinv := hxA.inv_elliptic
        have hnn1 : 0 ≤ matNormSq (A x) (φα.grad x) :=
          le_trans (mul_nonneg hxA.1.le (vecNormSq_nonneg _)) (hxA.2.2.2 _).1
        have hnn2 : 0 ≤ matNormSq (A x)⁻¹ (R x) :=
          le_trans (mul_nonneg hinv.1.le (vecNormSq_nonneg _)) (hinv.2.2.2 _).1
        calc (vecDot (φα.grad x) (R x)) ^ 2
            ≤ matNormSq (A x) (φα.grad x) * matNormSq (A x)⁻¹ (R x) := hpt
          _ = 1 * (matNormSq (A x) (φα.grad x) * matNormSq (A x)⁻¹ (R x)) := (one_mul _).symm
          _ ≤ (σmax * (σ (ρ t x))⁻¹) * (matNormSq (A x) (φα.grad x) * matNormSq (A x)⁻¹ (R x)) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg hnn1 hnn2)
          _ = (σmax * matNormSq (A x) (φα.grad x)) * ((σ (ρ t x))⁻¹ * matNormSq (A x)⁻¹ (R x)) := by ring)
    rw [integral_const_mul, ← conductanceMatrix_quadForm E.hA E.hBasis α] at hcs_space
    exact hcs_space
  -- Step 3: Time Cauchy–Schwarz on (0, T] for any α
  have htime_cs : ∀ α : Fin M → ℝ,
      (vecDot α (fun a => Qbulk a - Qbar a)) ^ 2 ≤
        (4 * σmax) * mftActionRate T Ω σ A ρ Kρ j * matNormSq CA α := by
    intro α
    set h_t : ℝ → ℝ := fun t =>
      (∑ a : Fin M, α a * ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) - vecDot α Qbar
    set g_t : ℝ → ℝ := fun t =>
      ∫ x in Ω, (σ (ρ t x))⁻¹ * matNormSq (A x)⁻¹ (fun i => j t x i + matMulVec (A x) ((Kρ t).grad x) i)
    have hh_int : Integrable h_t (volume.restrict (Set.Ioc 0 T)) :=
      (integrable_finset_sum Finset.univ (fun a _ => (hj_time a).const_mul (α a))).sub
        (integrable_const (vecDot α Qbar))
    have hvol : volume.real (Set.Ioc (0 : ℝ) T) = T := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
    have hhint_eq : (∫ t in Set.Ioc 0 T, h_t t) = T * vecDot α (fun a => Qbulk a - Qbar a) := by
      unfold h_t
      rw [integral_sub (integrable_finset_sum Finset.univ (fun a _ => (hj_time a).const_mul (α a)))
          (integrable_const _),
        integral_finset_sum Finset.univ (fun a _ => (hj_time a).const_mul (α a)),
        setIntegral_const, smul_eq_mul, hvol]
      have hterm : ∀ a : Fin M,
          (∫ t in Set.Ioc 0 T, α a * ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) =
          T * (α a * Qbulk a) := by
        intro a
        rw [integral_const_mul]
        unfold Qbulk qBulkTraj
        field_simp [hT.ne']
      simp_rw [hterm, ← Finset.mul_sum]
      unfold vecDot
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    have hcs_time := integral_sq_le_mul_integral
      (f := fun _ : ℝ => σmax * matNormSq CA α)
      (g := g_t)
      (h := h_t)
      (integrable_const _)
      hAct_time
      hh_int
      (Eventually.of_forall (fun _ => mul_nonneg hσmax.le (hPos α)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        refine integral_nonneg_of_ae ?_
        filter_upwards [E.hA.2.2.2, hσ_bnd t ht] with x hxA hxσ
        have hinv := hxA.inv_elliptic
        exact mul_nonneg (inv_nonneg.mpr hxσ.1.le)
          (le_trans (mul_nonneg hinv.1.le (vecNormSq_nonneg _)) (hinv.2.2.2 _).1))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hslice_cs α t ht)
    rw [hhint_eq, setIntegral_const, smul_eq_mul, hvol] at hcs_time
    have hLHS : (T * vecDot α (fun a => Qbulk a - Qbar a)) ^ 2 =
        T ^ 2 * (vecDot α (fun a => Qbulk a - Qbar a)) ^ 2 := by ring
    rw [hLHS] at hcs_time
    have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT.ne'
    have hdiv : (vecDot α (fun a => Qbulk a - Qbar a)) ^ 2 ≤
        ((T * (σmax * matNormSq CA α)) * ∫ t in Set.Ioc 0 T, g_t t) / T ^ 2 :=
      (le_div_iff₀' hT2).mpr hcs_time
    have hRHS_eq : ((T * (σmax * matNormSq CA α)) * ∫ t in Set.Ioc 0 T, g_t t) / T ^ 2 =
        (4 * σmax) * mftActionRate T Ω σ A ρ Kρ j * matNormSq CA α := by
      unfold mftActionRate g_t
      field_simp [hT.ne']
    rwa [hRHS_eq] at hdiv
  -- Step 4: Plug in α = C_A^+ (Q^{bulk} - Qbar)
  set ΔQ : Fin M → ℝ := fun a => Qbulk a - Qbar a
  have hQbulk_V0 : IsZeroSum Qbulk := by
    unfold IsZeroSum Qbulk qBulkTraj
    rw [← Finset.mul_sum, ← integral_finset_sum Finset.univ (fun a _ => hj_time a)]
    have hinner0 : ∀ t ∈ Set.Ioc 0 T,
        (∑ a : Fin M, ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) = 0 := by
      intro t ht
      rw [← integral_finset_sum Finset.univ (fun a _ =>
        integrable_vecDot_of_memLp (E.hBasis a).memLp_grad (hj_space t ht))]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [E.hBasis_grad_sum_zero] with x hx
      unfold vecDot
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [← Finset.sum_mul, hx i, zero_mul]
    have hae0 : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
        (∑ a : Fin M, ∫ x in Ω, vecDot ((E.hBasis a).grad x) (j t x)) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hinner0 t ht
    rw [integral_eq_zero_of_ae hae0, mul_zero]
  have hQbar_V0 : IsZeroSum Qbar := by
    refine (hRan Qbar).mp ⟨fun b => -kBar b, ?_⟩
    funext a; dsimp [Qbar]; unfold Matrix.mulVec dotProduct
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun b _ => by ring)
  have hΔQ_V0 : IsZeroSum ΔQ := by
    unfold IsZeroSum at hQbulk_V0 hQbar_V0 ⊢
    simp [ΔQ, Finset.sum_sub_distrib, hQbulk_V0, hQbar_V0]
  set α := (symmPinv CA).mulVec ΔQ
  have hCα : CA.mulVec α = ΔQ := symmPinv_mulVec_of_range hH ((hRan ΔQ).mpr hΔQ_V0)
  have hnorm_eq : matNormSq (symmPinv CA) ΔQ = matNormSq CA α := matNormSq_symmPinv_eq hH ΔQ
  have hdot_eq : vecDot α ΔQ = matNormSq CA α := by
    rw [matNormSq_eq_dotProduct, hCα]; rfl
  have hact_nn : 0 ≤ mftActionRate T Ω σ A ρ Kρ j := by
    unfold mftActionRate
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine integral_nonneg_of_ae ?_
    filter_upwards [E.hA.2.2.2, hσ_bnd t ht] with x hxA hxσ
    have hinv := hxA.inv_elliptic
    exact mul_nonneg (inv_nonneg.mpr hxσ.1.le)
      (le_trans (mul_nonneg hinv.1.le (vecNormSq_nonneg _)) (hinv.2.2.2 _).1)
  rw [hnorm_eq]
  by_cases h0 : matNormSq CA α = 0
  · rw [h0, mul_zero]; exact hact_nn
  · have hpos : 0 < matNormSq CA α := lt_of_le_of_ne (hPos α) (Ne.symm h0)
    have hcs := htime_cs α
    rw [hdot_eq] at hcs
    have h1 : matNormSq CA α ≤ (4 * σmax) * mftActionRate T Ω σ A ρ Kρ j := by nlinarith
    have h4σ : 0 < 4 * σmax := by linarith
    rw [one_div_mul_eq_div, div_le_iff₀ h4σ]
    linarith

/-! ## 4. Theorem 1(3): Stationary-Mobility Upper Bound, Covariance Floor, and TUR Domination -/

/-- **Theorem 1(3a) (Universal stationary-mobility static trial, no boundedness of `σ` needed).**
For any `Q ∈ V_0`, setting `β = C_{σ(ρbar)}⁺ (Q - Qbar)`, `φ_β = ∑ β_a ψ_a`, and
`j(x) = Jbar(x) + B(x) ∇φ_β(x)` yields a weakly divergence-free field in `H_{div,0}(Ω)` with
exact bulk flux `Q` and exact static action rate `(1/4) (Q - Qbar)ᵀ C_{σ(ρbar)}⁺ (Q - Qbar)`. -/
theorem theorem1_part3_stationary_trial {M : ℕ} {Ω : Set E3}
    {A B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax bMin bMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (WB : WeightedHarmonicBasisOT1 E B bMin bMax)
    (σ : ℝ → ℝ) (ρbar : E3 → ℝ) (kBar : Fin M → ℝ)
    (hB_def : ∀ᵐ x ∂volume.restrict Ω, 0 < σ (ρbar x) ∧ B x = σ (ρbar x) • A x)
    (Q : Fin M → ℝ) (hQ : IsZeroSum Q) :
    let CA := conductanceMatrix Ω A E.hBasis
    let CB := conductanceMatrix Ω B WB.ψBasis
    let Kbar := weakH1LinearComb E.hBasis kBar
    let Jbar : E3 → Fin 3 → ℝ := fun x i => -(matMulVec (A x) (Kbar.grad x) i)
    let Qbar : Fin M → ℝ := fun a => -(CA.mulVec kBar a)
    let β : Fin M → ℝ := (symmPinv CB).mulVec (fun a => Q a - Qbar a)
    let φβ := weakH1LinearComb WB.ψBasis β
    let jTrial : E3 → Fin 3 → ℝ := fun x i => Jbar x i + matMulVec (B x) (φβ.grad x) i
    IsWeakDivFreeNoFlux Ω E.H1Zero jTrial ∧
    (∀ a : Fin M, qBulkStatic Ω E.hBasis jTrial a = Q a) ∧
    mftActionStatic Ω σ A ρbar Kbar jTrial =
      (1 / 4) * matNormSq (symmPinv CB) (fun a => Q a - Qbar a) := by
  intro CA CB Kbar Jbar Qbar β φβ jTrial
  have hCA := theorem1_conductance_properties E
  have hCB := theorem1_weighted_conductance_properties E WB
  have hH_B : CB.IsHermitian := isHermitian_of_symm hCB.1
  have hQbar_V0 : IsZeroSum Qbar := by
    refine (hCA.2.2.2.2 Qbar).mp ⟨fun b => -kBar b, ?_⟩
    funext a; dsimp [Qbar]; unfold Matrix.mulVec dotProduct
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun b _ => by ring)
  have hΔQ_V0 : IsZeroSum (fun a => Q a - Qbar a) := by
    unfold IsZeroSum at hQ hQbar_V0 ⊢
    simp [Finset.sum_sub_distrib, hQ, hQbar_V0]
  have hCBβ : CB.mulVec β = fun a => Q a - Qbar a :=
    symmPinv_mulVec_of_range hH_B ((hCB.2.2.2.2 _).mpr hΔQ_V0)
  have hmem_Jbar : ∀ i : Fin 3, MemLp (fun x => Jbar x i) 2 (volume.restrict Ω) :=
    fun i => (memLp_matMulVec_of_elliptic E.hA Kbar.memLp_grad i).neg
  have hmem_Bφ : ∀ i : Fin 3, MemLp (fun x => matMulVec (B x) (φβ.grad x) i) 2 (volume.restrict Ω) :=
    memLp_matMulVec_of_elliptic WB.hB φβ.memLp_grad
  -- 1. Weakly divergence-free
  have hdiv : IsWeakDivFreeNoFlux Ω E.H1Zero jTrial := by
    refine ⟨fun i => (hmem_Jbar i).add (hmem_Bφ i), ?_⟩
    intro v hv
    have hsplit : (∫ x in Ω, vecDot (jTrial x) (v.grad x)) =
        (∫ x in Ω, vecDot (Jbar x) (v.grad x)) +
        (∫ x in Ω, vecDot (fun i => matMulVec (B x) (φβ.grad x) i) (v.grad x)) := by
      have hpt : ∀ x, vecDot (jTrial x) (v.grad x) =
          vecDot (Jbar x) (v.grad x) +
          vecDot (fun i => matMulVec (B x) (φβ.grad x) i) (v.grad x) :=
        fun x => vecDot_add_left _ _ _
      simp_rw [hpt]
      exact integral_add (integrable_vecDot_of_memLp hmem_Jbar v.memLp_grad)
        (integrable_vecDot_of_memLp hmem_Bφ v.memLp_grad)
    have h1 : (∫ x in Ω, vecDot (Jbar x) (v.grad x)) = 0 := by
      have hpt : ∀ x, vecDot (Jbar x) (v.grad x) =
          -(∑ a : Fin M, kBar a * matInner (A x) (v.grad x) ((E.hBasis a).grad x)) := by
        intro x
        unfold vecDot Jbar matMulVec matInner Kbar weakH1LinearComb
        simp only [neg_mul, Finset.sum_neg_distrib]
        congr 1
        calc ∑ i : Fin 3, (∑ j : Fin 3, A x i j * ∑ a : Fin M, kBar a * (E.hBasis a).grad x j) * v.grad x i
            = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin M,
                kBar a * (v.grad x i * A x i j * (E.hBasis a).grad x j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => by ring)
          _ = ∑ i : Fin 3, ∑ a : Fin M, ∑ j : Fin 3,
                kBar a * (v.grad x i * A x i j * (E.hBasis a).grad x j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = ∑ a : Fin M, ∑ i : Fin 3, ∑ j : Fin 3,
                kBar a * (v.grad x i * A x i j * (E.hBasis a).grad x j) := Finset.sum_comm
          _ = ∑ a : Fin M, kBar a * ∑ i : Fin 3, ∑ j : Fin 3,
                v.grad x i * A x i j * (E.hBasis a).grad x j := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
      simp_rw [hpt, integral_neg]
      rw [integral_finset_sum Finset.univ (fun a _ =>
        (integrable_matInner_of_elliptic E.hA v.memLp_grad (E.hBasis a).memLp_grad).const_mul (kBar a))]
      have h0 : (∑ a : Fin M, ∫ x in Ω, kBar a * matInner (A x) (v.grad x) ((E.hBasis a).grad x)) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => ?_)
        rw [integral_const_mul, E.hBasis_harmonic a v hv, mul_zero]
      rw [h0, neg_zero]
    have h2 : (∫ x in Ω, vecDot (fun i => matMulVec (B x) (φβ.grad x) i) (v.grad x)) = 0 := by
      have hpt : ∀ x, vecDot (fun i => matMulVec (B x) (φβ.grad x) i) (v.grad x) =
          ∑ a : Fin M, β a * matInner (B x) (v.grad x) ((WB.ψBasis a).grad x) := by
        intro x
        unfold vecDot matMulVec matInner φβ weakH1LinearComb
        calc ∑ i : Fin 3, (∑ j : Fin 3, B x i j * ∑ a : Fin M, β a * (WB.ψBasis a).grad x j) * v.grad x i
            = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin M,
                β a * (v.grad x i * B x i j * (WB.ψBasis a).grad x j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => by ring)
          _ = ∑ i : Fin 3, ∑ a : Fin M, ∑ j : Fin 3,
                β a * (v.grad x i * B x i j * (WB.ψBasis a).grad x j) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = ∑ a : Fin M, ∑ i : Fin 3, ∑ j : Fin 3,
                β a * (v.grad x i * B x i j * (WB.ψBasis a).grad x j) := Finset.sum_comm
          _ = ∑ a : Fin M, β a * ∑ i : Fin 3, ∑ j : Fin 3,
                v.grad x i * B x i j * (WB.ψBasis a).grad x j := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
      simp_rw [hpt]
      rw [integral_finset_sum Finset.univ (fun a _ =>
        (integrable_matInner_of_elliptic WB.hB v.memLp_grad (WB.ψBasis a).memLp_grad).const_mul (β a))]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [integral_const_mul, WB.ψBasis_harmonic a v hv, mul_zero]
    rw [hsplit, h1, h2, add_zero]
  -- 2. Exact bulk flux Q
  have hflux : ∀ a : Fin M, qBulkStatic Ω E.hBasis jTrial a = Q a := by
    intro a
    unfold qBulkStatic
    have hsplit : (∫ x in Ω, vecDot ((E.hBasis a).grad x) (jTrial x)) =
        (∫ x in Ω, vecDot ((E.hBasis a).grad x) (Jbar x)) +
        (∫ x in Ω, vecDot ((E.hBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i)) := by
      have hpt : ∀ x, vecDot ((E.hBasis a).grad x) (jTrial x) =
          vecDot ((E.hBasis a).grad x) (Jbar x) +
          vecDot ((E.hBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i) := by
        intro x; unfold vecDot jTrial
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
      simp_rw [hpt]
      exact integral_add (integrable_vecDot_of_memLp (E.hBasis a).memLp_grad hmem_Jbar)
        (integrable_vecDot_of_memLp (E.hBasis a).memLp_grad hmem_Bφ)
    have h1 : (∫ x in Ω, vecDot ((E.hBasis a).grad x) (Jbar x)) = Qbar a :=
      stationary_flux_eq_neg_mulVec E.hA E.hBasis kBar a
    -- Use h_a - ψ_a ∈ H1Zero and B-harmonicity of φ_β!
    have hdiff_zero : E.H1Zero (weakH1Sub (E.hBasis a) (WB.ψBasis a)) :=
      E.HasPortTrace_diff_zero (E.hBasis a) (WB.ψBasis a) _ (stdBasis a)
        (E.hBasis_trace a) (WB.ψBasis_trace a)
        (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun _ _ => rfl))
    have hdiff_orth :
        (∫ x in Ω, vecDot ((E.hBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i)) =
        ∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i) := by
      have hsub0 : (∫ x in Ω, vecDot ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x)
          (fun i => matMulVec (B x) (φβ.grad x) i)) = 0 := by
        have hpt : ∀ x, vecDot ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x)
              (fun i => matMulVec (B x) (φβ.grad x) i) =
            ∑ b : Fin M, β b * matInner (B x) ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x)
              ((WB.ψBasis b).grad x) := by
          intro x
          unfold vecDot matMulVec matInner φβ weakH1LinearComb
          calc ∑ i : Fin 3, (weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x i *
                  ∑ j : Fin 3, B x i j * ∑ b : Fin M, β b * (WB.ψBasis b).grad x j
              = ∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin M,
                  β b * ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x i * B x i j * (WB.ψBasis b).grad x j) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
            _ = ∑ i : Fin 3, ∑ b : Fin M, ∑ j : Fin 3,
                  β b * ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x i * B x i j * (WB.ψBasis b).grad x j) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
            _ = ∑ b : Fin M, ∑ i : Fin 3, ∑ j : Fin 3,
                  β b * ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x i * B x i j * (WB.ψBasis b).grad x j) :=
                Finset.sum_comm
            _ = ∑ b : Fin M, β b * ∑ i : Fin 3, ∑ j : Fin 3,
                  (weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x i * B x i j * (WB.ψBasis b).grad x j := by
                refine Finset.sum_congr rfl (fun b _ => ?_)
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
        simp_rw [hpt]
        rw [integral_finset_sum Finset.univ (fun b _ =>
          (integrable_matInner_of_elliptic WB.hB (weakH1Sub _ _).memLp_grad (WB.ψBasis b).memLp_grad).const_mul (β b))]
        refine Finset.sum_eq_zero (fun b _ => ?_)
        rw [integral_const_mul, WB.ψBasis_harmonic b _ hdiff_zero, mul_zero]
      have hsub_eq :
          (∫ x in Ω, vecDot ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x)
            (fun i => matMulVec (B x) (φβ.grad x) i)) =
          (∫ x in Ω, vecDot ((E.hBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i)) -
          (∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i)) := by
        have hpt : ∀ x, vecDot ((weakH1Sub (E.hBasis a) (WB.ψBasis a)).grad x)
              (fun i => matMulVec (B x) (φβ.grad x) i) =
            vecDot ((E.hBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i) -
            vecDot ((WB.ψBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i) := by
          intro x; unfold vecDot weakH1Sub
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
        simp_rw [hpt]
        exact integral_sub (integrable_vecDot_of_memLp (E.hBasis a).memLp_grad hmem_Bφ)
          (integrable_vecDot_of_memLp (WB.ψBasis a).memLp_grad hmem_Bφ)
      linarith
    have h2 : (∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i)) =
        CB.mulVec β a := by
      have hst := stationary_flux_eq_neg_mulVec WB.hB WB.ψBasis β a
      unfold qBulkStatic at hst
      dsimp only at hst
      have hneg : (fun x => vecDot ((WB.ψBasis a).grad x) (fun i => -(matMulVec (B x) (φβ.grad x) i))) =
          fun x => -(vecDot ((WB.ψBasis a).grad x) (fun i => matMulVec (B x) (φβ.grad x) i)) := by
        funext x; unfold vecDot; simp [mul_neg, Finset.sum_neg_distrib]
      change (∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (fun i => -(matMulVec (B x) (φβ.grad x) i))) =
          -((conductanceMatrix Ω B WB.ψBasis).mulVec β a) at hst
      rw [hneg, integral_neg] at hst
      dsimp [CB]
      linarith
    have hCBβa : CB.mulVec β a = Q a - Qbar a := congr_fun hCBβ a
    rw [hsplit, h1, hdiff_orth, h2, hCBβa]
    ring
  -- 3. Exact static action rate = (1/4) ΔQᵀ C_B⁺ ΔQ
  have hact : mftActionStatic Ω σ A ρbar Kbar jTrial =
      (1 / 4) * matNormSq (symmPinv CB) (fun a => Q a - Qbar a) := by
    unfold mftActionStatic
    rw [matNormSq_symmPinv_eq hH_B, conductanceMatrix_quadForm WB.hB WB.ψBasis β]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [E.hA.2.2.2, hB_def] with x hxA ⟨hσpos, hBx⟩
    have hvec : (fun i => jTrial x i + matMulVec (A x) (Kbar.grad x) i) =
        (B x).mulVec (φβ.grad x) := by
      funext i; dsimp [jTrial, Jbar]
      have : -matMulVec (A x) (Kbar.grad x) i + matMulVec (B x) (φβ.grad x) i +
          matMulVec (A x) (Kbar.grad x) i = matMulVec (B x) (φβ.grad x) i := by ring
      rw [this]; rfl
    rw [hvec, matNormSq_eq_dotProduct, matNormSq_eq_dotProduct]
    have hAinvB : (A x)⁻¹ * (B x) = σ (ρbar x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hBx, Matrix.mul_smul, hxA.inv_mul_self]
    have hmul : (A x)⁻¹.mulVec ((B x).mulVec (φβ.grad x)) = σ (ρbar x) • φβ.grad x := by
      rw [Matrix.mulVec_mulVec, hAinvB, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    change (σ (ρbar x))⁻¹ * (σ (ρbar x) * (φβ.grad x ⬝ᵥ (B x).mulVec (φβ.grad x))) =
      φβ.grad x ⬝ᵥ (B x).mulVec (φβ.grad x)
    field_simp [hσpos.ne']
  exact ⟨hdiv, hflux, hact⟩

/-- **Theorem 1(3b) (Rank-1 TUR domination & strict domination on `V_0 ∩ Qbar^⊥` for `M ≥ 3`).**
For `B(x) = σ(ρbar(x)) A(x)`, `C_B ⪰ Σdot_ss⁻¹ Qbar Qbarᵀ` whenever `Σdot_ss > 0`, and for
every nonzero `v ∈ V_0` orthogonal to `Qbar`, `0 < 2 (vᵀ C_B v)` while the rank-1 TUR gives `0`.
Moreover, whenever `M ≥ 3`, there exists a nonzero `v ∈ V_0 ∩ Qbar^⊥`. -/
theorem theorem1_part3_tur_domination {M : ℕ} {Ω : Set E3}
    {A B : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax bMin bMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (WB : WeightedHarmonicBasisOT1 E B bMin bMax)
    (kBar : Fin M → ℝ) :
    let CA := conductanceMatrix Ω A E.hBasis
    let CB := conductanceMatrix Ω B WB.ψBasis
    let Kbar := weakH1LinearComb E.hBasis kBar
    let Jbar : E3 → Fin 3 → ℝ := fun x i => -(matMulVec (A x) (Kbar.grad x) i)
    let Qbar : Fin M → ℝ := fun a => -(CA.mulVec kBar a)
    let epSS : ℝ := ∫ x in Ω, matNormSq (B x)⁻¹ (Jbar x)
    (0 ≤ epSS) ∧
    (∀ β : Fin M → ℝ, (vecDot β Qbar) ^ 2 ≤ matNormSq CB β * epSS) ∧
    (∀ (v : Fin M → ℝ), IsZeroSum v → v ≠ 0 → vecDot v Qbar = 0 →
      0 < matNormSq ((2 : ℝ) • CB) v) ∧
    (3 ≤ M → ∃ v : Fin M → ℝ, IsZeroSum v ∧ v ≠ 0 ∧ vecDot v Qbar = 0) := by
  intro CA CB Kbar Jbar Qbar epSS
  have hCB := theorem1_weighted_conductance_properties E WB
  have hmem_Jbar : ∀ i : Fin 3, MemLp (fun x => Jbar x i) 2 (volume.restrict Ω) :=
    fun i => (memLp_matMulVec_of_elliptic E.hA Kbar.memLp_grad i).neg
  have hBinv_ell : IsUniformlyEllipticField Ω (fun x => (B x)⁻¹) bMax⁻¹ bMin⁻¹ := by
    rcases WB.hB with ⟨hbmin, hble, hBmeas, hBae⟩
    have hbmax : 0 < bMax := lt_of_lt_of_le hbmin hble
    refine ⟨inv_pos.mpr hbmax, inv_anti₀ hbmin hble, ?_, ?_⟩
    · intro i j
      -- Entry of 3x3 inverse via adjugate / det is measurable from measurable entries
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
  have hepSS_nn : 0 ≤ epSS := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hBinv_ell.2.2.2] with x hx
    exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1
  -- 2. Cauchy–Schwarz TUR domination: (β · Qbar)^2 ≤ (βᵀ C_B β) epSS
  have hTUR : ∀ β : Fin M → ℝ, (vecDot β Qbar) ^ 2 ≤ matNormSq CB β * epSS := by
    intro β
    set φβ := weakH1LinearComb WB.ψBasis β
    have hdot_eq : vecDot β Qbar = ∫ x in Ω, vecDot (φβ.grad x) (Jbar x) := by
      have hdiff_zero : ∀ a : Fin M, E.H1Zero (weakH1Sub (WB.ψBasis a) (E.hBasis a)) := fun a =>
        E.HasPortTrace_diff_zero (WB.ψBasis a) (E.hBasis a) _ (stdBasis a)
          (WB.ψBasis_trace a) (E.hBasis_trace a)
          (Eventually.of_forall (fun _ => rfl)) (Eventually.of_forall (fun _ _ => rfl))
      have hQbar_ψ : ∀ a : Fin M, Qbar a = ∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (Jbar x) := by
        intro a
        have hst := stationary_flux_eq_neg_mulVec E.hA E.hBasis kBar a
        have hsub0 : (∫ x in Ω, vecDot ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x) (Jbar x)) = 0 := by
          have hpt : ∀ x, vecDot ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x) (Jbar x) =
              -(∑ b : Fin M, kBar b * matInner (A x) ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x)
                ((E.hBasis b).grad x)) := by
            intro x
            unfold vecDot Jbar matMulVec matInner Kbar weakH1LinearComb
            simp only [mul_neg, Finset.sum_neg_distrib]
            congr 1
            calc ∑ i : Fin 3, (weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x i *
                    ∑ j : Fin 3, A x i j * ∑ b : Fin M, kBar b * (E.hBasis b).grad x j
                = ∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin M,
                    kBar b * ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x i * A x i j * (E.hBasis b).grad x j) := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
              _ = ∑ i : Fin 3, ∑ b : Fin M, ∑ j : Fin 3,
                    kBar b * ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x i * A x i j * (E.hBasis b).grad x j) := by
                  refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
              _ = ∑ b : Fin M, ∑ i : Fin 3, ∑ j : Fin 3,
                    kBar b * ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x i * A x i j * (E.hBasis b).grad x j) :=
                  Finset.sum_comm
              _ = ∑ b : Fin M, kBar b * ∑ i : Fin 3, ∑ j : Fin 3,
                    (weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x i * A x i j * (E.hBasis b).grad x j := by
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
          simp_rw [hpt, integral_neg]
          rw [integral_finset_sum Finset.univ (fun b _ =>
            (integrable_matInner_of_elliptic E.hA (weakH1Sub _ _).memLp_grad (E.hBasis b).memLp_grad).const_mul (kBar b))]
          have h0 : (∑ b : Fin M, ∫ x in Ω, kBar b *
              matInner (A x) ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x) ((E.hBasis b).grad x)) = 0 := by
            refine Finset.sum_eq_zero (fun b _ => ?_)
            rw [integral_const_mul, E.hBasis_harmonic b _ (hdiff_zero a), mul_zero]
          rw [h0, neg_zero]
        have hsub_eq :
            (∫ x in Ω, vecDot ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x) (Jbar x)) =
            (∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (Jbar x)) -
            (∫ x in Ω, vecDot ((E.hBasis a).grad x) (Jbar x)) := by
          have hpt : ∀ x, vecDot ((weakH1Sub (WB.ψBasis a) (E.hBasis a)).grad x) (Jbar x) =
              vecDot ((WB.ψBasis a).grad x) (Jbar x) - vecDot ((E.hBasis a).grad x) (Jbar x) := by
            intro x; unfold vecDot weakH1Sub
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun i _ => by ring)
          simp_rw [hpt]
          exact integral_sub (integrable_vecDot_of_memLp (WB.ψBasis a).memLp_grad hmem_Jbar)
            (integrable_vecDot_of_memLp (E.hBasis a).memLp_grad hmem_Jbar)
        unfold qBulkStatic at hst
        dsimp [Qbar]
        linarith
      unfold vecDot
      simp_rw [hQbar_ψ]
      have hterm : ∀ a : Fin M,
          β a * (∫ x in Ω, vecDot ((WB.ψBasis a).grad x) (Jbar x)) =
          ∫ x in Ω, β a * vecDot ((WB.ψBasis a).grad x) (Jbar x) :=
        fun a => (integral_const_mul _ _).symm
      simp_rw [hterm]
      rw [← integral_finset_sum Finset.univ (fun a _ =>
        (integrable_vecDot_of_memLp (WB.ψBasis a).memLp_grad hmem_Jbar).const_mul (β a))]
      congr 1; funext x
      unfold vecDot φβ weakH1LinearComb
      calc ∑ a : Fin M, β a * ∑ i : Fin 3, (WB.ψBasis a).grad x i * Jbar x i
          = ∑ a : Fin M, ∑ i : Fin 3, (β a * (WB.ψBasis a).grad x i) * Jbar x i := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ i : Fin 3, ∑ a : Fin M, (β a * (WB.ψBasis a).grad x i) * Jbar x i := Finset.sum_comm
        _ = ∑ i : Fin 3, (∑ a : Fin M, β a * (WB.ψBasis a).grad x i) * Jbar x i := by
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    rw [hdot_eq, conductanceMatrix_quadForm WB.hB WB.ψBasis β]
    exact integral_sq_le_mul_integral
      (integrable_matInner_of_elliptic WB.hB φβ.memLp_grad φβ.memLp_grad)
      (integrable_matInner_of_elliptic hBinv_ell hmem_Jbar hmem_Jbar)
      (integrable_vecDot_of_memLp φβ.memLp_grad hmem_Jbar)
      (by
        filter_upwards [WB.hB.2.2.2] with x hx
        exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1)
      (by
        filter_upwards [hBinv_ell.2.2.2] with x hx
        exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.2 _).1)
      (by
        filter_upwards [WB.hB.2.2.2] with x hx
        exact dot_sq_le_matNormSq_mul_inv hx (φβ.grad x) (Jbar x))
  -- 3. Strict positivity of 2 C_B on V_0 \ {0}
  have hstrict : ∀ (v : Fin M → ℝ), IsZeroSum v → v ≠ 0 → vecDot v Qbar = 0 →
      0 < matNormSq ((2 : ℝ) • CB) v := by
    intro v hv_sum hv_ne _
    have htwo : matNormSq ((2 : ℝ) • CB) v = 2 * matNormSq CB v := by
      unfold matNormSq matInner
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Matrix.smul_apply]; ring
    rw [htwo]
    have hpos_v : 0 < matNormSq CB v := by
      refine lt_of_le_of_ne (hCB.2.1 v) ?_
      intro h0
      rcases (hCB.2.2.1 v).mp h0.symm with ⟨c, hc⟩
      have hM_ne : M ≠ 0 := by
        intro hM0; subst hM0; exact hv_ne (funext (fun i => Fin.elim0 i))
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM_ne)
      have hsum_c : (∑ a : Fin M, v a) = (M : ℝ) * c := by simp [hc]
      rw [hv_sum] at hsum_c
      have hc0 : c = 0 := (mul_eq_zero.mp hsum_c.symm).resolve_left hMpos.ne'
      exact hv_ne (funext (fun a => by rw [hc a, hc0]; rfl))
    linarith
  -- 4. Existence of nonzero v ∈ V_0 ∩ Qbar^⊥ whenever M ≥ 3
  have hexists : 3 ≤ M → ∃ v : Fin M → ℝ, IsZeroSum v ∧ v ≠ 0 ∧ vecDot v Qbar = 0 := by
    intro hM3
    let i0 : Fin M := ⟨0, by omega⟩
    let i1 : Fin M := ⟨1, by omega⟩
    let i2 : Fin M := ⟨2, by omega⟩
    -- Take linear combination of e_0 - e_1 and e_1 - e_2 orthogonal to Qbar!
    set a1 : ℝ := Qbar i0 - Qbar i1
    set a2 : ℝ := Qbar i1 - Qbar i2
    by_cases ha1 : a1 = 0
    · refine ⟨fun i => (if i = i0 then 1 else 0) - (if i = i1 then 1 else 0), ?_, ?_, ?_⟩
      · unfold IsZeroSum; simp [Finset.sum_sub_distrib]
      · intro h0
        have := congr_fun h0 i0
        have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        simp [hne] at this
      · unfold vecDot
        simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact ha1
    · refine ⟨fun i =>
          a2 * ((if i = i0 then 1 else 0) - (if i = i1 then 1 else 0)) -
          a1 * ((if i = i1 then 1 else 0) - (if i = i2 then 1 else 0)), ?_, ?_, ?_⟩
      · unfold IsZeroSum
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      · intro h0
        have := congr_fun h0 i2
        have h20 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
        have h21 : i2 ≠ i1 := by simp [i1, i2, Fin.ext_iff]
        simp [h20, h21] at this
        exact ha1 this
      · unfold vecDot
        have h1 : ∀ i : Fin M,
            (a2 * ((if i = i0 then (1 : ℝ) else 0) - (if i = i1 then 1 else 0)) -
              a1 * ((if i = i1 then 1 else 0) - (if i = i2 then 1 else 0))) * Qbar i =
            (if i = i0 then a2 * Qbar i else 0) - (if i = i1 then (a2 + a1) * Qbar i else 0) +
              (if i = i2 then a1 * Qbar i else 0) := by
          intro i; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        dsimp [a1, a2]; ring
  exact ⟨hepSS_nn, hTUR, hstrict, hexists⟩

/-! ## 5. Theorem 1(4): Exact `M ≥ 3` Breakdown of Single-Potential Harmonic Foliation -/

/-- **Theorem 1(4a) (Stationary-potential foliation realizes only `span{Qbar}`).** -/
theorem theorem1_part4a_stationary_foliation {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (kBar : Fin M → ℝ) (c : ℝ) :
    let CA := conductanceMatrix Ω A E.hBasis
    let Kbar := weakH1LinearComb E.hBasis kBar
    let Qbar : Fin M → ℝ := fun a => -(CA.mulVec kBar a)
    let jFol : E3 → Fin 3 → ℝ := fun x i => c * matMulVec (A x) (Kbar.grad x) i
    ∀ a : Fin M, qBulkStatic Ω E.hBasis jFol a = (-c) * Qbar a := by
  intro CA Kbar Qbar jFol a
  have hst := stationary_flux_eq_neg_mulVec E.hA E.hBasis kBar a
  unfold qBulkStatic at hst ⊢
  have hpt : ∀ x : E3, vecDot ((E.hBasis a).grad x) (jFol x) =
      (-c) * vecDot ((E.hBasis a).grad x) (fun i => -(matMulVec (A x) (Kbar.grad x) i)) := by
    intro x; unfold vecDot jFol
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  simp_rw [hpt]
  rw [integral_const_mul]
  dsimp only [Kbar] at hst ⊢
  rw [hst]

/-- **Theorem 1(4b) (General continuous `A`-harmonic foliation obstructions for `M ≥ 3`).**
If `φ` is `A`-harmonic with port traces `α`, `j = c A ∇φ` (`c ≠ 0`) achieves flux `Q`, and
`K ∘ F ∘ φ` has port traces `K ∘ ρbar` with `K` injective and `K ∘ F` continuous at each `α_a`:
(i) `F(α_a) = ρbar_a` for all `a`, and `α_a = ᾱ + c⁻¹ (C_A⁺ Q)_a`;
(ii) if `(C_A⁺ Q)_a = (C_A⁺ Q)_b` while `ρbar_a ≠ ρbar_b`, contradiction (no continuous `F`);
(iii) if `ρbar_a < ρbar_b < ρbar_c` and `F` is monotone (increasing or decreasing), then
`(C_A⁺ Q)_b` must lie strictly between `(C_A⁺ Q)_a` and `(C_A⁺ Q)_c`;
(iv) for `M ≥ 3`, the witness `α_Q = (1, -2, 1, 0, …)` with `Q = C_A α_Q ∈ V_0` lies in the
nonempty open failure cone where `(C_A⁺ Q)_1` lies strictly outside `[min, max]` of ports `0, 2`. -/
theorem theorem1_part4b_general_foliation_obstruction {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax c : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (hc : c ≠ 0)
    (φ KFφ : WeakH1 Ω) (Iρ : Set ℝ) (K F : ℝ → ℝ) (α ρbar Q : Fin M → ℝ)
    (hK_inj : Set.InjOn K Iρ)
    (hρbar_mem : ∀ a : Fin M, ρbar a ∈ Iρ)
    (hFα_mem : ∀ a : Fin M, F (α a) ∈ Iρ)
    (hφ_harm : IsWeakAHarmonic Ω E.H1Zero A φ)
    (hφ_tr : E.HasPortTrace φ α)
    (hKF_tr : E.HasPortTrace KFφ (fun a => K (ρbar a)))
    (hKF_val : ∀ᵐ x ∂volume.restrict Ω, KFφ.val x = K (F (φ.val x)))
    (hKF_cont : ∀ a : Fin M, ContinuousAt (fun s => K (F s)) (α a))
    (hflux : ∀ a : Fin M, qBulkStatic Ω E.hBasis (fun x i => c * matMulVec (A x) (φ.grad x) i) a = Q a) :
    let CA := conductanceMatrix Ω A E.hBasis
    let αQ : Fin M → ℝ := (symmPinv CA).mulVec Q
    (∀ a : Fin M, F (α a) = ρbar a) ∧
    (∃ cbar : ℝ, ∀ a : Fin M, α a = cbar + c⁻¹ * αQ a) ∧
    (∀ a b : Fin M, αQ a = αQ b → ρbar a = ρbar b) ∧
    ((Monotone F ∨ Antitone F) → ∀ a b d : Fin M,
      ρbar a < ρbar b → ρbar b < ρbar d →
      min (αQ a) (αQ d) < αQ b ∧ αQ b < max (αQ a) (αQ d)) := by
  intro CA αQ
  have hCA := theorem1_conductance_properties E
  -- Step 1: Lebesgue-point trace gives K(F(α_a)) = K(ρbar_a), hence F(α_a) = ρbar_a
  have hFα : ∀ a : Fin M, F (α a) = ρbar a := by
    intro a
    have hKeq := E.lebesgue_point_trace_comp φ KFφ (fun s => K (F s)) α (fun b => K (ρbar b))
      hφ_tr hKF_tr hKF_val hKF_cont a
    exact hK_inj (hFα_mem a) (hρbar_mem a) hKeq
  -- Step 2: Q = c C_A α, so α_a = cbar + c⁻¹ αQ_a
  have hQ_eq : Q = c • (CA.mulVec α) := by
    funext a
    rw [← hflux a]
    have hgrad_eq := E.harmonic_unique φ α hφ_harm hφ_tr
    have hst := stationary_flux_eq_neg_mulVec E.hA E.hBasis α a
    unfold qBulkStatic at hst ⊢
    have hcongr : (∫ x in Ω, vecDot ((E.hBasis a).grad x) (fun i => c * matMulVec (A x) (φ.grad x) i)) =
        (-c) * ∫ x in Ω, vecDot ((E.hBasis a).grad x)
          (fun i => -(matMulVec (A x) ((weakH1LinearComb E.hBasis α).grad x) i)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_eq] with x hx
      unfold vecDot matMulVec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [weakH1LinearComb]
      have hsum : (∑ j : Fin 3, A x i j * φ.grad x j) =
          ∑ j : Fin 3, A x i j * ∑ b : Fin M, α b * (E.hBasis b).grad x j :=
        Finset.sum_congr rfl (fun j _ => by rw [hx j])
      rw [hsum]; ring
    rw [hcongr, hst]
    dsimp [CA]
    change -c * -(CA.mulVec α a) = c * (CA.mulVec α a)
    ring
  have hα_aff : ∃ cbar : ℝ, ∀ a : Fin M, α a = cbar + c⁻¹ * αQ a := by
    by_cases hM : M = 0
    · subst hM; exact ⟨0, fun a => Fin.elim0 a⟩
    · have hcancel := symmPinv_mulVec_cancel_affine (Nat.pos_of_ne_zero hM)
        hCA.1 hCA.2.1 hCA.2.2.1 α
      rcases hcancel with ⟨cbar, hcbar⟩
      refine ⟨cbar, fun a => ?_⟩
      have hαQ_a : αQ a = c * ((symmPinv CA).mulVec (CA.mulVec α) a) := by
        dsimp [αQ]
        rw [hQ_eq, Matrix.mulVec_smul]; rfl
      rw [hαQ_a, hcbar a]
      field_simp [hc]
      ring
  -- Step 3: Equal-potential collision
  have hcoll : ∀ a b : Fin M, αQ a = αQ b → ρbar a = ρbar b := by
    intro a b hab
    rcases hα_aff with ⟨cbar, hcbar⟩
    have hαeq : α a = α b := by rw [hcbar a, hcbar b, hab]
    rw [← hFα a, ← hFα b, hαeq]
  -- Step 4: Monotone obstruction
  have hmono : (Monotone F ∨ Antitone F) → ∀ a b d : Fin M,
      ρbar a < ρbar b → ρbar b < ρbar d →
      min (αQ a) (αQ d) < αQ b ∧ αQ b < max (αQ a) (αQ d) := by
    intro hM a b d hab hbd
    rcases hα_aff with ⟨cbar, hcbar⟩
    have hα_between : min (α a) (α d) < α b ∧ α b < max (α a) (α d) := by
      rcases hM with hInc | hDec
      · have h1 : α a < α b := lt_of_not_ge (fun hge => not_lt_of_ge (hInc hge) (by rwa [hFα, hFα]))
        have h2 : α b < α d := lt_of_not_ge (fun hge => not_lt_of_ge (hInc hge) (by rwa [hFα, hFα]))
        exact ⟨lt_of_le_of_lt (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
      · have h1 : α b < α a := lt_of_not_ge (fun hge => not_lt_of_ge (hDec hge) (by rwa [hFα, hFα]))
        have h2 : α d < α b := lt_of_not_ge (fun hge => not_lt_of_ge (hDec hge) (by rwa [hFα, hFα]))
        exact ⟨lt_of_le_of_lt (min_le_right _ _) h2, lt_of_lt_of_le h1 (le_max_left _ _)⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hinv_neg : c⁻¹ < 0 := inv_lt_zero.mpr hc_neg
      have h1 : c⁻¹ * αQ d < c⁻¹ * αQ b ∨ c⁻¹ * αQ a < c⁻¹ * αQ b := by
        have := hα_between.1
        rw [hcbar a, hcbar b, hcbar d] at this
        rcases le_total (cbar + c⁻¹ * αQ a) (cbar + c⁻¹ * αQ d) with hle | hle
        · rw [min_eq_left hle] at this; exact Or.inr (by linarith)
        · rw [min_eq_right hle] at this; exact Or.inl (by linarith)
      have h2 : c⁻¹ * αQ b < c⁻¹ * αQ a ∨ c⁻¹ * αQ b < c⁻¹ * αQ d := by
        have := hα_between.2
        rw [hcbar a, hcbar b, hcbar d] at this
        rcases le_total (cbar + c⁻¹ * αQ a) (cbar + c⁻¹ * αQ d) with hle | hle
        · rw [max_eq_right hle] at this; exact Or.inr (by linarith)
        · rw [max_eq_left hle] at this; exact Or.inl (by linarith)
      constructor
      · rcases h2 with h2a | h2d
        · have : αQ a < αQ b := by nlinarith
          exact lt_of_le_of_lt (min_le_left _ _) this
        · have : αQ d < αQ b := by nlinarith
          exact lt_of_le_of_lt (min_le_right _ _) this
      · rcases h1 with h1d | h1a
        · have : αQ b < αQ d := by nlinarith
          exact lt_of_lt_of_le this (le_max_right _ _)
        · have : αQ b < αQ a := by nlinarith
          exact lt_of_lt_of_le this (le_max_left _ _)
    · have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc_pos
      have h1 : c⁻¹ * αQ a < c⁻¹ * αQ b ∨ c⁻¹ * αQ d < c⁻¹ * αQ b := by
        have := hα_between.1
        rw [hcbar a, hcbar b, hcbar d] at this
        rcases le_total (cbar + c⁻¹ * αQ a) (cbar + c⁻¹ * αQ d) with hle | hle
        · rw [min_eq_left hle] at this; exact Or.inl (by linarith)
        · rw [min_eq_right hle] at this; exact Or.inr (by linarith)
      have h2 : c⁻¹ * αQ b < c⁻¹ * αQ a ∨ c⁻¹ * αQ b < c⁻¹ * αQ d := by
        have := hα_between.2
        rw [hcbar a, hcbar b, hcbar d] at this
        rcases le_total (cbar + c⁻¹ * αQ a) (cbar + c⁻¹ * αQ d) with hle | hle
        · rw [max_eq_right hle] at this; exact Or.inr (by linarith)
        · rw [max_eq_left hle] at this; exact Or.inl (by linarith)
      constructor
      · rcases h1 with h1a | h1d
        · have : αQ a < αQ b := by nlinarith
          exact lt_of_le_of_lt (min_le_left _ _) this
        · have : αQ d < αQ b := by nlinarith
          exact lt_of_le_of_lt (min_le_right _ _) this
      · rcases h2 with h2a | h2d
        · have : αQ b < αQ a := by nlinarith
          exact lt_of_lt_of_le this (le_max_left _ _)
        · have : αQ b < αQ d := by nlinarith
          exact lt_of_lt_of_le this (le_max_right _ _)
  exact ⟨hFα, hα_aff, hcoll, hmono⟩

/-- **Theorem 1(4b) Witness (Nonempty failure cone in `V_0` for `M ≥ 3`).**
For `M ≥ 3`, `α₀ = (1, -2, 1, 0, …)` yields `Q₀ = C_A α₀ ∈ V_0` with `(C_A⁺ Q₀)_1 < min((C_A⁺ Q₀)_0, (C_A⁺ Q₀)_2)`,
violating monotonicity for every ordered triple `ρbar_0 < ρbar_1 < ρbar_2`. -/
theorem theorem1_part4b_witness {M : ℕ} (hM : 3 ≤ M) {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax) :
    let CA := conductanceMatrix Ω A E.hBasis
    ∃ Q : Fin M → ℝ, IsZeroSum Q ∧
      (symmPinv CA).mulVec Q ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM⟩ <
        min ((symmPinv CA).mulVec Q ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM⟩)
          ((symmPinv CA).mulVec Q ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM⟩) := by
  intro CA
  have hCA := theorem1_conductance_properties E
  let α0 : Fin M → ℝ := fun i =>
    if i.val = 0 then 1 else if i.val = 1 then -2 else if i.val = 2 then 1 else 0
  refine ⟨CA.mulVec α0, (hCA.2.2.2.2 _).mp ⟨α0, rfl⟩, ?_⟩
  rcases symmPinv_mulVec_cancel_affine (by omega : 0 < M) hCA.1 hCA.2.1 hCA.2.2.1 α0 with ⟨cbar, hcbar⟩
  rw [hcbar ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM⟩,
    hcbar ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM⟩,
    hcbar ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM⟩]
  have h0 : α0 ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM⟩ = 1 := rfl
  have h1 : α0 ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM⟩ = -2 := rfl
  have h2 : α0 ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM⟩ = 1 := rfl
  rw [h0, h1, h2]
  simp only [min_self]
  linarith

end MFT3DLaws

end
