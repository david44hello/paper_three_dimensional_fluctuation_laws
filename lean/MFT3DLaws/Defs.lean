-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Core Definitions for Three-Dimensional Macroscopic Fluctuation Theory

The shared definitions and nine interfaces in groups OT-1 through OT-6 include cited results
and assumptions from the paper's own arguments. See the README for their uses.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff

/-! ## 1. Ambient Euclidean Spaces, Vectors, and Symmetric Elliptic Tensors -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Ed (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Three-dimensional Euclidean space `ℝ^3`. -/
abbrev E3 : Type := Ed 3

/-- Two-dimensional Euclidean space `ℝ^2`. -/
abbrev E2 : Type := Ed 2

/-- Standard dot product `u · v` on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm `|v|^2 = v · v` on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  vecDot v v

/-- Matrix-vector product `(M v)_i = ∑_j M_{ij} v_j`. -/
def matMulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin d, M i j * v j

/-- Real quadratic/bilinear pairing `uᵀ M v`. -/
def matInner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, u i * M i j * v j

/-- Real quadratic form `vᵀ M v` (a squared norm when `M` is symmetric positive definite). -/
def matNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  matInner M v v

/-- Three-dimensional cross product `a × b`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Standard basis vector `e_k` in `Fin d → ℝ`. -/
def stdBasis {d : ℕ} (k : Fin d) : Fin d → ℝ :=
  fun i => if i = k then (1 : ℝ) else 0

/-- Constant ones vector `1 ∈ ℝ^M`. -/
def onesVec (M : ℕ) : Fin M → ℝ := fun _ => (1 : ℝ)

/-- Zero-sum terminal-flux subspace `V_0 = {q ∈ ℝ^M : ∑_a q_a = 0}`. -/
def IsZeroSum {M : ℕ} (q : Fin M → ℝ) : Prop :=
  (∑ a : Fin M, q a) = 0

/-- Symmetric uniform ellipticity `lamMin I ⪯ M ⪯ lamMax I` with `0 < lamMin`. -/
def IsSymmElliptic {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (lamMin lamMax : ℝ) : Prop :=
  0 < lamMin ∧ lamMin ≤ lamMax ∧
  (∀ i j : Fin d, M i j = M j i) ∧
  ∀ ξ : Fin d → ℝ, lamMin * vecNormSq ξ ≤ matNormSq M ξ ∧ matNormSq M ξ ≤ lamMax * vecNormSq ξ

/-- Measurable uniformly elliptic tensor field `A ∈ L^∞(Ω; ℝ^{3×3}_sym)`. -/
def IsUniformlyEllipticField (Ω : Set E3) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (lamMin lamMax : ℝ) : Prop :=
  0 < lamMin ∧ lamMin ≤ lamMax ∧
  (∀ i j : Fin 3, Measurable (fun x : E3 => A x i j)) ∧
  ∀ᵐ x ∂volume.restrict Ω, IsSymmElliptic (A x) lamMin lamMax

/-- Loewner order `A ⪯ B` on symmetric `M × M` real matrices. -/
def LoewnerLe {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∀ v : Fin M → ℝ, matNormSq A v ≤ matNormSq B v

/-- Symmetric Moore–Penrose pseudoinverse of a real Hermitian matrix `C`, defined spectrally.
For non-Hermitian inputs it falls back to `0`; all theorems apply it only to symmetric PSD matrices. -/
def symmPinv {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  if hC : C.IsHermitian then
    let U : Matrix (Fin M) (Fin M) ℝ := (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
    let D : Matrix (Fin M) (Fin M) ℝ :=
      Matrix.diagonal (fun i : Fin M =>
        if hC.eigenvalues i = 0 then (0 : ℝ) else (hC.eigenvalues i)⁻¹)
    U * D * star U
  else 0

/-! ## 2. Genuine Distributional Weak Gradients and `H¹(Ω)` Spaces -/

/-- Genuine distributional weak gradient `∇u = g` on `Ω ⊆ ℝ^d` against `C_c^∞(Ω)` test functions. -/
def HasWeakGrad {d : ℕ} (Ω : Set (Ed d)) (u : Ed d → ℝ) (g : Ed d → Fin d → ℝ) : Prop :=
  ∀ (i : Fin d) (φ : Ed d → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x i * φ x)

/-- Real Sobolev function `u ∈ H¹(Ω)` bundled with its distributional weak gradient. -/
structure WeakH1 {d : ℕ} (Ω : Set (Ed d)) where
  val : Ed d → ℝ
  grad : Ed d → Fin d → ℝ
  memLp_val : MemLp val 2 (volume.restrict Ω)
  memLp_grad : ∀ i : Fin d, MemLp (fun x => grad x i) 2 (volume.restrict Ω)
  hasGrad : HasWeakGrad Ω val grad

/-- Weakly divergence-free fields with zero normal flux on insulating walls `Γ_0`:
`H_{div,0}(Ω) = {u ∈ L²(Ω; ℝ³) : ∫_Ω u · ∇φ = 0 ∀ φ ∈ H¹_{Γ_D}(Ω)}`. -/
def IsWeakDivFreeNoFlux (Ω : Set E3) (H1Zero : WeakH1 Ω → Prop)
    (u : E3 → Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict Ω)) ∧
  ∀ v : WeakH1 Ω, H1Zero v → (∫ x in Ω, vecDot (u x) (v.grad x)) = 0

/-- Weak `A`-harmonicity `∇ · (A ∇ h) = 0` in `Ω`, `(A ∇ h) · n = 0` on `Γ_0`. -/
def IsWeakAHarmonic (Ω : Set E3) (H1Zero : WeakH1 Ω → Prop)
    (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (h : WeakH1 Ω) : Prop :=
  ∀ v : WeakH1 Ω, H1Zero v → (∫ x in Ω, matInner (A x) (v.grad x) (h.grad x)) = 0

/-- `M × M` Maxwell conductance matrix `(C_A)_{ab} = ∫_Ω ∇h_a · A ∇h_b d³x`. -/
def conductanceMatrix {M : ℕ} (Ω : Set E3) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (h : Fin M → WeakH1 Ω) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b => ∫ x in Ω, matInner (A x) ((h a).grad x) ((h b).grad x)

/-- Bulk-harmonic-weighted terminal flux for a static current `j`. -/
def qBulkStatic {M : ℕ} (Ω : Set E3) (h : Fin M → WeakH1 Ω)
    (j : E3 → Fin 3 → ℝ) (a : Fin M) : ℝ :=
  ∫ x in Ω, vecDot ((h a).grad x) (j x)

/-- Bulk-harmonic-weighted terminal flux for a space-time current `j` on `[0, T]` (`eq. (3.1)`). -/
def qBulkTraj {M : ℕ} (T : ℝ) (Ω : Set E3) (h : Fin M → WeakH1 Ω)
    (j : ℝ → E3 → Fin 3 → ℝ) (a : Fin M) : ℝ :=
  (1 / T) * ∫ t in Set.Ioc 0 T, (∫ x in Ω, vecDot ((h a).grad x) (j t x))

/-- Canonical static MFT action rate `(1/4) ∫_Ω σ(ρ)^{-1} |j + A ∇K(ρ)|²_{A⁻¹} d³x`
for factorized zero-field transport `D = D(ρ) A`, `σ = σ(ρ) A`. -/
def mftActionStatic (Ω : Set E3) (σ : ℝ → ℝ) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (ρ : E3 → ℝ) (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ) : ℝ :=
  (1 / 4) * ∫ x in Ω,
    (σ (ρ x))⁻¹ * matNormSq (A x)⁻¹ (fun i => j x i + matMulVec (A x) (Kρ.grad x) i)

/-- Canonical time-dependent MFT action rate `(1/(4T)) ∫_0^T ∫_Ω σ(ρ)^{-1} |j + A ∇K(ρ)|²_{A⁻¹} d³x dt`. -/
def mftActionRate (T : ℝ) (Ω : Set E3) (σ : ℝ → ℝ) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (ρ : ℝ → E3 → ℝ) (Kρ : ℝ → WeakH1 Ω) (j : ℝ → E3 → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
    (∫ x in Ω,
      (σ (ρ t x))⁻¹ * matNormSq (A x)⁻¹ (fun i => j t x i + matMulVec (A x) ((Kρ t).grad x) i))

/-- Canonical static MFT action rate for non-proportional factorized media
`D = D(ρ) A_D`, `σ = σ(ρ) A_σ`, `E ≡ 0` (Theorem 4). -/
def mftActionAnisoStatic (Ω : Set E3) (σ : ℝ → ℝ)
    (A_D A_σ : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (ρ : E3 → ℝ) (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ) : ℝ :=
  (1 / 4) * ∫ x in Ω,
    (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)

/-- General-tensor static/trajectory MFT action rate `(1/(4T)) ∫_0^T ∫_Ω (j - J_hyd)ᵀ B^{-1} (j - J_hyd)`
(Theorem 3). -/
def mftActionGeneralRate (T : ℝ) (Ω : Set E3)
    (B : ℝ → E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Jhyd j : ℝ → E3 → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
    (∫ x in Ω, matNormSq (B t x)⁻¹ (fun i => j t x i - Jhyd t x i))

/-- Scaled cumulant generating function (Legendre–Fenchel dual) on `V_0 ⊂ ℝ^M`, taking values
in `EReal` so unbounded duals evaluate to `⊤` rather than defaulting to `0`. -/
def scgfV0 {M : ℕ} (Φ : (Fin M → ℝ) → ℝ) (lam : Fin M → ℝ) : EReal :=
  ⨆ (q : Fin M → ℝ) (_ : IsZeroSum q), ((vecDot lam q - Φ q : ℝ) : EReal)

/-- Scaled cumulant generating function (Legendre–Fenchel dual) on `ℝ^d`, taking values in `EReal`. -/
def scgfVec {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (h : Fin d → ℝ) : EReal :=
  ⨆ (m : Fin d → ℝ), ((vecDot h m - Φ m : ℝ) : EReal)

/-- Scalar scaled cumulant generating function (Legendre–Fenchel dual) on `ℝ`, taking values in `EReal`. -/
def scgfScalar (Φ : ℝ → ℝ) (lam : ℝ) : EReal :=
  ⨆ (q : ℝ), ((lam * q - Φ q : ℝ) : EReal)

/-- Second-order directional Taylor expansion of `μ : (Fin d → ℝ) → ℝ` at `0` with gradient `g`
and symmetric Hessian `Cov`: `μ(0) = 0`, `(μ(t v) - t (v · g)) / t^2 → (1/2) vᵀ Cov v` as `t → 0`
(`t ≠ 0`), and `Cov` is symmetric. -/
def HasHessianAtZero {d : ℕ} (μ : (Fin d → ℝ) → ℝ) (g : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  μ 0 = 0 ∧
  (∀ v : Fin d → ℝ,
    Tendsto (fun t : ℝ => (μ (t • v) - t * vecDot v g) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 2) * matNormSq Cov v))) ∧
  (∀ i j : Fin d, Cov i j = Cov j i)

/-! ## 3. Inputs from the literature and the paper (OT-1 through OT-6) -/

/-- **OT-1 (Elliptic solvability, weak maximum principle & trace structure on a multi-terminal
Lipschitz domain; Evans 2010 §6.2.1, Gilbarg–Trudinger 2001 Thm 8.1, Evans–Gariepy 2015 Thm 5.7).**
The port trace laws, harmonic representation, partition of unity and trace composition
are supplied here. This includes the applications developed in the paper, in addition
to the cited background results. -/
structure MultiTerminalEllipticOT1 (M : ℕ) (Ω : Set E3)
    (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (lamMin lamMax : ℝ) where
  hΩ_meas : MeasurableSet Ω
  hΩ_vol_pos : 0 < volume.real Ω
  hA : IsUniformlyEllipticField Ω A lamMin lamMax
  /-- Membership in `H¹_{Γ_D}(Ω)` (functions with vanishing trace on all ports `Γ_1, …, Γ_M`). -/
  H1Zero : WeakH1 Ω → Prop
  /-- Closure of `H¹_{Γ_D}(Ω)` under linear combinations of weak `H¹` representatives. -/
  H1Zero_linear : ∀ (c₁ c₂ : ℝ) (u₁ u₂ w : WeakH1 Ω),
    H1Zero u₁ → H1Zero u₂ →
    (∀ᵐ x ∂volume.restrict Ω, w.val x = c₁ * u₁.val x + c₂ * u₂.val x) →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, w.grad x i = c₁ * u₁.grad x i + c₂ * u₂.grad x i) →
    H1Zero w
  /-- Trace matching on ports: `HasPortTrace u α` means `tr(u)|_{Γ_a} = α_a` for all `a`. -/
  HasPortTrace : WeakH1 Ω → (Fin M → ℝ) → Prop
  HasPortTrace_diff_zero : ∀ (u v w : WeakH1 Ω) (α : Fin M → ℝ),
    HasPortTrace u α → HasPortTrace v α →
    (∀ᵐ x ∂volume.restrict Ω, w.val x = u.val x - v.val x) →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, w.grad x i = u.grad x i - v.grad x i) →
    H1Zero w
  /-- Linearity of the Sobolev boundary trace operator on finite linear combinations. -/
  HasPortTrace_linearComb : ∀ (u : Fin M → WeakH1 Ω) (α : Fin M → Fin M → ℝ)
    (c : Fin M → ℝ) (w : WeakH1 Ω),
    (∀ a : Fin M, HasPortTrace (u a) (α a)) →
    (∀ᵐ x ∂volume.restrict Ω, w.val x = ∑ a : Fin M, c a * (u a).val x) →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, w.grad x i = ∑ a : Fin M, c a * (u a).grad x i) →
    HasPortTrace w (fun b => ∑ a : Fin M, c a * α a b)
  /-- Connectedness + positive port surface measure: a zero-gradient `H¹` function with port
  traces `α` has constant port traces `α_a = c`. -/
  connected_const_trace : ∀ (φ : WeakH1 Ω) (α : Fin M → ℝ),
    HasPortTrace φ α →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = 0) →
    ∃ c : ℝ, ∀ a : Fin M, α a = c
  /-- Unique weak `A`-harmonic basis `h_a ∈ H¹(Ω)` with `tr(h_a)|_{Γ_b} = δ_{ab}` (OT-1). -/
  hBasis : Fin M → WeakH1 Ω
  hBasis_harmonic : ∀ a : Fin M, IsWeakAHarmonic Ω H1Zero A (hBasis a)
  hBasis_trace : ∀ a : Fin M, HasPortTrace (hBasis a) (stdBasis a)
  hBasis_bounds : ∀ a : Fin M, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (hBasis a).val x ∧ (hBasis a).val x ≤ 1
  hBasis_sum_one : ∀ᵐ x ∂volume.restrict Ω, (∑ a : Fin M, (hBasis a).val x) = 1
  hBasis_grad_sum_zero : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, (∑ a : Fin M, (hBasis a).grad x i) = 0
  /-- Uniqueness of weak `A`-harmonic functions with given constant port traces `α`. -/
  harmonic_unique : ∀ (φ : WeakH1 Ω) (α : Fin M → ℝ),
    IsWeakAHarmonic Ω H1Zero A φ → HasPortTrace φ α →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = ∑ a : Fin M, α a * (hBasis a).grad x i)
  /-- Lebesgue-point trace composition (Evans–Gariepy 2015 Thm 5.7): if `φ ∈ H¹(Ω)` has port
  trace `α_a`, `G` is continuous at each `α_a`, and `G ∘ φ ∈ H¹(Ω)` has port trace `β_a`, then
  `G(α_a) = β_a`. -/
  lebesgue_point_trace_comp : ∀ (φ Gφ : WeakH1 Ω) (G : ℝ → ℝ) (α β : Fin M → ℝ),
    HasPortTrace φ α → HasPortTrace Gφ β →
    (∀ᵐ x ∂volume.restrict Ω, Gφ.val x = G (φ.val x)) →
    (∀ a : Fin M, ContinuousAt G (α a)) →
    ∀ a : Fin M, G (α a) = β a

/-- **OT-1b (Weighted elliptic basis `ψ_a` for stationary mobility `B = σ(ρbar) A`).** -/
structure WeightedHarmonicBasisOT1 {M : ℕ} {Ω : Set E3}
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {lamMin lamMax : ℝ}
    (E : MultiTerminalEllipticOT1 M Ω A lamMin lamMax)
    (B : E3 → Matrix (Fin 3) (Fin 3) ℝ) (bMin bMax : ℝ) where
  hB : IsUniformlyEllipticField Ω B bMin bMax
  ψBasis : Fin M → WeakH1 Ω
  ψBasis_harmonic : ∀ a : Fin M, IsWeakAHarmonic Ω E.H1Zero B (ψBasis a)
  ψBasis_trace : ∀ a : Fin M, E.HasPortTrace (ψBasis a) (stdBasis a)
  ψBasis_grad_sum_zero : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, (∑ a : Fin M, (ψBasis a).grad x i) = 0

/-- Fixed solenoidal zero-port-flux subspace `S_0 = {u ∈ H_{div,0}(Ω) : ∫_Ω ∇ψ_a · u = 0 ∀ a}`
(defined outside `WeightedHodgeOT2` so it is never an overridable structure field). -/
def IsSolenoidalZeroFlux {M : ℕ} (Ω : Set E3) (H1Zero : WeakH1 Ω → Prop)
    (ψBasis : Fin M → WeakH1 Ω) (u : E3 → Fin 3 → ℝ) : Prop :=
  IsWeakDivFreeNoFlux Ω H1Zero u ∧
    ∀ a : Fin M, (∫ x in Ω, vecDot ((ψBasis a).grad x) (u x)) = 0

/-- **OT-2 (Weighted 3-way Helmholtz–Hodge orthogonal decomposition; Girault–Raviart 1986 Ch. I,
Temam 2001 Ch. I §1.4).**
The weighted projection is supplied together with the paper's decomposition for divergence-free
fields and the membership of compactly supported curls in the zero-flux subspace. -/
structure WeightedHodgeOT2 (M : ℕ) (Ω : Set E3)
    (B : E3 → Matrix (Fin 3) (Fin 3) ℝ) (bMin bMax : ℝ) where
  hΩ_meas : MeasurableSet Ω
  hB : IsUniformlyEllipticField Ω B bMin bMax
  H1Zero : WeakH1 Ω → Prop
  ψBasis : Fin M → WeakH1 Ω
  ψBasis_harmonic : ∀ a : Fin M, IsWeakAHarmonic Ω H1Zero B (ψBasis a)
  /-- Orthogonal projection `Π_{S_0}` onto the fixed subspace `S_0` in `L²_{B⁻¹}`. -/
  projSol : (E3 → Fin 3 → ℝ) → (E3 → Fin 3 → ℝ)
  projSol_mem : ∀ u : E3 → Fin 3 → ℝ,
    (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) →
    IsSolenoidalZeroFlux Ω H1Zero ψBasis (projSol u)
  projSol_orth : ∀ (u w : E3 → Fin 3 → ℝ),
    (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) →
    IsSolenoidalZeroFlux Ω H1Zero ψBasis w →
    (∫ x in Ω, matInner (B x)⁻¹ (fun i => u x i - projSol u x i) (w x)) = 0
  /-- Every `u ∈ H_{div,0}(Ω)` decomposes as `u_harm + projSol u` with `u_harm = ∑ α_a B ∇ψ_a`
  and `u_harm ⊥_{B⁻¹} projSol u`. -/
  divFree_decomp : ∀ u : E3 → Fin 3 → ℝ,
    IsWeakDivFreeNoFlux Ω H1Zero u →
    ∃ α : Fin M → ℝ,
      (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
        u x i = (∑ a : Fin M, α a * matMulVec (B x) ((ψBasis a).grad x) i) + projSol u x i)
  /-- Every compactly supported smooth curl `∇ × (ξ n̂)` in `Ω` belongs to `S_0`. -/
  compact_curl_mem_S0 : ∀ (ξ : E3 → ℝ) (nhat : Fin 3 → ℝ),
    ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
    IsSolenoidalZeroFlux Ω H1Zero ψBasis (fun x =>
      cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) nhat)

/-- **OT-3 (Sharp Moser–Trudinger–Onofri / Cianchi inequality on 2D cross-section `Ω_⊥`;
Fontana 1993 Thm 1.7, Ding–Jost–Li–Wang 1999 Lemma 2.2, Chang–Yang 1988 Thm 1.1, Cianchi 2005 Thm 1.2).**
For every `v ∈ H¹(Ω_⊥)`, `ln(⨍ e^v) ≤ ⨍ v + (1 / (8 θ_min)) ∫ |∇_⊥ v|² + C_Onofri`. -/
def OnofriCianchiOT3 (Ωp : Set E2) (θmin COnofri : ℝ) : Prop :=
  0 < θmin ∧ 0 < volume.real Ωp ∧
  ∀ (u : WeakH1 Ωp),
    Integrable (fun y : E2 => Real.exp (2 * u.val y)) (volume.restrict Ωp) →
    Integrable (fun y : E2 => u.val y) (volume.restrict Ωp) →
    Real.log ((∫ y in Ωp, Real.exp (2 * u.val y)) / volume.real Ωp) ≤
      2 * ((∫ y in Ωp, u.val y) / volume.real Ωp) +
      (1 / (2 * θmin)) * (∫ y in Ωp, vecNormSq (u.grad y)) + COnofri

/-- **OT-4 (Szegő–Weinberger isoperimetric inequality for the first positive Neumann Laplacian
eigenvalue `λ_2(Ω_⊥)` on connected bounded Lipschitz planar domains; Szegő 1954, Weinberger 1956).** -/
def SzegoWeinbergerOT4 (IsConnBoundedLip2D : Set E2 → Prop)
    (lam2 : Set E2 → ℝ) (j11Prime : ℝ) (IsDisk : Set E2 → Prop) : Prop :=
  0 < j11Prime ∧
  ∀ Ωp : Set E2, IsConnBoundedLip2D Ωp → 0 < volume.real Ωp →
    0 < lam2 Ωp ∧
    lam2 Ωp ≤ j11Prime ^ 2 * Real.pi / volume.real Ωp ∧
    (lam2 Ωp = j11Prime ^ 2 * Real.pi / volume.real Ωp ↔ IsDisk Ωp)

/-- **OT-5a (Federer coarea formula for a Lipschitz foliation `f : Ω → [0, L]` with `|∇f| ≤ 1`;
Evans–Gariepy 2015 Ch. 3 §3.4.2 Thm 3.10).** -/
def FedererCoareaOT5 (Ω : Set E3) (L : ℝ) (f : E3 → ℝ) (gradF : E3 → Fin 3 → ℝ)
    (sliceArea : ℝ → ℝ) : Prop :=
  0 < L ∧
  (∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x ∧ f x ≤ L ∧ vecNormSq (gradF x) ≤ 1) ∧
  (∀ s : ℝ, 0 ≤ sliceArea s) ∧
  ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
    Integrable (fun x : E3 => g (f x) * Real.sqrt (vecNormSq (gradF x))) (volume.restrict Ω) →
    Integrable (fun s : ℝ => g s * sliceArea s) (volume.restrict (Set.Ioc 0 L)) →
    (∫ x in Ω, g (f x) * Real.sqrt (vecNormSq (gradF x))) =
      ∫ s in Set.Ioc 0 L, g s * sliceArea s

/-- **OT-5b (Pólya–Szegő symmetric decreasing rearrangement inequality & Brothers–Ziemer equality
rigidity; Pólya–Szegő 1951, Lieb–Loss 2001 §7.17, Brothers–Ziemer 1988 Thm 1.1).**
This interface records inclusion, volumes, two profiles, an energy comparison and its equality case.
The energy functions and predicate for concentric balls are parameters.
Harmonicity, boundary values and the relation by rearrangement are intended interpretations.
Applying the cited results to obtain the rigidity equivalence for these inputs is assumed.
The shell variational bound enters separately in Theorem 5(3). -/
structure PolyaSzegoRearrangementOT5 (Ωin Ωout : Set E3) (rIn rOut : ℝ)
    (IsConcentricBalls : Set E3 → Set E3 → Prop)
    (dirichletEnergy : WeakH1 Ωout → ℝ)
    (ballDirichletEnergy : WeakH1 (Metric.ball (0 : E3) rOut) → ℝ) where
  hrIn : 0 < rIn
  hlt : rIn < rOut
  hnested : closure Ωin ⊆ Ωout
  hVin : volume.real Ωin = (4 * Real.pi / 3) * rIn ^ 3
  hVout : volume.real Ωout = (4 * Real.pi / 3) * rOut ^ 3
  /-- Profile intended to represent the capacitary potential. -/
  uHarm : WeakH1 Ωout
  /-- Profile intended to represent the Schwarz rearrangement. -/
  uStar : WeakH1 (Metric.ball (0 : E3) rOut)
  /-- Pólya–Szegő inequality: `∫_{B_{r_out}} |∇u*|² ≤ ∫_{Ω_out} |∇u|²`. -/
  polya_szego_le : ballDirichletEnergy uStar ≤ dirichletEnergy uHarm
  /-- Assumed rigidity equivalence for the two supplied profiles and energy functions
  with respect to the given predicate for concentric balls. -/
  brothers_ziemer_eq :
    (ballDirichletEnergy uStar = dirichletEnergy uHarm ↔ IsConcentricBalls Ωin Ωout)

/-- **OT-6a (Lions–Magenes slice chain rule for `T`-periodic trajectories on open 3D tubes
`[0, L_x] × Ω_⊥`; Evans 2010 §5.9.2).**
This records the integration-by-parts identity for the supplied pair of functions.
The boundary terms use the prescribed mean flux and the two end densities.
The paper's application of the chain rule to three-dimensional trajectories
enters through hypotheses. The formal statement also supplies a separate
logarithmic identity and the integrability required in the argument. -/
structure LionsMagenesSliceOT6 (Lx Aperp T ρa ρb jstar δ : ℝ)
    (fδ dfδ : ℝ → ℝ) : Prop where
  hLx : 0 < Lx
  hAperp : 0 < Aperp
  hT : 0 < T
  hρa : 0 < ρa
  hρb : 0 < ρb
  hδ : 0 < δ
  /-- Integration by parts directly with the exact continuous-representative boundary traces
  `j_*/(ρ_a + δ)` and `j_*/(ρ_b + δ)` (invariant under modifying `f_δ` on null sets, including
  the endpoint slices `x = 0` and `x = L_x`). -/
  ibp : ∀ (p p' : ℝ → ℝ),
    (∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x) →
    ContinuousOn p' (Set.Icc 0 Lx) →
    (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) =
      ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
        ∫ x in Set.Ioc 0 Lx, p' x * fδ x

/-- **OT-6b (Disintegration and conditional Jensen along harmonic levels).**
See Evans–Gariepy 2015 for the background. The record supplies the three pushforward
identities, integrability and a conditional cost inequality. The constant projected
current follows with additional weak test hypotheses in Theorem4.lean.
The auxiliary integration-by-parts argument there assumes an untruncated product test.
The paper's limit from truncated tests remains outside that argument. -/
structure CoareaDisintegrationOT6 (Ω : Set E3) (CD : ℝ)
    (σtilde : ℝ → ℝ) (hval k a_j a_k weight : E3 → ℝ) where
  hCD : 0 < CD
  kbar : ℝ → ℝ
  ajbar : ℝ → ℝ
  akbar : ℝ → ℝ
  /-- Explicit integrability of conditional expectations and weighted inputs (no silent 0 integrals). -/
  kbar_int : Integrable kbar (volume.restrict (Set.Ioc 0 1))
  ajbar_int : Integrable ajbar (volume.restrict (Set.Ioc 0 1))
  akbar_int : Integrable akbar (volume.restrict (Set.Ioc 0 1))
  k_weighted_int : Integrable (fun x : E3 => k x * weight x) (volume.restrict Ω)
  aj_weighted_int : Integrable (fun x : E3 => a_j x * weight x) (volume.restrict Ω)
  ak_weighted_int : Integrable (fun x : E3 => a_k x * weight x) (volume.restrict Ω)
  /-- Pushforward characterization of conditional expectations under `dμ_h = CD⁻¹ weight d³x`. -/
  pushforward_k : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
    (∫ s in Set.Ioc 0 1, ψ s * kbar s) = (1 / CD) * ∫ x in Ω, ψ (hval x) * k x * weight x
  pushforward_aj : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
    (∫ s in Set.Ioc 0 1, ψ s * ajbar s) = (1 / CD) * ∫ x in Ω, ψ (hval x) * a_j x * weight x
  pushforward_ak : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
    (∫ s in Set.Ioc 0 1, ψ s * akbar s) = (1 / CD) * ∫ x in Ω, ψ (hval x) * a_k x * weight x
  /-- Integrability of the conditional and ambient perspective costs. -/
  cond_cost_int : Integrable (fun s : ℝ => (ajbar s + akbar s) ^ 2 / σtilde (kbar s))
    (volume.restrict (Set.Ioc 0 1))
  amb_cost_int : Integrable (fun x : E3 => ((a_j x + a_k x) ^ 2 / σtilde (k x)) * weight x)
    (volume.restrict Ω)
  /-- Conditional Jensen inequality for the jointly convex perspective `(a, b) ↦ a^2 / σ̃(b)`
  under a.e. positivity `0 < σ̃(kbar s)` (allowing boundary touches on a null set). -/
  cond_jensen :
    (∀ᵐ s ∂volume.restrict (Set.Ioc 0 1), 0 < σtilde (kbar s)) →
    (∫ s in Set.Ioc 0 1, (ajbar s + akbar s) ^ 2 / σtilde (kbar s)) ≤
      (1 / CD) * ∫ x in Ω, ((a_j x + a_k x) ^ 2 / σtilde (k x)) * weight x

/-! ## 4. Spectral Filamentation & 3D Current Dipole Definitions (Theorems 2, 3, and 5) -/

/-- Projected Hessian eigenvalue `Λ_{nm}(j_*)` of mode `(n, m)` with longitudinal wavenumber `k`
and transverse Neumann/periodic eigenvalue `lam` (Theorem 2(1)). -/
def hessianModeEig (D0 σ0 dσ ddσ k lam jstar : ℝ) : ℝ :=
  (4 * σ0)⁻¹ * (D0 ^ 2 * (k ^ 2 + lam) +
    jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (k ^ 2 / (k ^ 2 + lam)) -
    jstar ^ 2 * ddσ / (2 * σ0))

/-- Transverse static linear filamentation threshold `j_c^{3D} = D_0 √(2 σ_0 λ_2 / σ_0'')`
(Theorems 2(1) and 5(1)). -/
def jc3D (D0 σ0 ddσ lam2 : ℝ) : ℝ :=
  D0 * Real.sqrt (2 * σ0 * lam2 / ddσ)

/-- 3D current dipole weight vector `w_k(x) = (1/2) (e_k × (x - x₀))` (Theorem 3). -/
def dipoleWeight (x0 : E3) (k : Fin 3) (x : E3) : Fin 3 → ℝ :=
  fun i => (1 / 2) * cross3 (stdBasis k) (fun j => x j - x0 j) i

/-- Static 3D current dipole moment `m_k[j] = ∫_Ω w_k · j d³x` (Theorem 3). -/
def dipoleMomentStatic (Ω : Set E3) (x0 : E3) (j : E3 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ∫ x in Ω, vecDot (dipoleWeight x0 k x) (j x)

/-- Space-time averaged 3D solenoidal dipole moment `m_k^{sol} = (1/T) ∫_0^T ∫_Ω v_k · j d³x dt` (Theorem 3). -/
def dipoleMomentTraj (T : ℝ) (Ω : Set E3) (v : Fin 3 → E3 → Fin 3 → ℝ)
    (j : ℝ → E3 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  (1 / T) * ∫ t in Set.Ioc 0 T, (∫ x in Ω, vecDot (v k x) (j t x))

/-- `3 × 3` `B⁻¹`-weighted Gram matrix `(M_sol)_{kl} = ∫_Ω u_kᵀ B⁻¹ u_l d³x` (Theorem 3). -/
def dipoleSusceptibilityMatrix (Ω : Set E3) (B : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 3 → E3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => ∫ x in Ω, matInner (B x)⁻¹ (u k x) (u l x)

/-- `3 × 3` unweighted Leray-projected Gram matrix `(G_v)_{kl} = ∫_Ω v_k · v_l d³x` (Theorem 3). -/
def dipoleGramMatrix (Ω : Set E3) (v : Fin 3 → E3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => ∫ x in Ω, vecDot (v k x) (v l x)

/-! ## 5. Open-Reservoir 3D KMP Admissible Spaces, Cost Sets, and Pure OT-6 Chain Rule (Theorem 2(4)) -/

/-- One-dimensional Sobolev space `H¹(0, L_x)` via the absolutely continuous representative
`r(x) = ρ_a + ∫_0^x r'(s) ds` with weak derivative `r' ∈ L²(0, L_x)` and Dirichlet endpoints
`r(0) = ρ_a`, `r(L_x) = ρ_b`. -/
def IsH1_1D (Lx ρa ρb : ℝ) (r r' : ℝ → ℝ) : Prop :=
  MemLp r' 2 (volume.restrict (Set.Ioc 0 Lx)) ∧
  (∀ x ∈ Set.Icc 0 Lx, r x = ρa + ∫ s in (0 : ℝ)..x, r' s) ∧
  r Lx = ρb

/-- 1D open-reservoir KMP action per unit cross-sectional area:
`F_{1D}[r] = (1 / (4 c_σ)) ∫_0^{L_x} (j_* + D_0 r'(x))² / r(x)² dx`. -/
def open1DAction (Lx D0 cσ jstar : ℝ) (r r' : ℝ → ℝ) : ℝ :=
  (1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2

/-- 1D admissible profile `r ∈ H¹(0, L_x)` with `r > 0` a.e. (no `essinf r > 0` assumption),
Dirichlet endpoints `r(0) = ρ_a`, `r(L_x) = ρ_b`, and finite 1D KMP action. -/
def IsOpen1DAdmissible (Lx D0 ρa ρb jstar : ℝ) (r r' : ℝ → ℝ) : Prop :=
  IsH1_1D Lx ρa ρb r r' ∧
  (∀ᵐ x ∂volume.restrict (Set.Ioc 0 Lx), 0 < r x) ∧
  Integrable (fun x : ℝ => (jstar + D0 * r' x) ^ 2 / r x ^ 2)
    (volume.restrict (Set.Ioc 0 Lx))

/-- Concrete 1D KMP static cost set (per unit cross-sectional area) for Theorem 2(4). -/
def open1DCostSet (Lx D0 cσ ρa ρb jstar : ℝ) : Set ℝ :=
  {a : ℝ | ∃ r r' : ℝ → ℝ,
    IsOpen1DAdmissible Lx D0 ρa ρb jstar r r' ∧
    a = open1DAction Lx D0 cσ jstar r r'}

/-- Exact 1D open-reservoir KMP rate function `Φ_{1D}^{open,KMP}(j_*)`. -/
def open1DRate (Lx D0 cσ ρa ρb jstar : ℝ) : ℝ :=
  sInf (open1DCostSet Lx D0 cσ ρa ρb jstar)

/-- Spatial product measure on the open 3D tube `(0, L_x] × Ω_⊥`. -/
def openSpaceMeasure (Lx : ℝ) (Ωp : Set E2) : Measure (ℝ × E2) :=
  (volume.restrict (Set.Ioc 0 Lx)).prod (volume.restrict Ωp)

/-- Space-time product measure on `(0, L_x] × ((0, T] × Ω_⊥)`. -/
def openSpaceTimeMeasure (Lx T : ℝ) (Ωp : Set E2) : Measure (ℝ × ℝ × E2) :=
  (volume.restrict (Set.Ioc 0 Lx)).prod
    ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ωp))

/-- Static 3D open-reservoir KMP action `(1 / (4 c_σ)) ∫_{(0, L_x] × Ω_⊥} |j + D_0 ∇ρ|² / ρ²`. -/
def openStaticAction (Ωp : Set E2) (Lx D0 cσ : ℝ)
    (ρ : ℝ × E2 → ℝ) (gradρ j : ℝ × E2 → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * cσ)) * ∫ p,
    vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2 ∂openSpaceMeasure Lx Ωp

/-- Time-periodic 3D open-reservoir KMP action rate
`(1 / (4 c_σ T)) ∫_{(0, L_x] × (0, T] × Ω_⊥} |j + D_0 ∇ρ|² / ρ²`. -/
def openPeriodicAction (Ωp : Set E2) (Lx T D0 cσ : ℝ)
    (ρ : ℝ × ℝ × E2 → ℝ) (gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * cσ * T)) * ∫ p,
    vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2 ∂openSpaceTimeMeasure Lx T Ωp

/-- Genuine distributional 3D weak gradient `∇u = g` on the open tube `(0, L_x) × Ω_⊥`
against `C_c^∞((0, L_x) × Ω_⊥)` test functions (binding all three components `∂_x, ∂_{y₁}, ∂_{y₂}`). -/
def HasOpenWeakGrad3D (Ωp : Set E2) (Lx : ℝ)
    (u : ℝ × E2 → ℝ) (g : ℝ × E2 → Fin 3 → ℝ) : Prop :=
  ∀ (φ : ℝ × E2 → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 Lx ×ˢ Ωp →
    ((∫ p, u p * fderiv ℝ φ p (1, 0) ∂openSpaceMeasure Lx Ωp) =
      -(∫ p, g p 0 * φ p ∂openSpaceMeasure Lx Ωp)) ∧
    (∀ k : Fin 2,
      (∫ p, u p * fderiv ℝ φ p (0, EuclideanSpace.single k 1) ∂openSpaceMeasure Lx Ωp) =
        -(∫ p, g p k.succ * φ p ∂openSpaceMeasure Lx Ωp))

/-- Spatial test function vanishing on the Dirichlet end-caps `x = 0` and `x = L_x`,
with all three gradient components bound by genuine directional derivatives `(∂_x φ, ∂_{y₁} φ, ∂_{y₂} φ)`. -/
def IsOpenSpatialTest (Ωp : Set E2) (Lx : ℝ)
    (φ : ℝ × E2 → ℝ) (gradφ : ℝ × E2 → Fin 3 → ℝ) : Prop :=
  (∀ y ∈ Ωp, φ (0, y) = 0 ∧ φ (Lx, y) = 0) ∧
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Ωp,
    HasDerivAt (fun ξ => φ (ξ, y)) (gradφ (x, y) 0) x ∧
    ∀ k : Fin 2,
      HasDerivAt (fun s : ℝ => φ (x, y + s • EuclideanSpace.single k 1))
        (gradφ (x, y) k.succ) 0) ∧
  (∀ y ∈ Ωp, ContinuousOn (fun ξ => gradφ (ξ, y) 0) (Set.Icc 0 Lx)) ∧
  (∀ i : Fin 3, MemLp (fun p => gradφ p i) 2 (openSpaceMeasure Lx Ωp))

/-- Space-time `T`-periodic test function vanishing on the Dirichlet end-caps `x = 0, L_x`. -/
def IsOpenPeriodicTest (Ωp : Set E2) (Lx T : ℝ)
    (φ φt : ℝ × ℝ × E2 → ℝ) (gradφ : ℝ × ℝ × E2 → Fin 3 → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Ωp, φ (x, T, y) = φ (x, 0, y)) ∧
  (∀ x ∈ Set.Icc 0 Lx, ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Ωp,
    HasDerivAt (fun τ => φ (x, τ, y)) (φt (x, t, y)) t) ∧
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Ωp, ContinuousOn (fun τ => φt (x, τ, y)) (Set.Icc 0 T)) ∧
  MemLp φt 2 (openSpaceTimeMeasure Lx T Ωp) ∧
  (∀ t ∈ Set.Ioc 0 T,
    IsOpenSpatialTest Ωp Lx (fun xy => φ (xy.1, t, xy.2)) (fun xy => gradφ (xy.1, t, xy.2))) ∧
  (∀ i : Fin 3, MemLp (fun p => gradφ p i) 2 (openSpaceTimeMeasure Lx T Ωp))

/-- Static 3D admissible pair `(ρ, ∇ρ, j)` on the open tube `(0, L_x] × Ω_⊥` with
`ρ > 0` a.e. (no `essinf ρ > 0`), `ρ, ∇ρ, j ∈ L²`, genuine 3D weak gradient `∇ρ`,
finite KMP action, a.e. axial `H¹(0, L_x)` fibers with Dirichlet endpoints `(ρ_a, ρ_b)`,
mean axial current `L_x A_⊥ j_*`, and weak divergence-free no-wall-flux condition
`∫ j · ∇φ = 0` against Dirichlet tests. -/
def IsOpenStaticAdmissible (Ωp : Set E2) (Lx D0 ρa ρb jstar : ℝ)
    (ρ : ℝ × E2 → ℝ) (gradρ j : ℝ × E2 → Fin 3 → ℝ) : Prop :=
  (∀ᵐ p ∂openSpaceMeasure Lx Ωp, 0 < ρ p) ∧
  MemLp ρ 2 (openSpaceMeasure Lx Ωp) ∧
  (∀ i : Fin 3, MemLp (fun p => gradρ p i) 2 (openSpaceMeasure Lx Ωp)) ∧
  HasOpenWeakGrad3D Ωp Lx ρ gradρ ∧
  (∀ i : Fin 3, MemLp (fun p => j p i) 2 (openSpaceMeasure Lx Ωp)) ∧
  Integrable (fun p => vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2)
    (openSpaceMeasure Lx Ωp) ∧
  (∀ᵐ y ∂volume.restrict Ωp,
    IsH1_1D Lx ρa ρb (fun x => ρ (x, y)) (fun x => gradρ (x, y) 0)) ∧
  (∫ p, j p 0 ∂openSpaceMeasure Lx Ωp) = Lx * volume.real Ωp * jstar ∧
  (∀ φ gradφ, IsOpenSpatialTest Ωp Lx φ gradφ →
    (∫ p, vecDot (j p) (gradφ p) ∂openSpaceMeasure Lx Ωp) = 0)

/-- Core regularity, positivity, interior 3D weak gradient, axial `H¹(0, L_x)` Dirichlet traces,
finite KMP action, and space-time mean axial current shared by BOTH insulating-wall open tubes
and flat-torus `𝕋²` cross-sections (does not restrict transverse boundary fluxes on `∂Ω_⊥`, so
constant transverse torus currents `(j_*, c_1, c_2)` belong to this class). -/
def IsOpenPeriodicBase (Ωp : Set E2) (Lx T D0 ρa ρb jstar : ℝ)
    (ρ : ℝ × ℝ × E2 → ℝ) (gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ) : Prop :=
  (∀ᵐ p ∂openSpaceTimeMeasure Lx T Ωp, 0 < ρ p) ∧
  MemLp ρ 2 (openSpaceTimeMeasure Lx T Ωp) ∧
  (∀ i : Fin 3, MemLp (fun p => gradρ p i) 2 (openSpaceTimeMeasure Lx T Ωp)) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
    HasOpenWeakGrad3D Ωp Lx (fun xy => ρ (xy.1, t, xy.2)) (fun xy => gradρ (xy.1, t, xy.2))) ∧
  (∀ i : Fin 3, MemLp (fun p => j p i) 2 (openSpaceTimeMeasure Lx T Ωp)) ∧
  Integrable (fun p => vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2)
    (openSpaceTimeMeasure Lx T Ωp) ∧
  (∀ᵐ ty ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Ωp)),
    IsH1_1D Lx ρa ρb (fun x => ρ (x, ty)) (fun x => gradρ (x, ty) 0)) ∧
  (1 / T) * (∫ p, j p 0 ∂openSpaceTimeMeasure Lx T Ωp) = Lx * volume.real Ωp * jstar

/-- Time-periodic 3D admissible trajectory `(ρ, ∇ρ, j)` on an insulating-wall open tube
`(0, L_x] × (0, T] × Ω_⊥` with `IsOpenPeriodicBase` and weak `T`-periodic continuity
`∫ (ρ ∂_t φ + j · ∇φ) = 0` against Dirichlet-end-cap tests (`j · n_⊥ = 0` on `∂Ω_⊥`). -/
def IsOpenPeriodicAdmissible (Ωp : Set E2) (Lx T D0 ρa ρb jstar : ℝ)
    (ρ : ℝ × ℝ × E2 → ℝ) (gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ) : Prop :=
  IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j ∧
  (∀ φ φt gradφ, IsOpenPeriodicTest Ωp Lx T φ φt gradφ →
    (∫ p, (ρ p * φt p + vecDot (j p) (gradφ p)) ∂openSpaceTimeMeasure Lx T Ωp) = 0)

/-- Concrete static 3D open-reservoir KMP cost set `S_{AP}(j_*)` (insulating walls). -/
def openStaticCostSet (Ωp : Set E2) (Lx D0 cσ ρa ρb jstar : ℝ) : Set ℝ :=
  {a : ℝ | ∃ (ρ : ℝ × E2 → ℝ) (gradρ j : ℝ × E2 → Fin 3 → ℝ),
    IsOpenStaticAdmissible Ωp Lx D0 ρa ρb jstar ρ gradρ j ∧
    a = openStaticAction Ωp Lx D0 cσ ρ gradρ j}

/-- Exact static 3D Additivity Principle rate function `Φ_{AP}^{open,3D,KMP}(j_*)` (insulating walls). -/
def openStaticRate (Ωp : Set E2) (Lx D0 cσ ρa ρb jstar : ℝ) : ℝ :=
  sInf (openStaticCostSet Ωp Lx D0 cσ ρa ρb jstar)

/-- Concrete `T`-periodic 3D open-reservoir KMP cost set `S_T(j_*)` (insulating walls). -/
def openPeriodicCostSet (Ωp : Set E2) (Lx T D0 cσ ρa ρb jstar : ℝ) : Set ℝ :=
  {a : ℝ | ∃ (ρ : ℝ × ℝ × E2 → ℝ) (gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ),
    IsOpenPeriodicAdmissible Ωp Lx T D0 ρa ρb jstar ρ gradρ j ∧
    a = openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j}

/-- Exact finite-period 3D open-reservoir KMP rate function `(1/T) inf_{T-per.} I_{[0,T]}`
(insulating walls). -/
def openPeriodicRate (Ωp : Set E2) (Lx T D0 cσ ρa ρb jstar : ℝ) : ℝ :=
  sInf (openPeriodicCostSet Ωp Lx T D0 cσ ρa ρb jstar)

/-- **OT-6 (Nonlinear `T`-periodic parabolic chain rule for mixed-boundary open tubes;
Brézis 1973 Lemma 3.3 for convex subdifferentials in `V = H¹_0,x` / `V'` applied to
`H(x, r) + C (r - b)² / 2` and `C (r - b)² / 2` with `C > sup |H_{rr}|`, alongside the
Lions–Magenes Hilbert-space framework, Evans 2010 §5.9.2 Thm 3).**
For a `T`-periodic trajectory `(ρ, ∇ρ, j)` on `(0, L_x] × (0, T] × Ω_⊥` with Dirichlet end-caps
`(ρ_a, ρ_b)` and zero net transverse boundary flux (insulating walls or flat torus `𝕋²`), and any
smooth potential `H(x, r)` (specified by its `r`-derivative `H_r` and bounded continuous second
partials `H_{xr}, H_{rr}` on `[0, L_x] × [0, ∞)`) whose test function `ψ = H_r(x, ρ)` vanishes on
the Dirichlet end-caps `H_r(0, ρ_a) = H_r(L_x, ρ_b) = 0`, `T`-periodicity gives
`0 = ∫ [H(x, ρ(T)) - H(x, ρ(0))] = ∫_0^T ⟨∂_t ρ, ψ⟩ dt = ∫ (j_x H_{xr} + H_{rr} j · ∇ρ)`.
No paper-specific slice function `f_δ`, flux endpoint, or logarithmic identity is assumed here;
all of those are proved in Lean from this general nonlinear chain rule and admissibility. -/
def LionsMagenesChainRuleOT6 (Ωp : Set E2) (Lx T ρa ρb : ℝ)
    (ρ : ℝ × ℝ × E2 → ℝ) (gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ) : Prop :=
  ∀ (Hr Hxr Hrr : ℝ → ℝ → ℝ),
    Hr 0 ρa = 0 → Hr Lx ρb = 0 →
    (∀ x ∈ Set.Icc 0 Lx, ∀ r ≥ 0, HasDerivAt (fun ξ => Hr ξ r) (Hxr x r) x) →
    (∀ x ∈ Set.Icc 0 Lx, ∀ r ≥ 0, HasDerivAt (fun s => Hr x s) (Hrr x r) r) →
    ContinuousOn (fun q : ℝ × ℝ => Hxr q.1 q.2) (Set.Icc 0 Lx ×ˢ Set.Ici 0) →
    ContinuousOn (fun q : ℝ × ℝ => Hrr q.1 q.2) (Set.Icc 0 Lx ×ˢ Set.Ici 0) →
    (∃ M : ℝ, ∀ x ∈ Set.Icc 0 Lx, ∀ r ≥ 0, |Hxr x r| ≤ M ∧ |Hrr x r| ≤ M) →
    (∫ p,
      (j p 0 * Hxr p.1 (ρ p) + Hrr p.1 (ρ p) * vecDot (j p) (gradρ p))
      ∂openSpaceTimeMeasure Lx T Ωp) = 0

end MFT3DLaws

end
