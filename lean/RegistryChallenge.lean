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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Mathlib-only comparison of 17 results covering parts of Theorems 1–5 (version 1). See README.md for assumptions. -/

@[expose] public section
noncomputable section
namespace MFT3DLaws
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff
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
/-- Symmetric Moore–Penrose pseudoinverse of a real Hermitian matrix `C`, defined spectrally. For non-Hermitian inputs it falls back to `0`; all theorems apply it only to symmetric PSD matrices. -/
def symmPinv {M : ℕ} (C : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  if hC : C.IsHermitian then
    let U : Matrix (Fin M) (Fin M) ℝ := (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
    let D : Matrix (Fin M) (Fin M) ℝ :=
      Matrix.diagonal (fun i : Fin M =>
        if hC.eigenvalues i = 0 then (0 : ℝ) else (hC.eigenvalues i)⁻¹)
    U * D * star U
  else 0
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
/-- Weakly divergence-free fields with zero normal flux on insulating walls `Γ_0`: `H_{div,0}(Ω) = {u ∈ L²(Ω; ℝ³) : ∫_Ω u · ∇φ = 0 ∀ φ ∈ H¹_{Γ_D}(Ω)}`. -/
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
/-- Canonical static MFT action rate `(1/4) ∫_Ω σ(ρ)^{-1} |j + A ∇K(ρ)|²_{A⁻¹} d³x` for factorized zero-field transport `D = D(ρ) A`, `σ = σ(ρ) A`. -/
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
/-- Canonical static MFT action rate for non-proportional factorized media `D = D(ρ) A_D`, `σ = σ(ρ) A_σ`, `E ≡ 0` (Theorem 4). -/
def mftActionAnisoStatic (Ω : Set E3) (σ : ℝ → ℝ)
    (A_D A_σ : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (ρ : E3 → ℝ) (Kρ : WeakH1 Ω) (j : E3 → Fin 3 → ℝ) : ℝ :=
  (1 / 4) * ∫ x in Ω,
    (σ (ρ x))⁻¹ * matNormSq (A_σ x)⁻¹ (fun i => j x i + matMulVec (A_D x) (Kρ.grad x) i)
/-- General-tensor static/trajectory MFT action rate `(1/(4T)) ∫_0^T ∫_Ω (j - J_hyd)ᵀ B^{-1} (j - J_hyd)` (Theorem 3). -/
def mftActionGeneralRate (T : ℝ) (Ω : Set E3)
    (B : ℝ → E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Jhyd j : ℝ → E3 → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * T)) * ∫ t in Set.Ioc 0 T,
    (∫ x in Ω, matNormSq (B t x)⁻¹ (fun i => j t x i - Jhyd t x i))
/-- Scaled cumulant generating function (Legendre–Fenchel dual) on `V_0 ⊂ ℝ^M`, taking values in `EReal` so unbounded duals evaluate to `⊤` rather than defaulting to `0`. -/
def scgfV0 {M : ℕ} (Φ : (Fin M → ℝ) → ℝ) (lam : Fin M → ℝ) : EReal :=
  ⨆ (q : Fin M → ℝ) (_ : IsZeroSum q), ((vecDot lam q - Φ q : ℝ) : EReal)
/-- Scaled cumulant generating function (Legendre–Fenchel dual) on `ℝ^d`, taking values in `EReal`. -/
def scgfVec {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (h : Fin d → ℝ) : EReal :=
  ⨆ (m : Fin d → ℝ), ((vecDot h m - Φ m : ℝ) : EReal)
/-- Scalar scaled cumulant generating function (Legendre–Fenchel dual) on `ℝ`, taking values in `EReal`. -/
def scgfScalar (Φ : ℝ → ℝ) (lam : ℝ) : EReal :=
  ⨆ (q : ℝ), ((lam * q - Φ q : ℝ) : EReal)
/-- Second-order directional Taylor expansion of `μ : (Fin d → ℝ) → ℝ` at `0` with gradient `g` and symmetric Hessian `Cov`: `μ(0) = 0`, `(μ(t v) - t (v · g)) / t^2 → (1/2) vᵀ Cov v` as `t → 0` (`t ≠ 0`), and `Cov` is symmetric. -/
def HasHessianAtZero {d : ℕ} (μ : (Fin d → ℝ) → ℝ) (g : Fin d → ℝ)
    (Cov : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  μ 0 = 0 ∧
  (∀ v : Fin d → ℝ,
    Tendsto (fun t : ℝ => (μ (t • v) - t * vecDot v g) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 2) * matNormSq Cov v))) ∧
  (∀ i j : Fin d, Cov i j = Cov j i)
/-- **OT-1 (Elliptic solvability, weak maximum principle & trace structure on a multi-terminal Lipschitz domain; Evans 2010 §6.2.1, Gilbarg–Trudinger 2001 Thm 8.1, Evans–Gariepy 2015 Thm 5.7).** The port trace laws, harmonic representation, partition of unity and trace composition are supplied here. This includes the applications developed in the paper, in addition to the cited background results. -/
structure MultiTerminalEllipticOT1 (M : ℕ) (Ω : Set E3)
    (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (lamMin lamMax : ℝ) where
  hΩ_meas : MeasurableSet Ω
  hΩ_vol_pos : 0 < volume.real Ω
  hA : IsUniformlyEllipticField Ω A lamMin lamMax
  H1Zero : WeakH1 Ω → Prop
  H1Zero_linear : ∀ (c₁ c₂ : ℝ) (u₁ u₂ w : WeakH1 Ω),
    H1Zero u₁ → H1Zero u₂ →
    (∀ᵐ x ∂volume.restrict Ω, w.val x = c₁ * u₁.val x + c₂ * u₂.val x) →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, w.grad x i = c₁ * u₁.grad x i + c₂ * u₂.grad x i) →
    H1Zero w
  HasPortTrace : WeakH1 Ω → (Fin M → ℝ) → Prop
  HasPortTrace_diff_zero : ∀ (u v w : WeakH1 Ω) (α : Fin M → ℝ),
    HasPortTrace u α → HasPortTrace v α →
    (∀ᵐ x ∂volume.restrict Ω, w.val x = u.val x - v.val x) →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, w.grad x i = u.grad x i - v.grad x i) →
    H1Zero w
  HasPortTrace_linearComb : ∀ (u : Fin M → WeakH1 Ω) (α : Fin M → Fin M → ℝ)
    (c : Fin M → ℝ) (w : WeakH1 Ω),
    (∀ a : Fin M, HasPortTrace (u a) (α a)) →
    (∀ᵐ x ∂volume.restrict Ω, w.val x = ∑ a : Fin M, c a * (u a).val x) →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, w.grad x i = ∑ a : Fin M, c a * (u a).grad x i) →
    HasPortTrace w (fun b => ∑ a : Fin M, c a * α a b)
  connected_const_trace : ∀ (φ : WeakH1 Ω) (α : Fin M → ℝ),
    HasPortTrace φ α →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = 0) →
    ∃ c : ℝ, ∀ a : Fin M, α a = c
  hBasis : Fin M → WeakH1 Ω
  hBasis_harmonic : ∀ a : Fin M, IsWeakAHarmonic Ω H1Zero A (hBasis a)
  hBasis_trace : ∀ a : Fin M, HasPortTrace (hBasis a) (stdBasis a)
  hBasis_bounds : ∀ a : Fin M, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (hBasis a).val x ∧ (hBasis a).val x ≤ 1
  hBasis_sum_one : ∀ᵐ x ∂volume.restrict Ω, (∑ a : Fin M, (hBasis a).val x) = 1
  hBasis_grad_sum_zero : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, (∑ a : Fin M, (hBasis a).grad x i) = 0
  harmonic_unique : ∀ (φ : WeakH1 Ω) (α : Fin M → ℝ),
    IsWeakAHarmonic Ω H1Zero A φ → HasPortTrace φ α →
    (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3, φ.grad x i = ∑ a : Fin M, α a * (hBasis a).grad x i)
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
/-- Fixed solenoidal zero-port-flux subspace `S_0 = {u ∈ H_{div,0}(Ω) : ∫_Ω ∇ψ_a · u = 0 ∀ a}` (defined outside `WeightedHodgeOT2` so it is never an overridable structure field). -/
def IsSolenoidalZeroFlux {M : ℕ} (Ω : Set E3) (H1Zero : WeakH1 Ω → Prop)
    (ψBasis : Fin M → WeakH1 Ω) (u : E3 → Fin 3 → ℝ) : Prop :=
  IsWeakDivFreeNoFlux Ω H1Zero u ∧
    ∀ a : Fin M, (∫ x in Ω, vecDot ((ψBasis a).grad x) (u x)) = 0
/-- **OT-2 (Weighted 3-way Helmholtz–Hodge orthogonal decomposition; Girault–Raviart 1986 Ch. I, Temam 2001 Ch. I §1.4).** The weighted projection is supplied together with the paper's decomposition for divergence-free fields and the membership of compactly supported curls in the zero-flux subspace. -/
structure WeightedHodgeOT2 (M : ℕ) (Ω : Set E3)
    (B : E3 → Matrix (Fin 3) (Fin 3) ℝ) (bMin bMax : ℝ) where
  hΩ_meas : MeasurableSet Ω
  hB : IsUniformlyEllipticField Ω B bMin bMax
  H1Zero : WeakH1 Ω → Prop
  ψBasis : Fin M → WeakH1 Ω
  ψBasis_harmonic : ∀ a : Fin M, IsWeakAHarmonic Ω H1Zero B (ψBasis a)
  projSol : (E3 → Fin 3 → ℝ) → (E3 → Fin 3 → ℝ)
  projSol_mem : ∀ u : E3 → Fin 3 → ℝ,
    (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) →
    IsSolenoidalZeroFlux Ω H1Zero ψBasis (projSol u)
  projSol_orth : ∀ (u w : E3 → Fin 3 → ℝ),
    (∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) →
    IsSolenoidalZeroFlux Ω H1Zero ψBasis w →
    (∫ x in Ω, matInner (B x)⁻¹ (fun i => u x i - projSol u x i) (w x)) = 0
  divFree_decomp : ∀ u : E3 → Fin 3 → ℝ,
    IsWeakDivFreeNoFlux Ω H1Zero u →
    ∃ α : Fin M → ℝ,
      (∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 3,
        u x i = (∑ a : Fin M, α a * matMulVec (B x) ((ψBasis a).grad x) i) + projSol u x i)
  compact_curl_mem_S0 : ∀ (ξ : E3 → ℝ) (nhat : Fin 3 → ℝ),
    ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
    IsSolenoidalZeroFlux Ω H1Zero ψBasis (fun x =>
      cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) nhat)
/-- **OT-3 (Sharp Moser–Trudinger–Onofri / Cianchi inequality on 2D cross-section `Ω_⊥`; Fontana 1993 Thm 1.7, Ding–Jost–Li–Wang 1999 Lemma 2.2, Chang–Yang 1988 Thm 1.1, Cianchi 2005 Thm 1.2).** For every `v ∈ H¹(Ω_⊥)`, `ln(⨍ e^v) ≤ ⨍ v + (1 / (8 θ_min)) ∫ |∇_⊥ v|² + C_Onofri`. -/
def OnofriCianchiOT3 (Ωp : Set E2) (θmin COnofri : ℝ) : Prop :=
  0 < θmin ∧ 0 < volume.real Ωp ∧
  ∀ (u : WeakH1 Ωp),
    Integrable (fun y : E2 => Real.exp (2 * u.val y)) (volume.restrict Ωp) →
    Integrable (fun y : E2 => u.val y) (volume.restrict Ωp) →
    Real.log ((∫ y in Ωp, Real.exp (2 * u.val y)) / volume.real Ωp) ≤
      2 * ((∫ y in Ωp, u.val y) / volume.real Ωp) +
      (1 / (2 * θmin)) * (∫ y in Ωp, vecNormSq (u.grad y)) + COnofri
/-- **OT-4 (Szegő–Weinberger isoperimetric inequality for the first positive Neumann Laplacian eigenvalue `λ_2(Ω_⊥)` on connected bounded Lipschitz planar domains; Szegő 1954, Weinberger 1956).** -/
def SzegoWeinbergerOT4 (IsConnBoundedLip2D : Set E2 → Prop)
    (lam2 : Set E2 → ℝ) (j11Prime : ℝ) (IsDisk : Set E2 → Prop) : Prop :=
  0 < j11Prime ∧
  ∀ Ωp : Set E2, IsConnBoundedLip2D Ωp → 0 < volume.real Ωp →
    0 < lam2 Ωp ∧
    lam2 Ωp ≤ j11Prime ^ 2 * Real.pi / volume.real Ωp ∧
    (lam2 Ωp = j11Prime ^ 2 * Real.pi / volume.real Ωp ↔ IsDisk Ωp)
/-- **OT-5a (Federer coarea formula for a Lipschitz foliation `f : Ω → [0, L]` with `|∇f| ≤ 1`; Evans–Gariepy 2015 Ch. 3 §3.4.2 Thm 3.10).** -/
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
/-- **OT-5b (Pólya–Szegő symmetric decreasing rearrangement inequality & Brothers–Ziemer equality rigidity; Pólya–Szegő 1951, Lieb–Loss 2001 §7.17, Brothers–Ziemer 1988 Thm 1.1).** This interface records inclusion, volumes, two profiles, an energy comparison and its equality case. The energy functions and predicate for concentric balls are parameters. Harmonicity, boundary values and the relation by rearrangement are intended interpretations. Applying the cited results to obtain the rigidity equivalence for these inputs is assumed. The shell variational bound enters separately in Theorem 5(3). -/
structure PolyaSzegoRearrangementOT5 (Ωin Ωout : Set E3) (rIn rOut : ℝ)
    (IsConcentricBalls : Set E3 → Set E3 → Prop)
    (dirichletEnergy : WeakH1 Ωout → ℝ)
    (ballDirichletEnergy : WeakH1 (Metric.ball (0 : E3) rOut) → ℝ) where
  hrIn : 0 < rIn
  hlt : rIn < rOut
  hnested : closure Ωin ⊆ Ωout
  hVin : volume.real Ωin = (4 * Real.pi / 3) * rIn ^ 3
  hVout : volume.real Ωout = (4 * Real.pi / 3) * rOut ^ 3
  uHarm : WeakH1 Ωout
  uStar : WeakH1 (Metric.ball (0 : E3) rOut)
  polya_szego_le : ballDirichletEnergy uStar ≤ dirichletEnergy uHarm
  brothers_ziemer_eq :
    (ballDirichletEnergy uStar = dirichletEnergy uHarm ↔ IsConcentricBalls Ωin Ωout)
/-- **OT-6a (Lions–Magenes slice chain rule for `T`-periodic trajectories on open 3D tubes `[0, L_x] × Ω_⊥`; Evans 2010 §5.9.2).** This records the integration-by-parts identity for the supplied pair of functions. The boundary terms use the prescribed mean flux and the two end densities. The paper's application of the chain rule to three-dimensional trajectories enters through hypotheses. The formal statement also supplies a separate logarithmic identity and the integrability required in the argument. -/
structure LionsMagenesSliceOT6 (Lx Aperp T ρa ρb jstar δ : ℝ)
    (fδ dfδ : ℝ → ℝ) : Prop where
  hLx : 0 < Lx
  hAperp : 0 < Aperp
  hT : 0 < T
  hρa : 0 < ρa
  hρb : 0 < ρb
  hδ : 0 < δ
  ibp : ∀ (p p' : ℝ → ℝ),
    (∀ x ∈ Set.Icc 0 Lx, HasDerivAt p (p' x) x) →
    ContinuousOn p' (Set.Icc 0 Lx) →
    (∫ x in Set.Ioc 0 Lx, (p x - 1) * dfδ x) =
      ((p Lx - 1) * (jstar / (ρb + δ)) - (p 0 - 1) * (jstar / (ρa + δ))) -
        ∫ x in Set.Ioc 0 Lx, p' x * fδ x
/-- **OT-6b (Disintegration and conditional Jensen along harmonic levels).** See Evans–Gariepy 2015 for the background. The record supplies the three pushforward identities, integrability and a conditional cost inequality. The constant projected current follows with additional weak test hypotheses in Theorem4.lean. The auxiliary integration-by-parts argument there assumes an untruncated product test. The paper's limit from truncated tests remains outside that argument. -/
structure CoareaDisintegrationOT6 (Ω : Set E3) (CD : ℝ)
    (σtilde : ℝ → ℝ) (hval k a_j a_k weight : E3 → ℝ) where
  hCD : 0 < CD
  kbar : ℝ → ℝ
  ajbar : ℝ → ℝ
  akbar : ℝ → ℝ
  kbar_int : Integrable kbar (volume.restrict (Set.Ioc 0 1))
  ajbar_int : Integrable ajbar (volume.restrict (Set.Ioc 0 1))
  akbar_int : Integrable akbar (volume.restrict (Set.Ioc 0 1))
  k_weighted_int : Integrable (fun x : E3 => k x * weight x) (volume.restrict Ω)
  aj_weighted_int : Integrable (fun x : E3 => a_j x * weight x) (volume.restrict Ω)
  ak_weighted_int : Integrable (fun x : E3 => a_k x * weight x) (volume.restrict Ω)
  pushforward_k : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
    (∫ s in Set.Ioc 0 1, ψ s * kbar s) = (1 / CD) * ∫ x in Ω, ψ (hval x) * k x * weight x
  pushforward_aj : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
    (∫ s in Set.Ioc 0 1, ψ s * ajbar s) = (1 / CD) * ∫ x in Ω, ψ (hval x) * a_j x * weight x
  pushforward_ak : ∀ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc 0 1) →
    (∫ s in Set.Ioc 0 1, ψ s * akbar s) = (1 / CD) * ∫ x in Ω, ψ (hval x) * a_k x * weight x
  cond_cost_int : Integrable (fun s : ℝ => (ajbar s + akbar s) ^ 2 / σtilde (kbar s))
    (volume.restrict (Set.Ioc 0 1))
  amb_cost_int : Integrable (fun x : E3 => ((a_j x + a_k x) ^ 2 / σtilde (k x)) * weight x)
    (volume.restrict Ω)
  cond_jensen :
    (∀ᵐ s ∂volume.restrict (Set.Ioc 0 1), 0 < σtilde (kbar s)) →
    (∫ s in Set.Ioc 0 1, (ajbar s + akbar s) ^ 2 / σtilde (kbar s)) ≤
      (1 / CD) * ∫ x in Ω, ((a_j x + a_k x) ^ 2 / σtilde (k x)) * weight x
/-- Projected Hessian eigenvalue `Λ_{nm}(j_*)` of mode `(n, m)` with longitudinal wavenumber `k` and transverse Neumann/periodic eigenvalue `lam` (Theorem 2(1)). -/
def hessianModeEig (D0 σ0 dσ ddσ k lam jstar : ℝ) : ℝ :=
  (4 * σ0)⁻¹ * (D0 ^ 2 * (k ^ 2 + lam) +
    jstar ^ 2 * (dσ ^ 2 / σ0 ^ 2) * (k ^ 2 / (k ^ 2 + lam)) -
    jstar ^ 2 * ddσ / (2 * σ0))
/-- Transverse static linear filamentation threshold `j_c^{3D} = D_0 √(2 σ_0 λ_2 / σ_0'')` (Theorems 2(1) and 5(1)). -/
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
/-- One-dimensional Sobolev space `H¹(0, L_x)` via the absolutely continuous representative `r(x) = ρ_a + ∫_0^x r'(s) ds` with weak derivative `r' ∈ L²(0, L_x)` and Dirichlet endpoints `r(0) = ρ_a`, `r(L_x) = ρ_b`. -/
def IsH1_1D (Lx ρa ρb : ℝ) (r r' : ℝ → ℝ) : Prop :=
  MemLp r' 2 (volume.restrict (Set.Ioc 0 Lx)) ∧
  (∀ x ∈ Set.Icc 0 Lx, r x = ρa + ∫ s in (0 : ℝ)..x, r' s) ∧
  r Lx = ρb
/-- 1D open-reservoir KMP action per unit cross-sectional area: `F_{1D}[r] = (1 / (4 c_σ)) ∫_0^{L_x} (j_* + D_0 r'(x))² / r(x)² dx`. -/
def open1DAction (Lx D0 cσ jstar : ℝ) (r r' : ℝ → ℝ) : ℝ :=
  (1 / (4 * cσ)) * ∫ x in Set.Ioc 0 Lx, (jstar + D0 * r' x) ^ 2 / r x ^ 2
/-- 1D admissible profile `r ∈ H¹(0, L_x)` with `r > 0` a.e. (no `essinf r > 0` assumption), Dirichlet endpoints `r(0) = ρ_a`, `r(L_x) = ρ_b`, and finite 1D KMP action. -/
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
/-- Time-periodic 3D open-reservoir KMP action rate `(1 / (4 c_σ T)) ∫_{(0, L_x] × (0, T] × Ω_⊥} |j + D_0 ∇ρ|² / ρ²`. -/
def openPeriodicAction (Ωp : Set E2) (Lx T D0 cσ : ℝ)
    (ρ : ℝ × ℝ × E2 → ℝ) (gradρ j : ℝ × ℝ × E2 → Fin 3 → ℝ) : ℝ :=
  (1 / (4 * cσ * T)) * ∫ p,
    vecNormSq (fun i => j p i + D0 * gradρ p i) / (ρ p) ^ 2 ∂openSpaceTimeMeasure Lx T Ωp
/-- Genuine distributional 3D weak gradient `∇u = g` on the open tube `(0, L_x) × Ω_⊥` against `C_c^∞((0, L_x) × Ω_⊥)` test functions (binding all three components `∂_x, ∂_{y₁}, ∂_{y₂}`). -/
def HasOpenWeakGrad3D (Ωp : Set E2) (Lx : ℝ)
    (u : ℝ × E2 → ℝ) (g : ℝ × E2 → Fin 3 → ℝ) : Prop :=
  ∀ (φ : ℝ × E2 → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 Lx ×ˢ Ωp →
    ((∫ p, u p * fderiv ℝ φ p (1, 0) ∂openSpaceMeasure Lx Ωp) =
      -(∫ p, g p 0 * φ p ∂openSpaceMeasure Lx Ωp)) ∧
    (∀ k : Fin 2,
      (∫ p, u p * fderiv ℝ φ p (0, EuclideanSpace.single k 1) ∂openSpaceMeasure Lx Ωp) =
        -(∫ p, g p k.succ * φ p ∂openSpaceMeasure Lx Ωp))
/-- Spatial test function vanishing on the Dirichlet end-caps `x = 0` and `x = L_x`, with all three gradient components bound by genuine directional derivatives `(∂_x φ, ∂_{y₁} φ, ∂_{y₂} φ)`. -/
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
/-- Static 3D admissible pair `(ρ, ∇ρ, j)` on the open tube `(0, L_x] × Ω_⊥` (insulating walls). -/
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
/-- Core regularity, positivity, interior 3D weak gradient, axial `H¹(0, L_x)` Dirichlet traces, finite KMP action, and space-time mean axial current shared by BOTH insulating-wall open tubes and flat-torus `𝕋²` cross-sections. -/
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
/-- Time-periodic 3D admissible trajectory `(ρ, ∇ρ, j)` on an insulating-wall open tube `(0, L_x] × (0, T] × Ω_⊥`. -/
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
/-- Exact finite-period 3D open-reservoir KMP rate function `(1/T) inf_{T-per.} I_{[0,T]}` (insulating walls). -/
def openPeriodicRate (Ωp : Set E2) (Lx T D0 cσ ρa ρb jstar : ℝ) : ℝ :=
  sInf (openPeriodicCostSet Ωp Lx T D0 cσ ρa ρb jstar)
/-- **OT-6 (Nonlinear `T`-periodic parabolic chain rule for mixed-boundary open tubes; Brézis 1973 Lemma 3.3 / Lions–Magenes framework, Evans 2010 §5.9.2 Thm 3).** -/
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

/-- **Theorem 1(1).** Zero-sum conservation of `qBulkTraj` (`T > 0`), conductance symmetry/PSD/kernel/range, and stationary Kirchhoff-field bounds (given ordered `kBar` bounds) and flux `Qbar = -C_A kBar` (does not prove stationary-density uniqueness or weak-flux agreement). Inputs include OT-1 (`MultiTerminalEllipticOT1` on measurable positive finite-volume `Ω` with uniformly elliptic measurable `A`, including basis partition, gradient-sum, and representation identities), spatial `L²` current at every real time, time-integrable harmonic projections, ordered `kBar` bounds. -/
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
  sorry
/-- **Theorem 1(2).** Trajectory-wide Kirchhoff–Maxwell lower bound for bounded positive mobility `0 < σ(ρ) ≤ σmax` on `(0, T]` (`T > 0`). Inputs include OT-1 (`MultiTerminalEllipticOT1` on measurable positive finite-volume `Ω` with uniformly elliptic measurable `A`), port traces, slicewise `L²` current, time-integrable harmonic projections, and finite integrable action. -/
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
  sorry
/-- **Theorem 1(3).** Stationary-mobility trial action, conditional `EReal` SCGF lower bound, conditional symmetric-Hessian covariance floor/enclosure (for `μ` agreeing locally with `scgfV0`), and transverse positivity for nonzero `v ∈ V_0 ∩ Qbar^⊥` (`M ≥ 3`). The rank-1 TUR interpretation requires `Qbar ≠ 0`. The affinity null direction and physical rate-envelope definition are omitted. Inputs include OT-1 (`MultiTerminalEllipticOT1` on measurable positive finite-volume `Ω` with uniformly elliptic measurable `A` and `WeightedHarmonicBasisOT1` with uniformly elliptic measurable `B`), `B = σ(ρbar) A` a.e., assumed rate upper/lower bounds on arbitrary `Φ`, and centered directional expansion `HasHessianAtZero`. -/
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
  sorry
/-- **Theorem 1(4).** Stationary-foliation flux identity, conditional `A`-harmonic foliation obstruction (`c ≠ 0`, matching port traces, values in `I_ρ`, global monotonicity/antitonicity needed for the ordered-triple clause), and one explicit `M ≥ 3` witness (omits open-dense assertion). Inputs include OT-1 (`MultiTerminalEllipticOT1` on measurable positive finite-volume `Ω` with uniformly elliptic measurable `A`, including trace-composition identity), Kirchhoff injectivity and composition continuity. -/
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
          ((symmPinv CA).mulVec Q ⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM⟩)) := by
  sorry
/-- **Theorem 2(1).** Abstract orthogonal-projection minimization of the prescribed quadratic form `secVar`, and stability inequalities for the prescribed mode formula `hessianModeEig` for `D_0, σ_0, λ_2, L_x > 0`. Concave/linear `σ''_0 ≤ 0` requires `λ ≥ 0, k² + λ > 0`. Convex `σ''_0 > 0` gives the transverse threshold and positivity on admissible modes `(λ = 0 ∧ k ≠ 0) ∨ λ ≥ λ_2` for current magnitude strictly below `j_c^{3D}` when `σ_0 σ''_0 ≤ 2 (σ'_0)²`, and on discrete longitudinal/transverse modes `(λ = 0 ∧ n ≠ 0) ∨ λ ≥ λ_2` below `min(j_c^{3D}, j_long)` in the longitudinal regime `2 (σ'_0)² < σ_0 σ''_0`. The derivation from the MFT action Hessian is omitted. Inputs include measurable `Ω`, abstract projector and subspace hypotheses (including `∫ q · ∇η = 0`, which the reduced minimization leaves unused). -/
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
  sorry
/-- **Theorem 2(2).** Conditional strict positivity floor (eq. (4.4), p. 10), conditional `+O(1)` logarithmic lower bound (eq. (4.5), p. 10) for `j_* ≠ 0`, and radial bubble profile integrals for `S ≥ 2, K ≥ 0, R, γ > 0` (physical upper bound on `Φ` is absent). Inputs include positive `L_x, A_⊥, D_0, c_σ, ρ_0, θ_min` and `hShift` (a separate shifted slice Moser–Trudinger–Onofri estimate with normalized positive slice means, `X_δ ≥ 1`, `G_δ ≥ 0`, integrable means, logarithms, and reduced cost, and reduced action bound for every `δ > 0`). -/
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
  sorry
/-- **Theorem 2(3a).** Conditional `sInf S = 0` (whose proof uses a separately proved rescaled droplet decay estimate `O(ℓ^{2β - 3}) → 0`), separate non-attainment (`> 0`) for finite-integrable trajectories with `j_* ≠ 0`, and conditional separation `sInf S < Φap` for `j_* ≠ 0` (does not construct moving 3D droplets in the tube PDE or link `S` to the trajectory class). Inputs include nonnegative `S`, positive `k, ℓ_0`, zero membership at `j_* = 0`, `hDroplet` (assumed competitor in `S` costing at most the rescaled droplet integral on small winding radii). For non-attainment, measurable positive-volume `Ω`, positive mobility `σ(ρ) > 0` a.e. on every slice, zero integrated axial gradient, and flux/integrability hypotheses. For strict separation, `j_* ≠ 0`, positive `A_⊥, θ_min`, and separate assumed static floor on `Φap`. -/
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
  sorry
/-- **Theorem 2(3b).** Trajectory-wide bounded-mobility protection floor `V j_*² / (4 σmax)` on measurable finite positive-volume `Ω`. Inputs include assumed zero integrated axial gradient `∫_Ω ∂_x K(ρ) = 0`, slicewise `L²` current, time-integrable mean flux `V j_*`, and finite integrable action. -/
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
        ∫ x in Ω, (σ (ρ t x))⁻¹ * vecNormSq (fun i => j t x i + (Kρ t).grad x i) := by
  sorry
/-- **Theorem 2(4a–4b).** Open-reservoir 3D KMP restoration of the Bodineau–Derrida Additivity Principle (`L_x, D_0, c_σ, ρ_a, ρ_b > 0`, measurable finite positive-area `Ωp`), taking the explicit wall nonlinear `T`-periodic chain-rule hypothesis `hOT6_wall` (`LionsMagenesChainRuleOT6`, mixed-boundary application motivated by Brézis 1973 Lemma 3.3 and Evans 2010 §5.9.2 Thm 3; zero assumed own-paper steps). Proves Part 4(a) `-O(1)` floor for `IsOpenPeriodicBase + LionsMagenesChainRuleOT6`, Part 4(b) exact equality `openPeriodicRate T = openStaticRate = A_⊥ * open1DRate` on concrete insulating-wall classes, `T → ∞` limit, existence of a strictly positive `C¹([0, L_x])` minimizer attaining `open1DRate` (four explicit regime formulas constructed in the proof), full `H¹(0, L_x)` uniqueness, conditional rate equality for any `(AdmS, AdmP)` satisfying the 1D-lift, static-embedding, and `IsOpenPeriodicBase + LionsMagenesChainRuleOT6` hypotheses (no separate flat-torus `𝕋²` predicate is defined in Lean), two-sided super-threshold bounds, and exact asymptotic slopes for `openStaticRate`. -/
theorem s107_thm2_part4_open_reservoir_restoration
    {Ωp : Set E2} {Lx D0 cσ ρa ρb : ℝ}
    (hLx : 0 < Lx) (hD0 : 0 < D0) (hcσ : 0 < cσ) (hρa : 0 < ρa) (hρb : 0 < ρb)
    (hΩp_meas : MeasurableSet Ωp) (hΩp_pos : 0 < volume.real Ωp) (hΩp_fin : volume Ωp ≠ ⊤)
    (hOT6_wall : ∀ T > 0, ∀ jstar : ℝ, ∀ ρ gradρ j,
      IsOpenPeriodicAdmissible Ωp Lx T D0 ρa ρb jstar ρ gradρ j →
      LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j) :
    let Ap : ℝ := volume.real Ωp
    (∀ T > 0, ∀ jstar : ℝ, ∀ ρ gradρ j,
      IsOpenPeriodicBase Ωp Lx T D0 ρa ρb jstar ρ gradρ j →
      LionsMagenesChainRuleOT6 Ωp Lx T ρa ρb ρ gradρ j →
      let ρin : ℝ := if 0 ≤ jstar then ρa else ρb
      D0 * Ap * |jstar| / (cσ * ρin) - Ap * D0 ^ 2 * Real.pi ^ 2 / (4 * cσ * Lx) ≤
        openPeriodicAction Ωp Lx T D0 cσ ρ gradρ j) ∧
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
  sorry
/-- **Theorem 2(4c).** Explicit 1D family `(ρ_M, j_M)` with boundary, lower-bound (for `M ≥ 0`), continuity-derivative, instantaneous mean-current, and reduced-integral vanishing checks (does not establish smoothness or identify the reduced integral with the original action via spatial density derivative). This uses only positive parameters `Lx, Ap, T, D0, cσ, ρa, ρb > 0`. -/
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
        ∫ t in Set.Ioc 0 T, ∫ x in Set.Ioc 0 Lx, (ρM M x t)⁻¹ ^ 2) atTop (𝓝 0) := by
  sorry
/-- **Theorem 3(1).** Conditional weighted dissipation splitting `Σ̇_ss = Qbarᵀ C_B⁺ Qbar + Σ̇_sol` and clamped-trial action identities (strict reduction requires `0 < Σ̇_sol`). The statement omits physical rate-envelope inequalities. Inputs include OT-2 (`WeightedHodgeOT2` with cited weighted projection, plus the paper's assumed divergence-free decomposition and compact-curl membership applications) and divergence-free no-wall-flux `Jbar`. -/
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
    (0 < epSol → actClamped < (1 / 4) * epSS) ∧ (Qbar = 0 → actClamped = 0) := by
  sorry
/-- **Theorem 3(2).** Dipole trial action and conditional susceptibility strict positivity, `EReal` SCGF lower bound, and symmetric-Hessian covariance floor `Σ_m ⪰ 2 M_sol` (for `μ` agreeing locally with `scgfVec`). The statement omits physical marginal-rate envelope definition. Inputs include OT-2 (`WeightedHodgeOT2`, including the paper's assumed divergence-free decomposition and compact-curl membership applications), divergence-free no-wall-flux `Jbar`, `L²` dipole weights, positive-integral compact smooth bump `ξ` with assumed coordinate IBP (`hξ_ibp`) and coordinate-product integrability, assumed marginal rate bound on arbitrary `Φ`, and `HasHessianAtZero`. -/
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
  sorry
/-- **Theorem 3(3).** Conditional closed-box trajectory lower bound, exact 3D ball dipole Gram integral `(2π R⁵ / 15) δ_{kl}` (`R > 0`), and algebraic sphere pinch `Φbox(m) = (15 / (8π σmax R⁵)) vecNormSq m` (`R > 0`). The statement omits Leray-projection identification and both covariance formulas. Inputs include measurable `Ω`, `T > 0`, `0 < σ(ρ) ≤ σmax` a.e., spatial `L²` currents, assumed `hv_divFree`, Gram positivity `hGv_pos`, `H1Space (Kρ t)` on every slice, time-integrable dipole projections, space- and time-integrable action, `R > 0` for the ball formulas, and both lower and upper quadratic bounds assumed on arbitrary `Φbox`. -/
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
      ∀ m : Fin 3 → ℝ, Φbox m = (15 / (8 * Real.pi * σmax * R ^ 5)) * vecNormSq m) := by
  sorry
/-- **Theorem 4(1).** Pointwise per-field action enclosure, conditional `EReal` SCGF duality (eq. (6.2), p. 14), lifted-action identity, conditional coarea lower bound, and abstract infimum equality `sInf SAP = C_D sInf S1D` (for nonempty `S1D`). The link to physical cost sets remains open. Inputs include measurable `Ω`, uniformly elliptic `A_D, A_σ`, positive mobility `σ(ρ) > 0` a.e., positive Loewner sandwich and action integrability, assumed primal rate enclosure for duality, supplied lifted fields/continuity/positivity/chain-rule/test hypotheses (`0 < C_D`, `h ∈ [0,1]` a.e., `HasDerivAt k1D k1D'`), coarea premises (divergence-free no-wall-flux current `j`, prescribed flux `∫ ∇h · j = Q`, mobility identification `σ(ρ) = σ̃(K(ρ)) > 0` a.e.), OT-6b (`CoareaDisintegrationOT6` + zero-trace test lift + `0 < σ̃(kbar)`), and assumed lift/lower-bound comparisons on abstract sets `S1D, SAP`. -/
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
      sInf SAP = CD * sInf S1D) := by
  sorry
/-- **Theorem 4(2) and Remark 6.1.** Exact iff Thomson criterion `Δ_Th = 0 ↔ ∃ c, A_D ∇h = c B ∇ψ_B` a.e., algebraic 2-layer composite slab identity (eq. (6.4), p. 14), and off-diagonal slab identity (Remark 6.1, p. 14). The statement omits smooth simply connected curl/tangential-trace reformulation and variance-improvement deduction. Inputs include measurable `Ω`, uniformly elliptic `A_D, B`, positive conductances `C_D, C_B`, assumed cross-pairing `hPair`, and positive slab parameters / positive off-diagonal determinant. -/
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
      (0 < Rfolo - CBo⁻¹ ↔ axy ≠ 0)) := by
  sorry
/-- **Theorem 5(1–2).** Spectral threshold inequality (`σ''_0 > 0`), algebraic ratio for prescribed rectangle (`r ≥ 1`) and disk eigenvalues, and bottleneck capacitance and action bounds (omits stationary-flux formula and derives bounds from supplied inequalities). Inputs include measurable `Ωp` with `IsConnBoundedLip2D Ωp` and positive area (`r ≥ 1` for the rectangle ratio), measurable finite-volume `Ω`, OT-4 (`SzegoWeinbergerOT4` abstract spectral predicate), OT-5a (`FedererCoareaOT5` with measurable foliation data, positive slice area a.e., integrable reciprocal area, positive resistance/capacitance), assumed regularized `ε`-trial Dirichlet inequality, and assumed scalar Maxwell bound. -/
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
        ((Qbulk - Qbar) ^ 2 / (4 * σmax)) * (∫ s in Set.Ioc 0 L, (sliceArea s)⁻¹) ≤ Irate)) := by
  sorry
/-- **Theorem 5(3).** Exact spherical-shell radial Dirichlet integral `4π / (r_in⁻¹ - r_out⁻¹)` and conditional capacitance, equilibrium-variance, and stationary-flux (for `k_1 ≠ k_2`) comparisons. Inputs include measurable `Ωin, Ωout`, `0 < rIn < rOut`, `σ_0 > 0`, OT-5b (`PolyaSzegoRearrangementOT5`, leaving energies and concentricity predicate free and supplying rigidity), and assumed `hShellDirichlet`. -/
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
    (k1 ≠ k2 → (CΩ * |k1 - k2| = Cball * |k1 - k2| ↔ IsConcentricBalls Ωin Ωout)) := by
  sorry

end MFT3DLaws

end
