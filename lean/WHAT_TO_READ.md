# Guide to the Lean 4 Formalization

This guide explains the structure, exact formalization scope, explicit external and paper-level
inputs, witnesses, and verification checks of the Lean 4.37.1 formalization covering portions of
Theorems 1–5 of *Bodineau and Derrida's (2004) Additivity Principle Holds for 3D KMP Heat Flow
Between Reservoirs but Fails in Periodic Tubes* (version 1).

## Note on Library Comments

The comments in this library, including those above the compared theorems and at the head of a
file, are short descriptions and do not always repeat every hypothesis. Read the Lean declarations
for complete hypotheses; what is proved is the Lean statement below the comment.

## File Overview

- `MFT3DLaws/Defs.lean` — Shared mathematical definitions (`E3`, `E2`, symmetric uniform
  ellipticity, Loewner order, spectral Moore–Penrose pseudoinverse `symmPinv`, weak gradient
  `HasWeakGrad` and `WeakH1`, divergence-free fields, conductance matrices, MFT action
  functionals, `EReal` scaled cumulant generating functions, symmetric directional expansion
  `HasHessianAtZero`, prescribed mode formula `hessianModeEig` and `jc3D`, 3D dipole weights and
  Gram matrices) together with nine explicit input interfaces organized into six groups (OT-1
  through OT-6) combining cited-literature statements and paper-specific bridge/reduction
  identities.
- `MFT3DLaws/LinearAlgebra.lean` — Symmetric positive-definite inverse, Loewner antitonicity,
  Cauchy–Schwarz, spectral Moore–Penrose algebra, `EReal` Legendre–Fenchel duality and scaling,
  and second-order directional Hessian covariance bounds.
- `MFT3DLaws/Theorem1.lean` — Conservation, conductance matrix properties, stationary Kirchhoff
  bounds and flux, trajectory-wide Kirchhoff–Maxwell lower bound, stationary-mobility trial
  action, transverse positivity, and conditional harmonic-foliation obstruction with one `M ≥ 3`
  witness (the conditional SCGF duality and covariance assembly for Theorem 1(3) stands in
  `MFT3DLaws/Paper/Statements.lean` using `MFT3DLaws/LinearAlgebra.lean`).
- `MFT3DLaws/Theorem2Static.lean` — Abstract orthogonal-projection minimization of the prescribed
  quadratic form `secVar`, stability inequalities for `hessianModeEig`, quartic algebra and
  traveling-wave cancellation (nonzero wavenumber), conditional Onofri–Cianchi strict positivity
  and `+O(1)` logarithmic lower bound from `hShift` (and a separate lemma using
  `OnofriCianchiOT3`), exact radial bubble profile integrals, and 1D ring estimate (positive
  integrable profile of fixed mean `ρ_0` with integrable inverse square) plus strip lower-bound
  algebra (`m, S_2 > 0, G ≥ 0`) assuming the paper's slice second-moment inequality and explicit
  upper-trial estimates above the current threshold for Remark 4.1 (p. 11).
- `MFT3DLaws/Theorem2Dynamic.lean` — Separately proved rescaled unit-ball droplet decay for
  `α > 3/2` (used by the compared `sInf S = 0` proof), conditional fixed-period infimum vanishing
  and strict separation, separate non-attainment (`> 0`) for finite-integrable trajectories with
  `j_* ≠ 0`, bounded-mobility floor given zero integrated axial gradient, conditional Bogomolny
  weighted slice inequality, non-asymptotic `-O(1)` floor (eq. (4.7), p. 10), all-`j_*` 3D ≥ 1D
  lower bound across all four regimes, abstract infimum equality (from lifting, `SAP ⊆ ST`, and
  domination; a separate uncompared equality lemma assumes a common optimum and its periodic lower
  bound) and asymptotic slopes, uniqueness among positive `C¹([0, L_x])` 1D minimizers, and
  explicit 1D free-endpoint family with boundary, lower-bound (`M ≥ 0`), continuity-derivative,
  mean-current, and reduced-integral vanishing checks.
- `MFT3DLaws/Theorem3.lean` — Conditional `B⁻¹`-weighted Hodge dissipation splitting and clamped
  zero-flux trial identities, dipole susceptibility strict positivity and clamped trial action,
  conditional closed-box trajectory lower bound, exact 3D spherical dipole Gram integral
  `(2π R⁵ / 15) δ_{kl}`, and algebraic closed-ball pinch (the conditional dipole SCGF duality and
  covariance assembly for Theorem 3(2) stands in `MFT3DLaws/Paper/Statements.lean` using
  `MFT3DLaws/LinearAlgebra.lean`).
- `MFT3DLaws/Theorem4.lean` — Pointwise per-field Loewner action enclosure and conditional `EReal`
  SCGF duality (eq. (6.2), p. 14), joint convexity of the perspective `(a, b) ↦ a² / σ̃(b)` (for
  positive concave `σ̃`), lifted-action identity, an auxiliary weak IBP lemma assuming an
  untruncated product-gradient test and integrability (omitting the paper's truncated-test limiting
  argument), conditional coarea lower bound, blend convexity (for positive concave `σ̃` on a convex
  interval `I`, endpoint and a.e. profile membership in `I`, and integrability of the original,
  linear, and every blended cost) and limiting comparison assuming the paper's comparison with
  every interior blend, abstract infimum equality (their application to a physical variational
  infimum remains unproved), Thomson criterion given the cross-pairing, algebraic 2-layer
  (eq. (6.4), p. 14) and off-diagonal slab (Remark 6.1, p. 14) identities, and numerical `Δ_Th` vs.
  `Δ_Dir` separation examples for Remark 6.1 (pp. 14–15).
- `MFT3DLaws/Theorem5.lean` — Spectral threshold inequality from OT-4, algebraic ratio for
  prescribed rectangle and disk eigenvalues, bottleneck capacitance and action bounds from OT-5a
  plus the supplied regularized `ε`-trial and scalar Maxwell inequalities, exact spherical-shell
  radial Dirichlet integral, and conditional nested-shell energy and uniqueness comparisons from
  OT-5b and `hShellDirichlet`.
- `MFT3DLaws/Witnesses.lean` — Selected concrete witnesses, simplified instances, and a
  constant-profile OT-3 check on the unit cube `(0, 1)³`, unit square `(0, 1)²`, unit disk
  `B_1(0) ⊂ ℝ²`, and concentric balls `B_1(0) ⊂ B_2(0) ⊂ ℝ³`: nontrivial cube conductance
  `!![1, -1; -1, 1] ≠ 0`, `L¹` slab-trace construction (with flux balance included in the
  definition) of `MultiTerminalEllipticOT1`, Hilbert-space `starProjection` construction of
  `WeightedHodgeOT2`, concrete `C_c^∞` bump via `ContDiffBump`, a constant-profile check of
  `OnofriCianchiOT3`, a single-disk instance of `SzegoWeinbergerOT4`, and zero-profile /
  constant-energy instances of `PolyaSzegoRearrangementOT5`.
- `MFT3DLaws/Paper/Statements.lean` — The 17 compared statements corresponding to portions of
  Theorems 1 through 5 (version 1).
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — Self-contained
  Mathlib-only challenge file, solution barrel, and Comparator configuration for the 17 compared
  statements.
- `PrintAxioms.lean` — Axiom audit for all 17 compared statements and three selected witnesses
  (`multiTerminalEllipticOT1_unitCube`, `weightedHodgeOT2_unitCube`,
  `nonzero_smooth_bump_unitCube3`).

## Explicit Input Groups and Sources

Nine interfaces in six groups (plus per-theorem hypotheses in `MFT3DLaws/Paper/Statements.lean`)
enter as explicit hypotheses (zero custom Lean `axiom` declarations). They combine classical
published literature results with paper-specific bridge and reduction steps that are not proved in
this repository:

1. **OT-1 (`MultiTerminalEllipticOT1`, `WeightedHarmonicBasisOT1`):** L. C. Evans, *Partial
   Differential Equations* (2nd ed., AMS, 2010), Ch. 6 §6.2.1 Thm 1; D. Gilbarg & N. S. Trudinger,
   *Elliptic Partial Differential Equations of Second Order* (Springer, 2001), Ch. 8 Thm 8.1;
   L. C. Evans & R. F. Gariepy, *Measure Theory and Fine Properties of Functions* (rev. ed., CRC,
   2015), Ch. 5 §5.5 Thm 5.7 (on measurable positive finite-volume `Ω` with uniformly elliptic
   measurable `A`, and uniformly elliptic measurable `B` in `WeightedHarmonicBasisOT1`); plus the
   paper's partition-of-unity, harmonic-representation, constant-trace, and nonlinear
   trace-composition identities.
2. **OT-2 (`WeightedHodgeOT2`):** V. Girault & P.-A. Raviart, *Finite Element Methods for
   Navier–Stokes Equations* (Springer, 1986), Ch. I §§2–3 Thms 2.5, 2.8, 3.2; R. Temam,
   *Navier–Stokes Equations* (3rd ed., AMS Chelsea, 2001), Ch. I §1.4 Thm 1.4; cited weighted
   projection, plus the paper's assumed divergence-free decomposition and compact-curl membership
   applications.
3. **OT-3 (`OnofriCianchiOT3`, plus `hShift` in Theorem 2(2)):** L. Fontana, *Comment. Math.
   Helv.* 68 (1993), 415–454, Thm 1.7; W. Ding, J. Jost, J. Li, G. Wang, *Ann. Inst. H. Poincaré C
   Anal. Non Linéaire* 16 (1999), 653–666, Lemma 2.2; S.-Y. A. Chang & P. C. Yang, *J. Differential
   Geom.* 27 (1988), 259–296, Thm 1.1; A. Cianchi, *Indiana Univ. Math. J.* 54 (2005), 669–706,
   Thm 1.2. Theorem 2(2) takes the paper's shifted slice estimate and reduced action bound `hShift`
   directly rather than deriving them from `OnofriCianchiOT3`.
4. **OT-4 (`SzegoWeinbergerOT4`):** G. Szegő, *J. Rational Mech. Anal.* 3 (1954), 343–356;
   H. F. Weinberger, *J. Rational Mech. Anal.* 5 (1956), 633–636; encoded as an abstract
   eigenvalue-comparison predicate.
5. **OT-5 (`FedererCoareaOT5`, `PolyaSzegoRearrangementOT5`):** Evans & Gariepy (2015), Ch. 3
   §3.4.2 Thm 3.10; G. Pólya & G. Szegő, *Isoperimetric Inequalities in Mathematical Physics*
   (Princeton, 1951), Ch. I–II; E. H. Lieb & M. Loss, *Analysis* (2nd ed., AMS, 2001), Ch. 7 §7.17;
   J. E. Brothers & W. P. Ziemer, *J. Reine Angew. Math.* 384 (1988), 153–179, Thm 1.1;
   supplemented by the paper's regularized `ε`-trial bound, scalar Maxwell bound, and
   `hShellDirichlet`.
6. **OT-6 (`LionsMagenesSliceOT6`, `CoareaDisintegrationOT6`):** Evans (2010), §5.9.2;
   Evans & Gariepy (2015), Ch. 1–3; encoding the paper's regularized slice integration by parts,
   endpoint logarithmic integral identity, weighted coarea pushforwards, integrability conditions,
   and conditional Jensen bound.

## Scope and Precision Remarks

- **Selected trials and conditional consequences:** The compared statements formalize selected
  explicit trials (stationary-mobility trial in 1(3), solenoidal clamped trial in 3(1), dipole
  trial in 3(2), 1D free-endpoint family in 2(4c)) and prove algebraic, variational, dual, and
  covariance consequences from supplied trial/rate/slice/coarea bounds. Infinite-dimensional
  trajectory-infimum rate envelopes, 3D moving-droplet PDE realization, 3D radial-bubble upper
  bounds on `Φ`, and 1D infimum attainment are not formalized in Lean.
- **Abstract action sets:** In Theorems 2(3a), 2(4b), and 4(1), the sets `S`, `S1D`, `SAP`, and
  `ST` are abstract sets of real numbers (with `S1D` nonempty, and bounded below in 2(4b));
  physical realization and integrability of concrete trajectories populating those sets must be
  established separately.
- **Uniqueness regularity in Theorem 2(4b):** Uniqueness of the 1D KMP minimizer is formalized
  among strictly positive `C¹([0, L_x])` profiles matching the Dirichlet boundary conditions;
  existence/attainment of a minimizer is not proved in Lean.
- **Smooth simply connected curl remark in Theorem 4(2):** The Lean theorem establishes the
  criterion `Δ_Th = 0 ↔ ∃ c, A_D ∇h = c B ∇ψ_B` a.e. given the cross-pairing `hPair`, together
  with the algebraic 2-layer and off-diagonal slab (Remark 6.1, p. 14) identities; the smooth
  simply connected curl and tangential port-trace reformulation and variance improvement are not
  formalized.
- **Numerical tests:** Section 8 of the paper reports independent numerical checks that are not
  used by any theorem or formalized in Lean.

## Verification Checks

This formalization is checked with Lean 4.37.1, `PrintAxioms.lean` (checking all 17 compared
statements and three selected witnesses against Lean's standard foundations), and
`lake --no-cache comparator` (comparing the 17 compared statements in `RegistrySolution` against
`RegistryChallenge.lean` with bundled `nanoda` and additional independent checkers).
