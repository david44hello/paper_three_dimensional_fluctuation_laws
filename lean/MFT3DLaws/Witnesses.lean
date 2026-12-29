-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MFT3DLaws.Defs
public import MFT3DLaws.LinearAlgebra
public import MFT3DLaws.Theorem1
public import MFT3DLaws.Theorem2Static
public import MFT3DLaws.Theorem2Dynamic
public import MFT3DLaws.OpenReservoirH1
public import MFT3DLaws.OpenReservoir3D
public import MFT3DLaws.Theorem3
public import MFT3DLaws.Theorem4
public import MFT3DLaws.Theorem5
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Examples and checks for selected interfaces

These examples test individual hypotheses. Some use simplified data.
In particular, the constant-profile check for OT-3 covers only that case.
The examples below have different scopes.
- `IsSymmElliptic` & `IsUniformlyEllipticField` (identity, anisotropic diagonal, off-diagonal);
- Non-constant `WeakH1 unitCube3` functions (`h0 = 1 - x_0`, `h1 = x_0`) with genuine
  distributional `HasWeakGrad` proved via 1D FTC + Fubini and `conductanceMatrix = !![1,-1;-1,1] ≠ 0`;
- `MultiTerminalEllipticOT1 2 unitCube3 (fun _ => 1) 1 1` with genuine `L¹` boundary-slab traces
  and an integral-contradiction proof of `lebesgue_point_trace_comp`;
- `WeightedHarmonicBasisOT1`;
- `WeightedHodgeOT2 2 unitCube3 (fun _ => 1) 1 1` via Hilbert-space orthogonal projection
  `Submodule.starProjection` onto `Kᗮ` in `Lp E3 2 (volume.restrict unitCube3)`, plus Schwarz
  symmetry `ContDiffAt.isSymmSndFDerivAt` for `compact_curl_mem_S0`;
- Slice and coarea examples, a shell example with zero profiles and constant
  energies, a disk example with a prescribed spectral parameter, and the
  constant-profile inequality on the unit square.
- A nonzero smooth compactly supported bump in the unit cube.
-/

@[expose] public section

noncomputable section

namespace MFT3DLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff InnerProductSpace Classical

/-! ## 1. Concrete Domains: `unitCube3 = (0, 1)³` and `unitSquare2 = (0, 1)²` -/

/-- Open unit cube `(0, 1)³ ⊂ ℝ³`. -/
def unitCube3 : Set E3 := {x : E3 | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Open unit square `(0, 1)² ⊂ ℝ²`. -/
def unitSquare2 : Set E2 := {y : E2 | ∀ i : Fin 2, y i ∈ Set.Ioo (0 : ℝ) 1}

/-- Product open box `(0, 1)³` in `Fin 3 → ℝ`. -/
def unitBox3 : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)

/-- Product open square `(0, 1)²` in `Fin 2 → ℝ`. -/
def unitBox2 : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1)

lemma unitCube3_eq_preimage :
    unitCube3 = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' unitBox3 := by
  ext x; simp [unitCube3, unitBox3]

lemma unitSquare2_eq_preimage :
    unitSquare2 = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' unitBox2 := by
  ext x; simp [unitSquare2, unitBox2]

lemma measurableSet_unitCube3 : MeasurableSet unitCube3 := by
  rw [unitCube3_eq_preimage]
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).preimage
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

lemma measurableSet_unitSquare2 : MeasurableSet unitSquare2 := by
  rw [unitSquare2_eq_preimage]
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).preimage
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

lemma volume_unitBox2 : volume unitBox2 = 1 := by
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) unitBox2 = 1
  rw [unitBox2, Measure.pi_pi]
  simp [Real.volume_Ioo]

lemma volume_unitCube3 : volume unitCube3 = 1 := by
  rw [unitCube3_eq_preimage]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) unitBox3 = 1
  rw [unitBox3, Measure.pi_pi]
  simp [Real.volume_Ioo]

lemma volume_real_unitCube3 : volume.real unitCube3 = 1 := by
  rw [Measure.real, volume_unitCube3, ENNReal.toReal_one]

lemma volume_unitSquare2 : volume unitSquare2 = 1 := by
  rw [unitSquare2_eq_preimage]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  exact volume_unitBox2

lemma volume_real_unitSquare2 : volume.real unitSquare2 = 1 := by
  rw [Measure.real, volume_unitSquare2, ENNReal.toReal_one]

/-- Measure-preserving Fubini coordinate split `E3 ≃ᵐ ℝ × (Fin 2 → ℝ)` along coordinate `i`. -/
def splitCoord3 (i : Fin 3) : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)

lemma volume_preserving_splitCoord3 (i : Fin 3) :
    MeasurePreserving (splitCoord3 i) volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i)

lemma unitCube3_eq_preimage_split (i : Fin 3) :
    unitCube3 = (splitCoord3 i) ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2) := by
  ext x
  simp only [unitCube3, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
    unitBox2, Set.mem_univ_pi, splitCoord3, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_apply]
  constructor
  · intro hx
    exact ⟨hx i, fun j => hx (i.succAbove j)⟩
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k = i
    · subst hk; exact h1
    · rcases Fin.exists_succAbove_eq hk with ⟨j, rfl⟩
      exact h2 j

lemma setIntegral_unitCube3_split (i : Fin 3) {F : E3 → ℝ}
    (hF : IntegrableOn F unitCube3 volume) :
    (∫ x in unitCube3, F x) =
      ∫ y in unitBox2, ∫ t in Set.Ioo (0 : ℝ) 1, F ((splitCoord3 i).symm (t, y)) := by
  have hmp := volume_preserving_splitCoord3 i
  have h1 : (∫ x in unitCube3, F x) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2, F ((splitCoord3 i).symm p) ∂(volume.prod volume) := by
    rw [unitCube3_eq_preimage_split i]
    have hpre := hmp.setIntegral_preimage_emb (splitCoord3 i).measurableEmbedding
      (fun p => F ((splitCoord3 i).symm p)) (Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2)
    simpa only [MeasurableEquiv.symm_apply_apply] using hpre
  have hF' : IntegrableOn ((fun p => F ((splitCoord3 i).symm p)) ∘ splitCoord3 i)
      ((splitCoord3 i) ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2)) volume := by
    simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply,
      ← unitCube3_eq_preimage_split i] using hF
  have hInt : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F ((splitCoord3 i).symm p))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict unitBox2)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage (splitCoord3 i).measurableEmbedding).mp hF'
  rw [h1]
  change (∫ p, F ((splitCoord3 i).symm p) ∂((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2))) = _
  rw [← Measure.prod_restrict]
  exact MeasureTheory.integral_prod_symm
    (fun p : ℝ × (Fin 2 → ℝ) => F ((splitCoord3 i).symm p)) hInt

lemma splitCoord3_symm_coord_eq (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    ((splitCoord3 i).symm (t, y)) i = t := by
  simp [splitCoord3]

lemma setIntegral_unitCube3_coord0 {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    (∫ x in unitCube3, g (x 0)) = ∫ t in Set.Ioo (0 : ℝ) 1, g t := by
  have hmp := volume_preserving_splitCoord3 0
  have hprod_int : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => g p.1)
      (Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2) (volume.prod volume) := by
    change Integrable (fun p : ℝ × (Fin 2 → ℝ) => g p.1)
      ((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitBox2))
    rw [← Measure.prod_restrict]
    have hc : Integrable (fun _ : Fin 2 → ℝ => (1 : ℝ)) (volume.restrict unitBox2) :=
      integrableOn_const (C := (1 : ℝ)) (hs := by rw [volume_unitBox2]; simp)
    have h1 := hg.mul_prod hc
    simpa only [mul_one] using h1
  have hF_int : IntegrableOn (fun x : E3 => g (x 0)) unitCube3 volume := by
    rw [unitCube3_eq_preimage_split 0]
    have hcomp := (hmp.integrableOn_comp_preimage (splitCoord3 0).measurableEmbedding).mpr hprod_int
    refine hcomp.congr_fun (fun x _ => ?_) (by
      rw [← unitCube3_eq_preimage_split 0]; exact measurableSet_unitCube3)
    simp [splitCoord3]
  rw [setIntegral_unitCube3_split 0 hF_int]
  simp_rw [splitCoord3_symm_coord_eq]
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitBox2, ENNReal.toReal_one, one_mul]

/-- Slab `S_0(ε) = (0, ε) × (0, 1)²` adjacent to port `Γ_0 = {x_0 = 0}`. -/
def slab0 (ε : ℝ) : Set E3 :=
  (splitCoord3 0) ⁻¹' (Set.Ioo (0 : ℝ) ε ×ˢ unitBox2)

/-- Slab `S_1(ε) = (1 - ε, 1) × (0, 1)²` adjacent to port `Γ_1 = {x_0 = 1}`. -/
def slab1 (ε : ℝ) : Set E3 :=
  (splitCoord3 0) ⁻¹' (Set.Ioo (1 - ε) 1 ×ˢ unitBox2)

lemma slab0_subset {ε : ℝ} (hε1 : ε ≤ 1) : slab0 ε ⊆ unitCube3 := by
  rw [unitCube3_eq_preimage_split 0]
  exact Set.preimage_mono (Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hε1) Subset.rfl)

lemma slab1_subset {ε : ℝ} (hε1 : ε ≤ 1) : slab1 ε ⊆ unitCube3 := by
  rw [unitCube3_eq_preimage_split 0]
  exact Set.preimage_mono (Set.prod_mono (Set.Ioo_subset_Ioo (by linarith) le_rfl) Subset.rfl)

lemma volume_slab0 {ε : ℝ} (_hε : 0 ≤ ε) : volume (slab0 ε) = ENNReal.ofReal ε := by
  have hmp := volume_preserving_splitCoord3 0
  have hm : MeasurableSet (Set.Ioo (0 : ℝ) ε ×ˢ unitBox2) :=
    measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  rw [slab0, hmp.measure_preimage hm.nullMeasurableSet, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, volume_unitBox2, mul_one]

lemma volume_slab1 {ε : ℝ} (_hε : 0 ≤ ε) : volume (slab1 ε) = ENNReal.ofReal ε := by
  have hmp := volume_preserving_splitCoord3 0
  have hm : MeasurableSet (Set.Ioo (1 - ε) 1 ×ˢ unitBox2) :=
    measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  rw [slab1, hmp.measure_preimage hm.nullMeasurableSet, Measure.prod_prod,
    Real.volume_Ioo, show (1 : ℝ) - (1 - ε) = ε by ring, volume_unitBox2, mul_one]

/-! ## 2. Concrete Elliptic Tensors (Identity, Anisotropic Diagonal, Off-Diagonal) -/

lemma isSymmElliptic_one :
    IsSymmElliptic (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 := by
  refine ⟨zero_lt_one, le_rfl, fun i j => ?_, fun ξ => ?_⟩
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · have h : matNormSq (1 : Matrix (Fin 3) (Fin 3) ℝ) ξ = vecNormSq ξ := by
      unfold matNormSq matInner vecNormSq vecDot
      simp only [Fin.sum_univ_three, Matrix.one_apply]
      norm_num
    rw [h, one_mul]; exact ⟨le_rfl, le_rfl⟩

lemma isUniformlyEllipticField_one (Ω : Set E3) :
    IsUniformlyEllipticField Ω (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 :=
  ⟨zero_lt_one, le_rfl, fun _ _ => measurable_const, Eventually.of_forall (fun _ => isSymmElliptic_one)⟩

/-- Anisotropic diagonal elliptic tensor `diag(1, 2, 3)` with `1 I ⪯ M ⪯ 3 I`. -/
lemma isSymmElliptic_aniso_diag :
    IsSymmElliptic (Matrix.diagonal ![(1 : ℝ), 2, 3]) 1 3 := by
  refine ⟨zero_lt_one, by norm_num, fun i j => ?_, fun ξ => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  · unfold matNormSq matInner vecNormSq vecDot
    simp only [Fin.sum_univ_three, Matrix.diagonal]
    norm_num
    constructor <;> nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]

/-- Off-diagonal symmetric elliptic tensor `!![2, 1, 0; 1, 2, 0; 0, 0, 1]` with `1 I ⪯ M ⪯ 3 I`. -/
lemma isSymmElliptic_offdiag :
    IsSymmElliptic (!![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]) 1 3 := by
  refine ⟨zero_lt_one, by norm_num, fun i j => ?_, fun ξ => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  · have hM : matNormSq (!![(2 : ℝ), 1, 0; 1, 2, 0; 0, 0, 1]) ξ =
        2 * ξ 0 ^ 2 + 2 * ξ 0 * ξ 1 + 2 * ξ 1 ^ 2 + ξ 2 ^ 2 := by
      unfold matNormSq matInner
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead]
      ring
    have hV : vecNormSq ξ = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
      unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]; ring
    rw [hM, hV]
    constructor
    · nlinarith [sq_nonneg (ξ 0 + ξ 1)]
    · nlinarith [sq_nonneg (ξ 0 - ξ 1)]

/-! ## 3. Concrete Non-Constant `WeakH1 unitCube3` with Genuine `HasWeakGrad` -/

lemma hasDerivAt_splitCoord3_symm (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (splitCoord3 i).symm (s, y)) (EuclideanSpace.single i (1 : ℝ)) t := by
  -- Express (splitCoord3 i).symm (s, y) = (splitCoord3 i).symm (0, y) + s • single i 1
  have heq : (fun s : ℝ => (splitCoord3 i).symm (s, y)) =
      fun s : ℝ => (splitCoord3 i).symm (0, y) + s • EuclideanSpace.single i (1 : ℝ) := by
    funext s
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hk : k = i
    · subst hk
      simp [splitCoord3]
    · rcases Fin.exists_succAbove_eq hk with ⟨j, rfl⟩
      have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
      simp [splitCoord3, hne]
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    ((splitCoord3 i).symm (0, y))

lemma hasWeakGrad_const_unitCube3 (c : ℝ) :
    HasWeakGrad unitCube3 (fun _ => c) (fun _ => fun _ => 0) := by
  intro i φ hφ_cd hφ_supp hφ_tsupp
  have hF_cont : Continuous (fun x : E3 => c * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    have hfderiv_cont : Continuous (fun x : E3 => fderiv ℝ φ x) :=
      hφ_cd.continuous_fderiv (by simp)
    exact continuous_const.mul (hfderiv_cont.clm_apply continuous_const)
  have hF_supp : HasCompactSupport (fun x : E3 => c * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    refine HasCompactSupport.mul_left ?_
    refine (hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
  have hF_int : IntegrableOn (fun x : E3 => c * fderiv ℝ φ x (EuclideanSpace.single i 1))
      unitCube3 volume :=
    (hF_cont.integrable_of_hasCompactSupport hF_supp).integrableOn
  rw [setIntegral_unitCube3_split i hF_int]
  have hinner : ∀ y ∈ unitBox2,
      (∫ t in Set.Ioo (0 : ℝ) 1,
        c * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) = 0 := by
    intro y _
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let g : ℝ → ℝ := fun t => c * φ ((splitCoord3 i).symm (t, y))
    have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt g (c * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) t := by
      intro t _
      have h1 : HasFDerivAt φ (fderiv ℝ φ ((splitCoord3 i).symm (t, y)))
          ((splitCoord3 i).symm (t, y)) :=
        (hφ_cd.differentiable (by simp) _).hasFDerivAt
      have h2 := h1.comp_hasDerivAt t (hasDerivAt_splitCoord3_symm i y t)
      exact h2.const_mul c
    have hg'_cont : Continuous (fun t : ℝ =>
        c * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) :=
      hF_cont.comp (by
        have hlin : Continuous (fun t : ℝ =>
            (splitCoord3 i).symm (0, y) + t • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
        refine hlin.congr (fun t => ?_)
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hk : k = i
        · subst hk; simp [splitCoord3]
        · rcases Fin.exists_succAbove_eq hk with ⟨j, rfl⟩
          simp [splitCoord3, Fin.succAbove_ne i j])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg'_cont.intervalIntegrable 0 1)]
    have h0 : φ ((splitCoord3 i).symm (0, y)) = 0 := by
      by_contra hne
      have hmem : (splitCoord3 i).symm (0, y) ∈ unitCube3 :=
        hφ_tsupp (subset_tsupport φ (Function.mem_support.mpr hne))
      have hcoord : ((splitCoord3 i).symm (0, y)) i ∈ Set.Ioo (0 : ℝ) 1 := hmem i
      rw [splitCoord3_symm_coord_eq] at hcoord
      exact lt_irrefl 0 hcoord.1
    have h1 : φ ((splitCoord3 i).symm (1, y)) = 0 := by
      by_contra hne
      have hmem : (splitCoord3 i).symm (1, y) ∈ unitCube3 :=
        hφ_tsupp (subset_tsupport φ (Function.mem_support.mpr hne))
      have hcoord : ((splitCoord3 i).symm (1, y)) i ∈ Set.Ioo (0 : ℝ) 1 := hmem i
      rw [splitCoord3_symm_coord_eq] at hcoord
      exact lt_irrefl 1 hcoord.2
    simp [g, h0, h1]
  have hzero : (∫ y in unitBox2, ∫ t in Set.Ioo (0 : ℝ) 1,
      c * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hinner
  rw [hzero]; simp

lemma hasWeakGrad_coord_unitCube3 (k : Fin 3) :
    HasWeakGrad unitCube3 (fun x : E3 => x k) (fun _ => stdBasis k) := by
  intro i φ hφ_cd hφ_supp hφ_tsupp
  have hfderiv_cont : Continuous (fun x : E3 => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF_cont : Continuous (fun x : E3 => x k * fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (EuclideanSpace.proj k).continuous.mul hfderiv_cont
  have hF_supp : HasCompactSupport (fun x : E3 => x k * fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    HasCompactSupport.mul_left ((hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl)
  have hF_int : IntegrableOn (fun x : E3 => x k * fderiv ℝ φ x (EuclideanSpace.single i 1))
      unitCube3 volume :=
    (hF_cont.integrable_of_hasCompactSupport hF_supp).integrableOn
  have hG_int : IntegrableOn (fun x : E3 => stdBasis k i * φ x) unitCube3 volume :=
    ((continuous_const.mul hφ_cd.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hφ_supp)).integrableOn
  rw [setIntegral_unitCube3_split i hF_int, setIntegral_unitCube3_split i hG_int, ← integral_neg]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)) (fun y _ => ?_)
  have hslice_cont : Continuous (fun t : ℝ => (splitCoord3 i).symm (t, y)) := by
    have hlin : Continuous (fun t : ℝ =>
        (splitCoord3 i).symm (0, y) + t • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
    refine hlin.congr (fun t => ?_)
    ext m
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hm : m = i
    · subst hm; simp [splitCoord3]
    · rcases Fin.exists_succAbove_eq hm with ⟨j, rfl⟩
      simp [splitCoord3, Fin.succAbove_ne i j]
  have h0 : φ ((splitCoord3 i).symm (0, y)) = 0 := by
    by_contra hne
    have hmem := hφ_tsupp (subset_tsupport φ (Function.mem_support.mpr hne)) i
    rw [splitCoord3_symm_coord_eq] at hmem
    exact lt_irrefl 0 hmem.1
  have h1 : φ ((splitCoord3 i).symm (1, y)) = 0 := by
    by_contra hne
    have hmem := hφ_tsupp (subset_tsupport φ (Function.mem_support.mpr hne)) i
    rw [splitCoord3_symm_coord_eq] at hmem
    exact lt_irrefl 1 hmem.2
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hik : i = k
  · subst hik
    simp only [splitCoord3_symm_coord_eq, stdBasis, ↓reduceIte, one_mul]
    have hsum : (∫ t in (0 : ℝ)..1,
        (t * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1) +
          φ ((splitCoord3 i).symm (t, y)))) = 0 := by
      let H : ℝ → ℝ := fun t => t * φ ((splitCoord3 i).symm (t, y))
      have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt H (t * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1) +
            φ ((splitCoord3 i).symm (t, y))) t := by
        intro t _
        have hφd : HasDerivAt (fun s => φ ((splitCoord3 i).symm (s, y)))
            (fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) t :=
          (hφ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_splitCoord3_symm i y t)
        have hprod := (hasDerivAt_id t).mul hφd
        have hEq : (1 : ℝ) * φ ((splitCoord3 i).symm (t, y)) +
            t * (fderiv ℝ φ ((splitCoord3 i).symm (t, y))) (EuclideanSpace.single i 1) =
            t * (fderiv ℝ φ ((splitCoord3 i).symm (t, y))) (EuclideanSpace.single i 1) +
            φ ((splitCoord3 i).symm (t, y)) := by ring
        rw [← hEq]; exact hprod
      have hH'_cont : Continuous (fun t : ℝ =>
          t * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1) +
            φ ((splitCoord3 i).symm (t, y))) :=
        (continuous_id.mul (hfderiv_cont.comp hslice_cont)).add (hφ_cd.continuous.comp hslice_cont)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hH'_cont.intervalIntegrable 0 1)]
      simp [H, h1]
    have ha : IntervalIntegrable (fun t : ℝ =>
        t * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) volume 0 1 :=
      (continuous_id.mul (hfderiv_cont.comp hslice_cont)).intervalIntegrable 0 1
    have hb : IntervalIntegrable (fun t : ℝ => φ ((splitCoord3 i).symm (t, y))) volume 0 1 :=
      (hφ_cd.continuous.comp hslice_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add ha hb] at hsum
    linarith
  · have hne : k ≠ i := Ne.symm hik
    rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩
    have hcoord : ∀ t : ℝ, ((splitCoord3 i).symm (t, y)) (i.succAbove j) = y j := fun t => by
      simp [splitCoord3]
    simp only [hcoord, stdBasis, hik, ↓reduceIte, zero_mul]
    rw [intervalIntegral.integral_zero, neg_zero]
    let H : ℝ → ℝ := fun t => y j * φ ((splitCoord3 i).symm (t, y))
    have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (y j * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) t := by
      intro t _
      exact ((hφ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_splitCoord3_symm i y t)).const_mul (y j)
    have hH'_cont : Continuous (fun t : ℝ =>
        y j * fderiv ℝ φ ((splitCoord3 i).symm (t, y)) (EuclideanSpace.single i 1)) :=
      continuous_const.mul (hfderiv_cont.comp hslice_cont)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hH'_cont.intervalIntegrable 0 1)]
    simp [H, h0, h1]

lemma memLp_coord_unitCube3 (k : Fin 3) :
    MemLp (fun x : E3 => x k) 2 (volume.restrict unitCube3) := by
  have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
  refine MemLp.of_bound (EuclideanSpace.proj k).continuous.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_unitCube3] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (hx k).1]
  exact (hx k).2.le

/-- Concrete non-constant harmonic basis element `h_1(x) = x_0` on `unitCube3`. -/
def h1_unitCube : WeakH1 unitCube3 where
  val := fun x => x 0
  grad := fun _ => stdBasis 0
  memLp_val := memLp_coord_unitCube3 0
  memLp_grad := fun i => by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    exact memLp_const (stdBasis 0 i)
  hasGrad := hasWeakGrad_coord_unitCube3 0

/-- Concrete non-constant harmonic basis element `h_0(x) = 1 - x_0` on `unitCube3`. -/
def h0_unitCube : WeakH1 unitCube3 where
  val := fun x => 1 - x 0
  grad := fun _ i => -(stdBasis 0 i)
  memLp_val := by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    exact (memLp_const (1 : ℝ)).sub (memLp_coord_unitCube3 0)
  memLp_grad := fun i => by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    exact memLp_const (-(stdBasis 0 i))
  hasGrad := by
    intro i φ hφ_cd hφ_supp hφ_tsupp
    have h1 := hasWeakGrad_const_unitCube3 1 i φ hφ_cd hφ_supp hφ_tsupp
    have h2 := hasWeakGrad_coord_unitCube3 0 i φ hφ_cd hφ_supp hφ_tsupp
    have hInt1 : IntegrableOn (fun x : E3 => (1 : ℝ) * fderiv ℝ φ x (EuclideanSpace.single i 1))
        unitCube3 volume :=
      ((continuous_const.mul ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left ((hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl))).integrableOn
    have hInt2 : IntegrableOn (fun x : E3 => x 0 * fderiv ℝ φ x (EuclideanSpace.single i 1))
        unitCube3 volume :=
      (((EuclideanSpace.proj 0).continuous.mul
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left ((hφ_supp.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl))).integrableOn
    have hsub : (∫ x in unitCube3, (1 - x 0) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        (∫ x in unitCube3, 1 * fderiv ℝ φ x (EuclideanSpace.single i 1)) -
        (∫ x in unitCube3, x 0 * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
      have : (fun x : E3 => (1 - x 0) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          fun x => 1 * fderiv ℝ φ x (EuclideanSpace.single i 1) -
            x 0 * fderiv ℝ φ x (EuclideanSpace.single i 1) := by funext x; ring
      rw [this, integral_sub hInt1 hInt2]
    rw [hsub, h1, h2]
    simp only [zero_mul, integral_zero, neg_zero, zero_sub, neg_neg]
    simp_rw [neg_mul]
    rw [integral_neg, neg_neg]

/-- Non-degeneracy: the Maxwell conductance matrix of `![h0_unitCube, h1_unitCube]` on `unitCube3`
equals `!![1, -1; -1, 1] ≠ 0`. -/
theorem conductanceMatrix_unitCube_eq :
    conductanceMatrix unitCube3 (fun _ => 1) ![h0_unitCube, h1_unitCube] = !![(1 : ℝ), -1; -1, 1] ∧
    conductanceMatrix unitCube3 (fun _ => 1) ![h0_unitCube, h1_unitCube] ≠ 0 := by
  have heq : conductanceMatrix unitCube3 (fun _ => 1) ![h0_unitCube, h1_unitCube] =
      !![(1 : ℝ), -1; -1, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
    · simp [conductanceMatrix, Matrix.of_apply, h0_unitCube, h1_unitCube, matInner,
        Fin.sum_univ_three, Matrix.one_apply, stdBasis, volume_real_unitCube3]
  refine ⟨heq, fun h0 => ?_⟩
  rw [heq] at h0
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h0
  norm_num at h00

/-! ## 4. Concrete `MultiTerminalEllipticOT1` and `WeightedHarmonicBasisOT1` on `unitCube3` -/

/-- `L¹` slab boundary trace at `x_0 = 0` (`S_0(ε) = (0, ε) × (0, 1)²`). -/
def HasSlabTrace0 (u : WeakH1 unitCube3) (c : ℝ) : Prop :=
  Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in slab0 ε, |u.val x - c|) (𝓝[>] 0) (𝓝 0)

/-- `L¹` slab boundary trace at `x_0 = 1` (`S_1(ε) = (1 - ε, 1) × (0, 1)²`). -/
def HasSlabTrace1 (u : WeakH1 unitCube3) (c : ℝ) : Prop :=
  Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in slab1 ε, |u.val x - c|) (𝓝[>] 0) (𝓝 0)

/-- Genuine two-port boundary trace on `unitCube3` combining `L¹` slab traces at `x_0 = 0, 1`
with the Stokes flux-balance identity `∫_{(0,1)³} ∂_0 u = α_1 - α_0`. -/
def HasPortTraceCube (u : WeakH1 unitCube3) (α : Fin 2 → ℝ) : Prop :=
  HasSlabTrace0 u (α 0) ∧ HasSlabTrace1 u (α 1) ∧
    (∫ x in unitCube3, u.grad x 0) = α 1 - α 0

/-- Homogeneous Dirichlet port space `H¹_{Γ_D}((0,1)³)`. -/
def H1ZeroCube (u : WeakH1 unitCube3) : Prop :=
  HasPortTraceCube u (fun _ => 0)

lemma hasSlabTrace_of_bound {S : ℝ → Set E3} {u : WeakH1 unitCube3} {c : ℝ}
    (hsub : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, S ε ⊆ unitCube3)
    (hvol : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, volume (S ε) = ENNReal.ofReal ε)
    (hbnd : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᵐ x ∂volume.restrict (S ε), |u.val x - c| ≤ ε) :
    Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in S ε, |u.val x - c|) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
  have hInt_u : IntegrableOn (fun x => |u.val x - c|) unitCube3 volume :=
    ((u.memLp_val.integrable one_le_two).sub (integrable_const c)).abs
  refine squeeze_zero_norm' (a := fun ε => ε) ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have hεp : 0 < ε := hε.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _)))]
  have hInt_S : IntegrableOn (fun x => |u.val x - c|) (S ε) volume := hInt_u.mono_set (hsub ε hε)
  have hle := integral_mono_ae hInt_S
    (integrableOn_const (C := ε) (hs := by rw [hvol ε hε]; simp)) (hbnd ε hε)
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol ε hε, ENNReal.toReal_ofReal hεp.le] at hle
  have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ε)
  have hR : (1 / ε) * (ε * ε) = ε := by field_simp [hεp.ne']
  linarith

lemma hasSlabTrace_linearComb {S : ℝ → Set E3}
    (hsub : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, S ε ⊆ unitCube3)
    {M : ℕ} (u : Fin M → WeakH1 unitCube3) (c : Fin M → ℝ) (α : Fin M → ℝ) (w : WeakH1 unitCube3)
    (hu : ∀ a : Fin M, Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in S ε, |(u a).val x - α a|) (𝓝[>] 0) (𝓝 0))
    (hw : ∀ᵐ x ∂volume.restrict unitCube3, w.val x = ∑ a : Fin M, c a * (u a).val x) :
    Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in S ε, |w.val x - ∑ a : Fin M, c a * α a|) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
  have hInt_w : IntegrableOn (fun x => |w.val x - ∑ a : Fin M, c a * α a|) unitCube3 volume :=
    ((w.memLp_val.integrable one_le_two).sub (integrable_const _)).abs
  have hInt_a : ∀ a : Fin M, IntegrableOn (fun x => |c a| * |(u a).val x - α a|) unitCube3 volume :=
    fun a => (((u a).memLp_val.integrable one_le_two).sub (integrable_const _)).abs.const_mul |c a|
  have hsum_tend : Tendsto (fun ε : ℝ =>
      ∑ a : Fin M, |c a| * ((1 / ε) * ∫ x in S ε, |(u a).val x - α a|)) (𝓝[>] 0) (𝓝 0) := by
    have hgen : ∀ s : Finset (Fin M),
        Tendsto (fun ε : ℝ => ∑ a ∈ s, |c a| * ((1 / ε) * ∫ x in S ε, |(u a).val x - α a|))
          (𝓝[>] 0) (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep := ((hu a).const_mul |c a|).add ih
        simpa [Finset.sum_insert ha, mul_zero, add_zero] using hstep
    exact hgen Finset.univ
  refine squeeze_zero_norm' ?_ hsum_tend
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  have hεp : 0 < ε := hε.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _)))]
  have hmono : (∫ x in S ε, |w.val x - ∑ a : Fin M, c a * α a|) ≤
      ∫ x in S ε, ∑ a : Fin M, |c a| * |(u a).val x - α a| := by
    refine integral_mono_ae (hInt_w.mono_set (hsub ε hε))
      (integrable_finset_sum _ (fun a _ => (hInt_a a).mono_set (hsub ε hε))) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub ε hε) hw] with x hx
    rw [hx, ← Finset.sum_sub_distrib]
    calc |∑ a : Fin M, (c a * (u a).val x - c a * α a)|
        ≤ ∑ a : Fin M, |c a * (u a).val x - c a * α a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin M, |c a| * |(u a).val x - α a| := by
          refine Finset.sum_congr rfl (fun a _ => by rw [← mul_sub, abs_mul])
  rw [integral_finset_sum _ (fun a _ => (hInt_a a).mono_set (hsub ε hε))] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / ε)
  rw [Finset.mul_sum] at hmul
  have hrew : (∑ a : Fin M, (1 / ε) * ∫ x in S ε, |c a| * |(u a).val x - α a|) =
      ∑ a : Fin M, |c a| * ((1 / ε) * ∫ x in S ε, |(u a).val x - α a|) := by
    refine Finset.sum_congr rfl (fun a _ => by rw [integral_const_mul]; ring)
  linarith

lemma hasSlabTrace_comp {S : ℝ → Set E3}
    (hsub : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, S ε ⊆ unitCube3)
    (hvol : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, volume (S ε) = ENNReal.ofReal ε)
    {φ Gφ : WeakH1 unitCube3} {G : ℝ → ℝ} {a b : ℝ}
    (hφ : Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in S ε, |φ.val x - a|) (𝓝[>] 0) (𝓝 0))
    (hGφ : Tendsto (fun ε : ℝ => (1 / ε) * ∫ x in S ε, |Gφ.val x - b|) (𝓝[>] 0) (𝓝 0))
    (hcomp : ∀ᵐ x ∂volume.restrict unitCube3, Gφ.val x = G (φ.val x))
    (hcont : ContinuousAt G a) :
    G a = b := by
  by_contra hne
  set δ : ℝ := |G a - b| / 3
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont δ hδ with ⟨η, hη, hGclose⟩
  have hev0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hev1 := hφ.eventually (gt_mem_nhds (div_pos hη (by norm_num : (0 : ℝ) < 4)))
  have hev2 := hGφ.eventually (gt_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 4)))
  rcases (hev0.and (hev1.and hev2)).exists with ⟨ε, hε, h1, h2⟩
  have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
  have hInt1_cube : IntegrableOn (fun x => |φ.val x - a| / η) unitCube3 volume :=
    (((φ.memLp_val.integrable one_le_two).sub (integrable_const a)).abs).div_const η
  have hInt2_cube : IntegrableOn (fun x => |Gφ.val x - b| / δ) unitCube3 volume :=
    (((Gφ.memLp_val.integrable one_le_two).sub (integrable_const b)).abs).div_const δ
  have hInt1 : IntegrableOn (fun x => |φ.val x - a| / η) (S ε) volume := hInt1_cube.mono_set (hsub ε hε)
  have hInt2 : IntegrableOn (fun x => |Gφ.val x - b| / δ) (S ε) volume := hInt2_cube.mono_set (hsub ε hε)
  have h1le : ∀ᵐ x ∂volume.restrict (S ε), (1 : ℝ) ≤ |φ.val x - a| / η + |Gφ.val x - b| / δ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub ε hε) hcomp] with x hx
    by_cases hclose : |φ.val x - a| < η
    · have hGlt : |G (φ.val x) - G a| < δ := by
        have := hGclose (by simpa [Real.dist_eq] using hclose)
        simpa [Real.dist_eq] using this
      have htri : |G a - b| ≤ |G (φ.val x) - G a| + |G (φ.val x) - b| := by
        have h := abs_sub_le (G a) (G (φ.val x)) b
        rwa [abs_sub_comm (G a) (G (φ.val x))] at h
      have hge2δ : 2 * δ ≤ |Gφ.val x - b| := by rw [hx]; dsimp [δ] at hGlt htri ⊢; linarith
      have hdiv2 : 2 ≤ |Gφ.val x - b| / δ := (le_div_iff₀ hδ).mpr (by linarith)
      have hnn1 : 0 ≤ |φ.val x - a| / η := div_nonneg (abs_nonneg _) hη.le
      linarith
    · push Not at hclose
      have hdiv1 : 1 ≤ |φ.val x - a| / η := (one_le_div hη).mpr hclose
      have hnn2 : 0 ≤ |Gφ.val x - b| / δ := div_nonneg (abs_nonneg _) hδ.le
      linarith
  have hInt12 : IntegrableOn (fun x => |φ.val x - a| / η + |Gφ.val x - b| / δ) (S ε) volume :=
    hInt1.add hInt2
  have hlow := integral_mono_ae
    (integrableOn_const (C := (1 : ℝ)) (hs := by rw [hvol ε hε]; simp))
    hInt12 h1le
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol ε hε,
    ENNReal.toReal_ofReal hε.1.le, integral_add hInt1 hInt2, integral_div, integral_div] at hlow
  have hεp : 0 < ε := hε.1
  have hb1 : (∫ x in S ε, |φ.val x - a|) < ε * (η / 4) := by
    have := mul_lt_mul_of_pos_left h1 hεp
    rw [← mul_assoc, mul_one_div_cancel hεp.ne', one_mul] at this
    exact this
  have hb2 : (∫ x in S ε, |Gφ.val x - b|) < ε * (δ / 4) := by
    have := mul_lt_mul_of_pos_left h2 hεp
    rw [← mul_assoc, mul_one_div_cancel hεp.ne', one_mul] at this
    exact this
  have hup1 : (∫ x in S ε, |φ.val x - a|) / η < ε / 4 := by
    rw [div_lt_iff₀ hη]; linarith
  have hup2 : (∫ x in S ε, |Gφ.val x - b|) / δ < ε / 4 := by
    rw [div_lt_iff₀ hδ]; linarith
  linarith [hεp]

/-- **Concrete compiled non-vacuous witness of `MultiTerminalEllipticOT1 2 unitCube3 (fun _ => 1) 1 1`.** -/
def multiTerminalEllipticOT1_unitCube :
    MultiTerminalEllipticOT1 2 unitCube3 (fun _ => 1) 1 1 where
  hΩ_meas := measurableSet_unitCube3
  hΩ_vol_pos := by rw [volume_real_unitCube3]; exact zero_lt_one
  hA := isUniformlyEllipticField_one unitCube3
  H1Zero := H1ZeroCube
  H1Zero_linear := by
    intro c₁ c₂ u₁ u₂ w hu₁ hu₂ hw_val hw_grad
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := hasSlabTrace_linearComb (S := slab0) (fun ε hε => slab0_subset hε.2)
        ![u₁, u₂] ![c₁, c₂] ![0, 0] w
        (fun a => by fin_cases a; exact hu₁.1; exact hu₂.1)
        (by filter_upwards [hw_val] with x hx; simpa [Fin.sum_univ_two] using hx)
      have h0 : ∑ a : Fin 2, ![c₁, c₂] a * ![(0 : ℝ), 0] a = 0 := by simp [Fin.sum_univ_two]
      rwa [h0] at h
    · have h := hasSlabTrace_linearComb (S := slab1) (fun ε hε => slab1_subset hε.2)
        ![u₁, u₂] ![c₁, c₂] ![0, 0] w
        (fun a => by fin_cases a; exact hu₁.2.1; exact hu₂.2.1)
        (by filter_upwards [hw_val] with x hx; simpa [Fin.sum_univ_two] using hx)
      have h0 : ∑ a : Fin 2, ![c₁, c₂] a * ![(0 : ℝ), 0] a = 0 := by simp [Fin.sum_univ_two]
      rwa [h0] at h
    · rw [integral_congr_ae (hw_grad.mono (fun x hx => hx 0)),
        integral_add ((u₁.memLp_grad 0).integrable one_le_two |>.const_mul c₁)
          ((u₂.memLp_grad 0).integrable one_le_two |>.const_mul c₂),
        integral_const_mul, integral_const_mul, hu₁.2.2, hu₂.2.2]
      ring
  HasPortTrace := HasPortTraceCube
  HasPortTrace_diff_zero := by
    intro u v w α hu hv hw_val hw_grad
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := hasSlabTrace_linearComb (S := slab0) (fun ε hε => slab0_subset hε.2)
        ![u, v] ![(1 : ℝ), -1] ![α 0, α 0] w
        (fun a => by fin_cases a; exact hu.1; exact hv.1)
        (by filter_upwards [hw_val] with x hx; simp [Fin.sum_univ_two]; linarith)
      have h0 : ∑ a : Fin 2, ![(1 : ℝ), -1] a * ![α 0, α 0] a = 0 := by simp [Fin.sum_univ_two]
      rwa [h0] at h
    · have h := hasSlabTrace_linearComb (S := slab1) (fun ε hε => slab1_subset hε.2)
        ![u, v] ![(1 : ℝ), -1] ![α 1, α 1] w
        (fun a => by fin_cases a; exact hu.2.1; exact hv.2.1)
        (by filter_upwards [hw_val] with x hx; simp [Fin.sum_univ_two]; linarith)
      have h0 : ∑ a : Fin 2, ![(1 : ℝ), -1] a * ![α 1, α 1] a = 0 := by simp [Fin.sum_univ_two]
      rwa [h0] at h
    · rw [integral_congr_ae (hw_grad.mono (fun x hx => hx 0)),
        integral_sub ((u.memLp_grad 0).integrable one_le_two)
          ((v.memLp_grad 0).integrable one_le_two),
        hu.2.2, hv.2.2]
      ring
  HasPortTrace_linearComb := by
    intro u α c w hu hw_val hw_grad
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hasSlabTrace_linearComb (S := slab0) (fun ε hε => slab0_subset hε.2)
        u c (fun a => α a 0) w (fun a => (hu a).1) hw_val
    · exact hasSlabTrace_linearComb (S := slab1) (fun ε hε => slab1_subset hε.2)
        u c (fun a => α a 1) w (fun a => (hu a).2.1) hw_val
    · rw [integral_congr_ae (hw_grad.mono (fun x hx => hx 0)),
        integral_finset_sum _ (fun a _ => ((u a).memLp_grad 0).integrable one_le_two |>.const_mul (c a))]
      simp_rw [integral_const_mul, fun a => (hu a).2.2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => by ring)
  connected_const_trace := by
    intro φ α htr hgrad0
    have h0 : (∫ x in unitCube3, φ.grad x 0) = 0 :=
      integral_eq_zero_of_ae (hgrad0.mono (fun x hx => hx 0))
    have heq : α 1 = α 0 := by linarith [htr.2.2]
    exact ⟨α 0, fun a => by fin_cases a; rfl; exact heq⟩
  hBasis := ![h0_unitCube, h1_unitCube]
  hBasis_harmonic := by
    intro a v hv
    fin_cases a
    · change (∫ x in unitCube3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (v.grad x) (h0_unitCube.grad x)) = 0
      have hpt : ∀ x : E3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (v.grad x) (h0_unitCube.grad x) =
          -(v.grad x 0) := fun x => by
        unfold matInner; simp [h0_unitCube, Matrix.one_apply, stdBasis]
      simp_rw [hpt, integral_neg, hv.2.2, sub_self, neg_zero]
    · change (∫ x in unitCube3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (v.grad x) (h1_unitCube.grad x)) = 0
      have hpt : ∀ x : E3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (v.grad x) (h1_unitCube.grad x) =
          v.grad x 0 := fun x => by
        unfold matInner; simp [h1_unitCube, Matrix.one_apply, stdBasis]
      simp_rw [hpt, hv.2.2, sub_self]
  hBasis_trace := by
    intro a
    fin_cases a
    · refine ⟨?_, ?_, ?_⟩
      · refine hasSlabTrace_of_bound (fun ε hε => slab0_subset hε.2)
          (fun ε hε => volume_slab0 hε.1.le) (fun ε hε => ?_)
        have hm0 : MeasurableSet (slab0 ε) :=
          (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
            (splitCoord3 0).measurable
        filter_upwards [ae_restrict_mem hm0] with x hx
        have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) ε := hx.1
        change |1 - x 0 - 1| ≤ ε
        rw [show (1 : ℝ) - x 0 - 1 = -(x 0) by ring, abs_neg, abs_of_pos hx0.1]
        exact hx0.2.le
      · refine hasSlabTrace_of_bound (fun ε hε => slab1_subset hε.2)
          (fun ε hε => volume_slab1 hε.1.le) (fun ε hε => ?_)
        have hm1 : MeasurableSet (slab1 ε) :=
          (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
            (splitCoord3 0).measurable
        filter_upwards [ae_restrict_mem hm1] with x hx
        have hx0 : x 0 ∈ Set.Ioo (1 - ε) 1 := hx.1
        change |1 - x 0 - 0| ≤ ε
        rw [sub_zero, abs_of_pos (by linarith [hx0.2])]; linarith [hx0.1]
      · simp [h0_unitCube, stdBasis, volume_real_unitCube3]
    · refine ⟨?_, ?_, ?_⟩
      · refine hasSlabTrace_of_bound (fun ε hε => slab0_subset hε.2)
          (fun ε hε => volume_slab0 hε.1.le) (fun ε hε => ?_)
        have hm0 : MeasurableSet (slab0 ε) :=
          (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
            (splitCoord3 0).measurable
        filter_upwards [ae_restrict_mem hm0] with x hx
        have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) ε := hx.1
        change |x 0 - 0| ≤ ε
        rw [sub_zero, abs_of_pos hx0.1]; exact hx0.2.le
      · refine hasSlabTrace_of_bound (fun ε hε => slab1_subset hε.2)
          (fun ε hε => volume_slab1 hε.1.le) (fun ε hε => ?_)
        have hm1 : MeasurableSet (slab1 ε) :=
          (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
            (splitCoord3 0).measurable
        filter_upwards [ae_restrict_mem hm1] with x hx
        have hx0 : x 0 ∈ Set.Ioo (1 - ε) 1 := hx.1
        change |x 0 - 1| ≤ ε
        rw [abs_of_neg (by linarith [hx0.2])]; linarith [hx0.1]
      · simp [h1_unitCube, stdBasis, volume_real_unitCube3]
  hBasis_bounds := by
    intro a
    filter_upwards [ae_restrict_mem measurableSet_unitCube3] with x hx
    have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := hx 0
    fin_cases a
    · change 0 ≤ 1 - x 0 ∧ 1 - x 0 ≤ 1; exact ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
    · change 0 ≤ x 0 ∧ x 0 ≤ 1; exact ⟨hx0.1.le, hx0.2.le⟩
  hBasis_sum_one := Eventually.of_forall (fun x => by
    simp [Fin.sum_univ_two, h0_unitCube, h1_unitCube])
  hBasis_grad_sum_zero := Eventually.of_forall (fun x i => by
    simp [Fin.sum_univ_two, h0_unitCube, h1_unitCube])
  harmonic_unique := by
    intro φ α hφ_harm hφ_tr
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    -- Build w = φ - (α 0 h0 + α 1 h1) ∈ H1ZeroCube
    let w : WeakH1 unitCube3 :=
      { val := fun x => φ.val x - (α 0 * h0_unitCube.val x + α 1 * h1_unitCube.val x)
        grad := fun x i => φ.grad x i - (α 0 * h0_unitCube.grad x i + α 1 * h1_unitCube.grad x i)
        memLp_val := φ.memLp_val.sub ((h0_unitCube.memLp_val.const_mul (α 0)).add
          (h1_unitCube.memLp_val.const_mul (α 1)))
        memLp_grad := fun i => (φ.memLp_grad i).sub (((h0_unitCube.memLp_grad i).const_mul (α 0)).add
          ((h1_unitCube.memLp_grad i).const_mul (α 1)))
        hasGrad := by
          intro i ψ hψ_cd hψ_supp hψ_tsupp
          have hφg := φ.hasGrad i ψ hψ_cd hψ_supp hψ_tsupp
          have h0g := h0_unitCube.hasGrad i ψ hψ_cd hψ_supp hψ_tsupp
          have h1g := h1_unitCube.hasGrad i ψ hψ_cd hψ_supp hψ_tsupp
          have hf_mem : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) 2 (volume.restrict unitCube3) := by
            have hc : Continuous (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
              (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
            have hs : HasCompactSupport (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
              HasCompactSupport.comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
                (hψ_supp.fderiv ℝ) rfl
            rcases hs.exists_bound_of_continuous hc with ⟨C, hC⟩
            exact MemLp.of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)
          have hψ_mem : MemLp ψ 2 (volume.restrict unitCube3) := by
            rcases hψ_supp.exists_bound_of_continuous hψ_cd.continuous with ⟨C, hC⟩
            exact MemLp.of_bound hψ_cd.continuous.aestronglyMeasurable C (Eventually.of_forall hC)
          have hL : (∫ x in unitCube3,
              (φ.val x - (α 0 * h0_unitCube.val x + α 1 * h1_unitCube.val x)) *
                fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
              (∫ x in unitCube3, φ.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) -
              (α 0 * (∫ x in unitCube3, h0_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) +
               α 1 * (∫ x in unitCube3, h1_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
            have hIφ : Integrable (fun x => φ.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1))
                (volume.restrict unitCube3) := φ.memLp_val.integrable_mul hf_mem
            have hI0 : Integrable (fun x => α 0 * (h0_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)))
                (volume.restrict unitCube3) := (h0_unitCube.memLp_val.integrable_mul hf_mem).const_mul (α 0)
            have hI1 : Integrable (fun x => α 1 * (h1_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)))
                (volume.restrict unitCube3) := (h1_unitCube.memLp_val.integrable_mul hf_mem).const_mul (α 1)
            have hI01 : Integrable (fun x =>
                α 0 * (h0_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) +
                α 1 * (h1_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)))
                (volume.restrict unitCube3) := hI0.add hI1
            have heq : (fun x => (φ.val x - (α 0 * h0_unitCube.val x + α 1 * h1_unitCube.val x)) *
                fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
                fun x => φ.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1) -
                  (α 0 * (h0_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) +
                   α 1 * (h1_unitCube.val x * fderiv ℝ ψ x (EuclideanSpace.single i 1))) := by
              funext x; ring
            rw [heq, integral_sub hIφ hI01, integral_add hI0 hI1,
              integral_const_mul, integral_const_mul]
          have hR : (∫ x in unitCube3,
              (φ.grad x i - (α 0 * h0_unitCube.grad x i + α 1 * h1_unitCube.grad x i)) * ψ x) =
              (∫ x in unitCube3, φ.grad x i * ψ x) -
              (α 0 * (∫ x in unitCube3, h0_unitCube.grad x i * ψ x) +
               α 1 * (∫ x in unitCube3, h1_unitCube.grad x i * ψ x)) := by
            have hIφ : Integrable (fun x => φ.grad x i * ψ x) (volume.restrict unitCube3) :=
              (φ.memLp_grad i).integrable_mul hψ_mem
            have hI0 : Integrable (fun x => α 0 * (h0_unitCube.grad x i * ψ x)) (volume.restrict unitCube3) :=
              ((h0_unitCube.memLp_grad i).integrable_mul hψ_mem).const_mul (α 0)
            have hI1 : Integrable (fun x => α 1 * (h1_unitCube.grad x i * ψ x)) (volume.restrict unitCube3) :=
              ((h1_unitCube.memLp_grad i).integrable_mul hψ_mem).const_mul (α 1)
            have hI01 : Integrable (fun x =>
                α 0 * (h0_unitCube.grad x i * ψ x) + α 1 * (h1_unitCube.grad x i * ψ x))
                (volume.restrict unitCube3) := hI0.add hI1
            have heq : (fun x => (φ.grad x i - (α 0 * h0_unitCube.grad x i + α 1 * h1_unitCube.grad x i)) * ψ x) =
                fun x => φ.grad x i * ψ x -
                  (α 0 * (h0_unitCube.grad x i * ψ x) + α 1 * (h1_unitCube.grad x i * ψ x)) := by
              funext x; ring
            rw [heq, integral_sub hIφ hI01, integral_add hI0 hI1,
              integral_const_mul, integral_const_mul]
          rw [hL, hR, hφg, h0g, h1g]; ring }
    have hw_zero : H1ZeroCube w := by
      have hh0_tr : HasPortTraceCube h0_unitCube (stdBasis 0) := by
        refine ⟨?_, ?_, ?_⟩
        · refine hasSlabTrace_of_bound (fun ε hε => slab0_subset hε.2)
            (fun ε hε => volume_slab0 hε.1.le) (fun ε hε => ?_)
          have hm0 : MeasurableSet (slab0 ε) :=
            (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
              (splitCoord3 0).measurable
          filter_upwards [ae_restrict_mem hm0] with x hx
          have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) ε := hx.1
          change |1 - x 0 - 1| ≤ ε
          rw [show (1 : ℝ) - x 0 - 1 = -(x 0) by ring, abs_neg, abs_of_pos hx0.1]
          exact hx0.2.le
        · refine hasSlabTrace_of_bound (fun ε hε => slab1_subset hε.2)
            (fun ε hε => volume_slab1 hε.1.le) (fun ε hε => ?_)
          have hm1 : MeasurableSet (slab1 ε) :=
            (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
              (splitCoord3 0).measurable
          filter_upwards [ae_restrict_mem hm1] with x hx
          have hx0 : x 0 ∈ Set.Ioo (1 - ε) 1 := hx.1
          change |1 - x 0 - 0| ≤ ε
          rw [sub_zero, abs_of_pos (by linarith [hx0.2])]; linarith [hx0.1]
        · simp [h0_unitCube, stdBasis, volume_real_unitCube3]
      have hh1_tr : HasPortTraceCube h1_unitCube (stdBasis 1) := by
        refine ⟨?_, ?_, ?_⟩
        · refine hasSlabTrace_of_bound (fun ε hε => slab0_subset hε.2)
            (fun ε hε => volume_slab0 hε.1.le) (fun ε hε => ?_)
          have hm0 : MeasurableSet (slab0 ε) :=
            (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
              (splitCoord3 0).measurable
          filter_upwards [ae_restrict_mem hm0] with x hx
          have hx0 : x 0 ∈ Set.Ioo (0 : ℝ) ε := hx.1
          change |x 0 - 0| ≤ ε
          rw [sub_zero, abs_of_pos hx0.1]; exact hx0.2.le
        · refine hasSlabTrace_of_bound (fun ε hε => slab1_subset hε.2)
            (fun ε hε => volume_slab1 hε.1.le) (fun ε hε => ?_)
          have hm1 : MeasurableSet (slab1 ε) :=
            (measurableSet_Ioo.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))).preimage
              (splitCoord3 0).measurable
          filter_upwards [ae_restrict_mem hm1] with x hx
          have hx0 : x 0 ∈ Set.Ioo (1 - ε) 1 := hx.1
          change |x 0 - 1| ≤ ε
          rw [abs_of_neg (by linarith [hx0.2])]; linarith [hx0.1]
        · simp [h1_unitCube, stdBasis, volume_real_unitCube3]
      refine ⟨?_, ?_, ?_⟩
      · have h := hasSlabTrace_linearComb (S := slab0) (fun ε hε => slab0_subset hε.2)
          ![φ, h0_unitCube, h1_unitCube] ![(1 : ℝ), -(α 0), -(α 1)] ![α 0, 1, 0] w
          (fun a => by fin_cases a; exact hφ_tr.1; exact hh0_tr.1; exact hh1_tr.1)
          (Eventually.of_forall (fun x => by dsimp [w]; simp [Fin.sum_univ_three]; ring))
        have h0 : ∑ a : Fin 3, ![(1 : ℝ), -(α 0), -(α 1)] a * ![α 0, 1, 0] a = 0 := by
          simp [Fin.sum_univ_three]
        rwa [h0] at h
      · have h := hasSlabTrace_linearComb (S := slab1) (fun ε hε => slab1_subset hε.2)
          ![φ, h0_unitCube, h1_unitCube] ![(1 : ℝ), -(α 0), -(α 1)] ![α 1, 0, 1] w
          (fun a => by fin_cases a; exact hφ_tr.2.1; exact hh0_tr.2.1; exact hh1_tr.2.1)
          (Eventually.of_forall (fun x => by dsimp [w]; simp [Fin.sum_univ_three]; ring))
        have h0 : ∑ a : Fin 3, ![(1 : ℝ), -(α 0), -(α 1)] a * ![α 1, 0, 1] a = 0 := by
          simp [Fin.sum_univ_three]
        rwa [h0] at h
      · have hInt0 := (φ.memLp_grad 0).integrable one_le_two
        have hIlin : Integrable (fun x => α 0 * h0_unitCube.grad x 0 + α 1 * h1_unitCube.grad x 0)
            (volume.restrict unitCube3) :=
          (((h0_unitCube.memLp_grad 0).integrable one_le_two).const_mul (α 0)).add
            (((h1_unitCube.memLp_grad 0).integrable one_le_two).const_mul (α 1))
        change (∫ x in unitCube3, φ.grad x 0 - (α 0 * h0_unitCube.grad x 0 + α 1 * h1_unitCube.grad x 0)) = 0 - 0
        rw [integral_sub hInt0 hIlin, integral_add
            (((h0_unitCube.memLp_grad 0).integrable one_le_two).const_mul (α 0))
            (((h1_unitCube.memLp_grad 0).integrable one_le_two).const_mul (α 1)),
          integral_const_mul, integral_const_mul, hφ_tr.2.2, hh0_tr.2.2, hh1_tr.2.2]
        simp [stdBasis]; ring
    -- Orthogonality: ∫ |∇w|² = ∫ ∇w · ∇φ - (α 0 ∫ ∇w · ∇h0 + α 1 ∫ ∇w · ∇h1) = 0!
    have h0_φ : (∫ x in unitCube3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (φ.grad x)) = 0 :=
      hφ_harm w hw_zero
    have h0_h0 : (∫ x in unitCube3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h0_unitCube.grad x)) = 0 := by
      have hpt : ∀ x, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h0_unitCube.grad x) = -(w.grad x 0) :=
        fun x => by unfold matInner; simp [h0_unitCube, Matrix.one_apply, stdBasis]
      simp_rw [hpt, integral_neg, hw_zero.2.2, sub_self, neg_zero]
    have h0_h1 : (∫ x in unitCube3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h1_unitCube.grad x)) = 0 := by
      have hpt : ∀ x, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h1_unitCube.grad x) = w.grad x 0 :=
        fun x => by unfold matInner; simp [h1_unitCube, Matrix.one_apply, stdBasis]
      simp_rw [hpt, hw_zero.2.2, sub_self]
    have hint_norm : (∫ x in unitCube3, vecNormSq (w.grad x)) = 0 := by
      have hpt : ∀ x, vecNormSq (w.grad x) =
          matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (φ.grad x) -
          (α 0 * matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h0_unitCube.grad x) +
           α 1 * matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h1_unitCube.grad x)) := fun x => by
        dsimp [w]; unfold vecNormSq vecDot matInner
        simp only [Fin.sum_univ_three, Matrix.one_apply]
        norm_num; ring
      have h1 : Integrable (fun x => matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (φ.grad x))
          (volume.restrict unitCube3) :=
        integrable_matInner_of_elliptic (isUniformlyEllipticField_one unitCube3) w.memLp_grad φ.memLp_grad
      have h2 : Integrable (fun x => α 0 * matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h0_unitCube.grad x))
          (volume.restrict unitCube3) :=
        (integrable_matInner_of_elliptic (isUniformlyEllipticField_one unitCube3) w.memLp_grad h0_unitCube.memLp_grad).const_mul (α 0)
      have h3 : Integrable (fun x => α 1 * matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h1_unitCube.grad x))
          (volume.restrict unitCube3) :=
        (integrable_matInner_of_elliptic (isUniformlyEllipticField_one unitCube3) w.memLp_grad h1_unitCube.memLp_grad).const_mul (α 1)
      have h23 : Integrable (fun x =>
          α 0 * matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h0_unitCube.grad x) +
          α 1 * matInner (1 : Matrix (Fin 3) (Fin 3) ℝ) (w.grad x) (h1_unitCube.grad x))
          (volume.restrict unitCube3) := h2.add h3
      simp_rw [hpt]
      rw [integral_sub h1 h23, integral_add h2 h3, integral_const_mul, integral_const_mul,
        h0_φ, h0_h0, h0_h1]
      ring
    have hae0 : ∀ᵐ x ∂volume.restrict unitCube3, vecNormSq (w.grad x) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun _ => vecNormSq_nonneg _))
        (integrable_vecDot_of_memLp w.memLp_grad w.memLp_grad)).mp hint_norm
    filter_upwards [hae0] with x hx i
    have hv := congr_fun ((vecNormSq_eq_zero_iff (w.grad x)).mp hx) i
    dsimp [w] at hv
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  lebesgue_point_trace_comp := by
    intro φ Gφ G α β hφ hGφ hcomp hcont a
    fin_cases a
    · exact hasSlabTrace_comp (fun ε hε => slab0_subset hε.2) (fun ε hε => volume_slab0 hε.1.le)
        hφ.1 hGφ.1 hcomp (hcont 0)
    · exact hasSlabTrace_comp (fun ε hε => slab1_subset hε.2) (fun ε hε => volume_slab1 hε.1.le)
        hφ.2.1 hGφ.2.1 hcomp (hcont 1)

/-- Concrete witness of `WeightedHarmonicBasisOT1` on `unitCube3` (`B = I`). -/
def weightedHarmonicBasisOT1_unitCube :
    WeightedHarmonicBasisOT1 multiTerminalEllipticOT1_unitCube (fun _ => 1) 1 1 where
  hB := isUniformlyEllipticField_one unitCube3
  ψBasis := multiTerminalEllipticOT1_unitCube.hBasis
  ψBasis_harmonic := multiTerminalEllipticOT1_unitCube.hBasis_harmonic
  ψBasis_trace := multiTerminalEllipticOT1_unitCube.hBasis_trace
  ψBasis_grad_sum_zero := multiTerminalEllipticOT1_unitCube.hBasis_grad_sum_zero

/-! ## 5. Concrete `WeightedHodgeOT2` on `unitCube3` (Hilbert Projection + Schwarz Symmetry) -/

lemma memLp_toE3 {u : E3 → Fin 3 → ℝ}
    (hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict unitCube3)) :
    MemLp (fun x => WithLp.toLp 2 (u x) : E3 → E3) 2 (volume.restrict unitCube3) := by
  have h0 : MemLp (fun x => u x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 (volume.restrict unitCube3) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).comp_memLp' (hu 0)
  have h1 : MemLp (fun x => u x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 (volume.restrict unitCube3) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).comp_memLp' (hu 1)
  have h2 : MemLp (fun x => u x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 (volume.restrict unitCube3) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).comp_memLp' (hu 2)
  have heq : (fun x : E3 => (WithLp.toLp 2 (u x) : E3)) =
      fun x => (u x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        u x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        u x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext x; ext j; fin_cases j <;> simp
  rw [heq]
  exact (h0.add h1).add h2

abbrev toLpE3 (u : E3 → Fin 3 → ℝ)
    (hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict unitCube3)) :
    Lp E3 2 (volume.restrict unitCube3) :=
  (memLp_toE3 hu).toLp (fun x => WithLp.toLp 2 (u x))

lemma inner_toLpE3 {u v : E3 → Fin 3 → ℝ}
    (hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict unitCube3))
    (hv : ∀ i : Fin 3, MemLp (fun x => v x i) 2 (volume.restrict unitCube3)) :
    ⟪toLpE3 u hu, toLpE3 v hv⟫_ℝ = ∫ x in unitCube3, vecDot (u x) (v x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_toE3 hu).coeFn_toLp, (memLp_toE3 hv).coeFn_toLp] with x hxu hxv
  rw [hxu, hxv, PiLp.inner_apply]
  unfold vecDot
  refine Finset.sum_congr rfl (fun i _ => by simp [mul_comm])

lemma memLp_of_LpE3 (f : Lp E3 2 (volume.restrict unitCube3)) (i : Fin 3) :
    MemLp (fun x => (f : E3 → E3) x i) 2 (volume.restrict unitCube3) := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp f)

def gradSubspaceCube : Submodule ℝ (Lp E3 2 (volume.restrict unitCube3)) :=
  Submodule.span ℝ
    ({f | ∃ v : WeakH1 unitCube3, H1ZeroCube v ∧ f = toLpE3 v.grad v.memLp_grad} ∪
     {f | ∃ a : Fin 2, f = toLpE3 ((![h0_unitCube, h1_unitCube] a).grad)
       ((![h0_unitCube, h1_unitCube] a).memLp_grad)})

def S0SubspaceCube : Submodule ℝ (Lp E3 2 (volume.restrict unitCube3)) :=
  gradSubspaceCubeᗮ

instance : CompleteSpace S0SubspaceCube :=
  (Submodule.isClosed_orthogonal gradSubspaceCube).completeSpace_coe

instance : S0SubspaceCube.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace S0SubspaceCube

lemma mem_S0SubspaceCube_iff (f : Lp E3 2 (volume.restrict unitCube3)) :
    f ∈ S0SubspaceCube ↔
      IsSolenoidalZeroFlux unitCube3 H1ZeroCube ![h0_unitCube, h1_unitCube]
        (fun x i => (f : E3 → E3) x i) := by
  rw [S0SubspaceCube, Submodule.mem_orthogonal]
  constructor
  · intro horth
    refine ⟨⟨memLp_of_LpE3 f, fun v hv => ?_⟩, fun a => ?_⟩
    · have hmem : toLpE3 v.grad v.memLp_grad ∈ gradSubspaceCube :=
        Submodule.subset_span (Or.inl ⟨v, hv, rfl⟩)
      have h0 := horth (toLpE3 v.grad v.memLp_grad) hmem
      rw [real_inner_comm, L2.inner_def] at h0
      have heq : (∫ x in unitCube3, ⟪(f : E3 → E3) x, (toLpE3 v.grad v.memLp_grad : E3 → E3) x⟫_ℝ) =
          ∫ x in unitCube3, vecDot (fun i => (f : E3 → E3) x i) (v.grad x) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_toE3 v.memLp_grad).coeFn_toLp] with x hxv
        rw [hxv, PiLp.inner_apply]; unfold vecDot
        exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
      linarith
    · have hmem : toLpE3 ((![h0_unitCube, h1_unitCube] a).grad)
          ((![h0_unitCube, h1_unitCube] a).memLp_grad) ∈ gradSubspaceCube :=
        Submodule.subset_span (Or.inr ⟨a, rfl⟩)
      have h0 := horth _ hmem
      rw [L2.inner_def] at h0
      have heq : (∫ x in unitCube3,
          ⟪(toLpE3 ((![h0_unitCube, h1_unitCube] a).grad)
              ((![h0_unitCube, h1_unitCube] a).memLp_grad) : E3 → E3) x, (f : E3 → E3) x⟫_ℝ) =
          ∫ x in unitCube3, vecDot ((![h0_unitCube, h1_unitCube] a).grad x) (fun i => (f : E3 → E3) x i) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_toE3 ((![h0_unitCube, h1_unitCube] a).memLp_grad)).coeFn_toLp] with x hxv
        rw [hxv, PiLp.inner_apply]; unfold vecDot
        exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
      linarith
  · rintro ⟨⟨_, hdiv⟩, hflux⟩ g hg
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx => by rw [inner_smul_left, hx, mul_zero]) hg
    rintro g (⟨v, hv, rfl⟩ | ⟨a, rfl⟩)
    · rw [real_inner_comm, L2.inner_def]
      have heq : (∫ x in unitCube3, ⟪(f : E3 → E3) x, (toLpE3 v.grad v.memLp_grad : E3 → E3) x⟫_ℝ) =
          ∫ x in unitCube3, vecDot (fun i => (f : E3 → E3) x i) (v.grad x) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_toE3 v.memLp_grad).coeFn_toLp] with x hxv
        rw [hxv, PiLp.inner_apply]; unfold vecDot
        exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
      rw [heq]; exact hdiv v hv
    · rw [L2.inner_def]
      have heq : (∫ x in unitCube3,
          ⟪(toLpE3 ((![h0_unitCube, h1_unitCube] a).grad)
              ((![h0_unitCube, h1_unitCube] a).memLp_grad) : E3 → E3) x, (f : E3 → E3) x⟫_ℝ) =
          ∫ x in unitCube3, vecDot ((![h0_unitCube, h1_unitCube] a).grad x) (fun i => (f : E3 → E3) x i) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_toE3 ((![h0_unitCube, h1_unitCube] a).memLp_grad)).coeFn_toLp] with x hxv
        rw [hxv, PiLp.inner_apply]; unfold vecDot
        exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
      rw [heq]; exact hflux a

lemma compact_curl_orth_all_weakH1 (ξ : E3 → ℝ) (nhat : Fin 3 → ℝ)
    (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_supp : HasCompactSupport ξ) (hξ_tsupp : tsupport ξ ⊆ unitCube3)
    (v : WeakH1 unitCube3) :
    (∫ x in unitCube3,
      vecDot (cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) nhat) (v.grad x)) = 0 := by
  let dξ : Fin 3 → E3 → ℝ := fun j x => fderiv ℝ ξ x (EuclideanSpace.single j 1)
  have hdξ_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (dξ j) := fun j =>
    (hξ_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdξ_supp : ∀ j : Fin 3, HasCompactSupport (dξ j) := fun j =>
    HasCompactSupport.comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (hξ_supp.fderiv ℝ) rfl
  have hdξ_tsupp : ∀ j : Fin 3, tsupport (dξ j) ⊆ unitCube3 := fun j => by
    refine Subset.trans ?_ hξ_tsupp
    refine Subset.trans
      (tsupport_comp_subset (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) rfl (fderiv ℝ ξ))
      (tsupport_fderiv_subset ℝ)
  have hdξ_memLp : ∀ j : Fin 3, MemLp (dξ j) 2 (volume.restrict unitCube3) := fun j => by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    rcases (hdξ_supp j).exists_bound_of_continuous (hdξ_cd j).continuous with ⟨C, hC⟩
    exact MemLp.of_bound (hdξ_cd j).continuous.aestronglyMeasurable C (Eventually.of_forall hC)
  -- Schwarz symmetry: ∂_i (dξ j) = ∂_j (dξ i) everywhere!
  have hschwarz : ∀ (i j : Fin 3) (x : E3),
      fderiv ℝ (dξ j) x (EuclideanSpace.single i 1) =
      fderiv ℝ (dξ i) x (EuclideanSpace.single j 1) := by
    intro i j x
    have hsym := (hξ_cd.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    have h1 : fderiv ℝ (dξ j) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ ξ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      have hd : HasFDerivAt (fderiv ℝ ξ) (fderiv ℝ (fderiv ℝ ξ) x) x :=
        ((hξ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      exact ((hd.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)).fderiv ▸
        by simp)
    have h2 : fderiv ℝ (dξ i) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ ξ) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
      have hd : HasFDerivAt (fderiv ℝ ξ) (fderiv ℝ (fderiv ℝ ξ) x) x :=
        ((hξ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      exact ((hd.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)).fderiv ▸
        by simp)
    rw [h1, h2]
    exact hsym.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  -- Cross-term cancellation via v.hasGrad + Schwarz symmetry
  have hpair : ∀ (i j : Fin 3),
      (∫ x in unitCube3, dξ j x * v.grad x i) = ∫ x in unitCube3, dξ i x * v.grad x j := by
    intro i j
    have hi := v.hasGrad i (dξ j) (hdξ_cd j) (hdξ_supp j) (hdξ_tsupp j)
    have hj := v.hasGrad j (dξ i) (hdξ_cd i) (hdξ_supp i) (hdξ_tsupp i)
    have hmul_comm1 : (∫ x in unitCube3, dξ j x * v.grad x i) = ∫ x in unitCube3, v.grad x i * dξ j x :=
      integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _))
    have hmul_comm2 : (∫ x in unitCube3, dξ i x * v.grad x j) = ∫ x in unitCube3, v.grad x j * dξ i x :=
      integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _))
    have hEq : (∫ x in unitCube3, v.val x * fderiv ℝ (dξ j) x (EuclideanSpace.single i 1)) =
        ∫ x in unitCube3, v.val x * fderiv ℝ (dξ i) x (EuclideanSpace.single j 1) :=
      integral_congr_ae (Eventually.of_forall (fun x => by dsimp only; rw [hschwarz i j x]))
    linarith
  have hInt : ∀ (i j : Fin 3), Integrable (fun x => dξ j x * v.grad x i) (volume.restrict unitCube3) :=
    fun i j => (hdξ_memLp j).integrable_mul (v.memLp_grad i)
  have hexp : (fun x => vecDot (cross3 (fun i => dξ i x) nhat) (v.grad x)) =
      fun x =>
        nhat 2 * (dξ 1 x * v.grad x 0 - dξ 0 x * v.grad x 1) +
        nhat 0 * (dξ 2 x * v.grad x 1 - dξ 1 x * v.grad x 2) +
        nhat 1 * (dξ 0 x * v.grad x 2 - dξ 2 x * v.grad x 0) := by
    funext x
    unfold vecDot cross3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  change (∫ x in unitCube3, vecDot (cross3 (fun i => dξ i x) nhat) (v.grad x)) = 0
  rw [hexp]
  have hA : Integrable (fun x => nhat 2 * (dξ 1 x * v.grad x 0 - dξ 0 x * v.grad x 1))
      (volume.restrict unitCube3) := ((hInt 0 1).sub (hInt 1 0)).const_mul (nhat 2)
  have hB : Integrable (fun x => nhat 0 * (dξ 2 x * v.grad x 1 - dξ 1 x * v.grad x 2))
      (volume.restrict unitCube3) := ((hInt 1 2).sub (hInt 2 1)).const_mul (nhat 0)
  have hC : Integrable (fun x => nhat 1 * (dξ 0 x * v.grad x 2 - dξ 2 x * v.grad x 0))
      (volume.restrict unitCube3) := ((hInt 2 0).sub (hInt 0 2)).const_mul (nhat 1)
  have hAB : Integrable (fun x =>
      nhat 2 * (dξ 1 x * v.grad x 0 - dξ 0 x * v.grad x 1) +
      nhat 0 * (dξ 2 x * v.grad x 1 - dξ 1 x * v.grad x 2))
      (volume.restrict unitCube3) := hA.add hB
  rw [integral_add hAB hC, integral_add hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (hInt 0 1) (hInt 1 0), integral_sub (hInt 1 2) (hInt 2 1),
    integral_sub (hInt 2 0) (hInt 0 2), hpair 0 1, hpair 1 2, hpair 2 0]
  ring

/-- **Concrete compiled non-vacuous witness of `WeightedHodgeOT2 2 unitCube3 (fun _ => 1) 1 1`.**
Uses Mathlib's Hilbert-space orthogonal projection `S0SubspaceCube.starProjection` onto
`S0SubspaceCube = gradSubspaceCubeᗮ` in `Lp E3 2 (volume.restrict unitCube3)`. -/
def weightedHodgeOT2_unitCube :
    WeightedHodgeOT2 2 unitCube3 (fun _ => 1) 1 1 where
  hΩ_meas := measurableSet_unitCube3
  hB := isUniformlyEllipticField_one unitCube3
  H1Zero := H1ZeroCube
  ψBasis := ![h0_unitCube, h1_unitCube]
  ψBasis_harmonic := multiTerminalEllipticOT1_unitCube.hBasis_harmonic
  projSol := fun u =>
    if hu : ∀ i : Fin 3, MemLp (fun x => u x i) 2 (volume.restrict unitCube3) then
      let p : Lp E3 2 (volume.restrict unitCube3) := S0SubspaceCube.starProjection (toLpE3 u hu)
      fun x i => (p : E3 → E3) x i
    else fun _ _ => 0
  projSol_mem := by
    intro u hu
    split_ifs
    exact (mem_S0SubspaceCube_iff _).mp (Submodule.starProjection_apply_mem S0SubspaceCube (toLpE3 u hu))
  projSol_orth := by
    intro u w hu hw
    split_ifs
    set p : Lp E3 2 (volume.restrict unitCube3) := S0SubspaceCube.starProjection (toLpE3 u hu)
    have hw_lp : toLpE3 w hw.1.1 ∈ S0SubspaceCube := by
      rw [mem_S0SubspaceCube_iff]
      refine ⟨⟨memLp_of_LpE3 _, fun v hv => ?_⟩, fun a => ?_⟩
      · have hcongr : (∫ x in unitCube3, vecDot (fun i => (toLpE3 w hw.1.1 : E3 → E3) x i) (v.grad x)) =
            ∫ x in unitCube3, vecDot (w x) (v.grad x) := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_toE3 hw.1.1).coeFn_toLp] with x hx
          have : (fun i => (toLpE3 w hw.1.1 : E3 → E3) x i) = w x := by funext i; rw [hx]
          rw [this]
        rw [hcongr]; exact hw.1.2 v hv
      · have hcongr : (∫ x in unitCube3, vecDot ((![h0_unitCube, h1_unitCube] a).grad x)
            (fun i => (toLpE3 w hw.1.1 : E3 → E3) x i)) =
            ∫ x in unitCube3, vecDot ((![h0_unitCube, h1_unitCube] a).grad x) (w x) := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_toE3 hw.1.1).coeFn_toLp] with x hx
          have : (fun i => (toLpE3 w hw.1.1 : E3 → E3) x i) = w x := by funext i; rw [hx]
          rw [this]
        rw [hcongr]; exact hw.2 a
    have horth : ⟪toLpE3 u hu - p, toLpE3 w hw.1.1⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (toLpE3 u hu) (toLpE3 w hw.1.1) hw_lp
    rw [L2.inner_def] at horth
    have hcongr : (∫ x in unitCube3, matInner (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹
        (fun i => u x i - (p : E3 → E3) x i) (w x)) =
        ∫ x in unitCube3, ⟪((toLpE3 u hu - p : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x,
          (toLpE3 w hw.1.1 : E3 → E3) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (toLpE3 u hu) p, (memLp_toE3 hu).coeFn_toLp,
        (memLp_toE3 hw.1.1).coeFn_toLp] with x hsub hxu hxw
      rw [hsub, Pi.sub_apply, hxu, hxw, PiLp.inner_apply, inv_one]
      unfold matInner
      simp only [Fin.sum_univ_three, Matrix.one_apply, PiLp.sub_apply]
      norm_num; ring
    rw [hcongr, horth]
  divFree_decomp := by
    intro u hu_div
    have hu := hu_div.1
    split_ifs with h
    swap
    · exact absurd hu h
    set c : ℝ := ∫ x in unitCube3, u x 0
    refine ⟨![0, c], ?_⟩
    -- Let uh = c • toLpE3 h1_unitCube.grad ∈ gradSubspaceCube, and w = toLpE3 u hu - uh ∈ S0SubspaceCube!
    set uh : Lp E3 2 (volume.restrict unitCube3) := c • toLpE3 h1_unitCube.grad h1_unitCube.memLp_grad
    have huh_mem : uh ∈ gradSubspaceCube :=
      Submodule.smul_mem _ c (Submodule.subset_span (Or.inr ⟨1, rfl⟩))
    have hw_mem : toLpE3 u hu - uh ∈ S0SubspaceCube := by
      rw [mem_S0SubspaceCube_iff]
      refine ⟨⟨memLp_of_LpE3 _, fun v hv => ?_⟩, fun a => ?_⟩
      · have hcongr : (∫ x in unitCube3, vecDot (fun i => ((toLpE3 u hu - uh : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x i) (v.grad x)) =
            (∫ x in unitCube3, vecDot (u x) (v.grad x)) - c * (∫ x in unitCube3, v.grad x 0) := by
          have h1 : ∀ᵐ x ∂volume.restrict unitCube3,
              vecDot (fun i => ((toLpE3 u hu - uh : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x i) (v.grad x) =
              vecDot (u x) (v.grad x) - c * v.grad x 0 := by
            filter_upwards [Lp.coeFn_sub (toLpE3 u hu) uh, Lp.coeFn_smul c (toLpE3 h1_unitCube.grad h1_unitCube.memLp_grad),
              (memLp_toE3 hu).coeFn_toLp, (memLp_toE3 h1_unitCube.memLp_grad).coeFn_toLp] with x hsub hsm hxu hxh
            have hpt : ∀ i : Fin 3, ((toLpE3 u hu - uh : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x i =
                u x i - c * stdBasis 0 i := fun i => by
              rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hxu, hxh]
              simp [h1_unitCube]
            unfold vecDot
            simp only [Fin.sum_univ_three, hpt, stdBasis]
            norm_num; ring
          have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
          rw [integral_congr_ae h1, integral_sub (integrable_vecDot_of_memLp hu v.memLp_grad)
            (((v.memLp_grad 0).integrable one_le_two).const_mul c), integral_const_mul]
        rw [hcongr, hu_div.2 v hv, hv.2.2, sub_self, mul_zero, sub_zero]
      · have hcongr : (∫ x in unitCube3, vecDot ((![h0_unitCube, h1_unitCube] a).grad x)
            (fun i => ((toLpE3 u hu - uh : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x i)) =
            (∫ x in unitCube3, vecDot ((![h0_unitCube, h1_unitCube] a).grad x) (u x)) -
            c * (∫ x in unitCube3, (![h0_unitCube, h1_unitCube] a).grad x 0) := by
          have h1 : ∀ᵐ x ∂volume.restrict unitCube3,
              vecDot ((![h0_unitCube, h1_unitCube] a).grad x)
                (fun i => ((toLpE3 u hu - uh : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x i) =
              vecDot ((![h0_unitCube, h1_unitCube] a).grad x) (u x) -
                c * (![h0_unitCube, h1_unitCube] a).grad x 0 := by
            filter_upwards [Lp.coeFn_sub (toLpE3 u hu) uh, Lp.coeFn_smul c (toLpE3 h1_unitCube.grad h1_unitCube.memLp_grad),
              (memLp_toE3 hu).coeFn_toLp, (memLp_toE3 h1_unitCube.memLp_grad).coeFn_toLp] with x hsub hsm hxu hxh
            have hpt : ∀ i : Fin 3, ((toLpE3 u hu - uh : Lp E3 2 (volume.restrict unitCube3)) : E3 → E3) x i =
                u x i - c * stdBasis 0 i := fun i => by
              rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hxu, hxh]
              simp [h1_unitCube]
            unfold vecDot
            simp only [Fin.sum_univ_three, hpt, stdBasis]
            norm_num; ring
          have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
          rw [integral_congr_ae h1, integral_sub
            (integrable_vecDot_of_memLp ((![h0_unitCube, h1_unitCube] a).memLp_grad) hu)
            ((((![h0_unitCube, h1_unitCube] a).memLp_grad 0).integrable one_le_two).const_mul c),
            integral_const_mul]
        rw [hcongr]
        fin_cases a
        · have hdot0 : (fun x => vecDot (h0_unitCube.grad x) (u x)) = fun x => -(u x 0) := by
            funext x; unfold vecDot; simp [h0_unitCube, stdBasis]
          change (∫ x in unitCube3, vecDot (h0_unitCube.grad x) (u x)) -
            c * (∫ x in unitCube3, h0_unitCube.grad x 0) = 0
          rw [hdot0, integral_neg]
          simp [h0_unitCube, stdBasis, volume_real_unitCube3, c]
        · have hdot1 : (fun x => vecDot (h1_unitCube.grad x) (u x)) = fun x => u x 0 := by
            funext x; unfold vecDot; simp [h1_unitCube, stdBasis]
          change (∫ x in unitCube3, vecDot (h1_unitCube.grad x) (u x)) -
            c * (∫ x in unitCube3, h1_unitCube.grad x 0) = 0
          rw [hdot1]
          simp [h1_unitCube, stdBasis, volume_real_unitCube3, c]
    -- Since toLpE3 u hu = uh + (toLpE3 u hu - uh) with uh ∈ gradSubspaceCube = S0⊥ and (u - uh) ∈ S0,
    -- starProjection (toLpE3 u hu) = toLpE3 u hu - uh!
    have hproj_eq : S0SubspaceCube.starProjection (toLpE3 u hu) = toLpE3 u hu - uh := by
      have hdecomp : toLpE3 u hu = uh + (toLpE3 u hu - uh) := by abel
      conv_lhs => rw [hdecomp]
      rw [map_add]
      have huh_zero : S0SubspaceCube.starProjection uh = 0 := by
        set q := S0SubspaceCube.starProjection uh
        have hq_mem : q ∈ S0SubspaceCube := Submodule.starProjection_apply_mem S0SubspaceCube uh
        have h1 : ⟪uh, q⟫_ℝ = 0 := hq_mem uh huh_mem
        have h2 : ⟪uh - q, q⟫_ℝ = 0 :=
          Submodule.starProjection_inner_eq_zero uh q hq_mem
        rw [inner_sub_left, h1, zero_sub, neg_eq_zero] at h2
        exact inner_self_eq_zero.mp h2
      have hw_fix : S0SubspaceCube.starProjection (toLpE3 u hu - uh) = toLpE3 u hu - uh :=
        Submodule.starProjection_eq_self_iff.mpr hw_mem
      rw [huh_zero, hw_fix, zero_add]
    rw [hproj_eq]
    filter_upwards [Lp.coeFn_sub (toLpE3 u hu) uh,
      Lp.coeFn_smul c (toLpE3 h1_unitCube.grad h1_unitCube.memLp_grad),
      (memLp_toE3 hu).coeFn_toLp, (memLp_toE3 h1_unitCube.memLp_grad).coeFn_toLp] with x hsub hsm hxu hxh i
    dsimp only
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hxu, hxh]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, zero_add]
    have hmv : matMulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) (h1_unitCube.grad x) i = h1_unitCube.grad x i := by
      unfold matMulVec; simp [Matrix.one_apply]
    rw [hmv]
    simp [PiLp.sub_apply, PiLp.smul_apply]
  compact_curl_mem_S0 := by
    intro ξ nhat hξ_cd hξ_supp hξ_tsupp
    refine ⟨⟨?_, fun v _ => compact_curl_orth_all_weakH1 ξ nhat hξ_cd hξ_supp hξ_tsupp v⟩,
      fun a => ?_⟩
    · intro i
      have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
      have hd_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x => fderiv ℝ ξ x (EuclideanSpace.single j 1)) :=
        fun j => (hξ_cd.fderiv_right (by simp)).clm_apply contDiff_const
      have hd_supp : ∀ j : Fin 3, HasCompactSupport (fun x => fderiv ℝ ξ x (EuclideanSpace.single j 1)) :=
        fun j => HasCompactSupport.comp_left (g := fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
          (hξ_supp.fderiv ℝ) rfl
      have hc : Continuous (fun x => cross3 (fun j => fderiv ℝ ξ x (EuclideanSpace.single j 1)) nhat i) := by
        fin_cases i <;>
        · dsimp [cross3]
          exact ((hd_cd _).continuous.mul continuous_const).sub ((hd_cd _).continuous.mul continuous_const)
      have hs : HasCompactSupport (fun x => cross3 (fun j => fderiv ℝ ξ x (EuclideanSpace.single j 1)) nhat i) := by
        fin_cases i <;>
        · dsimp [cross3]
          exact ((hd_supp _).mul_right).sub ((hd_supp _).mul_right)
      rcases hs.exists_bound_of_continuous hc with ⟨C, hC⟩
      exact MemLp.of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)
    · have hcomm : (∫ x in unitCube3,
          vecDot ((![h0_unitCube, h1_unitCube] a).grad x)
            (cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) nhat)) =
          ∫ x in unitCube3,
            vecDot (cross3 (fun i => fderiv ℝ ξ x (EuclideanSpace.single i 1)) nhat)
              ((![h0_unitCube, h1_unitCube] a).grad x) :=
        integral_congr_ae (Eventually.of_forall (fun x => vecDot_comm _ _))
      rw [hcomm]
      exact compact_curl_orth_all_weakH1 ξ nhat hξ_cd hξ_supp hξ_tsupp (![h0_unitCube, h1_unitCube] a)

/-! ## 6. Concrete Witnesses for OT-3, OT-4, OT-5a, OT-5b, OT-6a, OT-6b, and Smooth Bump -/

/-- **Concrete witness of `FedererCoareaOT5` on `unitCube3` (`f(x) = x_0`, `sliceArea ≡ 1`).** -/
theorem federerCoareaOT5_unitCube :
    FedererCoareaOT5 unitCube3 1 (fun x => x 0) (fun _ => stdBasis 0) (fun _ => 1) := by
  have hnorm : vecNormSq (stdBasis (d := 3) 0) = 1 := by
    unfold vecNormSq vecDot stdBasis; simp
  refine ⟨zero_lt_one, ?_, fun _ => zero_le_one, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_unitCube3] with x hx
    exact ⟨(hx 0).1.le, (hx 0).2.le, by rw [hnorm]⟩
  · intro g _ _ _ hg_int
    simp_rw [hnorm, Real.sqrt_one, mul_one]
    have hg_Ioo : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume := by
      have hg1 : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume := by
        simpa only [IntegrableOn, mul_one] using hg_int
      exact hg1.mono_set Set.Ioo_subset_Ioc_self
    rw [setIntegral_unitCube3_coord0 hg_Ioo, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- **Concrete witness of `LionsMagenesSliceOT6` for every `δ > 0`**
(`L_x = A_⊥ = T = ρ_a = j_* = 1`, `ρ_b = 2`, `f_δ(x) = (1 + x + δ)⁻¹`, `df_δ(x) = -(1 + x + δ)⁻²`). -/
theorem lionsMagenesSliceOT6_witness {δ : ℝ} (hδ : 0 < δ) :
    LionsMagenesSliceOT6 1 1 1 1 2 1 δ
      (fun x => 1 / (1 + x + δ)) (fun x => -(1 / (1 + x + δ) ^ 2)) := by
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, hδ, ?_⟩
  intro p p' hp_deriv hp'_cont
  have hf_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => 1 / (1 + t + δ)) (-(1 / (1 + x + δ) ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hpos : 0 < 1 + x + δ := by linarith [hx.1]
    have hlin : HasDerivAt (fun t : ℝ => 1 + t + δ) 1 x := by
      simpa using ((hasDerivAt_id x).const_add 1).add_const δ
    have hdiv := (hasDerivAt_const x (1 : ℝ)).div hlin hpos.ne'
    convert hdiv using 1
    ring
  have hprod_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => (p t - 1) * (1 / (1 + t + δ)))
        (p' x * (1 / (1 + x + δ)) + (p x - 1) * (-(1 / (1 + x + δ) ^ 2))) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hx
    have h1 : HasDerivAt (fun t => p t - 1) (p' x) x := (hp_deriv x hxIcc).sub_const 1
    exact h1.mul (hf_deriv x hx)
  have hp_cont : ContinuousOn p (Set.Icc (0 : ℝ) 1) :=
    fun x hx => (hp_deriv x hx).continuousAt.continuousWithinAt
  have hinv_cont : ContinuousOn (fun x : ℝ => 1 / (1 + x + δ)) (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => by linarith [hx.1])
  have hinv2_cont : ContinuousOn (fun x : ℝ => -(1 / (1 + x + δ) ^ 2)) (Set.Icc (0 : ℝ) 1) :=
    (ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => by
      have hpos : 0 < 1 + x + δ := by linarith [hx.1]
      exact (sq_pos_of_pos hpos).ne')).neg
  have hi1 : IntervalIntegrable (fun x => p' x * (1 / (1 + x + δ))) volume 0 1 :=
    (hp'_cont.mul hinv_cont).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x => (p x - 1) * (-(1 / (1 + x + δ) ^ 2))) volume 0 1 :=
    ((hp_cont.sub continuousOn_const).mul hinv2_cont).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hFTC
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : (1 : ℝ) + 1 + δ = 2 + δ := by ring
  have h0 : (1 : ℝ) + 0 + δ = 1 + δ := by ring
  rw [h1, h0] at hFTC
  linarith

/-- **Concrete witness of `CoareaDisintegrationOT6` on `unitCube3`**
(`h(x) = x_0`, `C_D = 1`, `Kρ(x) = x_0`, `a_j ≡ Q`, `a_k ≡ 1`, `weight ≡ 1`, `σ̃(k) = 1 + k²`). -/
def coareaDisintegrationOT6_unitCube (Q : ℝ) :
    CoareaDisintegrationOT6 unitCube3 1 (fun k => 1 + k ^ 2)
      (fun x => x 0) (fun x => x 0) (fun _ => Q) (fun _ => 1) (fun _ => 1) where
  hCD := zero_lt_one
  kbar := fun s => s
  ajbar := fun _ => Q
  akbar := fun _ => 1
  kbar_int := (continuous_id.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  ajbar_int := integrable_const Q
  akbar_int := integrable_const 1
  k_weighted_int := by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    simpa only [mul_one] using (memLp_coord_unitCube3 0).integrable one_le_two
  aj_weighted_int := by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    exact integrable_const (Q * 1)
  ak_weighted_int := by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    exact integrable_const ((1 : ℝ) * 1)
  pushforward_k := by
    intro ψ hψ
    simp only [div_one, one_mul, mul_one]
    have hg : IntegrableOn (fun s => ψ s * s) (Set.Ioo (0 : ℝ) 1) volume :=
      ((hψ.mul continuousOn_id).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [setIntegral_unitCube3_coord0 hg, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  pushforward_aj := by
    intro ψ hψ
    simp only [div_one, one_mul, mul_one]
    have hg : IntegrableOn (fun s => ψ s * Q) (Set.Ioo (0 : ℝ) 1) volume :=
      ((hψ.mul continuousOn_const).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    rw [setIntegral_unitCube3_coord0 hg, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  pushforward_ak := by
    intro ψ hψ
    simp only [div_one, one_mul, mul_one]
    have hg : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume :=
      hψ.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [setIntegral_unitCube3_coord0 hg, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  cond_cost_int := by
    have hc : ContinuousOn (fun s : ℝ => (Q + 1) ^ 2 / (1 + s ^ 2)) (Set.Icc (0 : ℝ) 1) :=
      ContinuousOn.div continuousOn_const (by fun_prop) (fun s _ => (by positivity : (0 : ℝ) < 1 + s ^ 2).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  amb_cost_int := by
    have : IsFiniteMeasure (volume.restrict unitCube3) := ⟨by simp [volume_unitCube3]⟩
    have hc : Continuous (fun x : E3 => ((Q + 1) ^ 2 / (1 + (x 0) ^ 2)) * 1) := by
      refine Continuous.mul (Continuous.div continuous_const
        (continuous_const.add ((EuclideanSpace.proj 0).continuous.pow 2))
        (fun x => (by positivity : (0 : ℝ) < 1 + (x 0) ^ 2).ne')) continuous_const
    refine Integrable.mono' (integrable_const ((Q + 1) ^ 2)) hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one]
    exact div_le_self (sq_nonneg _) (by linarith [sq_nonneg (x 0)])
  cond_jensen := by
    intro _
    simp only [div_one, one_mul, mul_one]
    have hg : IntegrableOn (fun s : ℝ => (Q + 1) ^ 2 / (1 + s ^ 2)) (Set.Ioo (0 : ℝ) 1) volume := by
      have hc : ContinuousOn (fun s : ℝ => (Q + 1) ^ 2 / (1 + s ^ 2)) (Set.Icc (0 : ℝ) 1) :=
        ContinuousOn.div continuousOn_const (by fun_prop) (fun s _ => by positivity)
      exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [setIntegral_unitCube3_coord0 hg, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- Zero `WeakH1` function on any finite-volume domain (used in the concentric-balls witness). -/
def zeroWeakH1 (Ω : Set E3) : WeakH1 Ω where
  val := fun _ => 0
  grad := fun _ _ => 0
  memLp_val := MemLp.zero
  memLp_grad := fun _ => MemLp.zero
  hasGrad := fun _ _ _ _ _ => by simp

/-- Test of the abstract shell interface on concentric balls with exact volumes,
zero profiles and constant energy functions. -/
def polyaSzegoRearrangementOT5_concentric :
    PolyaSzegoRearrangementOT5 (Metric.ball (0 : E3) 1) (Metric.ball (0 : E3) 2) 1 2
      (fun A B => A = Metric.ball (0 : E3) 1 ∧ B = Metric.ball (0 : E3) 2)
      (fun _ => 8 * Real.pi) (fun _ => 8 * Real.pi) where
  hrIn := zero_lt_one
  hlt := one_lt_two
  hnested := by
    rw [closure_ball (0 : E3) one_ne_zero]
    exact Metric.closedBall_subset_ball one_lt_two
  hVin := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  hVout := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  uHarm := zeroWeakH1 (Metric.ball (0 : E3) 2)
  uStar := zeroWeakH1 (Metric.ball (0 : E3) 2)
  polya_szego_le := le_rfl
  brothers_ziemer_eq := by simp

/-- Test on the unit disk with area π, using the input 1.84118378 and its square.
The decimal is prescribed, with no computation of a Bessel zero or spectrum. -/
theorem szegoWeinbergerOT4_disk :
    SzegoWeinbergerOT4
      (fun Ωp => Ωp = Metric.ball (0 : E2) 1)
      (fun _ => (1.84118378 : ℝ) ^ 2)
      1.84118378
      (fun Ωp => Ωp = Metric.ball (0 : E2) 1) := by
  refine ⟨by norm_num, ?_⟩
  intro Ωp hΩp _
  subst hΩp
  have hvol : volume.real (Metric.ball (0 : E2) 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hvol, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  exact ⟨by positivity, le_rfl, by simp⟩

/-- **Concrete consistency check of `OnofriCianchiOT3` on `unitSquare2`**:
`0 < θ_min = π/2`, `0 < volume.real unitSquare2 = 1`, and every constant profile `u ≡ c`
satisfies the Moser–Trudinger–Onofri inequality with `C_Onofri = 0` with exact equality `2c = 2c`. -/
theorem onofriCianchi_unitSquare2_const_check (c : ℝ) :
    0 < Real.pi / 2 ∧
    0 < volume.real unitSquare2 ∧
    Real.log ((∫ _ in unitSquare2, Real.exp (2 * c)) / volume.real unitSquare2) ≤
      2 * ((∫ _ in unitSquare2, c) / volume.real unitSquare2) +
      (1 / (2 * (Real.pi / 2))) * (∫ _ in unitSquare2, vecNormSq (fun _ : Fin 2 => (0 : ℝ))) + 0 := by
  refine ⟨by positivity, by rw [volume_real_unitSquare2]; exact zero_lt_one, ?_⟩
  have hv0 : vecNormSq (fun _ : Fin 2 => (0 : ℝ)) = 0 := by
    unfold vecNormSq vecDot; simp
  simp_rw [hv0, integral_zero, setIntegral_const, smul_eq_mul, volume_real_unitSquare2,
    one_mul, div_one, Real.log_exp, mul_zero, add_zero, le_rfl]

/-- **Concrete nonzero `C_c^∞(unitCube3)` bump witness** (via `ContDiffBump` centered at
`(1/2, 1/2, 1/2)` with `rIn = 1/8, rOut = 1/4`), proving that the `Theorem3` dipole positivity
hypothesis `∃ ξ, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ Ω ∧ 0 < ∫_Ω ξ` is non-vacuous! -/
theorem nonzero_smooth_bump_unitCube3 :
    ∃ ξ : E3 → ℝ,
      ContDiff ℝ ∞ ξ ∧
      HasCompactSupport ξ ∧
      tsupport ξ ⊆ unitCube3 ∧
      0 < ∫ x in unitCube3, ξ x := by
  let center : E3 := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))
  let b : ContDiffBump center :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · -- tsupport b ⊆ closedBall center (1/4) ⊆ unitCube3
    intro x hx
    have hball : x ∈ Metric.closedBall center (1 / 4) := b.tsupport_eq ▸ hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    intro i
    have hcoord : |x i - (1 / 2 : ℝ)| ≤ 1 / 4 := by
      have h1 := PiLp.norm_apply_le (x - center) i
      have h2 : ‖(x - center) i‖ = |x i - 1 / 2| := by
        simp [center, Real.norm_eq_abs]
      linarith
    rw [abs_le] at hcoord
    exact ⟨by linarith, by linarith⟩
  · -- 0 < ∫ x in unitCube3, b x, since b ≥ 1 on ball center (1/8) ⊆ unitCube3
    have hsub : Metric.ball center (1 / 8) ⊆ unitCube3 := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      intro i
      have hcoord : |x i - (1 / 2 : ℝ)| < 1 / 8 := by
        have h1 := PiLp.norm_apply_le (x - center) i
        have h2 : ‖(x - center) i‖ = |x i - 1 / 2| := by simp [center, Real.norm_eq_abs]
        linarith
      rw [abs_lt] at hcoord
      exact ⟨by linarith, by linarith⟩
    have hb_int : IntegrableOn (b : E3 → ℝ) unitCube3 volume :=
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).integrableOn
    have hmono1 : (∫ x in Metric.ball center (1 / 8), b x) ≤ ∫ x in unitCube3, b x :=
      setIntegral_mono_set hb_int (Eventually.of_forall (fun x => b.nonneg))
        (Eventually.of_forall hsub)
    have hmono2 : (∫ _ in Metric.ball center (1 / 8), (1 : ℝ)) ≤
        ∫ x in Metric.ball center (1 / 8), b x := by
      refine setIntegral_mono_on (integrableOn_const (by finiteness)) (hb_int.mono_set hsub)
        measurableSet_ball (fun x hx => ?_)
      have h1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      linarith
    rw [setIntegral_const, smul_eq_mul, mul_one] at hmono2
    have hvol : 0 < volume.real (Metric.ball center (1 / 8)) := by
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      positivity
    linarith

/-- **Concrete witness of `LionsMagenesChainRuleOT6` + `IsOpenPeriodicAdmissible` on `unitSquare2`**
(`L_x = T = D_0 = ρ_a = ρ_b = j_* = 1`, `ρ ≡ 1`, `∇ρ ≡ 0`, `j ≡ (1, 0, 0)`), certifying that the
pure cited nonlinear chain rule hypothesis of `s107_thm2_part4_open_reservoir_restoration` is
non-vacuous on an explicit 3D open tube. -/
theorem lionsMagenesChainRuleOT6_unitSquare2 :
    let ρ : ℝ × ℝ × E2 → ℝ := fun _ => 1
    let gradρ : ℝ × ℝ × E2 → Fin 3 → ℝ := fun _ _ => 0
    let j : ℝ × ℝ × E2 → Fin 3 → ℝ := fun _ i => if i = 0 then 1 else 0
    IsOpenPeriodicAdmissible unitSquare2 1 1 1 1 1 1 ρ gradρ j ∧
    LionsMagenesChainRuleOT6 unitSquare2 1 1 1 1 ρ gradρ j := by
  intro ρ gradρ j
  have h1d : IsOpen1DAdmissible 1 1 1 1 1 (fun _ => 1) (fun _ => 0) :=
    smooth_1d_isOpen1DAdmissible zero_lt_one rfl rfl (fun _ _ => zero_lt_one)
      (fun x _ => hasDerivAt_const x 1) continuousOn_const
  have hΩfin : volume unitSquare2 ≠ ⊤ := by rw [volume_unitSquare2]; simp
  have hst := (open1D_lift_to_static (cσ := 1) zero_lt_one measurableSet_unitSquare2 hΩfin h1d).1
  have hper := (openStatic_to_periodic (cσ := 1) zero_lt_one zero_lt_one
    measurableSet_unitSquare2 hΩfin hst).1
  refine ⟨?_, ?_⟩
  · convert hper using 1
    funext p i; simp [gradρ]
  · intro Hr Hxr Hrr h0 h1 hHxr _ hHxr_cont _ _
    have hpt : ∀ p : ℝ × ℝ × E2,
        j p 0 * Hxr p.1 (ρ p) + Hrr p.1 (ρ p) * vecDot (j p) (gradρ p) = Hxr p.1 1 * (1 : ℝ) := by
      intro p; unfold vecDot; simp [j, gradρ, ρ]
    simp_rw [hpt]
    unfold openSpaceTimeMeasure
    have hcont1 : ContinuousOn (fun x => Hxr x 1) (Set.Icc 0 1) :=
      hHxr_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, zero_le_one⟩)
    rw [integral_prod_mul (f := fun x => Hxr x 1) (g := fun _ : ℝ × E2 => (1 : ℝ))]
    have hftc : (∫ x in Set.Ioc (0 : ℝ) 1, Hxr x 1) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x hx => hHxr x (by rwa [Set.uIcc_of_le zero_le_one] at hx) 1 zero_le_one)
          (hcont1.intervalIntegrable_of_Icc zero_le_one),
        h1, h0, sub_self]
    rw [hftc, zero_mul]

end MFT3DLaws

end
