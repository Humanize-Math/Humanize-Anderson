import FixedMass.DistributionModes
import FixedMass.DistributionSequence
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Fourier distributions for the unit torus and symmetric kernels

The kernel coordinates are the symmetric real mode pairings. Evaluating
only diagonal quadratic forms is sufficient by polarization on sums of
pairs of real trigonometric modes.
-/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Polynomial frequency weight in the physical unit-torus coordinates. -/
def unitTorusModeWeight (i : RealTorusMode) : ℝ :=
  bracketSq (periodicFrequency 1 i.1)

/-- A product weight is equivalent, up to changing the polynomial order,
to a single polynomial weight on the product lattice. -/
def unitTorusKernelWeight (p : RealTorusMode × RealTorusMode) : ℝ :=
  unitTorusModeWeight p.1 * unitTorusModeWeight p.2

theorem one_le_unitTorusModeWeight (i : RealTorusMode) : 1 ≤ unitTorusModeWeight i := by
  unfold unitTorusModeWeight bracketSq
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem one_le_unitTorusKernelWeight (p : RealTorusMode × RealTorusMode) :
    1 ≤ unitTorusKernelWeight p :=
  one_le_mul_of_one_le_of_one_le (one_le_unitTorusModeWeight p.1) (one_le_unitTorusModeWeight p.2)

theorem unitTorusModeWeight_inverse_sum :
    (∑' i, ENNReal.ofReal ((unitTorusModeWeight i ^ 2)⁻¹ ^ 2)) < ∞ := by
  have hrpow (a : ℝ) (ha : 0 ≤ a) : ((a ^ 2)⁻¹ ^ 2) = a ^ (-(8 : ℝ) / 2) := by
    rw [show -(8 : ℝ) / 2 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha,
      Real.rpow_natCast, inv_pow, ← pow_mul]
  obtain ⟨C, hC, hLat⟩ := normalized_period_lattice (n := 4) (s := 8) (by norm_num)
  have h := hLat 1 le_rfl (0 : Coordinates 4)
  let g (k : Grid 4) := ENNReal.ofReal ((unitTorusModeWeight (k, false) ^ 2)⁻¹ ^ 2)
  have hg : (∑' k, g k) < ∞ := by
    refine lt_of_le_of_lt ?_ hC
    have hEq (k : Grid 4) : g k =
        ENNReal.ofReal ((1 + ∑ j : Fin 4, (gridPoint (2 * Real.pi) k j) ^ 2) ^ (-(8 : ℝ) / 2)) := by
      dsimp only [g]
      rw [hrpow _ (zero_le_one.trans (one_le_unitTorusModeWeight _))]
      simp only [unitTorusModeWeight, bracketSq, periodicFrequency, div_one]
    simp_rw [hEq]
    simpa only [inv_one, one_pow, ENNReal.ofReal_one, one_mul, Pi.zero_apply, sub_zero, div_one]
      using h
  change (∑' i : Grid 4 × Bool, g i.1) < ∞
  rw [ENNReal.tsum_prod (f := fun k : Grid 4 ↦ fun _ : Bool ↦ g k)]
  simp_rw [tsum_fintype, Fintype.sum_bool, ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨hg, hg⟩

theorem unitTorusKernelWeight_inverse_sum :
    (∑' p, ENNReal.ofReal ((unitTorusKernelWeight p ^ 2)⁻¹ ^ 2)) < ∞ := by
  let g (i : RealTorusMode) := ENNReal.ofReal ((unitTorusModeWeight i ^ 2)⁻¹ ^ 2)
  have hEq (p : RealTorusMode × RealTorusMode) :
      ENNReal.ofReal ((unitTorusKernelWeight p ^ 2)⁻¹ ^ 2) = g p.1 * g p.2 := by
    unfold unitTorusKernelWeight g
    rw [mul_pow, mul_inv, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hEq]
  change (∑' p : RealTorusMode × RealTorusMode, g p.1 * g p.2) < ∞
  rw [ENNReal.tsum_prod (f := fun i j : RealTorusMode ↦ g i * g j)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top unitTorusModeWeight_inverse_sum unitTorusModeWeight_inverse_sum

abbrev UnitTorusDistribution := FourierDistribution unitTorusModeWeight

abbrev UnitTorusKernelDistribution := FourierDistribution unitTorusKernelWeight

/-- The real symmetric part of the Fourier distribution space on
the product torus. -/
abbrev UnitTorusSymmetricKernel :=
  {k : UnitTorusKernelDistribution // ∀ i j, k.coeff (i, j) = k.coeff (j, i)}

instance : BorelSpace UnitTorusSymmetricKernel :=
  Subtype.borelSpace {k : UnitTorusKernelDistribution | ∀ i j, k.coeff (i, j) = k.coeff (j, i)}

abbrev UnitTorusJointDistribution := UnitTorusDistribution × UnitTorusSymmetricKernel

theorem unitTorusSymmetricKernel_isClosed :
    IsClosed {k : UnitTorusKernelDistribution | ∀ i j, k.coeff (i, j) = k.coeff (j, i)} := by
  have hEq : {k : UnitTorusKernelDistribution | ∀ i j, k.coeff (i, j) = k.coeff (j, i)} =
      ⋂ i : RealTorusMode, ⋂ j : RealTorusMode,
        {k : UnitTorusKernelDistribution | k.coeff (i, j) = k.coeff (j, i)} := by
    ext k
    simp
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply _).comp FourierDistribution.continuous_coeff)
      ((continuous_apply _).comp FourierDistribution.continuous_coeff)

theorem unitTorusSymmetricKernel_isCompact_box (b : ℕ × ℕ) :
    IsCompact {k : UnitTorusSymmetricKernel | k.1.coeff ∈ distributionCoefficientBox
      unitTorusKernelWeight b} :=
  unitTorusSymmetricKernel_isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (FourierDistribution.isCompact_box (weight := unitTorusKernelWeight) b)

/-- In the joint Fourier model the Borel sigma-algebra is the product
sigma-algebra. Each compact pair of growth boxes embeds in the coefficient
space, and countably many such box pairs cover the state space. -/
instance : BorelSpace UnitTorusJointDistribution where
  measurable_eq := by
    refine le_antisymm prod_le_borel_prod ?_
    apply MeasurableSpace.generateFrom_le
    intro U (hU : IsOpen U)
    let c (u : UnitTorusJointDistribution) := (u.1.coeff, u.2.1.coeff)
    have hc : Continuous c := (FourierDistribution.continuous_coeff.comp continuous_fst).prodMk
      (FourierDistribution.continuous_coeff.comp (continuous_subtype_val.comp continuous_snd))
    have hcM : Measurable c := (FourierDistribution.continuous_coeff.measurable.comp
      measurable_fst).prodMk (FourierDistribution.continuous_coeff.measurable.comp
        (measurable_subtype_coe.comp measurable_snd))
    have hcI : Injective c := by
      intro u v huv
      exact Prod.ext (FourierDistribution.coeff_injective (congrArg Prod.fst huv))
        (Subtype.ext (FourierDistribution.coeff_injective (congrArg Prod.snd huv)))
    let B (b : (ℕ × ℕ) × (ℕ × ℕ)) : Set UnitTorusJointDistribution :=
      (FourierDistribution.coeff ⁻¹' distributionCoefficientBox unitTorusModeWeight b.1) ×ˢ
        {k : UnitTorusSymmetricKernel |
          k.1.coeff ∈ distributionCoefficientBox unitTorusKernelWeight b.2}
    have hBC (b) : IsCompact (B b) :=
      (FourierDistribution.isCompact_box b.1).prod (unitTorusSymmetricKernel_isCompact_box b.2)
    have hBM (b) : MeasurableSet (B b) :=
      (FourierDistribution.isCompact_box (weight := unitTorusModeWeight) b.1).isClosed.measurableSet.prod
        (unitTorusSymmetricKernel_isCompact_box b.2).isClosed.measurableSet
    have hLift (b) : ∃ V, IsOpen V ∧ (fun u : B b ↦ c u.1) ⁻¹' V =
        Subtype.val ⁻¹' U := by
      letI : CompactSpace (B b) := isCompact_iff_compactSpace.mp (hBC b)
      have he : Topology.IsClosedEmbedding (fun u : B b ↦ c u.1) :=
        (hc.comp continuous_subtype_val).isClosedEmbedding (hcI.comp Subtype.val_injective)
      exact he.isInducing.isOpen_iff.mp (hU.preimage continuous_subtype_val)
    choose V hV hEq using hLift
    have hUeq : U = ⋃ b, B b ∩ c ⁻¹' V b := by
      ext u
      constructor
      · intro hu
        obtain ⟨b₁, hb₁⟩ := u.1.2
        obtain ⟨b₂, hb₂⟩ := u.2.1.2
        have hb : u ∈ B (b₁, b₂) := ⟨hb₁, hb₂⟩
        refine mem_iUnion.mpr ⟨(b₁, b₂), hb, ?_⟩
        have hsub : (⟨u, hb⟩ : B (b₁, b₂)) ∈ Subtype.val ⁻¹' U := hu
        rwa [← hEq (b₁, b₂)] at hsub
      · intro hu
        obtain ⟨b, hb, hv⟩ := mem_iUnion.mp hu
        have hsub : (⟨u, hb⟩ : B b) ∈ (fun u : B b ↦ c u.1) ⁻¹' V b := hv
        rwa [hEq b] at hsub
    rw [hUeq]
    exact MeasurableSet.iUnion fun b ↦ (hBM b).inter (hcM (hV b).measurableSet)

abbrev UnitTorusDistributionProbe := RealTorusMode ⊕ (RealTorusMode × RealTorusMode)

/-- Linear noise coordinate or real diagonal kernel coordinate of a sum
of two basis modes. -/
def jointDistributionProbeValue (w : UnitTorusJointDistribution) :
    UnitTorusDistributionProbe → ℝ
  | Sum.inl i => w.1.coeff i
  | Sum.inr (i, j) => w.2.1.coeff (i, i) + 2 * w.2.1.coeff (i, j) + w.2.1.coeff (j, j)

theorem continuous_jointDistributionProbeValue (q : UnitTorusDistributionProbe) :
    Continuous (fun w : UnitTorusJointDistribution ↦ jointDistributionProbeValue w q) := by
  rcases q with i | ⟨i, j⟩
  · exact (continuous_apply i).comp (FourierDistribution.continuous_coeff.comp continuous_fst)
  · let h := FourierDistribution.continuous_coeff.comp (continuous_subtype_val.comp continuous_snd :
        Continuous (fun w : UnitTorusJointDistribution ↦ (w.2 : UnitTorusKernelDistribution)))
    exact (((continuous_apply (i, i)).comp h).add
      (continuous_const.mul ((continuous_apply (i, j)).comp h))).add ((continuous_apply (j, j)).comp h)

theorem jointDistributionProbeValue_injective :
    Injective jointDistributionProbeValue := by
  intro u v huv
  apply Prod.ext
  · exact FourierDistribution.ext fun i ↦ congrFun huv (Sum.inl i)
  · apply Subtype.ext
    apply FourierDistribution.ext
    rintro ⟨i, j⟩
    have hDiag (a : RealTorusMode) : u.2.1.coeff (a, a) = v.2.1.coeff (a, a) := by
      have h := congrFun huv (Sum.inr (a, a))
      dsimp [jointDistributionProbeValue] at h
      linarith
    have h := congrFun huv (Sum.inr (i, j))
    dsimp [jointDistributionProbeValue] at h
    linarith [hDiag i, hDiag j]

def unitTorusProbeEnumeration : ℕ → UnitTorusDistributionProbe :=
  Classical.choose (exists_surjective_nat UnitTorusDistributionProbe)

theorem unitTorusProbeEnumeration_surjective : Surjective unitTorusProbeEnumeration :=
  Classical.choose_spec (exists_surjective_nat UnitTorusDistributionProbe)

def unitTorusJointCoordinates (w : UnitTorusJointDistribution) (n : ℕ) : ℝ :=
  jointDistributionProbeValue w (unitTorusProbeEnumeration n)

theorem continuous_unitTorusJointCoordinates : Continuous unitTorusJointCoordinates :=
  continuous_pi fun n ↦ continuous_jointDistributionProbeValue (unitTorusProbeEnumeration n)

theorem injective_unitTorusJointCoordinates : Injective unitTorusJointCoordinates := by
  intro u v huv
  apply jointDistributionProbeValue_injective
  funext q
  obtain ⟨n, rfl⟩ := unitTorusProbeEnumeration_surjective q
  exact congrFun huv n

def unitTorusPhysicalProbe (m : ℝ) (hm : 0 < m) (n : ℕ) : PhysicalProbe m hm :=
  match unitTorusProbeEnumeration n with
  | Sum.inl i => noiseModeProbe m hm i
  | Sum.inr (i, j) => sumModeProbe m hm i j

/-- Coordinate of the symmetric real part of an operator kernel. -/
def unitTorusOperatorPair (A : UnitTorusOperator) (i j : RealTorusMode) : ℝ :=
  ((⟪complexRealTorusMode i, A (complexRealTorusMode j)⟫_ℂ).re +
    (⟪complexRealTorusMode j, A (complexRealTorusMode i)⟫_ℂ).re) / 2

theorem unitTorusLp_norm_le_of_bound {K : Type*} [NormedAddCommGroup K]
    {f : Lp K 2 (volume : Measure UnitTorus)} {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖f x‖ ≤ B) : ‖f‖ ≤ B := by
  have hVol : measureUnivNNReal (volume : Measure UnitTorus) = 1 := by
    apply ENNReal.coe_injective
    simp [coe_measureUnivNNReal, torusVolume4]
  simpa [hVol] using Lp.norm_le_of_ae_bound hB hBound

theorem realTorusMode_norm_le (i : RealTorusMode) : ‖realTorusMode i‖ ≤ 1 :=
  unitTorusLp_norm_le_of_bound zero_le_one
    ((realTorusMode_coe i).mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs]
      exact abs_realTorusModeFn i x)

theorem greenModeProduct_norm_le (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    ‖greenModeProduct m hm i j‖ ≤ m⁻¹ ^ 2 :=
  unitTorusLp_norm_le_of_bound (sq_nonneg _)
    ((greenModeProduct_coe m hm i j).mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs, abs_mul, pow_two]
      exact mul_le_mul (abs_realGreenModeFn m hm i x) (abs_realGreenModeFn m hm j x)
        (abs_nonneg _) (inv_nonneg.mpr hm.le))

private theorem unitTorusModes_norm_le (i : RealTorusMode) : ‖complexRealTorusMode i‖ ≤ 1 :=
  unitTorusLp_norm_le_of_bound zero_le_one
    ((complexRealTorusMode_coe i).mono fun x hx ↦ by
      rw [hx, Complex.norm_real, Real.norm_eq_abs]
      exact abs_realTorusModeFn i x)

private theorem unitTorusOperatorMatrix_abs_le (A : UnitTorusOperator) (i j : RealTorusMode) :
    |(⟪complexRealTorusMode i, A (complexRealTorusMode j)⟫_ℂ).re| ≤ ‖A‖ := by
  calc
    _ ≤ ‖⟪complexRealTorusMode i, A (complexRealTorusMode j)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖complexRealTorusMode i‖ * ‖A (complexRealTorusMode j)‖ := norm_inner_le_norm _ _
    _ ≤ ‖A (complexRealTorusMode j)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (unitTorusModes_norm_le i)
    _ ≤ ‖A‖ * ‖complexRealTorusMode j‖ := A.le_opNorm _
    _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) (unitTorusModes_norm_le j)

theorem unitTorusOperatorPair_abs_le (A : UnitTorusOperator) (i j : RealTorusMode) :
    |unitTorusOperatorPair A i j| ≤ ‖A‖ := by
  rw [unitTorusOperatorPair, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((abs_add_le ..).trans ?_)
  nlinarith [unitTorusOperatorMatrix_abs_le A i j, unitTorusOperatorMatrix_abs_le A j i]

theorem unitTorusOperatorPair_symm (A : UnitTorusOperator) (i j : RealTorusMode) :
    unitTorusOperatorPair A i j = unitTorusOperatorPair A j i := by
  unfold unitTorusOperatorPair
  ring

def unitTorusOperatorDistribution (A : UnitTorusOperator) : UnitTorusSymmetricKernel := by
  refine ⟨⟨fun p ↦ unitTorusOperatorPair A p.1 p.2, (0, ⌈‖A‖⌉₊), fun p _ ↦ abs_le.mp ?_⟩,
    fun i j ↦ unitTorusOperatorPair_symm A i j⟩
  simpa using (unitTorusOperatorPair_abs_le A p.1 p.2).trans (Nat.le_ceil ‖A‖)

@[simp]
theorem unitTorusOperatorDistribution_coeff (A : UnitTorusOperator) (p : RealTorusMode × RealTorusMode) :
    (unitTorusOperatorDistribution A).1.coeff p = unitTorusOperatorPair A p.1 p.2 := rfl

theorem measurable_unitTorusOperatorDistribution : Measurable unitTorusOperatorDistribution := by
  apply Measurable.subtype_mk
  apply FourierDistribution.measurable_iff_coeff.mpr
  apply measurable_pi_lambda
  intro p
  have hMatrix (i j : RealTorusMode) :
      Continuous (fun A : UnitTorusOperator ↦
        (⟪complexRealTorusMode i, A (complexRealTorusMode j)⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (complexRealTorusMode j)).continuous)
  simpa only [unitTorusOperatorDistribution_coeff, unitTorusOperatorPair] using
    (((hMatrix p.1 p.2).add (hMatrix p.2 p.1)).div_const (2 : ℝ)).measurable

theorem unitTorusOperatorPair_polarized (A : UnitTorusOperator) (i j : RealTorusMode) :
    unitTorusOperatorPair A i i + 2 * unitTorusOperatorPair A i j + unitTorusOperatorPair A j j =
      (⟪complexRealTorusMode i + complexRealTorusMode j,
        A (complexRealTorusMode i + complexRealTorusMode j)⟫_ℂ).re := by
  simp only [unitTorusOperatorPair, map_add, inner_add_left, inner_add_right, Complex.add_re]
  ring

end FixedMass
