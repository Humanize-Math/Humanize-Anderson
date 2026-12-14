import FixedMass.LocalizedGaussianCoordinate
import FixedMass.PhysicalInverseLocalMollifier
import FixedMass.PhysicalInverseLocalAnalytic

/-! The local Gaussian direction is literally the scaled cube indicator,
whose mollified profile is the damping cutoff of the comparison. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalInverseLocalGaussianDirection_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def localCubeGaussianDirection (r : ℝ) (B : Set UnitTorus) (hB : MeasurableSet B) : RealTorusL2 :=
  let f := B.indicator (fun _ : UnitTorus ↦ r⁻¹^2)
  let hf : MemLp f 2 (volume : Measure UnitTorus) := (memLp_const (r⁻¹^2)).indicator hB
  hf.toLp f

theorem localCubeGaussianDirection_coe (r : ℝ) (B : Set UnitTorus) (hB : MeasurableSet B) :
    ⇑(localCubeGaussianDirection r B hB) =ᵐ[(volume : Measure UnitTorus)]
      B.indicator (fun _ : UnitTorus ↦ r⁻¹^2) := by
  unfold localCubeGaussianDirection
  exact MemLp.coeFn_toLp _

theorem norm_sq_localCubeGaussianDirection (r : ℝ) (B : Set UnitTorus) (hB : MeasurableSet B) :
    ‖localCubeGaussianDirection r B hB‖^2 = r⁻¹^4*(volume : Measure UnitTorus).real B := by
  let f := localCubeGaussianDirection r B hB
  change ‖f‖^2 = _
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  have hEq : (fun y : UnitTorus ↦ ⟪f y,f y⟫_ℝ) =
      (fun y : UnitTorus ↦ (f y)^2) := funext fun _ ↦ by
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [hEq,integral_congr_ae ((localCubeGaussianDirection_coe r B hB).mono fun y hy ↦
    congrArg (fun z : ℝ ↦ z^2) hy)]
  have hSquare (y : UnitTorus) : (B.indicator (fun _ : UnitTorus ↦ r⁻¹^2) y)^2 =
      B.indicator (fun _ : UnitTorus ↦ r⁻¹^4) y := by
    by_cases hy : y ∈ B <;> simp [hy,pow_mul]
    ring
  simp_rw [hSquare,integral_indicator_const _ hB,smul_eq_mul,mul_comm]

theorem UnitTorusMollifier.coordinateProfile_localCube_eq (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (B : Set UnitTorus) (hB : MeasurableSet B)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (x : UnitTorus) :
    φ.coordinateProfile hε (localCubeGaussianDirection r B hB) x =
      ((r⁻¹^2 * unitTorusMollifiedIndicator κ B hB x : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [φ.coordinateProfile_re_eq hε _,Complex.ofReal_re]
    change (∫ y, localCubeGaussianDirection r B hB y *
      torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (x-y)) =
      r⁻¹^2 * ∫ y, B.indicator (fun y ↦ κ (x-y)) y
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [localCubeGaussianDirection_coe r B hB] with y hy
    rw [hy,← hκ]
    by_cases h : y ∈ B <;> simp [h]
  · exact Complex.ofReal_im _

theorem localGaussianPotential_eq_mollifiedCubeShift (φ : UnitTorusMollifier)
    {ε r : ℝ} (hε : 0 < ε) (B : Set UnitTorus) (hB : MeasurableSet B)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (V : UnitTorusOperator) (σ g : ℝ) (z : ℂ) :
    let d := unitTorusMollifiedIndicator κ B hB
    localGaussianPotential V (dampingSquareRoot d) σ (g/r^2) z =
      V - torusScaledNoiseOperator (g : ℂ) (z • φ.coordinateProfile hε (localCubeGaussianDirection r B hB)) -
        Complex.I • ((σ : ℂ) • 1) := by
  intro d
  let a : C(UnitTorus, ℂ) := ⟨fun x ↦ (d x : ℂ),Complex.continuous_ofReal.comp d.continuous⟩
  have hd : ∀ x, 0 ≤ d x := fun x ↦ (unitTorusMollifiedIndicator_nonneg_le_one κ hκ₀ hMass B hB x).1
  have hD : dampingSquareRoot d * dampingSquareRoot d = torusMultiplicationCLM a :=
    dampingSquareRoot_mul_self d hd
  have hP : φ.coordinateProfile hε (localCubeGaussianDirection r B hB) =
      ((r⁻¹^2 : ℝ) : ℂ) • a := by
    ext x
    simpa only [a,d,ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_mul] using
      φ.coordinateProfile_localCube_eq hε r B hB κ hκ x
  have hScalar : z * ((g/r^2 : ℝ) : ℂ) = (g : ℂ)*z*((r⁻¹^2 : ℝ) : ℂ) := by
    push_cast
    rw [inv_pow]
    ring
  simp only [localGaussianPotential,hD,hP,torusScaledNoiseOperator,map_smul,smul_smul,hScalar,mul_assoc]

end FixedMass
