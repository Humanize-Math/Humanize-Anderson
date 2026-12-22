import Critical.LoopTransform
import PAM4D.PhysicalMollifierMass

/-! Exact rescaling of the physical mollifier at all frequencies.
No small-support assumption is needed at this step. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 130000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {ε : ℝ} (k : Grid 4)

def dilated (m : UnitTorusMollifier) (ε : ℝ) (x : X) :=
  realMollifierDilation4 ε m.φ x

theorem dilated_meas (ε : ℝ) : Measurable (dilated m ε) :=
  realMollifierDilation4_measurable ε m.smooth.continuous.measurable

theorem dilated_int (hε : 0 < ε) : Integrable (dilated m ε) := by
  by_contra h
  have he : (∫ x, dilated m ε x) = 1 := (realMollifierDilation4_integral hε _).trans m.mass
  exact one_ne_zero (he.symm.trans (integral_undef h))

def wave (m : UnitTorusMollifier) (ε : ℝ) (k : Grid 4) (x : X) :=
  (dilated m ε x : ℂ) * spatialCharacter (periodicFrequency 1 k) x

theorem wave_int (hε : 0 < ε) : Integrable (wave m ε k) := by
  refine (dilated_int m hε).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_ofReal.measurable.comp (dilated_meas m ε)).mul
      (spatialCharacter_measurable _)).aestronglyMeasurable
  rw [wave,norm_mul,spatialCharacter_norm,mul_one,Complex.norm_real]

theorem wave_scale (hε : 0 < ε) (x : X) :
    wave m ε k x = (((ε^4)⁻¹:ℝ):ℂ) *
      twisted m (ε • periodicFrequency 1 k) (ε⁻¹ • x) := by
  have he (ξ : X) : spatialCharacter (ε • ξ) (ε⁻¹ • x) = spatialCharacter ξ x := by
    unfold spatialCharacter
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_mul_mul_comm,mul_inv_cancel₀ hε.ne',one_mul]
  rw [wave,dilated,realMollifierDilation4,Complex.ofReal_mul,twisted,he,mul_assoc]

theorem wave_integral (hε : 0 < ε) :
    (∫ x, wave m ε k x) = transform m (ε • periodicFrequency 1 k) := by
  have hdim : Module.finrank ℝ X = 4 := by simp [Coordinates,Module.finrank_pi]
  simp_rw [wave_scale m k hε,integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hε.le,hdim,
    Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),
    Complex.ofReal_one,one_mul]
  rfl

end Critical.TwoLoop.Return
