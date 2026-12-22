import Critical.LoopHaar
import Critical.LoopUnit

/-! Exact energy of the two real white-noise tests behind one
complex Fourier mode of the clipped construction's input. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 130000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {ε : ℝ} (k : Grid 4)
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : (volume : Measure UnitTorus).IsNegInvariant :=
  ⟨measurePreserving_unitTorus_neg.map_eq⟩
local notation "ν" => (volume : Measure UnitTorus)

def averaged (hε : 0 < ε) (b : Bool) : RealTorusL2 :=
  ∫ x, unitTorusMicroscopicModeTest k 0 b x • m.test hε x

theorem averaged_apply (hε : 0 < ε) (b : Bool) :
    ⇑(averaged m k hε b) =ᵐ[ν] fun x => modeComponentValue b (responseAt m ε k x) := by
  rw [averaged,m.integral_smul_test_eq_haarMollifiedScalarTest hε]
  apply EventuallyEq.trans (MemLp.coeFn_toLp _)
  exact Eventually.of_forall (fun x => component_mode m k hε x b)

theorem split_sq (z : ℂ) :
    ‖z‖^2 = modeComponentValue false z ^ 2 + modeComponentValue true z ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [modeComponentValue,sq]

theorem response_sq (ε : ℝ) (x : UnitTorus) :
    ‖responseAt m ε k x‖^2 = covariance m ε k := by
  have h : ‖torusOperatorModeFn 1 (0-k) x‖ = 1 := by
    simp [torusOperatorModeFn,norm_prod,Circle.norm_coe]
  rw [responseAt,norm_mul,h,one_mul]
  rfl

theorem averaged_power (hε : 0 < ε) :
    ‖averaged m k hε false‖^2 + ‖averaged m k hε true‖^2 = covariance m ε k := by
  let a := averaged m k hε false
  let b := averaged m k hε true
  change ‖a‖^2 + ‖b‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner a a) (L2.integrable_inner b b)]
  calc
    _ = ∫ _ : UnitTorus, covariance m ε k := by
      apply integral_congr_ae
      filter_upwards [averaged_apply m k hε false,averaged_apply m k hε true] with x ha hb
      change a x = _ at ha
      change b x = _ at hb
      rw [ha,hb,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,Real.norm_eq_abs,
        Real.norm_eq_abs,sq_abs,sq_abs,← split_sq,response_sq]
    _ = _ := by simp

end Critical.TwoLoop.Return
