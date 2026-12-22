import Critical.LoopMollifier
import Critical.LoopRow
import FixedMass.PhysicalTerminalNoiseMode

/-! Each smoothed unit-torus cosine or sine has precisely its
Fourier multiplier. Both real components are taken from the same
complex observation. -/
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

def responseAt (m : UnitTorusMollifier) (ε : ℝ) (k : Grid 4) (x : UnitTorus) :=
  torusOperatorModeFn 1 (0-k) x * transform m (ε • periodicFrequency 1 k)

theorem paired_mode (hε : 0 < ε) (x : UnitTorus) :
    (∫ y : UnitTorus, (m.pairingProfile hε y : ℂ) * torusOperatorModeFn 1 (0-k) (x-y)) =
      responseAt m ε k x := by
  rw [← integral_neg_eq_self _ volume,responseAt,← mollifier_integral m k hε,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [torusOperatorModeFn_sub,reverse_character]
  change (torusRealMollifier 1 (dilated m ε) (- -y) : ℂ) * _ = _
  rw [neg_neg,mul_left_comm]

theorem component_mode (hε : 0 < ε) (x : UnitTorus) (b : Bool) :
    haarMollifiedScalar ν (m.pairingProfile hε) (unitTorusMicroscopicModeTest k 0 b) x =
      modeComponentValue b (responseAt m ε k x) := by
  let F (y : UnitTorus) := (m.pairingProfile hε y : ℂ) * torusOperatorModeFn 1 (0-k) (x-y)
  have hc : Continuous F :=
    (Complex.continuous_ofReal.comp (m.pairingProfile hε).continuous).mul
      ((continuous_unitTorusOperatorModeFn _).comp (continuous_const.sub continuous_id))
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have he : (∫ y, F y) = responseAt m ε k x := paired_mode m k hε x
  rw [← he]
  cases b
  · have hh : (∫ y, (F y).re) = (∫ y, F y).re := integral_re hi
    simp only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
    exact hh
  have hh : (∫ y, (F y).im) = (∫ y, F y).im := integral_im hi
  simp only [F,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hh
  exact hh

end Critical.TwoLoop.Return
