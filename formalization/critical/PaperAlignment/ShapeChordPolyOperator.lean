import Critical.OriginTouchLines

/-! Directional derivatives of the actual noncommutative Born polynomial. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot

local instance chordPolyOperatorOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def motion (k u d a b : Op) (s : ℝ) :=
  diagonal (Born.polynomial k (u+s • a) (d+s • b))

theorem motion_continuous (k u d a b : Op) : Continuous (motion k u d a b) := by
  unfold motion diagonal Born.polynomial
  fun_prop

theorem motion_deriv (k u d a b : Op) :
    HasDerivAt (motion k u d a b) (diagonal (polynomialStep k u u d d a b)) 0 := by
  have he : Continuous (fun t : ℝ => diagonal (polynomialStep k u (u+t • a) d (d+t • b) a b)) := by
    unfold diagonal polynomialStep
    fun_prop
  have hd := (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  simp only [zero_smul,add_zero] at hd
  refine hasDerivAt_iff_tendsto_slope_zero.mpr (hd.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ (0:ℝ) := ht
  have hi := step_eq k u (u+t • a) d (d+t • b) t⁻¹
  rw [add_sub_cancel_left,add_sub_cancel_left,inv_smul_smul₀ ht',inv_smul_smul₀ ht'] at hi
  rw [hi,motion,motion,zero_smul,zero_smul,add_zero,add_zero,real_scale]
  simp only [diagonal,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_sub_right,Complex.real_smul,zero_add]

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end