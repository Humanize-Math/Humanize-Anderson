import Critical.TangentThermalGrowth
import Critical.JointOffVelocityBound
import Critical.TransitHeatBoost

/-! Factor a shortened heat correction as a column of the real
screened generator paired with the analytic Gaussian connector. -/
noncomputable section
namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}


open Mass Force
open Method.Vary.Gauge.Shot.Backheat
variable (a : RealAxis.HeatSymbol) (l : ℝ) {t : ℝ} (ht : 0 < t)

def blade (x : UnitTorus) : UnitTorusL2 :=
  a.D (physicalHeatDomain ht x) + Screen.corr a (radiusTime l) (physicalHeatVector ht x)

theorem blade_repr (x : UnitTorus) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (blade a l ht x) k =
      ((a.ω k + correctionSymbol (radiusTime l) (a.ω k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr (physicalHeatVector ht x) k := by
  rw [blade,map_add,lp.coeFn_add,Pi.add_apply,RealAxis.HeatSymbol.D_repr,
    Screen.corr_repr a (pos l),Complex.ofReal_add,add_mul]
  rfl

theorem blade_heat (hw : 0 < w) (x : UnitTorus) :
    torusFourierHeat w hw.le (blade a l ht x) = blade a l (add_pos hw ht) x := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,blade_repr,blade_repr,← physicalHeatVector_add hw ht,
    torusFourierHeat_repr,mul_left_comm]

private theorem profile (t v : ℝ) (ht : 0 < t) (hv : 0 < v) :
    freeHeatSymbol t v*(v+correctionSymbol t v) = correctionSymbol t v := by
  have he : Real.exp (t*v)-1 ≠ 0 := (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos ht hv))).ne'
  unfold freeHeatSymbol correctionSymbol
  rw [neg_mul,Real.exp_neg]
  field_simp
  ring

theorem blade_velocity (x : UnitTorus) :
    connector a l (blade a l ht x) =
      ((2*radiusTime l:ℝ):ℂ) • Screen.corr a (radiusTime l) (physicalHeatVector ht x) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [repr_connector,blade_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    Screen.corr_repr a (pos l),← mul_assoc,← mul_assoc,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,multiplier,mul_assoc,profile _ _ (pos l) (a.pos k)]

def ray (f : UnitTorusL2) := T l (Force.residual a l (T l f))

theorem ray_entry (x : UnitTorus) :
    ∀ᵐ y ∂ν, ray a l (blade a l ht x) y =
      ⟪T l (Force.residual a l (Force.H l y)),blade a l ht x⟫_ℂ := by
  let f := blade a l ht x
  have hh (u v : UnitTorusL2) :
      ⟪Force.residual a l u,v⟫_ℂ = ⟪u,Force.residual a l v⟫_ℂ := by
    let e := (torusOperatorFourierBasis 1).repr
    rw [← e.inner_map_map (Force.residual a l u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    change ⟪e (Force.residual a l u) k,e v k⟫_ℂ = ⟪e u k,e (Force.residual a l v) k⟫_ℂ
    simp only [e,Force.residual,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
  filter_upwards [h_ae l (Force.residual a l (T l f))] with y hy
  rw [ray,hy,T,torusFourierHeat_inner_symmetric,hh]

theorem ray_blade (x : UnitTorus) :
    ray a l (blade a l (add_pos (eighth l) ht) x) =
      ((2*radiusTime l:ℝ):ℂ) • boost a (pos l) (physicalHeatVector ht x) := by
  have hi : Function.Injective (T l) := by
    intro u v he
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hh := congrArg (fun w => (torusOperatorFourierBasis 1).repr w k) he
    simp only [T,torusFourierHeat_repr] at hh
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hh
  apply hi
  rw [ray,map_smul]
  have hx : T l (blade a l ht x) = blade a l (add_pos (eighth l) ht) x :=
    blade_heat a l ht (eighth l) _
  rw [← hx,← Force.factor,blade_velocity]
  exact congrArg (fun u : UnitTorusL2 => ((2*radiusTime l:ℝ):ℂ) • u)
    (heat_boost a (pos l) (physicalHeatVector ht x)).symm

theorem ray_test (f : UnitTorusL2) :
    ∀ᵐ x ∂ν, (2*radiusTime l:ℝ) * ‖torusFourierHeat t ht.le (boost a (pos l) f) x‖ =
      ‖⟪ray a l (blade a l (add_pos (eighth l) ht) x),f⟫_ℂ‖ := by
  have hh (u v : UnitTorusL2) :
      ⟪boost a (pos l) u,v⟫_ℂ = ⟪u,boost a (pos l) v⟫_ℂ := by
    let e := (torusOperatorFourierBasis 1).repr
    rw [← e.inner_map_map (boost a (pos l) u),← e.inner_map_map u,lp.inner_eq_tsum,lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    change ⟪e (boost a (pos l) u) k,e v k⟫_ℂ = ⟪e u k,e (boost a (pos l) v) k⟫_ℂ
    simp only [e,boost,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht (boost a (pos l) f)] with x hx
  rw [ray_blade,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (pos l).le),hh,hx]

end Critical.Shield.Alarm.Thermal
