import Critical.SpatialSplit
import Critical.ContactEighthState
import Critical.ContactQuarterDecay

/-! The effective term of a dyadic increment uses precisely the
quarter-time kernel already estimated on the stopped physical course. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass
variable {t δ : ℝ} (y : Contact Z δ) (z : Z)
def slot := (y.S:ℂ) • (heat y.a (y.S/4) * y.field z * heat y.a (y.S/4))

theorem slot_split (ht : 0 < t) (hs : y.S = 3*t) (u : UnitTorusDomain) :
    heat y.a t u - heat y.a (4*t) u =
      ((y.S:ℂ)⁻¹) • heat y.a (t-y.S/4) (green y.a y.S
        (slot y z (heat y.a (y.S-y.S/4) u))) + heat y.a t (y.G z (y.b.A z u)) := by
  have he := congrArg (heat y.a t) (solve_field y z u)
  have hp := y.positive
  rw [map_add,map_add,← heat_add _ ht y.positive,show t+y.S = 4*t by linarith] at he
  rw [he,add_sub_right_comm,add_sub_cancel_left,slot,ContinuousLinearMap.smul_apply,
    map_smul,map_smul,inv_smul_smul₀ (by exact_mod_cast hp.ne'),ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← heat_add _ (by positivity) (by linarith only [hp]),
    add_sub_cancel,← heat_green _ (by positivity) hp,
    ← heat_add _ (by linarith only [ht,hs]) (by positivity),sub_add_cancel]

theorem quarter_ae (f : UnitTorusL2) :
    (fun x => ⟪y.reducedVector x,f⟫_ℂ) =ᵐ[ν] ⇑(heat y.a (y.S/4) f) := by
  have hh : heat y.a (y.S/4) f = y.quarterOperator (y.a.shortGreen y.s f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [heat_repr _ (by have := y.positive; positivity),y.reduced_repr]
  rw [hh]
  simp only [Contact.reducedVector,y.a.sym_short]
  exact y.quarter_inner _

theorem heat_symm (a : HeatSymbol) (t : ℝ) (u v : UnitTorusL2) :
    ⟪heat a t u,v⟫_ℂ = ⟪u,heat a t v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (heat a t u) v,← e.inner_map_map u (heat a t v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (heat a t u) k,e v k⟫_ℂ = ⟪e u k,e (heat a t v) k⟫_ℂ
  simp only [e,Mass.heat,pow_two,ContinuousLinearMap.mul_apply,halfHeat,
    torusFourierMultiplier_repr]
  simp only [← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

theorem slot_action (f : UnitTorusL2) :
    ⇑(slot y z f) =ᵐ[ν] (fun x => ∫ q, y.rawKernel (le_refl (1/4:ℝ)) z (x,q) * f q ∂ν) := by
  let L := heat y.a (y.S/4)
  let v := y.field z (L f)
  filter_upwards [quarter_ae y v,Lp.coeFn_smul (y.S:ℂ) (L v)] with x he hh
  change (((y.S:ℂ) • L v : UnitTorusL2) x) = _
  rw [hh,Pi.smul_apply,smul_eq_mul]
  change (y.S:ℂ) * (heat y.a (y.S/4) v x) = _
  rw [← he]
  unfold v L
  rw [← ContinuousLinearMap.adjoint_inner_left,← heat_symm,L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [quarter_ae y ((y.field z).adjoint (y.reducedVector x))] with q hq
  rw [← hq,y.quarter_field,RCLike.inner_apply]
  change (y.S:ℂ) * (f q * conj ⟪y.reducedVector q,(y.field z).adjoint (y.reducedVector x)⟫_ℂ) = _
  rw [inner_conj_symm,ContinuousLinearMap.adjoint_inner_left]
  ring

end Critical.Shield.Spatial
