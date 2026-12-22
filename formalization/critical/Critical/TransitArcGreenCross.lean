import Critical.TangentThermalPoint
import Critical.TransitArcGreenComm
import Critical.TransitArcGreenKernel
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcSourceDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcSourceVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot
open Critical.Collar
variable (b : Contact Y β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain

def responseDomain (z : Y) (x : UnitTorus) : Dom :=
  ⟨b.G z (markedSource b x),(b.inverse z).inDomain _⟩

theorem response_equation (z : Y) (x : UnitTorus) :
    b.b.A z (responseDomain b z x) + b.a.L b.s (b.G z (markedSource b x)) =
      markedSource b x := (b.inverse z).apply_inverse _

theorem source_free (x : UnitTorus) :
    b.a.shortGreen b.s (markedSource b x) = physicalHeatVector (cold b) x :=
  b.frozen_free.inverse_apply _

theorem marked_pair (z : Y) (p : PT) :
    physicalHeatSmoothedKernel (cold b) (b.field z) p =
      ⟪markedSource b p.1,(b.G z-b.a.shortGreen b.s) (markedSource b p.2)⟫_ℂ := by
  have he : b.G z - b.a.shortGreen b.s = b.a.shortGreen b.s * b.field z * b.a.shortGreen b.s :=
    Contact.screened_expansion b.frozen_free (b.inverse z) (b.screened_add z)
  rw [he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← b.a.sym_short,source_free,source_free]
  rfl

theorem cross_difference (z z' : Y) (p : PT) :
    let u := responseDomain b z' p.1
    let v := responseDomain b z p.2
    physicalHeatSmoothedKernel (cold b) (b.field z-b.field z') p =
      ⟪b.b.A z' u,(v:UV)⟫_ℂ - ⟪(u:UV),b.b.A z v⟫_ℂ := by
  intro u v
  have hu : b.b.A z' u = markedSource b p.1 - b.a.L b.s (u:UV) :=
    eq_sub_of_add_eq (response_equation b z' p.1)
  have hv : b.b.A z v = markedSource b p.2 - b.a.L b.s (v:UV) :=
    eq_sub_of_add_eq (response_equation b z p.2)
  have he : physicalHeatSmoothedKernel (cold b) (b.field z-b.field z') p =
      physicalHeatSmoothedKernel (cold b) (b.field z) p -
      physicalHeatSmoothedKernel (cold b) (b.field z') p := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  rw [hu,hv,inner_sub_left,inner_sub_right,b.a.sym_L,he,marked_pair,marked_pair]
  simp only [u,v,responseDomain,ContinuousLinearMap.sub_apply,inner_sub_right,
    b.a.sym_screen b.s b.b b.G b.inverse]
  ring

theorem cross_bound {z z' : Y} (p : PT)
    (d : Critical.Collar.Geometry (b.b.A z') P t C K)
    (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hk : 0 ≤ K)
    (hg : Positive (Critical.Collar.boost (b.b.A z') t)) (he : d.Same (b.b.A z)) :
    let u := responseDomain b z' p.1
    let v := responseDomain b z p.2
    t*‖physicalHeatSmoothedKernel (cold b) (b.field z-b.field z') p‖ ≤
      t*(‖b.b.A z' u‖*‖P v‖+‖P u‖*‖b.b.A z v‖) +
        2*K*(t*‖b.b.A z' u‖+(C+1)*‖P u‖)*(t*‖b.b.A z v‖+(C+1)*‖P v‖) := by
  intro u v
  rw [cross_difference]
  exact d.shared_comparison ht hc hp hk (b.b.symmetric z') (b.b.symmetric z) hg he u v

end Critical.Shield.Method.Vary.Gauge.Board.Green
