import Critical.TangentFlowPulseEdge
import Critical.TransitHeatQuiet
import Critical.TransitEndSilent
import Critical.OriginMaskDecay

/-! A single quiet cell region suppresses an actual mask insertion, before
any averaging over the independent auxiliary coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseStillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source

theorem quiet_edge_cut (q : Plan β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j+1 < s.grid.k), 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
    ∀ {y : ℝ}, y = s.grid.logPoint (j+1) →
    ∀ (hy : y ∈ s.grid.arc j) (hy' : y ∈ s.grid.arc (j+1))
      (x v : UnitTorus) (z : ℕ → Ω),
      let ht : 0 < radiusTime y/32 := by have := Alarm.Mass.pos y; positivity
      let F := (radiusTime y)^3*‖physicalHeatSmoothedKernel ht
        ((h.contact hj.le hy').field z) (x,v) -
        physicalHeatSmoothedKernel ht ((h.contact (Nat.lt_of_succ_lt hj).le hy).field z) (x,v)‖
      F ≤ C ∧ (h.Quiet (j+1) 0 x z → F ≤ C*Real.exp (-(c*A^2))) := by
  obtain ⟨C,c,hC,hc,h₀⟩ := Contact.covered_edge (by norm_num : (0:ℝ) < 1/32)
    q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,c,hC,hc,?_⟩
  intro Ω _ P W φ B A m s w h j hj hπ y hy₀ hy hy' x v z ht F
  let r := Real.sqrt (s.grid.t (j+1))
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have he : r^2 = s.grid.t (j+1) := Real.sq_sqrt (s.grid.pos _).le
  have he' : radiusTime y = r^2 := by
    rw [hy₀,radiusTime,Mesh.logPoint,min_eq_left hj.le,Real.exp_log hr]
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj.le)
  have hs : time (-y) = r^2 := by rw [time,neg_neg]; exact he'
  have ht' : 4*(radiusTime y/32) ≤ 1 := by
    linarith only [he',pow_le_one₀ hr.le hu (n:=2)]
  let p := (h.contact hj.le hy').medium h.cube z rfl hs
  let q' := (h.contact (Nat.lt_of_succ_lt hj).le hy).medium h.cube z rfl hs
  have hp : Decay.Prepared p.U r heatCost :=
    h.face_decay hj z hr he.ge
  have hq : Decay.Prepared q'.U r heatCost :=
    h.face_decay (Nat.lt_of_succ_lt hj) z hr
      ((s.grid.step _ (Nat.lt_of_succ_lt hj)).1.trans_eq he.symm)
  have hv := h₀ hr hu hπ ht (by rw [he']; ring) ht' h.cube p q' hp hq x v
  have heq : F = r^6*‖physicalHeatSmoothedKernel ht p.effective (x,v) -
        physicalHeatSmoothedKernel ht q'.effective (x,v)‖ := by
    have hh : (radiusTime y)^3 = r^6 := by rw [he']; ring
    exact congrArg (· * ‖physicalHeatSmoothedKernel ht p.effective (x,v) -
        physicalHeatSmoothedKernel ht q'.effective (x,v)‖) hh
  rw [heq]
  refine ⟨hv.1,fun hz => ?_⟩
  have hh : ∀ f, Screen.Supported f (testing (A^2*r) x) →
      p.U (f:UnitTorusL2) = q'.U (f:UnitTorusL2) := by
    intro f hf
    have hu' := quiet_insert s j (h.mask j z) hf
      (hz j (Nat.lt_succ_self _) (by simp))
    change (h.stage (j+1)).V (restore W z) (f:UnitTorusL2) =
      (h.stage j).V (restore W z) (f:UnitTorusL2)
    rw [← h.potential,← h.potential,h.evolve,ContinuousLinearMap.add_apply,hu',add_zero]
  have hfinal := hv.2 (by positivity) hh
  rwa [mul_div_cancel_right₀ _ hr.ne'] at hfinal

end Room
end Gauge
end Critical.Shield.Method.Vary

