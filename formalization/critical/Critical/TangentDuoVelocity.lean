import Critical.TransitArcJetSpeed
import Critical.TangentDuoSwitch
import Critical.TangentDuoFlat
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Cubic.Feed (duoScale)
open Tangent.Origin
variable {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}

def compensation (s₀ : ℝ) (e : State) : TangentV := (0,s₀^2*e.1,2*e.2.1,e.2.2)

theorem trial_compensation (s₀ g a b : ℝ) (e : State) :
    Tangent.Match.trial a b g (compensation s₀ e) = readingVelocity s₀ g e := by
  simp only [compensation,readingVelocity,Tangent.Match.trial,LinearMap.coe_mk,
    AddHom.coe_mk,zero_mul,zero_add]
  rw [← mul_assoc,mul_comm g (2:ℝ)]

theorem flat_velocity {e : State} (hg : 0 < x.2.1) (hH : 0 ≤ H)
    (hv : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (13*A)*H)
    (hx : Readings.size (x.2.1/(root N)^2) (compensation (r₀) e) ≤ H)
    (hD : ∀ i ≤ endIndex, d.physicalReadings.D i (readingVelocity (r₀) x.2.1 e) ≤ H) :
    d.FlatScale (readingVelocity (r₀) x.2.1 e) H := by
  have hh := Gauge.reading_forward (d.fit.pos (Nat.zero_le _)) hg e
  refine ⟨hH,by rw [hh];exact hv,?_,hD⟩
  have h₁ := s.scheduled d.fit d.small (Nat.zero_le endIndex)
  have ht : s.startTime ≤ (r₀)^2 := by
    have hu := (s.grid.onArc h₁.bound h₁.arc).before
    change s.grid.t _ ≤ RealAxis.HeatSymbol.time (-Real.log (r₀)) at hu
    rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos (Nat.zero_le _))] at hu
    exact s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) h₁.bound).trans hu)
  rw [hh]
  simp only [Readings.size,compensation,Tangent.expense,abs_zero,zero_mul,zero_add,abs_norm,
    abs_mul,abs_of_nonneg (sq_nonneg (r₀)),abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
  refine le_trans ?_ (le_mul_of_one_le_left hH (one_le_pow₀ (by linarith only [s.large])))
  change ‖(0:ℝ)‖ + s.startTime*‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖ ≤ H
  rw [norm_zero,zero_add,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [hx,mul_le_mul_of_nonneg_right ht (abs_nonneg e.1),abs_nonneg e.2.1]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem compensate_arc
    (hs : 0 < σ) (hm : cellMassSpeed A N J σ b r)
    (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*v| ≤ 800/Real.sqrt N)
    (hJ : 0 ≤ J) (h₀' : 64*(J+40) ≤ root N) :
    let e := arcDirection b r v (σ • L)
    let H := duoScale N σ
    σ ≤ H ∧ ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*A)*σ ∧
      Readings.size (x.2.1/(root N)^2) (compensation (r₀) e) ≤ H := by
  intro e H
  have hn := d.fit.positive.le
  have hr : root N ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1/100:ℝ) ≤ 1)
  have hN : root N ≤ Real.exp A :=
    hr.trans (d.fit.low.trans (by linarith only [Real.add_one_le_exp A]))
  have hq : 1 ≤ root N := by linarith only [h₀',hJ]
  have h₁ : (J+1601)*σ ≤ H := by
    exact mul_le_mul_of_nonneg_right ((by linarith only [h₀',hJ] : J+1601 ≤ root N).trans
      (le_self_pow₀ hq (by decide : (10:ℕ) ≠ 0))) hs.le
  refine ⟨le_mul_of_one_le_left hs.le (one_le_pow₀ hq),
    jet_speed d.fit hm hs hL hl (by linarith only [h₀',hJ,hN])
      (by linarith only [h₀',hJ,hN]),?_⟩
  have h₂ : |v| ≤ 800*σ := (origin_slope hl hs).trans
    (div_le_self (by positivity) (Real.one_le_sqrt.mpr hn))
  have h₃ : ‖σ • L‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have h₄ := origin_mass d.fit hm hs
  have h₅ : |2*v| ≤ 1600*σ := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₂]
  simp only [e,Readings.size,compensation,Tangent.expense,arcDirection,abs_zero,zero_mul,zero_add,
    abs_norm]
  exact ((add_le_add (add_le_add h₄ h₅) h₃).trans (by linarith only [h₁] : J*σ+1600*σ+σ ≤ H))

end Board
end Gauge
end Critical.Shield.Method.Vary
