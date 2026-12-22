import PaperAlignment.FixedInverse
import Critical.RollingGreen
import Critical.ClockThermalField

/-! A quadratic form lower bound at the new measurement scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}


theorem screen_gap_norm :
    ‖(matrixHeat (G x₀) (cube x₀ hx₀.1)).L (c₀).s - (c₀).a.L (c₀).s‖ ≤ β/2/(c₀).S := by
  rw [norm_sub_rev,← p.mode_screen h,← (c₀).corr_eq,p.scan_time h,screen_as_corr (room_small h).le]
  have hp := q.beta
  refine (Reset.matrix_measurement _ (cube x₀ hx₀.1) (Mass.pos y)
    (by positivity : 0 ≤ β/256) hx₀.2).trans_eq ?_
  ring

theorem screen_gap (z : ℕ → Ω) (x : UnitTorusDomain) :
    β/2/(c₀).S*‖(x:UnitTorusL2)‖^2 ≤
    (⟪(matrixHeat (G x₀) (cube x₀ hx₀.1)).screened (c₀).s ((c₀).b.A z) x,(x:UnitTorusL2)⟫_ℂ).re := by
  let T := (matrixHeat (G x₀) (cube x₀ hx₀.1)).L (c₀).s - (c₀).a.L (c₀).s
  let f : UnitTorusL2 := x
  have hb : β/(c₀).S*‖f‖^2 ≤ (⟪(c₀).T z x,f⟫_ℂ).re := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (c₀).positive,mul_comm _ (c₀).S]
    exact (c₀).gap z x
  have hd : |(⟪T f,f⟫_ℂ).re| ≤ β/2/(c₀).S*‖f‖^2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (T.le_of_opNorm_le (p.screen_gap_norm h hx₀) f) (norm_nonneg _)
  unfold T f at *
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re] at hd
  rw [Contact.T,RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re] at hb
  rw [RealAxis.HeatSymbol.screened_apply,inner_add_left,Complex.add_re]
  rw [show β/2/(c₀).S = β/(c₀).S/2 by ring] at hd ⊢
  linarith only [hb,(abs_le.mp hd).1]


end Shot
end Gauge
end Critical.Shield.Method.Vary
