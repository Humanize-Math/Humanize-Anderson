import Critical.AnnulusContact
import Critical.ClockThermalField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularModeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 130000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter

def sampleSensor : Sensor (c₀).b.V (p.sample w) (p.sampleFunctional w) := by
  refine (Lens.Annular.reference (c₀) h.near q.short).sensor
    (torusOperatorMode 1 (0:Grid 4)) (refValue y) ((refValue y)^2)⁻¹
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_ ?_
  · intro z
    rw [p.value h,div_eq_inv_mul]
    rfl
  · intro z
    rw [sampleFunctional,gradient,p.state_eq h]
    rfl

theorem sample_cost (z : ℕ → Ω) :
    ‖p.sampleFunctional w z‖ ≤ |((refValue y)^2)⁻¹| * ((c₀).S/(β/2))^2 := by
  refine (Lens.Annular.reference (c₀) h.near q.short).cost
    (torusOperatorMode 1 (0:Grid 4)) ((refValue y)^2)⁻¹
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_ z
  intro u
  rw [sampleFunctional,gradient,p.state_eq h]
  rfl



theorem reaction_eq (z : ℕ → Ω) :
    reaction (c₀).b t₀ (kinetic w.2.1) z = (c₀).G z := by
  have he := ((p.mode_frame h).1.solve z).1
  rw [p.mode_screen h] at he
  exact he.unique ((c₀).inverse z)

def modeSensor (k : Grid 4) :
    Sensor (c₀).b.V (p.observedMode k w) (p.modeFunctional h k) := by
  refine (model (c₀)).sensor (torusOperatorMode 1 k) (refSum t₀ (kinetic w.2.1) k)⁻¹ ((refSum t₀ (kinetic w.2.1) k)^2)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) ?_ ?_
  · intro z
    rw [p.mode_read h]
    change (refSum t₀ (kinetic w.2.1) k)^2 * obs k (reaction (c₀).b t₀ (kinetic w.2.1) z) - refSum t₀ (kinetic w.2.1) k = _
    rw [p.reaction_eq h,mul_sub,pow_two,show refSum t₀ (kinetic w.2.1) k * refSum t₀ (kinetic w.2.1) k * (refSum t₀ (kinetic w.2.1) k)⁻¹ = refSum t₀ (kinetic w.2.1) k from
      mul_inv_cancel_right₀ (refSum_pos (Mass.pos y) (room_small h).le k).ne' _]
    rfl
  intro z
  rfl

theorem mode_cost {k : Grid 4} (ht : t₀ ≤ 1) (hk : lowProbe k) (z : ℕ → Ω) :
    ‖p.modeFunctional h k z‖ ≤ (195/β)^2 := by
  refine ((model (c₀)).cost (D:=p.modeFunctional h k) (torusOperatorMode 1 k) ((refSum t₀ (kinetic w.2.1) k)^2)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _) (fun _ => rfl) z).trans ?_
  rw [abs_pow,p.scan_time h]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (thermal_symbol h ht hk) 2) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,← mul_div_assoc,div_mul_cancel₀ _ (Mass.pos y).ne']

end Shot
end Gauge
end Critical.Shield.Method.Vary
