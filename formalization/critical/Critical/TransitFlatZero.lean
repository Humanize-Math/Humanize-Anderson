import Critical.TransitFlatReference
import Critical.TransitFlatSecants
import Critical.PivotPhysicalRows
import Critical.ClockDiagonalChange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatZeroInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (g.grid.firstFace y)


variable {v : Input} {k : Grid 4} {X : ℝ}

open LinearFlow.Meter

theorem frozen_translation (v : Input) (ht : radiusTime y ≤ 1) :
    ∀ᶠ u in 𝓝 (0:ℝ),
      |radiusTime y*((∫ z, p.fixedMode h v 0 u z ∂ν₀) -
        (∫ z, p.observedMode 0 w z ∂ν₀))| ≤
          (1024/β^2)*‖kinetic v.2.1‖*|u| := by
  let a := kinetic w.2.1
  let b := kinetic v.2.1
  have he (u : ℝ) : ‖a-(a+u • b)‖ = ‖b‖*|u| := by
    rw [show a-(a+u • b) = -(u • b) by abel,norm_neg,norm_smul,Real.norm_eq_abs,mul_comm]
  have hs : ∀ᶠ u : ℝ in 𝓝 0, ‖b‖*|u| ≤ 1/16 :=
    (continuous_const.mul continuous_abs).continuousAt.eventually
      (ge_mem_nhds (by norm_num : ‖b‖*|(0:ℝ)| < 1/16))
  have hd := (p.mode_frame h).1
  filter_upwards [Frozen.secure_near hd (room_small h) b,hs,
    (p.fixed_bounded h v 0).moment ν₀] with u hu hl hm
  rw [← integral_sub (hm.integrable (by norm_num)) (p.mode_finite _ _),← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (fun z => ?_) : ∀ᵐ z ∂ν₀, ‖radiusTime y *
      (p.fixedMode h v 0 u z - p.observedMode 0 w z)‖ ≤ (1024/β^2)*‖b‖*|u|)).trans_eq (by simp [b])
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Mass.pos y),p.mode_read h]
  have hc := zero_move hd hu q.beta ht ((he u).le.trans hl) z
  rw [he,← mul_assoc] at hc
  exact hc

def scalarAt (a : Input) := radiusTime y * ∫ z, p.observedMode 0 a z ∂ν₀

end Shot
end Gauge
end Critical.Shield.Method.Vary
