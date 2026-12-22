import Critical.TangentFlowSpacePairSource
import Critical.TangentFlowSpaceAllFaces

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spacePairLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter

open Tangent.Cylindrical



namespace Source
variable {V R : (ℕ → Ω) → Operator} (s : Source g V)

theorem angular (hv : StronglyMeasurable V) (c : Elliptic V R K) (hk : 0 ≤ K) (hu : K*(β/2) ≤ 1) :
    s.charts.Evolution R (s.motion.inverse R).L (speed m A) := by
  have hr := inverse_strong c hv
  refine ⟨hr,
    (noise_measured (L:=s.input.rate) s.input.measured_rate hr c.compact).aestronglyMeasurable,?_,?_⟩
  · have hh : ∀ᵐ z ∂ν₀, ‖s.motion.L z‖ ≤ (β/2)^2 * speed m A :=
      .of_forall fun z => (s.input.rate_bound z).trans s.size
    filter_upwards [s.motion.charge_bound R c.upper hh] with z hz
    refine hz.trans ?_
    rw [← mul_assoc,← mul_pow]
    have hi : (K*(β/2))^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (mul_nonneg hk (half_pos q.beta).le) hu 2
    exact mul_le_of_le_one_left (Real.exp_pos _).le hi
  · filter_upwards [s.rotations] with t ht
    intro b hb
    obtain ⟨k⟩ := ht b hb
    exact ⟨⟨k.slide s.input c⟩,k.cycle s.input c hr⟩

end Source
end Shot
end Gauge
end Critical.Shield.Method.Vary
