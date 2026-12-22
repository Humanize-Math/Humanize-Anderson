import Critical.TransitTestedFlight
import PaperAlignment.ResolvedDirection

/-! Convex restrictions retaining the three speeds in physical variables. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fieldSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (DirectionTest)

namespace FieldSpeed
variable {θ g d : ℝ} {v y : State} {D₀ : DirectionTest}

def Bounds (N C g d s : ℝ) (v : State) : Prop :=
  |2*g*v.2.1 - d*(g^2)^2| ≤ (Tangent.cost C+1)*(g^2)^2*N^(-1/200:ℝ) ∧
  ‖kinetic v‖ ≤ (184*(1+C)+1)*g^2*N^(-1/200:ℝ) ∧
  |v.1| * s^2 ≤ 2*N

theorem affine {x y a b z ε : ℝ} (hx : |x-z| ≤ ε) (hy : |y-z| ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    |a*x+b*y-z| ≤ ε := by
  rw [show a*x+b*y-z = a*(x-z)+b*(y-z) by linear_combination z*he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,he,one_mul])

theorem blend {s a b : ℝ} (hv : Bounds N C g d s v) (hy : Bounds N C g d s y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    Bounds N C g d s (a • v + b • y) := by
  refine ⟨?_,Trajectory.velocities_convex kinetic _ hv.2.1 hy.2.1 ha hb he,?_⟩
  · change |2*g*(a*v.2.1+b*y.2.1)-_| ≤ _
    exact (le_of_eq (congrArg abs (by ring))).trans (affine hv.1 hy.1 ha hb he)
  change |a*v.1+b*y.1| * s^2 ≤ _
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,add_mul,mul_assoc,mul_assoc b]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv.2.2 ha)
    (mul_le_mul_of_nonneg_left hy.2.2 hb)).trans_eq (by rw [← add_mul,he,one_mul])

def guard (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C θ : ℝ)
    (D : DirectionTest) : DirectionTest where
  allowed N n w := {v | v ∈ D.allowed N n w ∧
    (N < (n:ℝ)+1 → ∀ L, Site W φ m B J R N L n w →
      Bounds N C w.2.1.2.1 (Gauge.leading w.2.1)
        (Tangent.Radii.radius N (max N (n:ℝ)) θ 0) v)}
  convex N n w := by
    intro v hv y hy a b ha hb he
    exact ⟨D.convex N n w hv.1 hy.1 ha hb he,
      fun hn L hs => blend (hv.2 hn L hs) (hy.2 hn L hs) ha hb he⟩

theorem off (hx : ¬ActiveCenter W φ m B J R N n w) (h : D₀.Near N n w v) :
    (guard W φ m B J R C θ D₀).Near N n w v := by
  by_cases hn : N < (n:ℝ)+1
  · have hh : ¬NearSite W φ m B J R N n w := fun hu => hx ⟨hn,hu⟩
    filter_upwards [h,not_frequently.mp hh] with u hu ht
    exact ⟨hu,fun _ l hs => (ht ⟨l,hs⟩).elim⟩
  exact h.mono fun _ hu => ⟨hu,fun ha => (hn ha).elim⟩

end FieldSpeed
end Critical.Shield.Method.Vary
