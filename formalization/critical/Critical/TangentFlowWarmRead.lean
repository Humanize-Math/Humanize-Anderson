import Critical.TangentFlowWarmAdapter

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdWarmReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm

def heatedSlots (hu : a.S ≤ 1) (E : Set Z) (M : Z → Op) (v : State) :
    Channels Z :=
  fun i j =>
    ⟨fun z => Cubic.Warm.kernel a.positive (a.field z) i j,
      E.indicator (fun z => Cubic.Warm.kernel (half_pos a.positive)
        (Cubic.Warm.adapted a.a a.positive hu a.base (sandwich a z v (M z))) i j)⟩

theorem heated_eq (hu : a.S ≤ 1) (E : Set Z) (M : Z → Op) (v : State) :
    heatedSlots a hu E M v = slots a.S (Cubic.readings a.a a.b.V v E M (-a.s)) := by
  funext i j
  have he {x y : Cubic.Slot Z} (h₁ : x.value = y.value) (h₂ : x.tangent = y.tangent) :
      x = y := by cases x;cases y;congr
  apply he
  · funext z
    change Cubic.Warm.kernel a.positive (a.field z) i j =
      ((Cubic.Warm.leg a.S i:ℂ)*Cubic.Warm.leg a.S j)*⟪e i,arcPotential a.a a.b (-a.s) z (e j)⟫_ℂ
    rw [a.arc_field,Cubic.Warm.kernel,← Cubic.Warm.coeff a.positive]
  funext z
  change E.indicator (fun x => Cubic.Warm.kernel (half_pos a.positive)
    (Cubic.Warm.adapted a.a a.positive hu a.base (sandwich a x v (M x))) i j) z =
    ((Cubic.Warm.leg a.S i:ℂ)*Cubic.Warm.leg a.S j)*(Cubic.readings a.a a.b.V v E M (-a.s) i j).tangent z
  rw [flow_read]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,hat_pair]
    rfl
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,mul_zero]

end Critical.Shield.Method.Vary.Gauge.Shot
