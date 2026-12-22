import Critical.PivotIntegrable

/-! Conversion from scaled forward velocities to the time, physical
mass, coupling and matrix coordinates of the sampled potential. The
second body is held fixed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotForwardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


def forward (s g : ℝ) : Velocity MatrixData →ₗ[ℝ] (Input) where
  toFun x := (-x.1,(x.2.1 / s^2,x.2.2.1/(2*g),x.2.2.2),0)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_) <;>
      simp [add_div,add_comm]
  map_smul' t v := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_) <;>
      simp [mul_div_assoc]

theorem forward_reverse (s g : ℝ) (x : Velocity MatrixData) (hx : x.1 = 1) :
    forward s g x = -direction (reverseVelocity s g x) := by
  simp [forward,direction,reverseVelocity,hx,neg_div]

namespace Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "k₀" => s.grid.firstFace y
variable (p : s.Shot y) (h : s.Room w)

def forwardMap (a : ℝ) (z : ℕ → Ω) : Velocity MatrixData →ₗ[ℝ] UnitTorusOperator :=
  (p.tangentMap h z).comp (forward a w.2.1.2.1)

theorem forwardMap_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (x : Velocity MatrixData) (hx : x.1 = 1) :
    let v := direction (reverseVelocity a w.2.1.2.1 x)
    ∀ᵐ z ∂(ν₀).restrict (h.safe (k₀)), p.forwardMap h a z x =
      -p.terminal h v (h.jet v s.surface (k₀)) z := by
  intro v
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  rw [forwardMap,LinearMap.comp_apply,forward_reverse _ _ _ hx,map_neg]
  exact congrArg Neg.neg hz

end Gauge.Shot
end Critical.Shield.Method.Vary
