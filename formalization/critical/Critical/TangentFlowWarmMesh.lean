import Critical.TangentFlowWarmRead
import Critical.TangentFlowGuardReal
import Critical.TangentThirdWarmSwitch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmMeshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmMeshTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable (h : s.Room w)
local notation "τ₀" => s.grid.logPoint (j+1)

theorem heat_time_le (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    (h.contact hj hy).S ≤ 1 :=
  (s.grid.onArc hj hy).short.trans (Real.exp_le_one_iff.mpr
    (by linarith only [mul_pos q.beta s.pos] : -2*β*A ≤ 0))

def heated (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) :=
  Shot.heatedSlots (h.contact hj hy) (h.heat_time_le hj hy) (h.safe j)
    (fun z => h.tangentJet j z v) v.2.1

theorem heated_ext (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc) :
    h.heated hj hy (forward σ w.2.1.2.1 X) =
      slots (radiusTime y) (h.records σ X j y) := by
  rw [heated,Shot.heated_eq]
  let a := h.contact hj hy
  rw [show -(h.contact hj hy).s = y from neg_neg _,
      show a.S = radiusTime y by
        change Real.exp (- -y)^2 = Real.exp y^2
        rw [neg_neg]]
  rfl

def eventDifference (F : Set (ℕ → Ω)) (U V : Channels (ℕ → Ω)) : Channels (ℕ → Ω) :=
  fun i k => commonGap F (V i k) (U i k)

omit [MeasurableSpace Ω] in
theorem event_slots (F : Set (ℕ → Ω)) (U V : Channels (ℕ → Ω)) (r : ℝ) :
    eventDifference F (slots r U) (slots r V) =
      slots r (eventDifference F U V) := by
  funext i k
  simp only [eventDifference,slots,Cubic.Warm.scale,commonGap,smul_sub]
  congr 1
  funext z
  by_cases hz : z ∈ F <;> simp [hz,mul_sub]

theorem mesh_switch (hj : j < s.grid.k) (σ : ℝ) (X : Bloc)
    (hl : τ₀ ∈ s.grid.arc j) (hr : τ₀ ∈ s.grid.arc (j+1)) :
    let v := forward σ w.2.1.2.1 X
    eventDifference (h.safe (j+1)) (h.heated hj.le hl v) (h.heated hj hr v) =
      slots (radiusTime (τ₀)) (h.commonInsertion j v) := by
  dsimp only
  rw [h.heated_ext,h.heated_ext,event_slots]
  exact congrArg (slots (radiusTime (τ₀))) (funext fun i => funext fun k =>
    (h.common_eq hj σ X i k).symm)

theorem switch_test (hj : j < s.grid.k) (σ : ℝ) (X : Bloc)
    (hl : τ₀ ∈ s.grid.arc j) (hr : τ₀ ∈ s.grid.arc (j+1))
    (hf : let v := forward σ w.2.1.2.1 X
          let U := h.heated hj.le hl v
          let V := h.heated hj hr v
          Cubic.Warm.Spatial ν₀ U V (eventDifference (h.safe (j+1)) U V) g L (radiusTime (τ₀)) K) :
    Targets ν₀ (h.records σ X j (τ₀)) (h.records σ X (j+1) (τ₀))
      (h.commonInsertion j (forward σ w.2.1.2.1 X)) g L (radiusTime (τ₀)) K := by
  dsimp only at hf
  rw [h.mesh_switch hj σ X hl hr,h.heated_ext,h.heated_ext] at hf
  exact Cubic.Warm.spatial hf (Alarm.Mass.pos _)

end Room
end Gauge
end Critical.Shield.Method.Vary
