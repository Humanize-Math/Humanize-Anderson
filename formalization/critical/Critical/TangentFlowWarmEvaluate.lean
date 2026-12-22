import Critical.TangentFlowWarmShot

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmEvaluateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmEvaluateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def localSignal (j : ℕ) (σ : ℝ) (X : Bloc) (i k : I) :=
  commonGap (h.safe (j+1)) (h.records σ X (j+1) (s.grid.logPoint (j+1)) i k)
    (h.records σ X j (s.grid.logPoint (j+1)) i k)

def spatialPrice (hj : j < s.grid.k) (v : Input) (g L C : ℝ) : Prop :=
  let t := s.grid.logPoint (j+1)
  let U := h.heatedForm hj.le (show t ∈ s.grid.arc j from
    ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩) v
  let V := h.heatedForm hj (show t ∈ s.grid.arc (j+1) from
    ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩) v
  SwitchCost ν₀ U V (Cubic.Warm.switch (h.safe (j+1)) U V) g L (radiusTime t) C

theorem signal_price (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k) (σ : ℝ) (X : Bloc)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hh : 0 ≤ L)
    (hc : h.spatialPrice hj (forward σ w.2.1.2.1 X) g L K) :
    Targets ν₀ (h.records σ X j (τ₀)) (h.records σ X (j+1) (τ₀))
      (h.localSignal j σ X) g L (radiusTime (τ₀)) K := by
  let v := forward σ w.2.1.2.1 X
  have hl : τ₀ ∈ s.grid.arc j := ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩
  have hr : τ₀ ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
  let U := h.heatedForm hj.le hl v
  let V := h.heatedForm hj hr v
  have he : bands (Cubic.Warm.switch (h.safe (j+1)) U V) =
      slots (radiusTime (τ₀)) (h.localSignal j σ X) := by
    funext i k
    change commonGap (h.safe (j+1)) (bands V i k) (bands U i k) = _
    rw [show bands V = _ from h.form_bands hj hr σ X,
      show bands U = _ from h.form_bands hj.le hl σ X]
    simp only [slots,Cubic.Warm.scale,commonGap,smul_sub,localSignal]
    congr 1
    funext z
    by_cases hz : z ∈ h.safe (j+1) <;> simp [hz,mul_sub]
  have hb : Cubic.Warm.Spatial ν₀ (bands U) (bands V)
      (bands (Cubic.Warm.switch (h.safe (j+1)) U V)) g L (radiusTime (τ₀)) K :=
    SwitchCost.common hc (h.form_line hw hj.le hl v) (h.form_line hw hj hr v)
      (h.safe_meas hj) (Alarm.Mass.pos _) hk hg hh
  rw [he,show bands V = _ from h.form_bands hj hr σ X,
    show bands U = _ from h.form_bands hj.le hl σ X] at hb
  exact Cubic.Warm.spatial hb (Alarm.Mass.pos _)

end Room
end Gauge
end Critical.Shield.Method.Vary
