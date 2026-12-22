import Critical.TangentFlowSpacePairBands
import Critical.TangentFlowSpacePairRead
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairMarkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairMarkTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 780000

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
open Cubic.Warm Tangent.Even
variable (h : s.Room w)


variable (U V : (ℕ → Ω) → Op) (c : ℝ)
local notation "τ₀" => s.grid.logPoint (j+1)

def rotatedBand (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) (i k : I) :=
  let v := forward σ w.2.1.2.1 X
  Cubic.rotatedGap (h.safe (j+1)) (h.records σ X (j+1) (τ₀) i k) (h.records σ X j (τ₀) i k)
    (h.translatedBands V c hj (s.grid.arc_left (j+1)) v i k)
    (h.translatedBands U c hj.le (s.grid.arc_right j) v i k)

theorem rotated_safe (hj : j < s.grid.k) (σ : ℝ) (X : Bloc)
    {z : ℕ → Ω} (hz : z ∈ h.safe (j+1)) (i k : I) :
    let v := forward σ w.2.1.2.1 X
    (h.rotatedBand U V c hj σ X i k).tangent z =
      Cubic.markChange (Readout.reference h.data) (τ₀) v.2.1 (h.fixedField j) (h.fixedField (j+1))
        (h.correctedJet U c j v) (h.correctedJet V c (j+1) v) z i k := by
  intro v
  rw [rotatedBand,Cubic.rotatedGap_safe hz,h.translated_safe _ _ _ _ _ hz,
    h.translated_safe _ _ _ _ _ (Shot.later_safe h (Nat.le_succ j) hz)]
  exact (h.active hj.le (s.grid.arc_right j)).mark_change
    (h.active hj (s.grid.arc_left (j+1))) z i k

theorem rotated_read (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (ha : Board.CrossingTrial h hj U V) (σ : ℝ) (X : Bloc) (i k : I) :
    let v := forward σ w.2.1.2.1 X
    Cubic.Admissible ν₀ (h.rotatedBand U V c hj σ X i k) ∧
    Cubic.avg ν₀ (h.commonInsertion j v i k).tangent =
      Cubic.avg ν₀ (h.rotatedBand U V c hj σ X i k).tangent := by
  intro v
  rw [show h.commonInsertion j v i k = _ from h.common_eq hj σ X i k]
  let a := h.contact hj.le (s.grid.arc_right j)
  let b := h.contact hj (s.grid.arc_left (j+1))
  let p := fun z => (a.G z,b.G z)
  let r := fun z => (Shot.MotionData.sandwich (a.G z) (U z),
                     Shot.MotionData.sandwich (b.G z) (V z))
  have hs : StationaryDerivative ν₀ p r := by
    intro G D C hG hD
    exact ha hG hD
  have x := Cubic.Rotation.extend (p:=p) (q:=r)
    (h.calibration_bands U c hw hj.le (s.grid.arc_right j) σ X i k)
    (ContinuousLinearMap.fst ℝ Op Op) (fun _ => norm_fst_le _) (fun _ => rfl) (fun _ => rfl)
  have y := Cubic.Rotation.extend (p:=p) (q:=r)
    (h.calibration_bands V c hw hj (s.grid.arc_left (j+1)) σ X i k)
    (ContinuousLinearMap.snd ℝ Op Op) (fun _ => norm_snd_le _) (fun _ => rfl) (fun _ => rfl)
  exact (y.common x (h.safe_meas hj)).correct (h:=hs)

end Room
end Gauge
end Critical.Shield.Method.Vary
