import Critical.TangentFlowSpacePairVelocity
import Critical.TangentFlowSpacePairMark
import Critical.TangentFlowSpacePairPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairTailInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairTailTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def calibrationEntry (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (σ : ℝ) (X : Bloc) (k : I) (z : ℕ → Ω) :=
  (h.records σ X j y k k).tangent z -
    (h.translatedBands U c hj hy (forward σ w.2.1.2.1 X) k k).tangent z

theorem calibration_cost (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (σ : ℝ) (X : Bloc) (k : I) (hu : Capped ν₀ 2 (fun z => c • U z) L) :
    Capped ν₀ 2 (h.calibrationEntry U c hj hy σ X k)
      ((4/β^2*Cubic.spread (radiusTime y) k k)*L) := by
  let a := h.contact hj hy
  let v := forward σ w.2.1.2.1 X
  have hh : 0 ≤ Cubic.spread (radiusTime y) k k := mul_self_nonneg _
  refine hu.weighted (by positivity) (.of_forall fun z => ?_)
  have he := Shot.band_tangent a z (h.safe j) v.2.1 (h.jetAt v j) U c k k
  rw [show -a.s = y from neg_neg _] at he
  rw [show h.calibrationEntry U c hj hy σ X k z = _ from he,
    ← Complex.real_smul,← map_smul,← map_smul]
  have hs : a.S = radiusTime y := by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]
  rw [← hs]
  exact Shot.observable_norm a z k (h.observation_time hj hy) _

theorem missed_price (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) (k : I)
    (hu : Capped ν₀ 2 (fun z => c • U z) L)
    (hv : Capped ν₀ 2 (fun z => c • V z) L)
    {D : ℝ} (hd : Real.sqrt ((ν₀).real (h.safe (j+1))ᶜ)*(8/β^2*L) ≤ D) :
    Capped ν₀ 1 ((h.safe (j+1))ᶜ.indicator
      (h.rotatedBand U V c hj σ X k k).tangent)
      (D*Cubic.spread (radiusTime (τ₀)) k k) := by
  have h₁ := h.calibration_cost U c hj.le (s.grid.arc_right j) σ X k hu
  have h₂ := h.calibration_cost V c hj (s.grid.arc_left (j+1)) σ X k hv
  have hs := Cubic.discarded_cost (h₁.sub h₂ (by decide)) (h.safe_meas hj).compl
  have hh : 0 ≤ Cubic.spread (radiusTime (τ₀)) k k := mul_self_nonneg _
  refine (hs.mono (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd hh))).major
    (.of_forall fun z => ?_)
  · ring
  by_cases hz : z ∈ h.safe (j+1)
  · simp [Set.indicator,hz]
  simp only [Set.indicator_of_mem (Set.mem_compl hz),rotatedBand,Cubic.rotatedGap,Cubic.commonGap,
    Pi.sub_apply,Set.indicator_of_not_mem hz,zero_sub,neg_sub,calibrationEntry,le_refl]

end Room
end Gauge
end Critical.Shield.Method.Vary
