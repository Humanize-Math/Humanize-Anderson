import Critical.TangentFlowSpaceProbe
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpaceSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpaceSampleTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Cubic.Warm Tangent.Even
variable (h : s.Room w)


def dualTests (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input)
    (g F L : ℝ) : Prop :=
  let c := h.contact hj hy
  let R := fun z => h.tangentJet j z v
  let t := radiusTime y
  ∀ (k : I) (x : UnitTorus),
    Capped (ν₀) 2 (fun z =>
      ⟪waveTest y x,Shot.ordinaryColumn c z k⟫_ℂ) (L*g/t) ∧
    Capped (ν₀) 2 (fun z =>
      ⟪waveTest y x,Shot.movingColumn c z (h.safe j) v.2.1 R k⟫_ℂ) (L*F/t)

theorem measured_vectors (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (v : Input) (k : I) :
    let c := h.contact hj hy
    let R := fun z => h.tangentJet j z v
    AEStronglyMeasurable (fun z => Shot.ordinaryColumn c z k) (ν₀) ∧
    AEStronglyMeasurable (fun z => Shot.movingColumn c z (h.safe j) v.2.1 R k) (ν₀) := by
  intro c R
  have hh := s.potential_meas j w
  rw [funext (h.potential j)] at hh
  have hv : StronglyMeasurable c.b.V := hh
  constructor
  · have hf : Continuous (fun V : Op =>
        (((c.base^2)⁻¹:ℝ):ℂ) • ((V-c.a.shortGreen c.s) (e k))) := by fun_prop
    exact (hf.comp_stronglyMeasurable (Shot.green_meas c hv)).aestronglyMeasurable
  have hp := Shot.finite_sandwich c hv
    (fun z => h.bounded hj (restore W z)) (h.finite_jet hw hj v) v.2.1
  apply (aestronglyMeasurable_indicator_iff (h.safe_meas hj)).mpr
  exact (show Continuous (fun V : Op => V (e k)) by fun_prop).comp_aestronglyMeasurable hp.1

theorem dualTest_cost (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) {F : ℝ}
    (ht : h.dualTests hj hy v g F L) (hp : L^2*g*F ≤ C) :
    h.washedSize hj hy v C := by
  intro k
  obtain ⟨hl,hr⟩ := h.measured_vectors hw hj hy v k
  refine ⟨_,_,wash_bound hl (fun x => (ht k x).1),
    wash_bound hr (fun x => (ht k x).2),?_⟩
  have hn := Alarm.Mass.pos y
  refine le_trans (le_of_eq ?_) hp
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
