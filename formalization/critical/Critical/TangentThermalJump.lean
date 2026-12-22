import Critical.TangentThermalChannels
import Critical.TangentFlowWarmMeshMean


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance tangentThermalFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Even
variable {F : Set Ω} {U V D : Channels Ω} {g H J A : ℝ}


/-- The compensated derivative is taken with simultaneous rotations of the
two inverse operators. This permits testing the difference on the whole
probability space, without differentiating an indicator. -/
theorem Guard.entire (h : Guard μ F U V D t A H) :
    Guard μ Set.univ U V (fun i j => commonGap Set.univ (V i j) (U i j)) t A H := by
  refine ⟨h.large,h.start,fun _ _ => rfl,MeasurableSet.univ,h.before,h.after,h.old,h.fresh,
    fun _ _ _ hz => (hz (Set.mem_univ _)).elim,?_⟩
  intro i j
  refine (h.cut i j).major (.of_forall fun z => ?_)
  simp [norm_nonneg]

end Critical.Tangent.Cubic

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFullInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance tangentThermalFullTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def fullCost (hj : j < s.grid.k) (v : Input) (g L K C : ℝ) : Prop :=
  let t := s.grid.logPoint (j+1)
  let U := h.heatedForm hj.le (s.grid.arc_right j) v
  let V := h.heatedForm hj (s.grid.arc_left (j+1)) v
  SwitchCost ν₀ U V (Cubic.Warm.switch Set.univ U V) g L (radiusTime t) K ∧
    Cubic.Warm.amount ν₀ (Cubic.Warm.switch Set.univ U V) (radiusTime t) ≤ K*(C*g*L)/8000514

theorem thermal_jump (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    {X : Bloc} (hz : Cubic.Guard ν₀ (h.safe (j+1)) (h.records σ X j (τ₀))
      (h.records σ X (j+1) (τ₀)) (h.commonInsertion j (forward σ w.2.1.2.1 X)) (τ₀) A L)
    (hk : Real.exp (-A) ≤ K) (hg : Real.exp (-A) ≤ g^3) (hu : g ≤ 1) (hh : 0 ≤ L)
    (hC : 1 ≤ C)
    (hc : h.fullCost hj (forward σ w.2.1.2.1 X) g L K C)
    (hp : 0 ≤ g) :
    Cubic.ThermalVariation (Cubic.paired ν₀ (h.records σ X (j+1) (τ₀)) -
      Cubic.paired ν₀ (h.records σ X j (τ₀))) (radiusTime (τ₀)) (radiusTime (τ₀))
      (20480*(2048*(K*(C*g*L)))) ∧
    Cubic.JumpTerms ν₀ (h.records σ X j (τ₀)) (h.records σ X (j+1) (τ₀)) g L (τ₀) K := by
  let v := forward σ w.2.1.2.1 X
  have hl : τ₀ ∈ s.grid.arc j := ⟨s.grid.logPoint_mono (Nat.le_succ j),le_rfl⟩
  have hr : τ₀ ∈ s.grid.arc (j+1) := ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩
  let U := h.heatedForm hj.le hl v
  let V := h.heatedForm hj hr v
  let E := fun i k => commonGap Set.univ (h.records σ X (j+1) (τ₀) i k) (h.records σ X j (τ₀) i k)
  have he : bands (Cubic.Warm.switch Set.univ U V) =
      slots (radiusTime (τ₀)) E := by
    funext i k
    change commonGap Set.univ (bands V i k) (bands U i k) = _
    rw [show bands V = _ from h.form_bands hj hr σ X,
      show bands U = _ from h.form_bands hj.le hl σ X]
    simp only [slots,Cubic.Warm.scale,commonGap,smul_sub,E]
    congr 1
    funext z
    simp [mul_sub]
  have hs : radiusTime (τ₀) ≤ 1 := by rw [jump_clock hj]; exact s.grid.unit _ hj
  have hw₁ : Cubic.Warm.Line ν₀ U := h.form_line hw hj.le hl v
  have hw₂ : Cubic.Warm.Line ν₀ V := h.form_line hw hj hr v
  refine ⟨switch_thermal hz.entire hs hk hg hu hh hC (hw₂.gap hw₁ MeasurableSet.univ) he hc.2,?_⟩
  have hb : Cubic.Warm.Spatial ν₀ (bands U) (bands V)
      (bands (Cubic.Warm.switch Set.univ U V)) g L (radiusTime (τ₀)) K :=
    SwitchCost.common hc.1 hw₁ hw₂ MeasurableSet.univ (Alarm.Mass.pos _) ((Real.exp_pos _).le.trans hk) hp hh
  rw [he,show bands V = _ from h.form_bands hj hr σ X,
    show bands U = _ from h.form_bands hj.le hl σ X] at hb
  have hv := Cubic.Warm.spatial hb (Alarm.Mass.pos _)
  exact hz.entire.jump ⟨hv.pair₁,hv.pair₂,hv.term₁,hv.term₂,hv.term₃⟩ hk hg hh

end Room
end Gauge
end Critical.Shield.Method.Vary

