import PaperAlignment.ShapeSolveHeating
import Critical.TangentThermalJump

/-! A whole-space finite difference of the two arc readings needs no differentiation of a safety indicator. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveSwitchOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}


open Cubic (Channels readings commonGap)
open Cubic.Warm
local notation "τ₀" => F.grid.logPoint (j+1)
local notation "a₀" => Readout.reference h.data
variable {K C : ℝ}

def fullShapeCost (hj : j < F.grid.k) (σ : ℝ) (X : Bloc) (g L K C : ℝ) : Prop :=
  let t := F.grid.logPoint (j+1)
  let U := shapeHeated h hj.le (F.grid.arc_right j) σ X
  let V := shapeHeated h hj (F.grid.arc_left (j+1)) σ X
  SwitchCost ν₀ U V (Cubic.Warm.switch Set.univ U V) g L (radiusTime t) K ∧
    Cubic.Warm.amount ν₀ (Cubic.Warm.switch Set.univ U V) (radiusTime t) ≤ K*(C*g*L)/8000514

include hw in
theorem thermal_shape_jump (hj : j < F.grid.k)
    (hQ : 40 ≤ Real.exp A)
    (hU : Cubic.ColumnBounds (a₀) (τ₀) (h.fixedField j) (Real.exp A))
    (hV : Cubic.ColumnBounds (a₀) (τ₀) (h.fixedField (j+1)) (Real.exp A))
    (hk : Real.exp (-A) ≤ K) (hg : Real.exp (-A) ≤ g^3) (hu : g ≤ 1) (hh : 0 ≤ H)
    (hC : 1 ≤ C) (hc : fullShapeCost h hj σ X g H K C) (hp : 0 ≤ g) :
    Cubic.ThermalVariation (Cubic.paired ν₀ (shapeRecords h σ X (j+1) (τ₀)) -
      Cubic.paired ν₀ (shapeRecords h σ X j (τ₀))) (radiusTime (τ₀)) (radiusTime (τ₀))
      (20480*(2048*(K*(C*g*H)))) ∧
    Cubic.JumpTerms ν₀ (shapeRecords h σ X j (τ₀)) (shapeRecords h σ X (j+1) (τ₀)) g H (τ₀) K := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  have hl := F.grid.arc_right j
  have hr := F.grid.arc_left (j+1)
  let U := shapeHeated h hj.le hl σ X
  let V := shapeHeated h hj hr σ X
  let E := fun i k => commonGap Set.univ (shapeRecords h σ X (j+1) (τ₀) i k) (shapeRecords h σ X j (τ₀) i k)
  have h₀ := h.active hj.le hl
  have h₁ := h.active hj hr
  have hz : Cubic.Guard ν₀ Set.univ (shapeRecords h σ X j (τ₀)) (shapeRecords h σ X (j+1) (τ₀))
      E (τ₀) A H := by
    refine ⟨hQ,hU.start,fun _ _ => rfl,MeasurableSet.univ,
      h₀.admissible (v:=v.2.1) (h.safe_meas hj.le) (finite_inputJet h hw hj.le σ X),
      h₁.admissible (v:=v.2.1) (h.safe_meas hj) (finite_inputJet h hw hj σ X),
      fun _ _ he z => hU.ordinary h₀ z he,fun _ _ he z => hV.ordinary h₁ z he,
      fun _ _ _ he => (he (Set.mem_univ _)).elim,?_⟩
    intro i k
    simp only [Set.compl_univ,Set.indicator_empty]
    apply Tangent.Even.Bound.capped
    refine ⟨mul_nonneg (by positivity) ?_,aestronglyMeasurable_zero,?_⟩
    · exact mul_nonneg (Cubic.planeFee_pos (Alarm.Mass.pos _).le _).le
        (Cubic.planeFee_pos (Alarm.Mass.pos _).le _).le
    simp
  have he : bands (Cubic.Warm.switch Set.univ U V) =
      slots (radiusTime (τ₀)) E := by
    funext i k
    change commonGap Set.univ (bands V i k) (bands U i k) = _
    rw [show bands V = _ from shape_bands h hj hr σ X,
      show bands U = _ from shape_bands h hj.le hl σ X]
    simp only [slots,Cubic.Warm.scale,commonGap,smul_sub,E]
    congr 1
    funext z
    simp [mul_sub]
  have hs : radiusTime (τ₀) ≤ 1 := (Room.jump_clock (s:=F.pinned r₀) hj).le.trans (F.grid.unit _ hj)
  have hw₁ : Cubic.Warm.Line ν₀ U := shape_line h hw hj.le hl σ X
  have hw₂ : Cubic.Warm.Line ν₀ V := shape_line h hw hj hr σ X
  refine ⟨switch_thermal hz hs hk hg hu hh hC (hw₂.gap hw₁ MeasurableSet.univ) he hc.2,?_⟩
  have hb : Cubic.Warm.Spatial ν₀ (bands U) (bands V)
      (bands (Cubic.Warm.switch Set.univ U V)) g H (radiusTime (τ₀)) K :=
    SwitchCost.common hc.1 hw₁ hw₂ MeasurableSet.univ (Alarm.Mass.pos _) ((Real.exp_pos _).le.trans hk) hp hh
  rw [he,show bands V = _ from shape_bands h hj hr σ X,
    show bands U = _ from shape_bands h hj.le hl σ X] at hb
  have hv := Cubic.Warm.spatial hb (Alarm.Mass.pos _)
  exact hz.jump ⟨hv.pair₁,hv.pair₂,hv.term₁,hv.term₂,hv.term₃⟩ hk hg hh


end ShapeGauges
end Critical.Shield.Method.Vary
