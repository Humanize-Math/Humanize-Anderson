import PaperAlignment.ShapeSolvePhysical
import Critical.TangentFlowPulseRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveDirectionsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
variable {k : ℕ} {Γ T : Type} [MeasurableSpace Γ]

def ShapeDirections (d : (stageRoom).RawMotion k Γ T) (a : ℝ) (X : Bloc) (j : ℕ)
    (g H c M' : ℝ) :=
  (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) → ∀ hl : l ≤ F.grid.k,
      DirectionWindows W (shapeAdjusted (stageRoom) (d.response l) a hl hx (rad 0) X) N τ c M'
        (radiusTime b) H (Cubic.Warm.reach N)) ∧
  ∀ l ∈ Set.Ico (indices j) (indices (j+1)), ∀ hl : l < F.grid.k,
    let t := F.grid.logPoint (l+1)
    let U := shapeHeated (stageRoom) hl.le (F.grid.arc_right l) (rad 0) X
    let V := shapeHeated (stageRoom) hl (F.grid.arc_left (l+1)) (rad 0) X
    let U' := shapeAdjusted (stageRoom) (d.response l) a hl.le (F.grid.arc_right l) (rad 0) X
    let V' := shapeAdjusted (stageRoom) (d.response (l+1)) a hl (F.grid.arc_left (l+1)) (rad 0) X
    DirectionWindows W U' N τ c M' (radiusTime t) H (Cubic.Warm.reach N) ∧
    DirectionWindows W V' N τ c M' (radiusTime t) H (Cubic.Warm.reach N) ∧
    DirectionWindows W (rotatedSwitch Set.univ U V U' V') N τ c M' (radiusTime t)
      H (insertionRate N*g^2)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
include board in
private theorem thin_step (hq : 2*Real.pi/β ≤ N) (l : ℕ) (hl : l < F.grid.k) :
    2*Real.pi*Real.sqrt (F.grid.t (l+1)) ≤ 1 := by
  have ht := (div_le_iff₀ q.beta).mp (hq.trans board.fit.low)
  have he : Real.sqrt (F.grid.t (l+1)) ≤ Real.exp (-(β*A)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(F.grid.last (l+1) hl).trans_eq ?_⟩
    rw [sq,← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [ht,Real.add_one_le_exp (β*A)]

variable {board} in
theorem ShapeDirections.openings {D₀ c₁ α : ℝ} (hj : j < endIndex)
    (d : (stageRoom).RawMotion k Γ T)
    (h : ShapeDirections board d α X j w.2.1.2.1 H c M')
    (hd : Room.Collected W (Critical.TwoLoop.Return.FinitePart.segment φ ψ r₀.val r₀.property) m B J R' D₀ c₁ N)
    (hF : 1 ≤ D₀) (hn : 100 ≤ Real.log N)
    (hp : w ∈ Plate β J A) (hv : Through ((stage).rolling (-w.1) w.2.1) P (-A/100) (2*R'))
    (hq : 2*Real.pi/β ≤ N) (ha : board.Pulses) :
    ShapeWindows board d α X j w.2.1.2.1 H (min c c₁) (max M' D₀) := by
  have hL := board.fit.low
  have hU := board.fit.high
  have hθ := board.fit.power.le
  have hd' : 0 ≤ max M' D₀ := zero_le_one.trans (hF.trans (le_max_right _ _))
  have hl := board.pulse_faces hn hj.le
  have hu := board.pulse_faces hn hj
  have hc : min c c₁ ≤ c₁ := min_le_right _ _
  have hf : D₀ ≤ max M' D₀ := le_max_right _ _
  have hb : 1 ≤ N := board.fit.positive.le
  let v := (0 : Input)
  let r := d
  let a := α
  constructor
  · intro l h₁ t h₂ h₃ ht₁
    have hh := h.1 l h₁ t h₂ h₃ ht₁
    refine hh.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_
    intro p
    have he := h₁.2.trans_lt hu.2.2
    have hwhole := (hd.whole hL hU board.room hp hv he h₂ (hl.1.trans h₃.1) (h₃.2.trans hu.2.1)
      hθ hc hf (r.response l) a v p).1
    simpa only [shapeAdjusted, Room.adjustedForm, Shot.adjustedProbe, Shot.probeRead] using hwhole
  intro l h₁ ht₁
  have hx := h.2 l h₁ ht₁
  obtain ⟨ht,ht'⟩ := board.pulse_time hn hj h₁
  have he : l+1 < (stage).grid.k := (show l+1 ≤ indices (j+1) from h₁.2).trans_lt hu.2.2
  have he' : l < (stage).grid.k := Nat.lt_of_succ_lt he
  have hh : (stageRoom).Activation (l+1) (Real.exp (-β*A)) := by
    intro k hk i
    exact (ha hj k (hk.trans_le h₁.2) i).trans (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right board.small (stage).pos.le,(stage).pos]))
  refine ⟨hx.1.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_,
    hx.2.1.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_,
    hx.2.2.openings hb (min_le_left _ _) (le_max_left _ _) hd' ?_⟩
  · intro p
    have hwhole := (hd.whole hL hU board.room hp hv he' ((stage).grid.arc_right l) ht ht'
      hθ hc hf (r.response l) a v p).1
    simpa only [shapeAdjusted, Room.adjustedForm, Shot.adjustedProbe, Shot.probeRead] using hwhole
  · intro p
    have hwhole := (hd.whole hL hU board.room hp hv he ((stage).grid.arc_left (l+1)) ht ht'
      hθ hc hf (r.response (l+1)) a v p).1
    simpa only [shapeAdjusted, Room.adjustedForm, Shot.adjustedProbe, Shot.probeRead] using hwhole
  · intro p
    have hjump := hd.jump hL hU board.room hp hv he (thin_step board hq _ he') hh rfl
      ((stage).grid.arc_right l) ((stage).grid.arc_left (l+1)) ht ht'
      hθ hc hf (r.response l) (r.response (l+1)) a v p
    simpa only [rotatedSwitch, Cubic.rotatedGap, shapeAdjusted, Room.adjustedForm,
      Shot.adjustedProbe, Shot.probeRead] using hjump

end ShapeGauges
end Critical.Shield.Method.Vary
end
