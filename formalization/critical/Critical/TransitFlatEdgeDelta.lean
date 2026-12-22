import Critical.TransitFlatMaskDifference
import Critical.TransitFlatEdgeFourth
import Critical.TransitFlatEdgeScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeDiffFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Room



open Outer.Residual
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {x' : State} {ρ D₁ H : ℝ}

structure EdgeDifferences (h : g.Room w) (h' : g.Room u') (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) (ρ D H : ℝ) : Prop where
  cost : (∫ z, maskEnergy (h'.mask j z) (h.mask j z) ∂ν₀) ≤ (ρ*D)^2
  left : TerminalFourth ν₀ (fun z => smear g j
    (Insertion.diff ρ (h'.edgeVector hj.le hl) (h.edgeVector hj.le hl) z)) H
  right : TerminalFourth ν₀ (fun z => smear g j
    (Insertion.diff ρ (h'.edgeVector hj hr) (h.edgeVector hj hr) z)) H

def EdgeDelta (h : g.Room (-A,x,0)) (hj : j < g.grid.k)
    (ht : g.grid.logPoint (j+1) = -β*A) (x' : State) (ρ : ℝ) : Prop :=
  let hl : -β*A ∈ g.grid.arc j := by rw [← ht]; exact g.grid.arc_right _
  let hr : -β*A ∈ g.grid.arc (j+1) := by rw [← ht]; exact g.grid.arc_left _
  ∀ h' : g.Room (-A,x',0), h.EdgeDifferences h' hj hl hr ρ
    (Real.exp (-(β/4)*A)) (Real.exp ((β/8)*A))

theorem EdgeDelta.tests {h : g.Room (-A,x,0)} {hj : j < g.grid.k}
    {ht : g.grid.logPoint (j+1) = -β*A} {R₀ : ℝ}
    (d : h.EdgeDelta hj ht x' ρ) (h' : g.Room (-A,x',0))
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J A x)
    (hi' : MeanPath.Interior (g.sample x') P R u) (hx' : Trajectory.Body.Safe β J A x')
    (hr : 5*R ≤ R₀) (hm : Reset.Available W φ m B J R₀ A)
    (he : EdgeFourth W φ m B A) :
    h.EdgeTests hj ht x' ρ := by
  have hl : -β*A ∈ g.grid.arc j := by rw [← ht]; exact g.grid.arc_right _
  have hu : -β*A ∈ g.grid.arc (j+1) := by rw [← ht]; exact g.grid.arc_left _
  have hd := d h'
  exact ⟨h',h.mask_difference_integrable h' j,hd.cost,
    he g h hj.le hl hj ht hx hi hr hm,he g h' hj.le hl hj ht hx' hi' hr hm,
    he g h' hj hu hj ht hx' hi' hr hm,hd.left,hd.right⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
