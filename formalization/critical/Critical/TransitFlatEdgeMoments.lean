import Critical.TransitFlatJumpRate
import Critical.TransitFlatMaskSquare
import Critical.TransitFlatActive
import Critical.JointInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeDataFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure EdgeMoments (h : g.Room w) (h' : g.Room u') (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) (ρ D H : ℝ) : Prop where
  mask : Integrable (fun z => maskEnergy (h'.mask j z) (h.mask j z)) ν₀
  cost : (∫ z, maskEnergy (h'.mask j z) (h.mask j z) ∂ν₀) ≤ (ρ*D)^2
  pre : TerminalFourth ν₀ (fun z => smear g j (h.edgeVector hj.le hl z)) H
  pre' : TerminalFourth ν₀ (fun z => smear g j (h'.edgeVector hj.le hl z)) H
  post' : TerminalFourth ν₀ (fun z => smear g j (h'.edgeVector hj hr z)) H
  left : TerminalFourth ν₀ (fun z => smear g j
    (Insertion.diff ρ (h'.edgeVector hj.le hl) (h.edgeVector hj.le hl) z)) H
  right : TerminalFourth ν₀ (fun z => smear g j
    (Insertion.diff ρ (h'.edgeVector hj hr) (h.edgeVector hj hr) z)) H

theorem EdgeMoments.changes {h : g.Room (-A,x,0)} {h' : g.Room (-A,x',0)}
    {hj : j < g.grid.k} {hl : y ∈ g.grid.arc j} {hr : y ∈ g.grid.arc (j+1)}
    (z : h.EdgeMoments h' hj hl hr ρ D₁ H)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J A x)
    (hn : 1 ≤ A) (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hρ : 0 < ρ) (hd : 0 < D₁) (hh : 0 < H) (hD : 2*Real.exp (-β*A) ≤ D₁^2) :
    h.Changes h' hj hl hr ρ D₁ H := by
  obtain ⟨hm,hc⟩ := h.mask_square (active_at_base hi hx h hn ht hj) (Real.exp_pos _).le
  have ha := hc.trans hD
  exact ⟨⟨mul_pos hρ hd,hh,z.pre'.spatial,z.post'.spatial,z.mask,z.pre'.random,
    z.post'.random,z.cost,z.pre'.high,z.post'.high⟩,
    ⟨hd,hh,z.left.spatial,z.post'.spatial,hm,z.left.random,z.post'.random,ha,z.left.high,z.post'.high⟩,
    ⟨hd,hh,z.pre.spatial,z.right.spatial,hm,z.pre.random,z.right.random,ha,z.pre.high,z.right.high⟩⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
