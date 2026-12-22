import Critical.TransitFlatEdge
import Critical.TransitFlatResolvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem jump_pair (h : g.Room w) (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) (z : ℕ → Ω) :
    let a := h.contact hj hr
    let b := h.contact hj.le hl
    obs 0 (a.field z - b.field z) =
      -(⟪g.update j (h.mask j z) (state a z (e₀)),state b z (e₀)⟫_ℂ).re := by
  intro a b
  have he : a.b.V z - b.b.V z = g.update j (h.mask j z) := by
    have hh := h.evolve j z
    rw [h.potential,h.potential] at hh
    exact sub_eq_of_eq_add' hh
  change (⟪e₀,(a.field z - b.field z) (e₀)⟫_ℂ).re = _
  rw [field_change a b rfl rfl,he,Complex.neg_re]

def insertion (h : g.Room w) (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) (z : ℕ → Ω) :=
  let a := h.contact hj hr
  let b := h.contact hj.le hl
  (⟪g.update j (h.mask j z) (state a z (e₀)),state b z (e₀)⟫_ℂ).re

theorem insertion_integrable (h : g.Room w) (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) :
    Integrable (h.insertion hj hl hr) ν₀ := by
  refine ((h.face_integrable hj hr 0).sub (h.face_integrable hj.le hl 0)).neg.congr ?_
  refine .of_forall fun z => ?_
  simp only [Pi.neg_apply,Pi.sub_apply,← map_sub,h.jump_pair hj hl hr,neg_neg]
  rfl

theorem jump_insert (h : g.Room (-A,x,0)) (hj : j < g.grid.k)
    (ht : g.grid.logPoint (j+1) = -β*A) :
    let hl : -β*A ∈ g.grid.arc j := by rw [← ht]; exact g.grid.arc_right j
    let hr : -β*A ∈ g.grid.arc (j+1) := by rw [← ht]; exact g.grid.arc_left _
    g.jumpAt j x = -(radiusTime (-β*A) * ∫ z, h.insertion hj hl hr z ∂ν₀) := by
  intro hl hr
  rw [h.jump_integral hj ht]
  simp_rw [h.jump_pair hj hl hr,integral_neg,mul_neg]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
