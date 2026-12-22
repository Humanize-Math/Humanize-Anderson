import Critical.TransitArcScalarIntegrated
import Critical.TransitArcScalarLateResponse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarBulkInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)



variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M






open Cubic.Feed.Scalar (Integrated real_mean)

include hw in
theorem late_bulk
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hN : Wide N) (hs : 0 < σ)
    (hK : 0 ≤ K) (hp : PairModes W φ m B J R N K)
    (hcut : y = endTime-(3/5)*Real.log N) (q₀ : g.Shot y) :
    let t := Tangent.Radii.radius N M θ 0
    let r := Real.log t
    let i := g.grid.firstFace r
    let j := g.grid.firstFace y
    let X := readingVelocity t x.2.1 e
    let V := h.records t X
    Cubic.Feed.Scalar.Integrated law₀ V (Readout.reference h.data) g.grid.logPoint i j N σ r y →
    h.LateBulk e t N σ (12+2*K) := by
  intro t r i j X V hh
  let r₀ := -(2*β)*M
  have hr : r ≤ r₀ := (first_early p).trans (by
    unfold r₀; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have ht : r₀ < endTime := by unfold r₀; linarith only [mul_pos q.beta g.pos]
  have hi₀ := g.grid.first_le (hr.trans (g.strip_shot ((duo_start p hn).trans hr) ht.le).arc.2)
  intro n hn' z hz hu hc
  have hz' : z < y := hc.trans_eq hcut.symm
  have hj : n ≤ j := by
    apply le_of_not_gt
    intro hle
    have hg := g.grid.logPoint_mono (show j+1 ≤ n from hle)
    exact (not_le.mpr hz') (q₀.arc.2.trans (hg.trans hz.1))
  have hl := (duo_face g (duo_start p hn) (hr.trans_lt ht) hn'.2).1
  have h₀ : n ∈ Icc i j := ⟨hi₀.trans hn'.1,hj⟩
  have h₁ : z ∈ Icc r y := ⟨hr.trans hu.1,hz'.le⟩
  have hreal := real_mean (V:=V n z) (h.records_real hw hl.le t X z)
    (LoopReflection.real_tangent h hw hl.le hz t X)
  exact (hh.mass n h₀ z hz h₁).bulk hN hs (hh.directions.small n h₀ z hz h₁)
    hK hr hcut.ge hz'.le hreal (hp.zero p hi hx h t X hl hz) (hh.tracked n h₀ z hz h₁)

end Room
end Gauge
end Critical.Shield.Method.Vary
