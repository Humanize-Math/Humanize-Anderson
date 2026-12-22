import Critical.TransitFlatPairCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance measuredJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def smear (g : Gauge W φ m B A) (j : ℕ) :=
  Screen.CutHeat.operator
    (div_pos (g.grid.pos (j+1)) (sq_pos_of_pos g.rolling_good.2.1.1))
    (Seed.χ_measurable (g.grid.t (j+1))) (Seed.χ_range (g.grid.t (j+1)))

def edgeVector (h : g.Room w) (hj : j ≤ g.grid.k)
    (hy : y ∈ g.grid.arc j) (z : ℕ → Ω) :=
  state (h.contact hj hy) z (e₀)

theorem as_pair (h : g.Room w) (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) (z : ℕ → Ω) :
    h.insertion hj hl hr z =
      Insertion.pair (insertCLM q.setup.M (g.grid.t (j+1)) (smear g j))
        (h.mask j z) (h.edgeVector hj.le hl z) (h.edgeVector hj hr z) := by
  unfold insertion
  dsimp only
  rw [← inner_conj_symm,Complex.conj_re]
  rfl

def Changes (h : g.Room w) (h' : g.Room u') (hj : j < g.grid.k)
    (hl : y ∈ g.grid.arc j) (hr : y ∈ g.grid.arc (j+1)) (ρ D H : ℝ) :=
  Insertion.Moments ν₀ (smear g j) (h.mask j) (h'.mask j)
    (h.edgeVector hj.le hl) (h.edgeVector hj hr) (h'.edgeVector hj.le hl) (h'.edgeVector hj hr) ρ D H

theorem Changes.bound {h : g.Room w} {h' : g.Room u'} {hj : j < g.grid.k}
    {hl : y ∈ g.grid.arc j} {hr : y ∈ g.grid.arc (j+1)} {ρ D H : ℝ}
    (hc : h.Changes h' hj hl hr ρ D H) (hρ : 0 < ρ) :
    |(∫ z, h'.insertion hj hl hr z ∂ν₀) - (∫ z, h.insertion hj hl hr z ∂ν₀)| ≤
      ρ * (|q.setup.M/g.grid.t (j+1)| * (9*D*H)) := by
  rw [← integral_sub (h'.insertion_integrable hj hl hr) (h.insertion_integrable hj hl hr)]
  simp_rw [h'.as_pair hj hl hr, h.as_pair hj hl hr]
  exact Insertion.Moments.change hc hρ q.setup.M (g.grid.t (j+1))

end Room
end Gauge
end Critical.Shield.Method.Vary
