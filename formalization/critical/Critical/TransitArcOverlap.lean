import Critical.TransitArcRepresentative

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripBoundArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N

/-- The measured covariance and kinetic multipliers before the final clock conversion. -/
def sensorModes (g : Gauge W φ e₁ B M) (R T A : ℝ) (x : State) :=
  Meter.ordinary (g.finalPhase (g.zeroInput R T A x)) g.acquisition 0

def EndpointChange (h : StripRange W φ m B J γ N)
    (g : Gauge W φ e₁ B M) (R T A D E : ℝ) (x : Point) : Prop :=
  let Z := sensorModes g R T A x.w.2.1
  Meter.raw ν₀ N 0 Z ∈ Meter.box D ∧ Meter.LowChange ν₀ N (h.modes x) Z E

theorem EndpointChange.price {g : Gauge W φ e₁ B M} {x : Point}
    (ht : EndpointChange h g R T A D E x)
    (hc : Meter.Control D C) (hx : h.raw x ∈ Meter.box D) :
    dist (h.read x) (g.sensor R T A N x.w.2.1) ≤ N*C*E :=
  ht.2.dist_scaled (by linarith only [h.large]) hc hx ht.1

structure StripPairs (h : StripRange W φ m B J γ N) (V D E : ℝ) : Prop where
  range : ∀ x : StripPoint W φ m B J V N, h.raw x ∈ interior (Meter.box D)
  mass : ∀ x y : StripPoint W φ m B J V N, x.n = y.n → x.w.1 = y.w.1 →
    x.w.2.1.2 = y.w.2.1.2 → x.w.2.1.1 ≠ y.w.2.1.1 →
    Meter.LowChange ν₀ N (h.modes x) (h.modes y) E
  boundary : ∀ x y : StripPoint W φ m B J V N, x.n+1 = y.n → -x.w.1 = y.n →
    x.w.1 = y.w.1 → x.w.2.1.2 = y.w.2.1.2 →
    Meter.LowChange ν₀ N (h.modes x) (h.modes y) E

namespace StripPairs
variable (d₀ : StripPairs h V D E)
include d₀

theorem overlap (hc : Meter.Control D C) (he : 0 ≤ E)
    (x y : Point) (ht : x.w.1 = y.w.1) (hx : x.w.2.1.2 = y.w.2.1.2) :
    dist (h.read x) (h.read y) ≤ N*C*E := by
  have hn : 0 < N := by linarith only [h.large]
  have hs (x : Point) := interior_subset (d₀.range x)
  rcases x.overlap y ht with hh|⟨hs',hb⟩|⟨hs',hb⟩
  · by_cases hm : x.w.2.1.1 = y.w.2.1.1
    · have hxy := h.anchor_invariant x y hh ht (Prod.ext hm hx)
      unfold StripRange.read StripRange.raw
      rw [hxy,dist_self]
      exact mul_nonneg (mul_nonneg hn.le (zero_le_one.trans hc.large)) he
    exact (d₀.mass x y hh ht hx hm).dist_scaled hn hc (hs x) (hs y)
  · exact (d₀.boundary x y hs' hb ht hx).dist_scaled hn hc (hs x) (hs y)
  rw [dist_comm]
  exact (d₀.boundary y x hs' (by rw [← ht,hb]) ht.symm hx.symm).dist_scaled hn hc (hs y) (hs x)

theorem picked (hc : Meter.Control D C) (he : 0 ≤ E) (x : Point) :
    dist (h.read x) (h.picked V (-x.w.1) (0,x.w.2.1.2)) ≤ N*C*E := by
  obtain ⟨y,ht,hy,hz⟩ := h.picked_eq x
  rw [hz]
  exact d₀.overlap hc he x y ht hy

end StripPairs
end Batch
end Critical.Shield.Method.Vary
