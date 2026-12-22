import Critical.TransitArcDuoWindows
import Critical.TransitArcGainTests
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDuoTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}

/-- Only the marked probes at strictly preterminal radii enter the first
condition. Both signs of the external momentum are combined in the second. -/
def DuoTests (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (s₀ y N σ f d₀ : ℝ) :=
  let r := Real.log s₀
  (∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ (hn : n < g.grid.k)
    {t : ℝ} (ht : t ∈ g.grid.arc n), t ∈ Ico r (endTime) →
      h.DuoProbe hn.le ht (0,e,0) N σ f d₀) ∧
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y), ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
    let V := h.records s₀ (readingVelocity s₀ x.2.1 e) n t
    Covariances law₀ (Readout.reference h.data) t V L (pairSize N σ r t)

variable {h}

include hw in
theorem DuoTests.gain
    (d : h.DuoTests e L (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : DuoLift W φ m B J R f d₀ N) (hs : 0 ≤ σ) :
    let t := Tangent.Radii.radius N M θ 0
    h.GainTests t (readingVelocity t x.2.1 e) L (Real.log t) y N σ := by
  intro t
  refine ⟨?_,d.2⟩
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 (readingVelocity t x.2.1 e) = (0,e,0) :=
    reading_forward (p.pos (Nat.zero_le _)) hg e
  intro n hn' z hz hu
  obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
  refine h.zero_on_closed hw t _ hr ht hn'.2 ?_ hz hu
  intro w hw' hw₀
  exact he p hi hx h hw hs t _ hk hw' (hr.trans hw₀.1) hw₀.2
    (by rw [hv]; exact d.1 n hn' hk hw' hw₀)

end Room
end Gauge
end Critical.Shield.Method.Vary
