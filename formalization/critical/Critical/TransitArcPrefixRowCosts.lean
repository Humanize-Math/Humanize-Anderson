import Critical.TransitArcPrefixRow
import Critical.TransitArcPrefixSpanCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRowCostsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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
local notation "τ" => RealAxis.HeatSymbol.time

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

def PrefixRowCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y N δ ξ J C₁ α₁ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixRow p z c (count N) i r y N δ ξ J C₁ α₁)


theorem PrefixRowCosts.span (h : v.PrefixRowCosts R T p z y N δ ξ J C₁ α₁)
    (q₀ : v.Shot y) (hy₀ : -(scale j) ≤ y) (hy : y ≤ -β*scale j) (hJ' : T < J)
    (hfree : ∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J (scale j) x →
      MeanPath.Interior (v.sample x) P R u → v.FreeLevel x)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hs : 1/Real.sqrt (scale j) ≤ β/2048) (hu : FirstWindow B D₀ (scale j))
    (hn : 1 ≤ N) (hl : N ≤ scale j) (hj : 800 < J)
    (hw : 0 < Meter.arcWeight N j p z (count N))
    (hshort : v.ShortMass D₀ R T κ C) (hC : 0 ≤ C) (hJ : C < J)
    (ha : v.ReplayWindow J d) (hwin : Room.SourceWindow v) (hδ : δ < 1/200) :
    v.PrefixSpanCosts R T p z y N δ ξ J C₁ α₁ := by
  intro c hc hd i hi a hm
  have he := fun t ht => (hd t ht).1
  have hs' : 1/Real.sqrt (scale j) ≤ β/1024 := hs.trans (by linarith only [q.beta])
  obtain ⟨_,_,_,hh⟩ := prefix_track q₀ e w ht hs' hc he hi
  filter_upwards [h c hc hd i hi hm,v.line_regular e w ht hc he hi,
    prefix_reader q₀ e w ht hs' hc he hi,hh.derivative (μ:=law₀)]
    with r h₁ h₂ h₄ h₃ hr
  have hsp := hshort.speed hC hJ e w ht hc hd hi hr (zero_lt_one.trans_le hn) hl hw (h₂ hr)
  exact ⟨(h₁ hr).some.toSpan q₀ hy₀ hy hJ' hfree e w hs hu hi hr hn hl hj hw (h₂ hr)
    hsp ha ht hd hwin hδ (h₃ hr) (h₄ hr).some⟩

end Gauge
end Critical.Shield.Method.Vary
