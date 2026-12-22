import Critical.TransitArcPrefixSpan
import Critical.TransitArcPrefixSingleCosts
import Critical.TransitArcPrefixRawCosts

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanCostsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixSpanCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y N δ ξ J C₁ α₁ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixSpan p z c (count N) i r y N δ ξ J C₁ α₁)



theorem PrefixSpanCosts.single (h : v.PrefixSpanCosts R T p z y N δ ξ J C₁ α₁)
    (q₀ : v.Shot y) (hstart : -(scale j)+Real.log 32/2 ≤ y) (hy : y < -β*scale j)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T) (hJ : T < J)
    (hs : 1/Real.sqrt (scale j) ≤ β/1024) (hl : N ≤ scale j) (hm : scale j ≤ 2*N)
    (hu : Room.SpanColumns W φ m B J R ξ N C₁ α₁)
    (hready : Room.MotionReady W φ m B ξ C₁ α₁ N)
    (hmean : Meter.MeanWindow (β/2) heatCost ξ δ C₁ α₁ N)
    (hcost : Meter.SignalWindow (β/2) heatCost α₁ ξ δ N)
    (hw : 0 < Meter.arcWeight N j p z (count N)) :
    v.PrefixSingleCosts R T p z y N δ ξ J C₁ α₁ := by
  intro c hc hd i hi a hm'
  have hN : 0 < N := by linarith only [hm,scale_pos j]
  filter_upwards [h c hc hd i hi hm',prefix_reader q₀ e w ht hs hc (fun t ht => (hd t ht).1) hi,
    prefix_signal q₀ e w ht hs hc (fun t ht => (hd t ht).1) hi hN hw]
    with r h₁ hread hsignal hr
  exact ⟨(h₁ hr).some.toSingle q₀ hstart hy e w ht hJ hs hd hi hr hl hm hu hready hmean hcost (hsignal hr)
    (hm' _ (Ioo_subset_Icc_self hr)) hw (hread hr).some⟩

end Gauge
end Critical.Shield.Method.Vary
