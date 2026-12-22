import Critical.TransitArcPrefixSheet
import Critical.TransitArcPrefixProjected

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcFromTimesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixChecks (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y K N δ D ξ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixSheet p z c (count N) i r y K N δ D ξ)

theorem PrefixChecks.arc (h : v.PrefixChecks R T p z y K N δ D₀ ξ) (g : v.Shot y)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hn : 0 < N) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hw : 0 < Meter.arcWeight N j p z (count N)) :
    v.PrefixArc R T p z y K N δ D₀ ξ := by
  intro c hc hd i hi a hm
  have he := fun t ht => (hd t ht).1
  obtain ⟨_,_,_,hr⟩ := prefix_track g e w hT hs hc he hi
  filter_upwards [h c hc hd i hi hm,v.line_regular e w hT hc he hi,
    v.table_derivatives e w hT hs hc he hi,
    hr.derivative (μ:=law₀)] with r h₁ h₂ h₃ h₅ hu
  obtain ⟨hb,⟨hc'⟩⟩ := (h₁ hu).some.checked g e w hT hs hc he hi hu hn hw
    (hm _ (Ioo_subset_Icc_self hu)) (h₂ hu) (h₃ hu) (h₅ hu)
  have hl := hc'.linearized (prefix_valid g e w hT hs hc he hi hu) hn hw
  simp only [prefixTable,Meter.Table.stop,if_neg (Nat.not_succ_le_self _)] at hb hl
  exact ⟨hb,fun _ => hl⟩

end Gauge
end Critical.Shield.Method.Vary
