import Critical.TransitArcPrefixModes
import Critical.TransitArcMassRegular
import Critical.TransitArcPrefixChecks

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixArcModeCostsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PrefixModeCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y K N δ D ξ : ℝ) (d : GridDrop.Rates β C₀ Z₀ θ₁) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixModes p z c (count N) i r y K N δ D ξ d)

theorem PrefixModeCosts.arc (h : v.PrefixModeCosts R T p z y K N δ D₀ ξ d) (g : v.Shot y)
    (hB : 0 < B) (hβ : β ≤ 1) (hy : y ≤ -β*scale j)
    (hroot : RootWindow β M₀ (scale j))
    (hgrid : 1+Real.log (8*(2+1+B+1))/2 ≤ β*scale j/4)
    (hclock : ClockWindow β D₀ (K/2) δ ξ M₀ N)
    (hang : AngularWindow β D₀ K N ξ)
    (hcells : MovingWindow m φ B (scale j) d) (hδ' : δ ≤ 1)
    (e : Ends β M₀ j p z) (w : Window M₀ T (scale j))
    (hT : 0 < T) (hs' : 1/Real.sqrt (scale j) ≤ β/2048)
    (hA : Meter.Trace.Near A) (ha' : A = Meter.Trace.nearby.choose)
    (hsq : v.SquareWindow T N) (hmk : v.MarkWindow T N J)
    (hshort : v.ShortMass M₀ R T κ C) (hC : 0 ≤ C) (hj : C < J)
    (hfirst : FirstWindow B M₀ (scale j)) (hf : ReadyMesh β M₀ (K/2) A N δ)
    (hk : Ample (K/2)) (hl : N ≤ scale j) (hu : scale j ≤ 2*N)
    (hδ : 0 ≤ δ) (hD : 0 < D₀) (hD' : D₀ ≤ (K/2)/4)
    (hw : 0 < Meter.arcWeight N j p z (count N)) :
    v.PrefixArc R T p z y K N δ D₀ ξ := by
  have hs : 1/Real.sqrt (scale j) ≤ β/1024 :=
    hs'.trans (by linarith only [q.beta])
  refine PrefixChecks.arc ?_ g e w hT hf.fine.positive hs hw
  intro c hc hd i hi a hm
  have he := fun t ht => (hd t ht).1
  filter_upwards [h c hc hd i hi hm,v.table_derivatives e w hT hs hc he hi,
    v.line_regular e w hT hc he hi,prefix_transport g e w hT hs hc he hi] with r h₁ h₂ h₃ h₄ hr
  have hsp := hshort.speed hC hj e w hT hc hd hi hr hf.fine.positive hl hw (h₃ hr)
  exact (h₁ hr).some.sheet g hB hβ hy hroot hgrid hclock hang hcells hδ' e w hT hs' hc hd hi hr (h₂ hr) (h₄ hr) hA ha' hsq hmk hsp hfirst hf hk hl hu hδ hD hD'
    hw (hm _ (Ioo_subset_Icc_self hr)) (h₃ hr)

end Gauge
end Critical.Shield.Method.Vary
