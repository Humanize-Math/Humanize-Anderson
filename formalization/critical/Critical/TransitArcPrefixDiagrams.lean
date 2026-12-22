import Critical.TransitArcScalarDiagrams
import Critical.TransitArcPrefixRemainders

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixDiagramInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

structure PrefixDiagrams (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y N ξ J C₁ α₁ f₀ : ℝ) where
  tails : Room.SpanBundle v (v.grid.firstFace y) (physicalLine j p z c k i r) (τ (-y))
              (kinetic (physicalLine j p z c k i r))
              (Meter.moved (v.prefixSeries y p z c k i r) (τ (-y)) (anchor p z k i)
                (v.prefixPulse y p z c k i r) (kinetic (physicalLine j p z c k i r)))
              N ξ (Meter.arcWeight N j p z k/N) C₁ α₁
  marked : let f := physicalLine j p z c k i
    let l := lineSlope j p z k i r
    let σ := Meter.arcWeight N j p z k/N
    let L := normalizedDirection N j p z k
    v.FreeLevel (f r) → v.Line f r l →
      cellMassSpeed (scale j) N J σ f r →
      tails.home.ArcDiagrams (arcDirection f r l (σ • L)) L y N σ f₀ C₁

def PrefixDiagramsCosts (v : Gauge W φ m B (scale j)) (R T : ℝ) (p z : Record.Box)
    (y N ξ J C₁ α₁ f₀ : ℝ) : Prop := ∀ c : ℝ → ℝ, (∃ H : ℝ≥0, LipschitzWith H c) →
    (∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0) →
    ∀ i < count N,
      let a := anchor p z (count N) i
      (∀ t ∈ Icc (0:ℝ) 1, ‖matrix p z (segmentAt (count N) i t)-a‖ ≤ ((scale j)^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        Nonempty (v.PrefixDiagrams p z c (count N) i r y N ξ J C₁ α₁ f₀)





theorem PrefixDiagramsCosts.remainders (h : v.PrefixDiagramsCosts R T p z y N ξ J C₁ α₁ f₀)
    (hβ : β ≤ 1/100000000) (hmove : MovingProbes m)
    (hJ : T < J) (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hu : FirstWindow B D₀ (scale j)) (hn : 1 ≤ N) (hl : N ≤ scale j)
    (hw : 0 < Meter.arcWeight N j p z (count N))
    (hwide : Tangent.Cubic.Feed.Wide N) (he₁ : Tangent.Cubic.Feed.Early β (scale j))
    (hlog : 100 ≤ Real.log N)
    (hy : y ≤ -(2*β)*scale j)
    (hlift : Room.EvidenceLift W φ m B J R f₀ C₁ N)
    (hfix : Meter.Trace.FixedWindow N) (hD : D₀ ≤ Tangent.Origin.root N) :
    v.PrefixRemaindersCosts R T p z y N ξ J C₁ α₁ f₀ := by
  intro c hc' hd i hi a hm
  have hp := zero_lt_one.trans_le hn
  have hb : β ≤ 1 := by linarith only [q.short]
  have q₁ : v.Shot (-β*scale j) :=
    v.strip_shot (by linarith only [mul_le_mul_of_nonneg_right hb (scale_pos j).le]) le_rfl
  filter_upwards [h c hc' hd i hi hm] with r h₁ hr
  obtain ⟨q₀⟩ := h₁ hr
  refine ⟨⟨q₀.tails,?_⟩⟩
  intro f l σ L fr hf hspeed
  have hg := segment_mem hi (Ioo_subset_Icc_self hr)
  have hsafe := e.safe w hb ht hJ (_,_) ⟨hg,Ioo_subset_Icc_self (hd _ hg).1⟩
  have ha : ‖kinetic (f r)‖ ≤ Meter.radius := (e.matrix_close hg).trans hu.range
  have hx : ‖kinetic (f r)‖ ≤ Tangent.Origin.root N/N :=
    (e.matrix_close hg).trans (div_le_div₀ (Real.rpow_nonneg hp.le _) hD hp hl)
  exact (q₀.marked fr hf hspeed).remainders fr.around hlog hβ (hd _ hg).2 hsafe hlift
    (div_pos hw hp) hy q₁ hwide hmove he₁ hfix (normalizedDirection_bound hp j p z _) ha hx

end Gauge
end Critical.Shield.Method.Vary
