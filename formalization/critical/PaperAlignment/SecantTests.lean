import PaperAlignment.SecantBand
import PaperAlignment.SecantRate

import Critical.FastClampMesh

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

structure StripMomentTests (v : Gauge W φ m B L) (p z b : State) (c : ℝ → ℝ)
    (k i : ℕ) (u N K δ D ξ : ℝ) where
  d : ℝ
  C : ℝ
  η : ℝ
  H : ℝ
  control : Meter.Control d C
  bound : 2*d ≤ D
  box : d ≤ K/4
  speed : H ≤ K
  price : C*(1+H)*η ≤ K*N^(-δ)
  start : let a := chordAnchor p z k i
          let U := secantDirection N p z k
          let Z := arcSize N p z k
          let g := v.stripTable (-N/100) p z c k i u
          let F := Meter.chordBare N p z k i
          Meter.Close (F u) (deriv F u) a U ((g.data μ₀ a U Z N).b 0)
            ((g.data μ₀ a U Z N).v 0) Z N d η H
  terminal : let g := v.stripTable (-N/100) p z c k i u
             Meter.EndTests μ₀ (v.stoppedSample (-N/100) p z c k i g.n) (g.t g.n)
               (arcMatrix p z k i) u (chordAnchor p z k i) (secantDirection N p z k)
               (g.P g.n) (arcSize N p z k) N d η H
  bands : StripBands μ₀ (v.stripTable (-N/100) p z c k i u) (chordAnchor p z k i) (kinetic b)
    (arcSize N p z k) N D ξ
  profiles : StripProfiles μ₀ (v.stripTable (-N/100) p z c k i u) (chordAnchor p z k i)
    (secantDirection N p z k) (arcSize N p z k) K N δ

def ChordTests (v : Gauge W φ m B L) (J R T : ℝ) (p z b : State) (N K δ d ξ : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := count N
    ∀ i < k,
      let a := chordAnchor p z k i
      let Z := arcSize N p z k
      (∀ t ∈ Icc (0:ℝ) 1, ‖Chord.mat p z (segmentAt k i t)-a‖ ≤ (L^4)⁻¹) →
      ∀ᵐ u : ℝ, u ∈ Ioo (0:ℝ) 1 →
        let g := v.stripTable (-N/100) p z c k i u
        (∀ j ≤ g.n, ∀ᵐ x ∂μ₀, HasDerivAt
          (fun r => Meter.reaction ((v.stripTable (-N/100) p z c k i r).d j) (g.t j) a x)
          (g.P j x) u) →
        0 < Z →
        Nonempty (v.StripMomentTests p z b c k i u N K δ d ξ)

theorem ChordTests.costs {A₀ : ℝ} (h : v.ChordTests J R T p z b N K δ D₀ ξ)
    (w : v.ChordStrip J R A T) (hk : Ample K) (hA : Meter.Trace.Near A₀)
    (hf : ReadyMesh (1/100) (Real.sqrt N) K A₀ N δ)
    (hw : ArcMargins D₀ K N δ ξ) (hξ : ξ+δ ≤ ε) (hδ : 0 ≤ δ)
    (hl : N ≤ L) (hu : L ≤ 2*N)
    (hs : 1/Real.sqrt L ≤ β/1024) (ho : v.Observation (-N/100))
    (hm : ‖kinetic b‖ ≤ β/1024)
    (hx : p ∈ v.ReadingDomain N J R ε b) (hz : z ∈ v.ReadingDomain N J R ε b) :
    v.ChordCosts J R T p z b N K δ D₀ ξ := by
  intro c hc k i hi a F Z U ha
  have hn := hf.fine.positive
  have hd := chord_measured hx.2.2 hz.2.2 hi
  have h₀ : ‖a‖ ≤ 1/Real.sqrt N :=
    (chord_node (Chord.safe_ends hx.1 hz.1 v.pos) hi).trans
      ((Chord.allowance_norm v.pos).le.trans
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hl)))
  filter_upwards [h c hc i hi ha] with u htest hr g hp hZ
  obtain ⟨r⟩ := htest hr hp hZ
  have hv := hc.table_valid w hx.1 hz.1 hs hi ho hr
  have hF := hc.finish w hx.1 hz.1 hs hi ho hr hn hZ (hp g.n le_rfl) r.terminal
  have hg := ho.geometry hf.fine hx.1 hz.1 hi hl c u
  refine ⟨r.bands.cumulants hv (hc.strip_segment w hx.1 hz.1 hs hi ho hm hr g.n) hw
    hf.fine.large hZ hd h₀ hξ hδ r.control r.bound r.speed hF r.price,?_⟩
  exact r.profiles.checks hv hg (ho.total hu) hf hk hA hδ r.control r.box r.speed
    r.start hF r.price

end Gauge
end Critical.Shield.Method.Vary
