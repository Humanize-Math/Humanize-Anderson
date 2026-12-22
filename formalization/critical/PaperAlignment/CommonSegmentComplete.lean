import PaperAlignment.CommonSegmentProof

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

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

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))



variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem orbit_terminal_profile (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hB : 0 < B) (hξ : 0 < ξ) (hδ : 0 < δ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2)
    (hk : Ample K) (hA : Meter.Trace.Near A) :
    ∀ᶠ N : ℝ in atTop, ∀ {L J R T E Q d D₀ H H₀ C : ℝ} {v : Gauge W φ m B L}
      {p z : State} {c : ℝ → ℝ} {k i : ℕ} {m₀ : Coordinates.Kinetic},
    Meter.Control d C → d ≤ K/4 → H₀ ≤ K → cap A K ≤ H →
    N ≤ L →
    OrbitRange v (-N/100) N J R δ ξ Q →
    v.ZeroMassTrack J R T p z c → v.ChordStrip J R E T →
    Trajectory.Body.Safe β J L p → Trajectory.Body.Safe β J L z →
    v.Observation (-N/100) → i < k → 0 < arcSize N p z k →
    ‖m₀‖ ≤ β/1024 → 1 ≤ H → 256/β ≤ d → Meter.shellConstant ≤ D₀ →
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    let a := chordAnchor p z k i
    let U := secantDirection N p z k
    let Z := arcSize N p z k
    let S := v.stripTable (-N/100) p z c k i r
    v.OrbitSite (secantPath p z c k i) r (secantSlope p z k i r) (-N/100) N (Z/N) J R Q U →
    ‖arcMatrix p z k i r - a‖ ≤ (L^4)⁻¹ →
    let F := Meter.chordBare N p z k i
    Meter.Close (F r) (deriv F r) a U ((S.data μ₀ a U Z N).b 0)
      ((S.data μ₀ a U Z N).v 0) Z N d (N^(-(2*δ))) H₀ →
    StripProfiles μ₀ S a U Z K N δ →
    Nonempty (StripBands μ₀ S a m₀ Z N D₀ ξ) ∧
    Meter.Finish μ₀ (S.d S.n) (S.t S.n) a U (S.P S.n) Z N d (N^(-(2*δ))) H := by
  filter_upwards [orbit_terminal W φ m B hξ hd hx,
    secant_rates q.beta hB hδ (by linarith only [hd]) hk hA] with N hclose hw₁
  obtain ⟨he,hw⟩ := hw₁
  intro L J R T E Q d D₀ H H₀ C v p z c k i m₀ hct hk' hH₀ hcap hl o h g hp hz ho hi hw₀ hm hH hD hshell
  have w := hw L hl
  have hs : 1/Real.sqrt L ≤ β/1024 := w.small.trans (by linarith only [q.beta])
  filter_upwards [hclose w o h g hp hz ho hi hw₀ hm hH hD hshell]
    with r hfin hr a U Z S e hnear F h₁ hpr
  have hv := h.table_valid g hp hz hs hi ho hr
  have hy : -N/100 ≤ -β*L := by linarith only [e.stop,mul_pos q.beta v.pos]
  obtain ⟨hb,hv'⟩ := w.profile hp hz ho hi hr e.lower e.upper hy e.safe.toInside hv hpr
    hct hk' hH₀ h₁ he hD
  exact hfin hr e hnear hb (hv'.trans hcap)

#print axioms orbit_terminal_profile
end Gauge
end Critical.Shield.Method.Vary
