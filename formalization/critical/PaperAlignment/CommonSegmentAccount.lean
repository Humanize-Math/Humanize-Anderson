import PaperAlignment.CommonSegmentArc
import PaperAlignment.CommonSegmentStripLaw
import PaperAlignment.SecantGeometry

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentAccountFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))


structure SecantRates (β B L N δ A K : ℝ) : Prop where
  positive : 0 < B
  mesh : ReadyMesh (1/100) (Real.sqrt N) K A N δ
  ample : Ample K
  near : Meter.Trace.Near A
  rate : 0 ≤ δ
  wire : Meter.Trace.wireCost none*(net (1/100) (Real.sqrt N)/N) ≤ (β/8)/(2*Real.pi^2)
  fee : K*N^(-δ) ≤ β/1000
  start : 1+Real.log (8*(2+1+B+1))/2 ≤ β*L/4
  upper : RootWindow β (Chord.allowance L) L
  small : 1/Real.sqrt L ≤ β/2048
  lower : -L+Real.log 32/2 ≤ -N/100
  phase : 2*Real.pi*Real.sqrt (radiusTime (-N/100)) ≤ 1
  width : 1/Real.sqrt L + N^(-(2*δ)) ≤ Meter.radius

local notation "a₁" => chordAnchor p z k i
local notation "U₁₁" => secantDirection N p z k
local notation "Z₁" => arcSize N p z k
local notation "F₁" => Meter.chordBare N p z k i
local notation "S₁" => v.stripTable (-N/100) p z c k i r

theorem SecantRates.profile {H₀ : ℝ}
    (h : SecantRates β B L N δ A K)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (ho : v.Observation (-N/100)) (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hy : -N/100 ≤ -β*L)
    (hreg : Inside L (secantPath p z c k i r))
    (hv : (S₁).Valid (a₁))
    (hpr : StripProfiles μ₀ (S₁) (a₁) (U₁₁) (Z₁) K N δ)
    (hc : Meter.Control d C) (hK : d ≤ K/4) (hH : H₀ ≤ K)
    (h₁ : Meter.Close ((F₁) r) (deriv (F₁) r) (a₁) (U₁₁) (((S₁).data μ₀ (a₁) (U₁₁) (Z₁) N).b 0)
      (((S₁).data μ₀ (a₁) (U₁₁) (Z₁) N).v 0) (Z₁) N d (N^(-(2*δ))) H₀)
    (hε : N^(-(2*δ)) ≤ β/1000) (hd : 256/β ≤ d) :
    let S := (S₁)
    N*Meter.primary μ₀ (S.d S.n) (S.t S.n) (a₁) ∈ Icc (1:ℝ) (256/β) ∧
    |N*Meter.velocity μ₀ (S.d S.n) (S.t S.n) (a₁) (U₁₁) (S.P S.n) ((Z₁)/N)| ≤ cap A K := by
  intro S
  have hn := h.mesh.fine.positive
  have hg := ho.geometry h.mesh.fine hx hz hi hl c r
  have ht := strip_clock_duration (v:=v) h.positive hy h.start p z c k i r
  have ha : ‖(a₁)‖ ≤ Meter.radius := by
    have hh := Metric.mem_closedBall.mp h₁.model.2
    rwa [dist_zero_right] at hh
  have hb : β ≤ 1 := by linarith only [q.short]
  have hlow : 2 ≤ N*(Chord.couplingAt p z (segmentAt k i r))^2 :=
    (first_range hn hl hu hreg).2.1
  have hhigh := h.upper.upper_chord q.beta hb (Chord.safe_ends hx hz v.pos)
    (segment_mem hi (Ioo_subset_Icc_self hr))
  have hs := hpr.scalar_terminal hv hg h.mesh h.near ha h.wire h.fee ht q.beta hb hl hu
    hlow hhigh (h₁.mass.trans hε)
  have ht' : S.time S.n - S.time 0 ≤ 6*N :=
    ht.trans (by linarith only [hu,hn,mul_pos q.beta v.pos])
  exact ⟨hs,(hpr.terminal_bounds hv hg ht' h.mesh h.ample h.near h.rate hc hK hH h₁
    (hs.2.trans (hd.trans hK))).2⟩

#print axioms SecantRates.profile
end Gauge
end Critical.Shield.Method.Vary
