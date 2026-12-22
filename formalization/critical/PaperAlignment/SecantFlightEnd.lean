import PaperAlignment.SecantFlightGrid
import PaperAlignment.SecantFlightRate
import PaperAlignment.CommonSegmentReads
import PaperAlignment.CommonSegmentRates

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFlightEndFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem flight_terminal (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hε : 2*ξ+δ ≤ ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {L J R T A K E Q C D₀ K₀ : ℝ} {v : Gauge W φ m B L}
      {p z b : State} {c : ℝ → ℝ} {k i : ℕ},
    SecantRates β B L N δ A K₀ →
    ∀ o : SafeOrbitRange v (-N/100) N J R δ ξ Q,
    v.ZeroMassTrack J R T p z c → v.ChordStrip J R E T →
    p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    v.Observation (-N/100) → i < k → 0 < arcSize N p z k →
    ‖kinetic b‖ ≤ β/1024 →
    Meter.SegmentFlightMargin β D₀ o.H N δ ξ ε → Meter.Control D₀ C →
    Meter.capacity o.H ≤ K/2 → C*(1+Meter.capacity o.H) ≤ K/2 → 0 < K →
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
    let a := chordAnchor p z k i
    let U := secantDirection N p z k
    let Z := arcSize N p z k
    let S := v.stripTable (-N/100) p z c k i r
    v.SafeOrbitSite (secantPath p z c k i) r (secantSlope p z k i r) (-N/100) N (Z/N) J R Q U →
    ‖S.response μ₀ N a (kinetic b) - secantMove N p z k‖ ≤ lineCost C D₀ (K/2)*N^(-δ)*Z := by
  filter_upwards [flight_closing (ε:=ε) W φ m B hξ hδ.le] with N hclose
  intro L J R T A K E Q C D₀ K₀ v p z b c k i w o h g hp₀ hz₀ ho hi hw hm hmar hct hK hK' hk
  have hp := hp₀.1
  have hz := hz₀.1
  let y := -N/100
  let j := v.grid.firstFace y
  let f := secantPath p z c k i
  have hn := w.mesh.fine.positive
  have he := Chord.safe_ends hp hz v.pos
  have hs : 1/Real.sqrt L ≤ β/1024 := w.small.trans (by linarith only [q.beta])
  have ha₀ := (chord_node he hi).trans g.region.range.small
  have ha := ha₀.trans w.small
  have hkin : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (f t)‖ ≤ β/1024 :=
    fun t ht => (he.matrix_close (segment_mem hi ht)).trans (g.region.range.small.trans hs)
  have hinside : ∀ t ∈ Icc (0:ℝ) 1, Inside L (f t) :=
    fun t ht => (h.2 _ (segment_mem hi ht)).2.1.toInside
  obtain ⟨hl,ht,h₁⟩ := ho.range (v.grid.firstFace (-N/100)+1)
  simp only [stopIndex,min_eq_right (Nat.le_succ _),stopTime,if_neg (Nat.not_succ_le_self _)] at hl ht h₁
  obtain ⟨M,I,C₀,hreg,hgrid⟩ := h.secant_regular g hp hz hs hi hl ht h₁
    (ha₀.trans hs)
  filter_upwards [terminal_reader hgrid ho hinside hkin] with r hread hr a U Z S e
  obtain ⟨hder,⟨hq⟩,hmark⟩ := hread hr
  have hs' := h.terminal_grid g hp hz hs hi ho hm hr
  obtain ⟨h₁,h₂⟩ := secant_move hn hw
  have hb : β ≤ 1 := by linarith only [q.short]
  have hband := (first_range hn e.lower e.upper (e.regular.domain _ (Ioo_subset_Icc_self hr))).2
  have hclock := exact_secant_clock (c:=c) he g.region.range hb hi hr hn hw e.regular.smooth
    hband e.small
  have hc : N*(Z/N) = Z := mul_div_cancel₀ Z hn.ne'
  have hclock' := congrArg (fun x : ℝ => Meter.scalarClock N (kinetic (f r)) U ((f r).2.1^2)
    (2*(f r).2.1*secantSlope p z k i r/(Z/N)) * x) hc
  have hwclock := hclock'.trans hclock
  have hderiv : HasDerivAt (fun t => kinetic (f t)) ((Z/N) • U) r :=
    arcMatrix_derivative hn hw i r
  have hshot : v.Shot (-N/100) := v.strip_shot (by linarith only [e.start,v.pos])
    (by linarith only [e.stop,mul_pos q.beta v.pos])
  have hseg := shot_safe_segment hshot e.safe.toInside (hkin r (Ioo_subset_Icc_self hr)) hm
  have hnear : ‖kinetic (f r)-kinetic b‖ ≤ 2*N^(-ε) := by
    rw [norm_sub_rev]
    exact ((h.into hp₀.2.2 hz₀.2.2 (segment_mem hi (Ioo_subset_Icc_self hr))).2.2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc₀ := hclose (C₂:=C) (D₀:=D₀) (K:=K) (m₀:=kinetic b) (u₀:=secantMove N p z k)
    (Q:=Meter.pulse (v.gridPhase j ∘ f) (radiusTime y) a r)
    e o hshot hr h₁ h₂ hwclock hkin ha hm hderiv
  have ht : RealAxis.HeatSymbol.time (-(-N/100)) = radiusTime (-N/100) := by
    rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  rw [ht] at hc₀
  obtain ⟨hcu,hat⟩ := hc₀ hder hq hmark w.lower w.phase hnear hmar hct hK hK' hseg
  have hrate := hcu.flight_rate hat hseg hs'.2.2.origin hmark hct o.rotation.large
    (mul_nonneg hn.le e.positive.le) hε hnear hk hδ
  rw [flight_response N hreg hr hs'.2.1,hc] at hrate
  exact hrate

end Gauge
end Critical.Shield.Method.Vary
