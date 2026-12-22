import Critical.TransitTestedCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitTestedPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

/-- The extra constraint is needed only at large scales, on the same board
as the original terminal equations. -/
def SweepTest (G : Trajectory.DirectionTest)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R C K₀ K₁ K₂ : ℝ) : Prop :=
  ∀ c, ∀ᶠ N in atTop, ∀ {n : ℕ} {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A},
    ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
    w ∈ Gauge.Plate β J A → Gauge.Covered W φ m B J R N →
    0 < w.2.1.2.1 → ‖w.2.1.2.1‖ ≤ 1 → Regime C N θ → θ ≤ 1/100000000 →
    ∀ d : Gauge.Board s w N θ M, d.UnderControl c → Gauge.Board.SweepStages s K₀ K₁ K₂ c →
      d.SweepDirections G n J R C K₀ K₁ K₂

theorem pulse_to_tested {G : Trajectory.DirectionTest} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C : ℝ)
    (hC : 1 ≤ C) (hu : β ≤ 1/100000000) (hJ : 0 < J) (hR : 1 ≤ R)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : MovingProbes m) (hpp : m.Profiles)
    (h₄ : VisiblePulses W φ m B J R)
    (htrip : Gauge.PaddedTriple W φ m B J R)
    {c₀ F₀ : ℝ} (h₁ : 0 < c₀) (h₂ : 0 ≤ F₀) {K₀ K₁ K₂ : ℝ}
    (h₃ : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c)
    (hgauge : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hguard : SweepTest G W φ m B J R C K₀ K₁ K₂) (f : ℕ) (len : ℕ → ℕ) :
    ∀ᶠ N in atTop, ∀ {θ M : ℝ}, θ ≤ 1/100000000 → Reading.charge ≤ C →
      Gauge.Covered W φ m B J R N →
      Gauge.FlightRates W φ m B J R N C → Gauge.SlopeReady W φ m B J R N C hu →
      OuterPulseTests W φ m B J R N C θ M hu c₀ F₀ K₀ K₁ K₂ →
        TestedFlight G W φ m B J R N C θ M hu f len := by
  obtain ⟨c,hc⟩ := Gauge.Board.under_control W φ m B hpp
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    ((Gauge.Board.filtered_ready C c hJ (zero_lt_one.trans_le hR) htrip).and
      ((Gauge.Board.switch_ready W φ m B).and ((h₃ c).and h₄)))
  obtain ⟨A₁,hprep⟩ := eventually_atTop.mp
    (Gauge.pad_scale.and (Gauge.Board.cells_eventually W φ m B C hgauge))
  filter_upwards [eventually_ge_atTop A₁,eventually_ge_atTop (184*(1+C)*64),hguard c,
    eventually_ge_atTop A₀,Gauge.Board.eventually_room,Gauge.Board.late_mixed R,
    Gauge.Shot.calibration_safe W φ m J R hu hclip,hc,Gauge.Board.inRange q B h₁ h₂,
    Gauge.Board.rotates W φ m B hpp,Gauge.Board.pulseRoom W φ m B]
    with N hA₁ hN' hdir hN hroom hcost hs hctrl hx h₅ h₆ θ M hθ hcharge hv hf hslope hb
  intro n hn w hw hc A ha s hl hp h₁ h₂ h₃ hy h p hg hq
  obtain ⟨E,he,hE⟩ := hb n hn w hw hc A ha s hl hp h₁ h₂ h₃ hy h p hg hq
  obtain ⟨ht,hr,hst,hv'⟩ := h₀ A (hN.trans p.low)
  refine ⟨E,he,fun hu' => ?_⟩
  let d := Gauge.Board.create p hu h₃ hu' he
  have hd : d.SafeCost := fun _ hk =>
    hs hv hc hl ha d.room p.high (d.radius_upper hk) (s.scheduled p hu hk) d.room.self_of_nhds
  obtain ⟨hz,hU⟩ := hctrl d hp.1 hg hq
  have hc' := d.pulse_ledger h₅ h₆ (hv' d hp hy) h hg hq hJ hl hd (hr s) hmv hp hy (by linarith only [hθ])
    hcost hroom hcharge hz (ht s) hU (hst s) (hx hθ) (hE hu')
  obtain ⟨hpad,hcell⟩ := hprep A (hA₁.trans p.low)
  obtain ⟨k,hk,hlo,hhi⟩ := hpad h p
  have hh := hdir hc hl ha hp hv hg (by rwa [Real.norm_of_nonneg hg.le]) h hθ d hU (hst s)
  exact d.cell_tested h hg hq hC (hcell s) (Gauge.Board.direct s w f len) hmv
    (by linarith only [hθ]) hcost hk hlo hhi hp hy hf hslope hc' hN' hh (hE hu')

end Critical.Shield.Method.Vary
