import Critical.TransitPulseTests

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPulseResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

open TwoLoop.Return.Difference

def Pulses (d : Board s w N θ M) : Prop :=
  ∀ {k}, k ≤ Tangent.Radii.count N A θ →
    d.room.self_of_nhds.Activation (Mesh.firstFace (Gauge.grid s)
      (Real.log (Tangent.Radii.radius N A θ k))) (Real.exp (-(1/50)*A))

variable {d} in
theorem PulseTrials.route {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b c F : ℝ} (p : d.PulseTrials h hg hq a b c F)
    (hd : Rotates W φ m B N) (hu' : PulseRoom W φ m B N)
    (hl : A/2 ≤ -w.1) (hp : d.Pulses)
    (hx : InRange q N B θ c F) (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hm : MovingProbes m) (hu : w.2.1.2.1 ≤ 1)
    (hplate : w ∈ Plate β J A) (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hθ : θ ≤ 1/400000)
    (hN : 10*R ≤ Cubic.allowanceScale N ∧ Cubic.LargeScale N ∧ Cubic.Afford N)
    (hroom : PointRoom N) (hcharge : Reading.charge ≤ C) :
    d.MixedPasses h hg hq a b := by
  intro x X i hi H
  have ht := d.trial_rotated hd hu' hl hp h hg hq hx hs hr ha hb hm hu x i hi ((p hs x i hi).1)
  let z := h.geometry d.fit hg hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
  have hl := (ht.localMoments hi hplate hN.1 hy).measured hi hg.le hh hN.2.1 h hθ hm
  obtain ⟨hf',_⟩ := hl.passes hi hg.le hh hN.2.2
  have hm' := hf'.mean hi hm
  exact ⟨ht,(p hs x i hi).2.point h hg hq hh hroom hcharge hm'⟩

theorem pulse_ledger (hd : Rotates W φ m B N) (hw₀ : PulseRoom W φ m B N) (hp : d.Pulses) (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) {n : ℕ} {c : ℝ} (hJ : 0 < J) (hn : ⌊A⌋₊ = n)
    (hs : d.SafeCost) (hr : ReadySwitch s)
    (hmv : MovingProbes m) (hplate : w ∈ Plate β J A)
    (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hθ : θ ≤ 1/400000)
    (hN : 10*R ≤ Cubic.allowanceScale N ∧ Cubic.LargeScale N ∧ Cubic.Afford N)
    (hroom : PointRoom N) (hcharge : Reading.charge ≤ C)
    (hw : w.2.1.2.1 ≤ 1) (hready : FilteredReady s C c J R)
    (hU : d.UnderControl c)
    {c₀ F₀ K₀ K₁ K₂ : ℝ} (hT : SweepStages s K₀ K₁ K₂ c) (hS : InRange q N B θ c₀ F₀)
    (ht : d.PulseLedger h hg hq n J R c₀ F₀ K₀ K₁ K₂) : d.CellLedger h hg hq n J R := by
  intro a b he hc ha₀ h₁
  obtain ⟨hb,hk⟩ := ht a b he hc ha₀ h₁
  have ht' := hb.route hd hw₀ (by linarith only [s.pos,hplate.1]) hp hS hs hr he.small he.slope hmv hw hplate hy hθ hN hroom hcharge
  refine ⟨ht',?_⟩
  intro ρ z P F hF hP hv hv₁ hv₂ hv₃ k hk' h₁ h₂ h₃
  have hh := hk ρ hF hP hv hv₁ hv₂ hv₃ k hk' h₁ h₂ h₃
  obtain ⟨g,f,u⟩ := (hh.filtered h hready.middle hT hplate.1 (by rwa [Real.norm_of_nonneg hg.le]) hU rfl hv₃ h₁ h₂).assign hJ hn hplate hready hU rfl hv₃ h₁ h₂ h₃
  exact ⟨g,f,u⟩

end Board
end Gauge

open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

def VisiblePulses (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) : Prop :=
  ∀ᶠ A in atTop, ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Gauge.Board s w N θ M),
    w ∈ Gauge.Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) → d.Pulses

theorem pulse_to_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R C : ℝ)
    (hu : β ≤ 1/100000000) (hJ : 0 < J) (hR : 1 ≤ R)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : MovingProbes m) (hpp : m.Profiles)
    (h₄ : VisiblePulses W φ m B J R)
    (htrip : Gauge.PaddedTriple W φ m B J R)
    {c₀ F₀ : ℝ} (h₁ : 0 < c₀) (h₂ : 0 ≤ F₀) {K₀ K₁ K₂ : ℝ}
    (h₃ : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c) :
    ∀ᶠ N in atTop, ∀ {θ M : ℝ}, θ ≤ 1/100000000 → Reading.charge ≤ C →
      Gauge.Covered W φ m B J R N →
      OuterPulseTests W φ m B J R N C θ M hu c₀ F₀ K₀ K₁ K₂ →
        OuterCellTests W φ m B J R N C θ M hu := by
  obtain ⟨c,hc⟩ := Gauge.Board.under_control W φ m B hpp
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    ((Gauge.Board.filtered_ready C c hJ (zero_lt_one.trans_le hR) htrip).and
      ((Gauge.Board.switch_ready W φ m B).and ((h₃ c).and h₄)))
  filter_upwards [eventually_ge_atTop A₀,Gauge.Board.eventually_room,Gauge.Board.late_mixed R,
    Gauge.Shot.calibration_safe W φ m J R hu hclip,hc,Gauge.Board.inRange q B h₁ h₂,
    Gauge.Board.rotates W φ m B hpp,Gauge.Board.pulseRoom W φ m B]
    with N hN hroom hcost hs hctrl hx h₅ h₆ θ M hθ hcharge hv hb
  intro n hn w hw hc A ha s hl hp h₁ h₂ h₃ hy h p hg hq
  obtain ⟨E,he,hE⟩ := hb n hn w hw hc A ha s hl hp h₁ h₂ h₃ hy h p hg hq
  obtain ⟨ht,hr,hst,hv'⟩ := h₀ A (hN.trans p.low)
  refine ⟨E,he,fun hu' => ?_⟩
  let d := Gauge.Board.create p hu h₃ hu' he
  have hd : d.SafeCost := fun _ hk =>
    hs hv hc hl ha d.room p.high (d.radius_upper hk) (s.scheduled p hu hk) d.room.self_of_nhds
  obtain ⟨hz,hU⟩ := hctrl d hp.1 hg hq
  exact d.pulse_ledger h₅ h₆ (hv' d hp hy) h hg hq hJ hl hd (hr s) hmv hp hy (by linarith only [hθ])
    hcost hroom hcharge hz (ht s) hU (hst s) (hx hθ) (hE hu')

end Critical.Shield.Method.Vary




