import Critical.MeterSensorCalm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorOuterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

/- The ordinary column is supplied by the frequency-adapted restart. -/
open TwoLoop.Return.Difference

def SensorTrials (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j, ∀ _hj : j < p.J, let H := d.request p z.size x X j
      d.CheckedArcs X j p.g H

def SensorLedger (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R K₀ K₁ K₂ : ℝ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      d.SensorTrials h hg hq a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled d.fit d.small (le_refl (endIndex))
        let F := P.spectrum (h₀) d.room (r₀) x
        F 0 = 0 →
        P.varianceRow (h₀) d.room (r₀) x = 0 →
        Tangent.Match.project F = 0 → d.SweepHandoff n J R C x K₀ K₁ K₂

end Board
end Gauge

open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

def OuterSensorTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ) (hu : β ≤ 1/100000000)
    (K₀ K₁ K₂ : ℝ) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E), Gauge.Board.Permitted m A P E ∧
          ∀ hr : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
            Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N M),
          (Gauge.Board.create p hu hw hr he).SensorLedger h hg hq n J R K₀ K₁ K₂

theorem OuterSensorTests.slot
    {c F K₀ K₁ K₂ : ℝ} {q₀ q₁ : ℕ} {hu : β ≤ 1/100000000}
    (h : OuterSensorTests W φ m B J R N C θ M hu K₀ K₁ K₂)
    (hquiet : Gauge.Board.QuietOffer W φ m B J R N θ M c F)
    (ht : Gauge.Board.Offers W φ m B J R N θ M q₀ q₁)
    {n r : ℕ} (ht' : Gauge.Board.Offers W φ m B J R N θ M n r)
    (h8 : Gauge.Board.EighthPrices W φ m B J C N θ M n r)
    (hraw : Gauge.Board.TrialSize W φ m B N) (hpair : Gauge.Board.InnerPrices W φ m B N)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/5000000000) (hθr : 2 ≤ θ*r)
    (hsec : 0 < c) (hsec' : c*(163850*Gauge.Board.focusRatio m) ≤ 1/3200)
    (hf : 0 ≤ F) (hnear : Gauge.Board.nearThreshold m φ M ≤ F)
    (hgood : ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Gauge.Board s w N θ M) {u : ℕ},
      ActiveCenter W φ m B J R N u w → ⌊A⌋₊ = u → A = max N (u:ℝ) →
      w ∈ Gauge.Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 → d.SafeCost ∧ d.Certified ∧ d.Pulses ∧ d.Sound n r ∧
        d.ArcPrices (2*Gauge.historyExponent m+60)) :
    OuterSlotTests W φ m B J R N C θ M hu q₀ q₁ c F K₀ K₁ K₂ := by
  intro n hn w hw hc A he s hl hp h₁ h₂ h₃ hy g p hg hq
  obtain ⟨E,hm,hfilter,H⟩ := h n hn w hw hc A he s hl hp h₁ h₂ h₃ hy g p hg hq
  refine ⟨E,hm,?_⟩
  intro hr
  let d := Gauge.Board.create p hu h₃ hr hm
  have hfiltered : d.FilteredAtEnd := ⟨E, Gauge.Board.create_good_of_monotone p hu h₃ hr hm
    (fun i hi => d.level_le le_rfl hi g),hfilter⟩
  intro a b hM hA hz h₄
  obtain ⟨h₅,h₆⟩ := H hr a b hM hA hz h₄
  obtain ⟨hs,hcert,hpulses,hsound,hprices⟩ := hgood d hc hl he hp hy hq
  obtain ⟨F₀,hsize⟩ := hraw d hs hp g hg hq hM.small hM.slope
  have hold := ht' d hc hl he hp hy hfiltered g hg hq hM.small hM.slope (c:=0) (F:=F₀)
    (fun x j hj => ⟨hsize x hj,h₅ x j hj⟩)
  refine ⟨ht d hc hl he hp hy hfiltered g hg hq hM.small hM.slope ?_,h₆⟩
  intro x X j hj H
  have hi := hquiet d hp hy hs hcert g hg hq hM.small hM.slope x hj
  refine ⟨hpair d d.sensor_signals hs hp hθ g hg hq hM.small hM.slope x hj c F hnear ?_,h₅ x j hj⟩
  exact h8 d hθ' hcert hs hprices hθr hsound hpulses hp g hg hq hM.small hA hM.slope
    x hj 0 F₀ (hold x j hj).1 c F _ hsec hsec' hf hi

end Critical.Shield.Method.Vary
