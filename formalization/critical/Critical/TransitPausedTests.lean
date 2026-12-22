import Critical.TangentSlotPaused
import Critical.TangentSlotWidth
import Critical.AnnulusConstantSmall
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPausedTestsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/- Only the change of the marked potential is tested beyond the oldest vacant level. -/
open TwoLoop.Return.Difference

def PausedLedger (d₀ q₀ f₀ n₀ : ℕ) (χ K : ℝ) (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (n : ℕ) (J R c F₀ K₀ K₁ K₂ : ℝ) : Prop :=
    let g := w.2.1.2.1
    let T := d.physicalReadings
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    ∀ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum d.fit d.small d.room (1,a,b,0) 0 = 0 →
      |(r₀)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      d.PausedTrials d₀ q₀ f₀ n₀ χ K h hg hq a b c F₀ ∧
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

def OuterPausedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ) (hu : β ≤ 1/100000000)
    (d₀ q₀ f₀ n₀ : ℕ) (χ K : ℝ) (c F K₀ K₁ K₂ : ℝ) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E),
          ∀ hr : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
            Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N M),
          (Gauge.Board.create p hu hw hr he).PausedLedger d₀ q₀ f₀ n₀ χ K h hg hq n J R c F K₀ K₁ K₂



open Gauge Gauge.Board

def CommonDecision (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  DecisionJets W φ m B ∧ ∀ {A N θ M : ℝ} {w : Input} {s : Gauge W φ m B A}
    (d : Gauge.Board s w N θ M), d.DecisionSignals

theorem paused_to_slot (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (K : ℝ)
    (hw : Gauge.slotWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K)
    (family : Alarm.Family m) (h₁ : OffBall.Clipping W φ 64 B)
    (h₂ : OffBall.Clipping W φ ((crudePrice m+2)+10) B)
    (h₃ : OffBall.Clipping W φ (crudePrice m+2) (B/2))
    (h₄ : OffBall.Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hnorm : Collar.normalized m) (hd : CommonDecision W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0,
    ∀ (r D f q₀ q₁ : ℕ), 1 ≤ f → ∀ θ M : ℝ,
      f+2+2*(4*n)+3 ≤ D → pdepth θ (f+2+2*(4*n)) ≤ r →
      ∀ᶠ N in atTop, Covered W φ m B J R N → ∀ {C c F K₀ K₁ K₂ : ℝ},
        OuterPausedTests W φ m B J R N C θ M hu r D f n χ K c F K₀ K₁ K₂ →
        OuterSlotTests W φ m B J R N C θ M hu q₀ q₁ c F K₀ K₁ K₂ := by
  filter_upwards [paused_slots W φ q hB m K hw hloc family h₁ h₂ h₃ h₄ hT hh hδ hu hg hnorm hd.1]
    with R hR
  filter_upwards [hR] with J hJ
  obtain ⟨n,hn,χ,hχ,hf⟩ := hJ
  refine ⟨n,hn,χ,hχ,?_⟩
  intro r D f q₀ q₁ hfe θ M hD hr
  filter_upwards [hf r D f q₀ q₁ hfe θ M hD hr,Shot.calibration_safe W φ m J R hu h₃]
    with N hN hcost
  intro hc C c F K₀ K₁ K₂ h l hl w hw' hact A he s hfloor hp hcap hnarrow hroom hy g p hpos hq
  obtain ⟨E,hm,H⟩ := h l hl w hw' hact A he s hfloor hp hcap hnarrow hroom hy g p hpos hq
  refine ⟨E,hm,?_⟩
  intro ht a b hM hA hz h₅
  let d := Gauge.Board.create p hu hroom ht hm
  obtain ⟨h₆,h₇⟩ := H ht a b hM hA hz h₅
  have hs : d.SafeCost := by
    intro k hk
    exact hcost hc hact hfloor he hroom (hp.1.trans hcap)
      (d.radius_upper hk) (s.scheduled d.fit d.small hk) d.room.self_of_nhds
  exact ⟨hN hc d hact hfloor he hp hy (hd.2 d) hs g hpos hq hM.small hM.slope c F h₆,h₇⟩

end Critical.Shield.Method.Vary

