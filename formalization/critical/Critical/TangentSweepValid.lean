import Critical.TangentSweepHandoff
import Critical.TangentSweepTrials

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepValidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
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
open Tangent.Match
open Alarm.Selection

open TwoLoop.Return.Difference


open Alarm.OffBall Room Slice

theorem SensorSetup.sweep_valid {u : ℝ} (hset : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m) (hnorm : Collar.normalized m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β/2)
    (hβ : β ≤ 1/100000000) (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hhalf : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half B M))
    (hquarter : ∀ᶠ M in atTop, Nonempty (Gauge W φ m.half.half B M))
    (hscreen : Screens W φ m 2 B (crudePrice m+13))
    {c H : ℝ} (hc : 0 ≤ c) (hclip : Clipping W φ (256*(c+100)+10) B)
    (h₁ : HeatSource W φ m B H) (h₂ : HeatSource W φ m.half B H)
    (h₃ : HeatSource W φ m.half.half B H)
    (hc₁ : Clipping W φ (64*(sweepDepth m).val) B)
    (hc₂ : Clipping W φ (64*(sweepDepth m.half).val) B)
    (hc₃ : Clipping W φ (64*(sweepDepth m.half.half).val) B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n n₀ : ℕ, 0 < n ∧ 0 < n₀ ∧
    ∀ᶠ C in atTop, ∀ θ M c₀ F : ℝ, θ ≤ 1/5000000000 → 0 < c₀ → 0 ≤ F →
    ∀ r r₀ : ℕ, 2 ≤ θ*r → 2 ≤ θ*r₀ → ∀ᶠ N in atTop,
    ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SafeCost → d.Certified → d.Pulses → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {a b : ℝ}, let g := w.2.1.2.1
      Matched (d.physicalReadings.m 0) (d.physicalReadings.b 0) C
        (leading w.2.1) N g a b →
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 →
      d.SlotTrials n₀ r₀ h hg hq a b c₀ F →
      ∀ ρ : State, let X := Tangent.Match.trial a b g (1,ρ)
      let P := s.scheduled d.fit d.small (le_refl (Tangent.Radii.count N A θ))
      let F := P.spectrum d.room.self_of_nhds d.room (Tangent.Radii.radius N A θ 0) X
      let e := h.geometry d.fit hg hq
      let p := e.budget h.ready
      F 0 = 0 →
      P.varianceRow d.room.self_of_nhds d.room (Tangent.Radii.radius N A θ 0) X = 0 →
      Tangent.Match.project F = 0 →
      d.ActiveViews p e.size (1,ρ) X (2*(n+1)*r+1) →
      (∀ k ≤ Tangent.Radii.count N A θ, d.Scalable X (d.request p e.size (1,ρ) X k) c) →
      d.PulsePrices (frozenExponent q m.H K) (Tangent.Even.offsetGain 1/8) →
      ∀ {i : ℕ}, ⌊A⌋₊ = i → ∀ {K₀ K₁ K₂ : ℝ}, d.SweepHandoff i J R C X K₀ K₁ K₂ := by
  have hδ₁ : q.δ ≤ β := by linarith only [hδ,q.beta]
  have hδ₂ : q.half.δ ≤ 2*(β/2) := by change q.δ ≤ _; linarith only [hδ₁]
  have hδ₃ : q.half.half.δ ≤ 2*(β/2/2) := by change q.δ ≤ _; linarith only [hδ]
  have ha := sweep_ready W φ m hB family h₁ hc₁ hT hh (by linarith only [hδ₁,q.beta]) hβ hgauge
  have hb := sweep_ready W φ m.half hB family.half h₂ hc₂ hT hh hδ₂
    (by linarith only [hβ]) hhalf
  have hd := sweep_ready W φ m.half.half hB family.half.half h₃ hc₃ hT hh hδ₃
    (by linarith only [hβ]) hquarter
  have he := hset.sweep_trials hB family hnorm hT hh hδ₁ hβ hgauge hscreen
  have hf := sweep_handoff W φ m hB family hc hclip hT hh hδ₁ hβ hgauge hset.localized
  filter_upwards [ha,hb,hd,he,hf] with R ha hb hd he hf
  filter_upwards [ha,hb,hd,he,hf] with J ha hb hd he hf
  obtain ⟨n,hn,h₁'⟩ := hf
  obtain ⟨n₀,hn₀,h₂'⟩ := he
  obtain ⟨A₀,hA⟩ := eventually_atTop.mp (hhalf.and (ha.and (hb.and hd)))
  refine ⟨n,n₀,hn,hn₀,?_⟩
  filter_upwards [h₂'] with C hC
  intro θ M c₀ F ht hc₀ hF r r₀ hr hr₀
  filter_upwards [h₁' r C θ M hr,hC θ M c₀ F ht hc₀ hF r₀ hr₀,eventually_ge_atTop A₀]
    with N h₁' h₂' hN
  intro A w s d hs hsafe hcert hp hw hy h hg hq a b g hmatch ham hslots ρ X p₀ F₀ e p
    hmean hvar hproj hv hscale hprices i hfloor K₀ K₁ K₂
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hA A (hN.trans d.fit.low)
  obtain ⟨hlead,hinit,hiter,hend⟩ := h₂' d hsafe hcert hp hw hy h hg hq hmatch ham hslots
  exact h₁' d hs hsafe hcert hw hy h₀ h₁ h₂ h₃ h hg hq ρ hmatch.small hmatch.slope hlead
    hmatch hinit hiter (hend ρ hmean hvar hproj) hv hscale hprices hfloor

end Board
end Gauge
end Critical.Shield.Method.Vary
