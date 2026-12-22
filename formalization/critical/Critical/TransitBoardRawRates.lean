import Critical.TransitBoardRawTrial
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardRawRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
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

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} (d : Board s (-A,x,0) N θ M)

open Room LinearFlow
open Tangent.Match

open Cubic.Feed (endPrice traceBudget)


open FreeSum

def RawTrialAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R θ M S A : ℝ) : Prop :=
  ∀ {σ r v u₀ : ℝ} {s : Gauge W φ m B A}
    {b : ℝ → State} {L : Coordinates.Kinetic},
    TrialSite s b r v A σ J R 1 u₀ L →
    ∀ (d : Board s (-A,b r,0) A θ M) (p : FlatBoard d.room.self_of_nhds θ S),
      d.good = d.room.self_of_nhds.safe (level s A θ (Tangent.Radii.count A A θ)) →
      p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)) →
      d.FilteredAtEnd → p.MeasuredEnd →
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) (b r).2.1
        (arcDirection b r v (σ • L))
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i X ≤ A^(1/50:ℝ)*σ) ∧
      |d.physicalReadings.m 0 X| ≤ 8*σ

theorem RawTrialAt.apply {S : ℝ} (ht : RawTrialAt W φ m B J R θ M S A)
    {s : Gauge W φ m B A} {e : State} {σ u₀ : ℝ}
    (hi : MeanPath.Interior (s.sample x) P R u₀) (hx : Trajectory.Body.Safe β J A x)
    (hf : s.FreeLevel x) (hσ : 0 < σ)
    (hk : ‖kinetic x‖ ≤ Tangent.Origin.root A/A)
    (hp : s.TerminalControl x e σ)
    (arc : ∃ (p : ℝ → State) (l : ℝ) (Z : Coordinates.Kinetic),
      p 0 = x ∧ ‖Z‖ ≤ 1 ∧ cellMassSpeed A A J σ p 0 ∧
      |σ⁻¹*l| ≤ 800/Real.sqrt A ∧ arcDirection p 0 l (σ • Z) = e)
    (d : Board s (-A,x,0) A θ M) (p : FlatBoard d.room.self_of_nhds θ S)
    (hd : d.good = d.room.self_of_nhds.safe (level s A θ (Tangent.Radii.count A A θ)))
    (hgood : p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)))
    (he : d.FilteredAtEnd) (hend : p.MeasuredEnd) :
    let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
    (∀ i ≤ p.grid.part.count, p.terminalRows.D i X ≤ A^(1/50:ℝ)*σ) ∧
      |d.physicalReadings.m 0 X| ≤ 8*σ := by
  obtain ⟨b,l,Q,rfl,hQ,hm,hl,rfl⟩ := arc
  have hh : TrialSite s b 0 l A σ J R 1 u₀ Q :=
    ⟨le_rfl,by linarith only [s.pos],hi,hx,hf,hσ,hQ,hm,hl,hk,by rw [one_mul]; exact hp⟩
  exact ht hh d p hd hgood he hend

def RawTrialRates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R : ℝ) : Prop :=
  ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ M in atTop, ∀ᶠ S in atTop, ∀ᶠ A in atTop, RawTrialAt W φ m B J R θ M S A

theorem SensorSetup.raw_trial_rates {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hwidth : frozenWidth W φ m B zero_lt_one K ≤ m.C)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hv : ∀ᶠ N in atTop, RareVolume N) :
    ∀ᶠ R in atTop, TrialTests W φ m B R hβ → RawTrialRates W φ m B R := by
  obtain ⟨c,hc,hc',hf⟩ := h.raw_trial_path hcover hwidth hsc hB family hnorm hT hh hδ hβ hg
  have ht := h.trial_ceiling hcover hsc hB family hnorm hT hh hδ hβ hg
  filter_upwards [ht,hf] with R ht hf
  unfold TrialTests RawTrialRates
  intro htest
  filter_upwards [ht,hf,htest] with J ht hf htest
  intro θ hθ hu
  obtain ⟨U,hU,hf⟩ := hf
  filter_upwards [ht θ hθ hu,hf θ hθ hu,htest θ hθ hu] with M ht hf htest
  filter_upwards [ht,htest,eventually_gt_atTop (0:ℝ)] with S ht htest hS
  obtain ⟨F,hF,hf⟩ := hf S hS
  obtain ⟨H,hf⟩ := (hf 1 zero_le_one).exists
  filter_upwards [ht,htest,hf c F hc le_rfl le_rfl,hv] with A ht htest hf hv
  intro σ r v u₀ s b L site d p hd hp he hend
  have hz := hf site (ht hv site (htest site)) d p hd hp he hend
  norm_num only at hz
  exact hz

end Board
end Gauge
end Critical.Shield.Method.Vary
