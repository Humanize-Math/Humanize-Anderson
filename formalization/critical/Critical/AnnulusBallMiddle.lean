import Critical.AnnulusBallPlan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallMiddleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

open Alarm.OffBall

theorem middle_sensor (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (h₁ : Clipping W φ (256*(c+11)+10) B) (h₂ : Clipping W φ (256*((u+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hw : PreparedAt W φ m B (c+26)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ (a f : ℕ), 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ) {X : TangentV} {H : ℝ},
      l ∈ between s N θ j → A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) →
      d.Higher X 256 H c →
      d.Tickets hj X l f n a u H (d.room.self_of_nhds.cloud (level s N θ (j+1)) n (f+2+2*(4*n))) →
      d.SensorPrice X (j+1) l (H + driftSource A (1/50) X) c := by
  obtain ⟨b,K,C,hb,hp⟩ := hw
  filter_upwards [step_statistics W φ m hB family hc hu h₁ h₂ hT hh hδ hβ hg] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨n,hn,χ,hχ,he⟩ := hJ
  refine ⟨n,hn,?_⟩
  intro a f hf
  let r := f+2+2*(4*n)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((he r).and (hp r n))
  filter_upwards [price_eventually (n:=n) W φ m B hχ (by norm_num : (0:ℝ) < 1/50) a hf,
    eventually_ge_atTop T] with N h₃ h₄
  intro A θ M s w d hP hS j l hj X H hl ht h₅ h₆
  obtain ⟨hu₀,he₀⟩ := hT A (h₄.trans d.fit.low)
  obtain ⟨ε,D,κ,o,hε,hp'⟩ := he₀ s
  obtain ⟨h₇,h₈,h₉⟩ := hu₀ d hP hS hj
  let E := d.room.self_of_nhds.cloud (level s N θ (j+1)) n r
  let E' := toMeasurable (ν₀) E
  have he' : E ⊆ E' := subset_toMeasurable _ _
  have hx : (ν₀).real E' ≤ Real.exp (-256*((c+11)*A)) := by
    unfold E'
    rw [measureReal_def,measure_toMeasurable]
    exact h₇
  have hA := s.pos
  exact h₃ d hj hl ((show A/2 ≤ A by linarith only [hA]).trans hP.1) ht hε hb le_rfl hp'
    h₅ (measurableSet_toMeasurable _ _) he' hx h₈ (d.board_activation hj h₉)
    (d.tickets_extend hj h₆ he')

end Board
end Gauge
end Critical.Shield.Method.Vary

