import Critical.TransitFlatBlock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatResumeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData

def FlatSurvey (h : s.Room w) (C U : ℝ) (e : State) : Prop :=
  ∃ (Γ I : Type) (_ : MeasurableSpace Γ) (d : FlatTape h Γ I) (b : Bounds),
    d.Estimates b C U e ∧
    ∀ Y : ℝ, (Y = -Critical.Budget.a * Seed.View.midway β A ∨ Y = -β*(2*A)) →
      ∃ i ≤ d.plan.J, d.atTime i = Y

theorem FlatSurvey.natural (v : FlatSurvey h C U e) (hu : 0 ≤ U)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U)
    (hy : Y = -Critical.Budget.a * Seed.View.midway β A ∨ Y = -β*(2*A) ∨ Y = -β*A)
    (p : s.Shot Y) :
    p.NaturalBlock h C U e := by
  obtain ⟨Γ,I,mi,d,b,hd,hs⟩ := v
  have hh : ∃ i ≤ d.plan.J, d.atTime i = Y := by
    rcases hy with he|he|he
    · exact hs Y (.inl he)
    · exact hs Y (.inr he)
    exact ⟨_,le_rfl,d.last.trans he.symm⟩
  obtain ⟨i,hi,he⟩ := hh
  subst Y
  let x := fixedColumn d.start w.2.1.2.1 e
  exact ⟨d.start,_,Γ,I,mi,d.motion i x,hd.cost hu hv,d.measured b x i hi⟩

end Gauge
end Critical.Shield.Method.Vary
