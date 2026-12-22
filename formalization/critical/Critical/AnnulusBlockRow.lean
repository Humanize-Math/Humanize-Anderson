import Critical.AnnulusResponseMeas
import Critical.AnnulusResponseCost
import Critical.TransitPointBlock

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBlockRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 290000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ENNReal
open Tangent Tangent.Match
open Trajectory (direction)
open Lifts (MatrixData)
variable {a : ℝ} {X : Tangent.Match.Velocity MatrixData} {U : (ℕ → Ω) → UnitTorusOperator}



open Lens.Annular Tangent.Cylindrical Tangent.Cylindrical.Channel
open scoped ScoreNoise
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {j l : ℕ} {b : Tangent.Motion (ℕ → Ω) Γ I (Directions (j+1))}

theorem blockRow_response (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hl : l ≤ s.grid.k) (e : Offsets W (h.channels j) b ρ A) :
    AEStronglyMeasurable (p.blockRow h a X (h.jointResponse (coord (j+1)) b ρ l)) ν := by
  have hh : AEStronglyMeasurable (p.forwardMap h a · X) ν := by
    have hu := p.blockRow_meas h hw hx (a:=a) (U:=fun _ => 0) aestronglyMeasurable_const
    refine hu.congr (.of_forall fun z => ?_)
    simp only [blockRow,noiseRow,zero_mul,mul_zero,smul_zero,add_zero]
  let c := model (a₀)
  have hg := (inverse_strong c (p.potential_strong h)).aestronglyMeasurable (μ:=ν₀)
  have hm := h.response_compact e hl hg (.of_forall c.compact)
  let c₁ := ((((a₀).base^2)⁻¹ : ℝ):ℂ)
  have hs : AEStronglyMeasurable (fun _ => c₁) ν := aestronglyMeasurable_const
  exact hh.add (hs.smul (hg.mul hm).restrict)

end Gauge.Shot
end Critical.Shield.Method.Vary

