import Critical.TangentThermalReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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
variable {g H : ℝ}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "Z" => ℕ → Ω

open Tangent.Even

open Shot.Thermal
local notation "H₀" => UnitTorusL2

/-- A deterministic preimage condition applies pathwise. No independence
between the tested inputs and the early random field is needed. -/
def LocalLeg {t : ℝ} (ht : 0 < t) (u : H₀) (x : UnitTorus) (r κ D : ℝ) :=
  ∃ f : H₀, ‖Decay.weight (screeningDistanceWeight x r κ) f‖ ≤ D ∧
    u = torusFourierHeat t ht.le f

theorem charged_pair (hj : j ≤ endIndex) (X : TangentV) {κ r D E : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
    (hμ : μ ≤ ((ν₀).restrict ((h₀).safe (level s N θ j)))) (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    {F G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (d.site hj).positive) (F z) x r κ D)
    (hG : ∀ᵐ z ∂μ, LocalLeg (Shot.warm_pos (d.site hj).positive) (G z) y r κ E) :
    Capped μ 128 (fun z => (((d.site hj).S^3:ℝ):ℂ)*⟪F z,d.current hj hj X z (G z)⟫_ℂ)
      ((D*E)*(radialCost hκ * r^4*d.charge hj X)) := by
  obtain ⟨V,hV,hv,hb⟩ := d.charged_version hj X
  refine random_pair (Shot.warm_pos (d.site hj).positive) (by decide : (64:ℕ) ≠ 0) hV (pow_nonneg (d.site hj).positive.le 3)
    (d.charge_nn hj X) (fun u => (hb u).mono_measure hμ) hκ hr hu x y hD hE ?_
  filter_upwards [hF,hG,ae_mono hμ hv] with z hf hg he
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨f,g,hf,hg,?_⟩
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (d.site hj).positive.le _),
    he,hf',hg']

end Board
end Gauge
end Critical.Shield.Method.Vary
