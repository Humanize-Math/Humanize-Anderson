import Critical.SpatialRestartEntry
import Critical.AnnulusPointPair
import Critical.TransitArcGreenLoose
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance arcGreenSourceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenSourceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4


def greenProbe (a : Contact (ℕ → Ω) β) (p : PT) : Op →L[ℝ] ℂ :=
  (((a.S^3:ℝ):ℂ) • ((innerSL ℂ (Reading.pulse a p.1)).comp
     (ContinuousLinearMap.apply ℂ UnitTorusL2 (Reading.pulse a p.2)))).restrictScalars ℝ

def pointLine (hj : j ≤ endIndex) (p : PT) (z : ℕ → Ω) : D₀ →L[ℝ] ℂ :=
  let v := s.scheduled d.fit d.small hj
  ((greenProbe (d.site hj) p).comp (v.rowEffect (h₀) z)).comp
    ((h₀).jointRate (π₀) (level s N θ j) z)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pointLine_apply (hj : j ≤ endIndex) (p : PT) (z : ℕ → Ω) (U : D₀) :
    d.pointLine hj p z U = d.cellSource hj z U p := by
  let a := d.site hj
  let Q := (h₀).jointRate (π₀) (level s N θ j) z U
  change Reading.report a.positive
    ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (Q * a.G z))) p = Reading.jump a z Q p
  rw [Reading.report_pulse,Reading.jump,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_smul_right,← Shot.green_symm,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem split_point (Q : Op →L[ℝ] ℂ) (R : Op →L[ℝ] Op)
    (U : D₀ →L[ℝ] Op) (T : Op) (x y : D₀) (σ : ℝ) :
    Q (T + R (σ • U x)) =
      Q (T + R (σ • U y)) + σ • ((Q.comp R).comp U) (x-y) := by
  simp only [map_sub,map_add,map_smul,ContinuousLinearMap.comp_apply,smul_sub]
  abel

theorem point_difference (hj : j ≤ endIndex) (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (p : PT) (z : ℕ → Ω) :
    Reading.report (d.site hj).positive (d.current hj hk X z) p =
      Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p +
        (scaling w A (r₀) X) • d.pointLine hj p z
          ((d.motion hk X).perturb.average volume z -
            (d.motion (hi.trans hk) X).perturb.average volume z) := by
  let a := s.scheduled d.fit d.small hj
  exact split_point (greenProbe (d.site hj) p) (a.rowEffect (h₀) z)
    ((h₀).jointRate (π₀) (level s N θ j) z) (a.forwardMap (h₀) (r₀) z X)
    ((d.motion hk X).perturb.average volume z)
    ((d.motion (hi.trans hk) X).perturb.average volume z) (scaling w A (r₀) X)

theorem point_split (hj : j ≤ endIndex) (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ p : PT,
    Reading.report (d.site hj).positive (d.current hj hk X z) p =
      Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p +
        (scaling w A (r₀) X) • ∫ t, ∑ e ∈ d.batch hk i,
          d.pointLine hj p z ((d.motion hk X).perturb.term t e z) := by
  filter_upwards [d.prefix_average hi hk X,d.term_integrable hk X] with z hz ht
  intro p
  let T := d.pointLine hj p z
  let F := (d.motion hk X).perturb
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e h => ht e (Finset.mem_filter.mp h).1)
  rw [d.point_difference hj hk hi X p z,hz,← T.integral_comp_comm hu]
  simp only [map_sum,T,F]

end Board
end Gauge
end Critical.Shield.Method.Vary
