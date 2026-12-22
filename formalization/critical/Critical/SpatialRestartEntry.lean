import Critical.SpatialRestartRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartEntrySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartEntryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4

/-- Linear response of a single heat entry. -/
def cellSource (hk : k ≤ endIndex) (z : ℕ → Ω) (U : D₀) (t : PT) :=
  Reading.jump (d.site hk) z ((h₀).jointRate (π₀) (level s N θ k) z U) t

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem line_integral (hk : k ≤ endIndex) (z : ℕ → Ω) (U : D₀) (x : UnitTorus) :
    d.shortLine hk x z U = (rad k ^ 8)⁻¹ *
      ∫ t in Shot.cube (rad k) (ℓ₀) x, (d.cellSource hk z U t).re := by
  let a := d.site hk
  let Q := (h₀).jointRate (π₀) (level s N θ k) z U
  have he (t : PT) : Reading.report a.positive
      ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (Q * a.G z))) t = d.cellSource hk z U t := by
    change Reading.report _ _ t = Reading.jump a z Q t
    rw [Reading.report_pulse,Reading.jump,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      inner_smul_right,← Shot.green_symm,div_eq_mul_inv,Complex.ofReal_mul,mul_assoc]
  exact congrArg (fun F : (PT) → ℂ => (rad k ^ 8)⁻¹ *
    ∫ t in Shot.cube (rad k) (ℓ₀) x, (F t).re) (funext he)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem entry_price (hk : k ≤ endIndex) (z : ℕ → Ω) (U : D₀) (x : UnitTorus)
    {Y : ℝ} (hy : 0 ≤ Y) (hp : ∀ t ∈ Shot.cube (rad k) (ℓ₀) x,
      ‖d.cellSource hk z U t‖ ≤ Y) :
    ‖d.shortLine hk x z U‖ ≤ (T₀) * Y := by
  have hr := d.fit.pos hk
  rw [d.line_integral,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (rad k ^ 8)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const
      (C:=Y) (measure_lt_top _ _) ?_).trans (mul_le_mul_of_nonneg_left
        (Shot.cube_volume hr (ℓ₀) x) hy)) (by positivity)).trans_eq ?_
  · intro t h
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hp t h)
  field_simp
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
