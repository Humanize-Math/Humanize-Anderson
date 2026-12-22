import Critical.SpatialRestartTotal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartCrudeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartCrudeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)


local notation "π₀" => coord (endLevel+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shortLine_norm (hk : k ≤ endIndex) (x : UnitTorus) (z : ℕ → Ω) :
    ‖d.shortLine hk x z‖ ≤ rowCost β M N *
      (Room.motionBudget s * ‖(h₀).combined (π₀) (level s N θ k)‖) := by
  let a := d.site hk
  let p := s.scheduled d.fit d.small hk
  have ha := a.positive
  have hu : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [s.pos]))
  have hβ := a.pos
  have hh := a.base_pos
  have hc := Shot.readingCost_pos (M*Real.log N)
  have he : ‖p.rowEffect (h₀) z‖ ≤ 4/β^2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro T
    change ‖(((a.base^2)⁻¹:ℝ):ℂ) • (a.G z * (T * a.G z))‖ ≤ _
    rw [_root_.norm_smul (((a.base^2)⁻¹:ℝ):ℂ) (a.G z * (T * a.G z)),Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    have hg : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
    have hc' : ‖a.G z‖ ≤ (2*a.base)/β :=
      hg.trans (div_le_div_of_nonneg_right (Reading.base_lower a hu) hβ.le)
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul hc' ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hc' (norm_nonneg T))) (norm_nonneg _)
      (by positivity))) (by positivity)).trans_eq ?_
    field_simp
    ring
  have hr : ‖d.cubeProbe hk x‖ ≤ Shot.readingCost (M*Real.log N)*2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T =>
      (p.cube_cost (h₀) hu (d.fit.pos hk) (M*Real.log N) T x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hu.trans (by norm_num : (1:ℝ) ≤ 2)) hc) (norm_nonneg _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hr he (norm_nonneg _) (by positivity)))
      ((h₀).jointRate_bound (π₀) p.bound z) (norm_nonneg _) (rowCost_nn _ _ _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shortLine_crude (hk : k ≤ endIndex)
    (hu : rowCost β M N ≤ Real.exp (5*A))
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (π₀) l‖ ≤ (β/2)^2 * Shot.speed m A)
    (x : UnitTorus) (z : ℕ → Ω) :
    ‖d.shortLine hk x z‖ ≤ Real.exp ((historyExponent m+21)*A) := by
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hp := (s.scheduled d.fit d.small hk).bound
  have hs : 0 ≤ (Room.motionBudget s:ℝ) * ‖(h₀).combined (π₀) (level s N θ k)‖ :=
    mul_nonneg (by positivity) (norm_nonneg ((h₀).combined (π₀) (level s N θ k)))
  refine (d.shortLine_norm hk x z).trans ((mul_le_mul hu
    ((hg _ hp).trans hv) hs (Real.exp_pos _).le).trans_eq ?_)
  rw [←Real.exp_add]
  ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
