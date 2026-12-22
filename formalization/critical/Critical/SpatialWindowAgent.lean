import Critical.SpatialWindowReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowAgentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {D r : ℕ} {a₁ a₂ : ℝ}

open Even.Pieces
variable {χ : ℝ} {e : ℕ}

local notation "π₀" => coord (endLevel+1)

def plateDepth (c : ℝ) : Spatial.Deep.Depth := ⟨max 1 (256*(c+12)),le_max_left _ _⟩

private theorem join_cost {c A : ℝ} (ha : 1 ≤ A) :
    Real.exp (-256*(((c+1)+11)*A)) + Real.exp (-(5*(plateDepth c).val)*A)
      ≤ Real.exp (-256*((c+11)*A)) := by
  have hc : 256*(c+12) ≤ (plateDepth c).val := le_max_right _ _
  have hx : 1 ≤ (plateDepth c).val := le_max_left _ _
  have hp := mul_le_mul_of_nonneg_right hc (zero_le_one.trans ha)
  have hy : Real.exp (-(5*(plateDepth c).val)*A) ≤ Real.exp (-256*(((c+1)+11)*A)) :=
    Real.exp_le_exp.mpr (by linarith only [hp,mul_le_mul_of_nonneg_right hx (zero_le_one.trans ha),ha])
  have ht : 2 ≤ Real.exp (256*A) :=
    (show (2:ℝ) ≤ 256*A+1 by linarith only [ha]).trans (Real.add_one_le_exp _)
  refine (add_le_add le_rfl hy).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem join_plate {c : ℝ} (hk : k ≤ endIndex)
    (h : d.FrozenSurvey k f n u χ (c+1) E)
    {F : Set (ℕ → Ω)} (hm : MeasurableSet F)
    (hf : (ν₀).real F ≤ Real.exp (-(5*(plateDepth c).val)*A))
    (hp : RateProbes s K)
    (hb : ∀ᵐ z ∂ν₀, z ∉ F → z ∈ (h₀).frozenSafe (level s N θ k) →
      (h₀).SensorBound (π₀) (level s N θ k) (strip χ A) z hp ∧
      (h₀).EnergyBound (π₀) (level s N θ k) (strip χ A) z) :
    d.FrozenSurvey k f n u χ c (E ∪ F) ∧ d.UniformGradient k hp χ (E ∪ F) := by
  refine ⟨⟨h.activation,h.measurable.union hm,?_,fun z hz => h.compact z
    (fun hx => hz (.inl hx)),h.cells⟩,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add h.tail hf).trans
      (join_cost (by linarith only [s.large])))
  have hs := (h₀).frozenSafe_meas (s.scheduled d.fit d.small hk).bound
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hb] with z hz ht
  exact fun hf => (ht (fun hx => hf (.inr hx)) hz).1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem before_level (hk : k ≤ endIndex) :
    s.grid.logPoint (level s N θ k) ≤ -A/100 :=
  (s.scheduled d.fit d.small hk).arc.1.trans (d.radius_upper hk)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem through_level (hk : k ≤ endIndex)
    (ht : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R)) :
    Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint (level s N θ k)) (2*R) :=
  fun i hi t h ht' => ht i hi t h (ht'.trans (d.before_level hk))

end Board
end Gauge
end Critical.Shield.Method.Vary
