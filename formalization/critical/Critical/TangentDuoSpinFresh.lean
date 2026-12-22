import Critical.TangentDuoSpinLoss
import Critical.AnnulusFreeFunctional
import Critical.AnnulusFreeMeanSymm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinFreshInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
set_option maxRecDepth 3500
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinFreshSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinFreshBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open FreeSum LinearFlow TwoLoop.Physical

attribute [local instance] Room.dual
theorem spin_primitive_zero (hi : i ≤ endIndex) (X : Column) (hb : SpinBudget (h:=h)) (L : Op →L[ℝ] ℝ) :
    let F z := L (turnArm (b.front i) z (b.spinU i X z))
    Integrable F ν₀ ∧ (∫ z, F z ∂ν₀) = 0 := by
  intro F
  let p := s.flat_shot b.grid i
  let a := b.terminalMotion i X
  have he : (level) i ≤ last := by
    have hc := b.terminal_levels hi
    change (level) i ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hc
    rwa [b.grid.last] at hc
  obtain ⟨e⟩ := a.swirls b.grid.fit.positive.le
  have hr : p.Transport h (a.response ((level) i)) :=
    ((e.earlier he).transports p hb).1
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  let a₀ := b.front i
  let V := a.response ((level) i)
  let T := Shot.MotionData.charge (U:=V) a₀.G
  have hu : Integrable (fun z => L (T z)) ν₀ ∧ (∫ z, L (T z) ∂ν₀) = 0 :=
    hr.linear_cancel L
  let scalar := -((a₀.base^2)⁻¹ * c)
  have heq : F = fun z => scalar * L (T z) := by
    funext z
    rw [← smul_eq_mul,← map_smul]
    change L ((((a₀.base^2)⁻¹:ℝ):ℂ) • (a₀.G z * ((c • V z) * a₀.G z))) =
      L ((-((a₀.base^2)⁻¹ * c)) • (-(a₀.G z*V z*a₀.G z)))
    rw [smul_mul_assoc,mul_smul_comm,neg_smul,smul_neg,neg_neg,mul_smul,
      mul_assoc (a₀.G z)]
    exact congrArg L (IsScalarTower.algebraMap_smul ℂ ((a₀.base^2)⁻¹) _)
  rw [heq,integral_const_mul,hu.2,mul_zero]
  exact ⟨hu.1.const_mul _,rfl⟩

theorem spin_direction_zero (hi : i ≤ endIndex) (X : Column) (hb : SpinBudget (h:=h))
    (L : Op →L[ℝ] ℝ) :
    Integrable (fun z => L (b.spinDirection i X z)) ν₀ ∧
      (∫ z, L (b.spinDirection i X z) ∂ν₀) = 0 := by
  let p := s.flat_shot b.grid i
  let E := h.safe ((level) i)
  let Y := fun z => p.forwardMap h (r₀) z X
  let V := fun z => turnArm (b.front i) z (b.spinU i X z)
  have hs : MeasurableSet E := h.safe_meas p.bound
  have hv : Integrable (fun z => L (V z)) ν₀ ∧ (∫ z, L (V z) ∂ν₀) = 0 :=
    b.spin_primitive_zero hi X hb L
  have hi : Integrable (E.indicator Y) ν₀ :=
    (integrable_indicator_iff hs).mpr (p.finite_forward h b.room (r₀) X)
  let Z := fun z => (E.indicator Y z) - ∫ b in E, Y b ∂ν₀
  have hz : Integrable Z ν₀ := hi.sub (integrable_const _)
  have hh : (∫ z, L (Z z) ∂ν₀) = 0 := by
    rw [L.integral_comp_comm hz]
    unfold Z
    rw [integral_sub hi (integrable_const _),integral_indicator hs,integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self,map_zero]
  change Integrable (fun z => L (Z z+V z)) ν₀ ∧ (∫ z, L (Z z+V z) ∂ν₀) = 0
  simp only [map_add]
  have hi' := L.integrable_comp hz
  rw [integral_add hi' hv.1,hh,hv.2,add_zero]
  exact ⟨hi'.add hv.1,rfl⟩


theorem spin_direction_on (i : ℕ) (X : Column) (z : ℕ → Ω) (hz : z ∈ h.safe ((level) i)) :
    b.spinDirection i X z = b.spinEarlier i X z - ((s.flat_shot b.grid i)).expected h (r₀) X := by
  let V := ((s.flat_shot b.grid i)).forwardMap h (r₀) z X
  let G := turnArm (b.front i) z (b.spinU i X z)
  have he : b.spinEarlier i X z = V + G := (b.full_row i X ((s.flat_shot b.grid i)) z).symm
  rw [spinDirection,Set.indicator_of_mem hz,he]
  change V-((s.flat_shot b.grid i)).expected h (r₀) X+G = V+G-((s.flat_shot b.grid i)).expected h (r₀) X
  abel

theorem spin_read_on (hm : MovingProbes m) (i : ℕ) (X : Column) :
    b.spinRead i X =ᵐ[(ν₀).restrict (h.safe ((level) (i+1)))] b.spinDirection i X := by
  have he := ((s.flat_shot b.grid i)).expected_projected h b.room hm (r₀) X
  filter_upwards [b.spinRead_eq i X,ae_restrict_mem (h.safe_meas (s.flat_shot b.grid (i+1)).bound)]
    with z hz hs
  rw [← hz,spinRoot,← he,b.spin_direction_on i X z
    (Shot.later_safe h (b.terminal_levels (Nat.le_succ i)) hs)]
  rfl

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
