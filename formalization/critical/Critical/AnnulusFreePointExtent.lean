import Critical.AnnulusFreePaymentCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointExtentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusFreePointExtentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointExtentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




theorem point_extent (hj : j < endIndex) (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(d.site hj.le).S*‖T‖)
    (hb : d.RowBudget) {c : ℝ} (hh : d.Higher X 256 H c)
    (hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H) :
    Bound ν₀ 256 (fun z => L (d.rowDirection hj.le X z) + L (d.seedEntry hj.le X))
      (9*(Shot.readingCost (ℓ₀)*(4/β^2))*(Real.exp (c*A)*H)) := by
  let Y := Real.exp (c*A)*H
  let a := d.site hj.le
  let D := 4/β^2 / a.S
  let p := s.scheduled d.fit d.small hj.le
  let Z := fun z => p.forwardMap (h₀) (r₀) z X
  let F := d.current hj.le hj.le X
  let G := (h₀).safe (level s N θ j)
  have hy : 0 ≤ Y := (norm_nonneg _).trans hh.1
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hw := hh.2.1 _ p.bound
  have hF : Capped ν₀ 256 F (D*(3*Y)) :=
    (d.current_256 hj.le hj.le X hw (hh.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hZ : Capped ν₀ 256 (Gᶜ.indicator Z) (D*(3*Y)) := by
    refine ((d.forward_256 hj.le X hw).mono (mul_le_mul_of_nonneg_left ?_ hd)).major ?_
    · change _ + Y ≤ _
      unfold Y at hy ⊢
      linarith only [hy,hz]
    refine .of_forall fun z => ?_
    change ‖Gᶜ.indicator Z z‖ ≤ ‖Z z‖
    by_cases hz' : z ∈ Gᶜ
    · rw [Set.indicator_of_mem hz']
    rw [Set.indicator_of_not_mem hz',norm_zero]
    exact norm_nonneg _
  have hX := hF.sub hZ (by decide)
  have hr := Shot.readingCost_pos (ℓ₀)
  have hme : AEStronglyMeasurable (fun z => L (d.rowDirection hj.le X z) + L (d.seedEntry hj.le X)) (ν₀) :=
    (d.row_direction_zero hj.le X hb L).1.1.add aestronglyMeasurable_const
  refine ((hX.weighted (mul_nonneg hr ha.le) ?_).bound hme).mono ?_
  · refine .of_forall fun z => ?_
    have he : d.rowDirection hj.le X z + d.seedEntry hj.le X =
        F z - Gᶜ.indicator Z z := by
      let U := rowArm a z (d.U hj.le X (level s N θ j) z)
      have hf : F z = Z z + U := rfl
      rw [hf]
      change (G.indicator Z z - d.seedEntry hj.le X + U) + d.seedEntry hj.le X = _
      by_cases hg : z ∈ G
      · rw [Set.indicator_of_mem hg,Set.indicator_of_not_mem (show z ∉ Gᶜ from fun h => h hg)]
        abel
      rw [Set.indicator_of_not_mem hg,Set.indicator_of_mem (show z ∈ Gᶜ from hg)]
      abel
    rw [← map_add,he]
    exact hL _
  have he : a.S * D = 4/β^2 := mul_div_cancel₀ _ ha.ne'
  have hD₁ : 0 ≤ Shot.readingCost (ℓ₀)*(a.S*D)*Y := by positivity
  change _ ≤ 9 * (_ * (4/β^2)) * Y
  rw [←he]
  linarith only [hD₁]

theorem point_price (hj : j < endIndex) (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(d.site hj.le).S*‖T‖)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N) :
    ∃ D : ℝ, Bound ν₀ 256 (fun z => L (d.rowDirection hj.le X z) + L (d.seedEntry hj.le X)) D ∧
      (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-1/6:ℝ)*H := by
  have hp := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  refine ⟨_,d.point_extent hj L hL hb hh hz,tail_integral_exponent hn d.fit.low
    (mul_nonneg (Shot.readingCost_pos _) (by positivity)) ?_ hy⟩
  have hm' : (2*(|M * Real.log N| + 1))^4 ≤ Real.exp A :=
    by linarith only [hw,d.fit.low,Real.add_one_le_exp A]
  rw [Shot.readingCost,mul_right_comm]
  exact mul_le_mul hm.report hm' (by positivity) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary
