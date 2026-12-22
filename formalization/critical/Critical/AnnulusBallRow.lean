import Critical.AnnulusBallSandwich
import Critical.AnnulusEvenStandard
import Critical.AnnulusBallPacked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem packed_row (hs : d.SafeCost) (hk : k ≤ endIndex) (X : TangentV) (hj : j < k)
    {D : ℝ} {p : ℕ} (hP : 128 ≤ p)
    (hu' : Even.Capped (d.pointLaw j) p (d.current (hj.le.trans hk) (hj.le.trans hk) X) D)
    (hv' : Even.Capped ν₀ p (d.current (hj.le.trans hk) (hj.le.trans hk) X)
      (Real.exp (24*A)*D)) (u : UnitTorus) :
    Even.Bound ν₀ p ((d.walk X k j).read u)
      (Shot.readingCost (M*Real.log N) * (d.site (hj.le.trans hk)).S *
        (3*D) / scaling w A (r₀) X) := by
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let i := hj.le.trans hk
  let q₁ := s.scheduled d.fit d.small i
  let T := d.current i i X
  let ℓ := M*Real.log N
  let a := d.site i
  have hu : a.S ≤ 1 := under ((d.radius_upper i).trans (by linarith only [s.pos]))
  have hn := a.positive
  have hd := Shot.readingCost_pos ℓ
  have hp : p ≠ 0 := by omega
  let S := (h₀).safe (level s N θ j)
  have hS : MeasurableSet S := (h₀).safe_meas q₁.bound
  have ha := (d.current_mem i i X).1
  have hhi : Even.Bound ν₀ p (S.indicator T) D := (hu'.bound ha).indicator hS
  have he : ‖∫ b, T b ∂ν₀‖ ≤ 2*D := by
    obtain ⟨Y,hY,hy⟩ := hv'
    have h₁ : Even.Bound (d.pointLaw j) 128 T D :=
      ((hhi.limit hP).mono_measure (Measure.restrict_le_self (s:=S))).major ha (by
        filter_upwards [ae_restrict_mem hS] with z hz
        rw [indicator_of_mem hz])
    have h₂ : Even.Capped ν₀ 128 T (Real.exp (24*A)*D) := ⟨Y,hY.limit hP,hy⟩
    refine (h₂.safe_mean hS h₁).trans ?_
    have h₃ : Real.sqrt ((ν₀).real Sᶜ) ≤ Real.exp (-(24*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,(hs j i).trans ?_⟩
      rw [sq,←Real.exp_add,Real.exp_le_exp]
      have h₄ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
      nlinarith only [mul_le_mul_of_nonneg_right h₄ s.pos.le,
        mul_nonneg (historyExponent_nonneg m) s.pos.le,s.pos]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃
      (mul_nonneg (Real.exp_pos _).le hu'.pos))).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,two_mul]
  have hh : ∀ᵐ z ∂ν₀, ‖(d.walk X k j).read u z‖ ≤
      (Shot.readingCost ℓ*a.S/c) * ‖S.indicator T z - ∫ b, T b ∂ν₀‖ := by
    filter_upwards [d.row_formula hk X hj] with z hz
    rw [hz u,Real.norm_eq_abs]
    by_cases h : z ∈ d.good
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ S from d.safe _ (hj.trans_le hk) h)]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (q₁.cube_cost (h₀) hu (d.fit.pos i) ℓ (T z - ∫ b, T b ∂ν₀) u) hc.le
    rw [indicator_of_not_mem h,abs_zero]
    positivity
  have hme : Measurable ((d.walk X k j).read u) :=
    (d.walk X k j).measured.comp (measurable_const.prodMk measurable_id)
  refine ((hhi.sub (Even.Bound.constant he) hp).weighted (by positivity)
    hme.aestronglyMeasurable hh).mono (le_of_eq ?_)
  rw [div_mul_eq_mul_div]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

