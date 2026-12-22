import Critical.OriginJetError
import Critical.TangentFourthSteady
import Critical.TangentFourthRough

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockDefectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary.Gauge.Shot (Paid excess)
variable {U : Ω → Op} {D J L T : ℝ} {S : Set Ω}

theorem entry_constant (M : Op) (h : ∀ d, Modulation.bracket (shift d) M = 0)
    (k : I) : entry M 1 k = entry M 1 0 := by
  have he := congrFun (entry_diff k M 1) 0
  simpa only [TwoLoop.Return.Difference.Fourth.diff,zero_add,h,bracket_one,entry,
    ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right,Complex.zero_re,
    add_zero,sub_eq_zero] using he

theorem entry_square (M X Y : Op) (hs : ∀ f g : H, ⟪M f,g⟫_ℂ = ⟪f,M g⟫_ℂ) :
    entry (M*X) X = entry (M*(X-Y)) (X-Y) +
      (2:ℝ) • entry (M*Y) X - entry (M*Y) Y := by
  funext k
  have hx : (⟪M (X (e k)),Y (e k)⟫_ℂ).re = (⟪M (Y (e k)),X (e k)⟫_ℂ).re := by
    rw [hs,← inner_conj_symm,Complex.conj_re]
  simp only [entry,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    map_sub,inner_sub_left,inner_sub_right,two_mul,Complex.sub_re,Complex.add_re,hx]
  ring

theorem entry_linear (M X Y : Op) (hs : ∀ f g : H, ⟪M f,g⟫_ℂ = ⟪f,M g⟫_ℂ) :
    entry (M*(1+X)) (1+X) - (2:ℝ) • entry (M*Y) 1 =
      entry M 1 + (2:ℝ) • entry M (X-Y) + entry (M*X) X := by
  funext k
  have he (f g : H) : (⟪M f,g⟫_ℂ).re = (⟪M g,f⟫_ℂ).re := by
    rw [hs,← inner_conj_symm,Complex.conj_re]
  have hx : (⟪M (X (e k)),e k⟫_ℂ).re = (⟪M (e k),X (e k)⟫_ℂ).re := he _ _
  have hy : (⟪M (Y (e k)),e k⟫_ℂ).re = (⟪M (e k),Y (e k)⟫_ℂ).re := he _ _
  simp only [entry,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,map_add,
    inner_add_left,inner_add_right,inner_sub_right,two_mul,Complex.sub_re,Complex.add_re,hx,hy]
  ring

theorem entry_norm (M X : Op) (hx : ‖X‖ ≤ C) (k : I) :
    |entry (M*X) X k| ≤ C^2*‖M‖ := by
  have hc := (norm_nonneg _).trans hx
  have hh := X.le_of_opNorm_le hx (e k)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one] at hh
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [ContinuousLinearMap.mul_apply]
  exact (mul_le_mul ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
    hh (norm_nonneg _) (by positivity)).trans_eq (by ring)

def squareFee (w D A B T J L R : ℝ) :=
  (16*(16*D*T)*T + 2*(16*J*A) + 16*J*B) + 16*(L^2*R)/w^4

theorem square_charge (hw : 0 < w) (hd : 0 ≤ D)
    (hc : ∀ z d, Modulation.bracket (shift d) (U z) = 0)
    (hs : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hx : Rows P E 2 4 w A X)
    (hy : Rows P E 2 4 w B Y)
    (ht : Rows P E 2 4 w T (fun z => X z-Y z))
    (hj : Rows P E 2 4 w J (fun z => U z*Y z))
    (hl : ∀ z, ‖X z‖ ≤ L)
    (he : Paid P (excess D U) R) :
    Fourth P E w (squareFee w D A B T J L R) (fun z => entry (U z*X z) (X z)) := by
  let V (z) := if ‖U z‖ ≤ D then U z else 0
  let f (z) := if ‖U z‖ ≤ D then (0 : I → ℝ) else entry (U z*X z) (X z)
  have hv : Steady P E 4 w D V := by
    refine Steady.commuting hw.le hd ?_ (.of_forall fun z => ?_)
    · intro z d
      unfold V
      split
      · exact hc _ _
      · simp [Modulation.bracket]
    · unfold V
      split
      · assumption
      · rw [norm_zero];exact hd
  have hf : Fourth P E w (16*(L^2*R)/w^4) f := by
    refine Fourth.rough hw (he.mul (sq_nonneg L)) ?_
    intro z k
    unfold f excess
    split
    · simp
    · exact (entry_norm (U z) (X z) (hl z) k).trans (le_abs_self _)
  have hr := ((((hv.mul (by decide) hw.le ht).fourth hw.le ht).add
    ((hj.fourth hw.le hx).scale 2)).sub (hj.fourth hw.le hy))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2),show (2:ℝ)^4 = 16 by norm_num] at hr
  refine hr.either hf (.of_forall fun z => ?_)
  by_cases hz : ‖U z‖ ≤ D
  · left
    simp only [V,if_pos hz]
    exact entry_square (U z) (X z) (Y z) (hs z)
  · right
    simp only [f,if_neg hz]


end Critical.Trajectory.FirstContact.Outer.Block

