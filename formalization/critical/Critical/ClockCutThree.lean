import Critical.ClockCutSecond

/-! The three-point tree on the complementary half of a conserved split. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}

theorem shade_le (hG : matrixCube G (1/8)) (x : ℝ) (p : Frequencies) :
    shade G x p ≤ 1 := by
  have hh (k) : gauss G (radiusTime x) (1/4) k ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (arg_nonneg hG (Mass.pos x) k))
  exact mul_le_one₀ (hh _) (Real.exp_pos _).le (hh _)

theorem leg_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (i : Grid 4) :
    |legMass G t i| ≤ 2*t := by
  let f (q : ℝ) := Real.exp (-(1+q)*t)-1
  let F (i : Grid 4) (q : ℝ) := f q * gauss G t q i
  have he (i) : legMass G t i = ∫ q in (0:ℝ)..1, F i q := by
    rw [legMass,massiveLeg,heatLeg,cutoff,cutoff,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((show Continuous (fun q => Real.exp (-t) *
        Real.exp (-q*(t+arg G t i))) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun q => Real.exp (-q*arg G t i)) by fun_prop).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro q _
    simp only [F,f,gauss,sub_mul,one_mul,← Real.exp_add]
    congr 2
    ring
  rw [he]
  apply interval zero_le_one le_rfl (by positivity)
  intro q hq
  have hf : |f q| ≤ 2*t := by
    unfold f
    rw [abs_le]
    constructor
    · linarith only [Real.add_one_le_exp (-(1+q)*t),mul_le_mul_of_nonneg_right hq.2 ht.le]
    · have hq₀ := hq.1
      linarith only [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (show 0 ≤ 1+q by positivity)) ht.le),ht]
  rw [show F i q = f q*gauss G t q i from rfl,abs_mul,abs_of_pos
    (show 0 < gauss G t q i from Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.1.le) (arg_nonneg hG ht i)))).trans hf

theorem six_bound (hG : matrixCube G (1/8)) (ht : 0 < t) (k : Legs) :
    |Real.exp (-t)*terms (massiveLeg G t) k - terms (heatLeg G t) k| ≤ 12*t := by
  have he (i j) := abs_le.mp (leg_bound hG ht (momentum k i j))
  unfold legMass at he
  unfold terms
  apply abs_le.mpr
  constructor <;> linarith only [he 0 1,he 0 2,he 1 0,he 1 2,he 2 0,he 2 1]

def remainder (μ : Measure Z) (V : Z → UnitTorusOperator) (z : Record.Box) (x : ℝ) :=
  (∫ p, ‖Tree.delta μ V z x x p‖) + 12*(radiusTime x)^2*(PairHeat.charge μ V)^2

theorem remainder_pos (μ : Measure Z) (V : Z → UnitTorusOperator) (z : Record.Box) (x : ℝ) :
    0 ≤ remainder μ V z x := add_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)

theorem third_cost (hG : matrixCube z.matrix (1/8)) (hi : Inputs V D a x) (hx : x ≤ 0)
    (μ : Measure Z) [IsProbabilityMeasure μ] (p w y : Frequencies)
    (hk : conserved ![p,w,y]) :
    shade z.matrix x p * shade z.matrix x w * shade z.matrix x y *
        |Real.exp (-(radiusTime x)) * (c₃ μ V p w y).re - radiusTime x*(PairHeat.charge μ V)^2*
          terms (heatLeg z.matrix (radiusTime x)) ![p,w,y]| ≤ remainder μ V z x := by
  let t := radiusTime x
  let b := PairHeat.charge μ V
  let k := ![p,w,y]
  let W := shade z.matrix x p * shade z.matrix x w * shade z.matrix x y
  let X := evaluated x (Tree.delta μ V z x x) k
  let Y := Real.exp (-t)*terms (massiveLeg z.matrix t) k - terms (heatLeg z.matrix t) k
  have ht : 0 < t := Mass.pos _
  have hw : 0 ≤ W := mul_nonneg (mul_nonneg (shade_pos _ _ _).le
    (shade_pos _ _ _).le) (shade_pos _ _ _).le
  have hu : W ≤ 1 := mul_le_one₀ (mul_le_one₀ (shade_le hG _ _) (shade_pos _ _ _).le
    (shade_le hG _ _)) (shade_pos _ _ _).le (shade_le hG _ _)
  have he : Real.exp (-t) * (c₃ μ V p w y).re - t*b^2*terms (heatLeg z.matrix t) k =
      Real.exp (-t)*X+t*b^2*Y := by
    rw [show X = Triple.value μ V k - t*b^2*terms (massiveLeg z.matrix t) k from
      delta_read hi hx μ z k hk,show Triple.value μ V k = (c₃ μ V p w y).re from rfl]
    unfold Y
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw).trans ?_
  rw [mul_add,abs_mul,abs_of_pos (Real.exp_pos _),abs_mul,abs_of_nonneg (show 0 ≤ t*b^2 by positivity)]
  apply add_le_add
  · have hh : W = weight z.matrix x k := by
      simp only [weight,Fin.prod_univ_three,k,W,Matrix.cons_val_zero,Matrix.cons_val_one,
        show ![p,w,y] 2 = y from rfl,mul_assoc]
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) (weight_pos _ _ _).le).trans
      ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (weight_pos _ _ _).le).trans
        (test_bound hG k (delta_cont_at hi μ z)))
  · exact (mul_le_of_le_one_left (by positivity) hu).trans
      ((mul_le_mul_of_nonneg_left (six_bound hG ht k) (by positivity)).trans_eq
        (by unfold t b;ring))

end FourPoint
end Critical.TwoLoop.Physical.Character

