import Critical.ClockTreeSymbol

/-! The mass correction retains the quadratic vanishing of the centered angle. -/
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


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist

variable {G : KineticMatrix} {t d : ℝ}

def legMass (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  Real.exp (-t)*massiveLeg G t k - heatLeg G t k

theorem heat_second (h : Rule G t d) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (k m : Grid 4) :
    |Twist.diff (gauss G t q) k m| ≤ 6400*arg G t m := by
  have hh (i : Grid 4) : |gauss G t q i| ≤ 200*(1:ℝ)^2 := by
    refine le_trans ?_ (show (1:ℝ) ≤ 200*(1:ℝ)^2 by norm_num)
    rw [gauss,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.1) (arg_nonneg h.wide h.time _)
  convert Twist.interpolate (by norm_num) zero_le_one hh
    (heat_fourth h.wide h.symm h.time hq) k m (arg_nonneg h.wide h.time _) using 1
  norm_num

theorem mass_second (h : Rule G t d) (k m : Grid 4) :
    |Twist.diff (legMass G t) k m| ≤ 12800*t*arg G t m := by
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
  have hm := arg_nonneg h.wide h.time m
  have ht := h.time
  rw [funext he]
  rw [difference_integral (F := F) (by intro i; unfold F f gauss; fun_prop)]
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
  rw [show Twist.diff (fun l => F l q) k m = f q * Twist.diff (gauss G t q) k m by unfold F Twist.diff; ring,abs_mul]
  exact (mul_le_mul hf (heat_second h ⟨hq.1.le,hq.2⟩ k m) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

def shape (f : Grid 4 → ℝ) (m k : Grid 4) (a : ℝ) (l : Grid 4) :=
  f m-f 0 + a/2*(Twist.diff f (l+k) m+Twist.diff f (l-k) m)

theorem shape_leg (G : KineticMatrix) (t : ℝ) (m k : Grid 4) (a : ℝ) (l : Grid 4) :
    Real.exp (-t)*shape (massiveLeg G t) m k a l - model G t m k a l =
      shape (legMass G t) m k a l := by
  simp only [model,shape,Twist.diff,legMass,(origin G t).1]
  ring

theorem price_leg (h : Rule G t d) (m k : Grid 4) {a : ℝ} (ha : |a| ≤ 2) (l : Grid 4) :
    |shape (legMass G t) m k a l| ≤ 32000*t*arg G t m := by
  have he : Twist.diff (legMass G t) 0 m = 2*(legMass G t m-legMass G t 0) := by
    simp only [Twist.diff,zero_add,zero_sub,legMass,massiveLeg,arg_neg,Twist.even]
    ring
  have hh := mass_second h 0 m
  rw [he,abs_mul,abs_of_pos zero_lt_two] at hh
  rw [shape]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hu := mul_le_mul (div_le_div_of_nonneg_right ha zero_lt_two.le)
    ((abs_add_le _ _).trans (add_le_add (mass_second h (l+k) m) (mass_second h (l-k) m)))
    (abs_nonneg _) (by positivity)
  linarith only [hh,hu]

end Triple
end Critical.TwoLoop.Physical.Character

