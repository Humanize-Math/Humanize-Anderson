import Critical.ClockTreeAngles

/-! Uniform weighted estimates from one physical angular moment. -/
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


open Return.Difference

def attenuate (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :=
  Stable.damp G k x * gauss G (radiusTime x) (1/2) l

theorem attenuate_neg (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :
    attenuate G x k (-l) = attenuate G x k l := by simp only [attenuate,gauss,arg_neg]

theorem attenuate_pos (G : KineticMatrix) (x : ℝ) (k l : Grid 4) :
    0 < attenuate G x k l := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem chord_average {a b w A : ℝ} (hw : 0 ≤ w) (ha : w*|a| ≤ A) (hb : w*|b| ≤ A) :
    w*|(a+b)/2| ≤ A := by
  rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2),← mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le a b) hw,ha,hb]

variable {G : KineticMatrix} {A : ℝ} {F : Vertices → ℂ}
  (hc : Continuous F) (h : Second x F A) (hG : matrixCube G (1/8))
  (he : ∀ i, conserved i → evaluated x F (-i) = evaluated x F i)

include hG in
theorem read_gauss (x : ℝ) (l : Grid 4) (p : Pair) :
    gauss G (radiusTime x) (1/2) l * ‖Projection.read x l p‖ ≤ 1 := by
  rw [read_norm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (read_bound hG l x)
  rw [Stable.damp,gauss,Real.exp_le_exp]
  linarith only [arg_nonneg hG (Mass.pos x) l]

include hc h hG

theorem weighted_chord (k l : Grid 4) {P : Grid 4 → Legs} (i j : Tip)
    (hu : ∀ m u, test x (P m) u =
      Projection.read x m (u i,u j)*Projection.read x l (u (1,false),u (0,true))) :
    attenuate G x k l * |chord (evaluated x F) P k| ≤ 4*axisValue G k*A := by
  have hk : 0 ≤ axisValue G k := form_nonneg hG _
  exact chord_price_of_pair hc h (Real.exp_pos _).le (Real.exp_pos _).le (by positivity)
    i j _ (fun _ => read_gauss hG x l _) hu (damp_test hG k x)

include he in
theorem forward_price (k l : Grid 4) :
    attenuate G x k l * |forward (evaluated x F) k l| ≤ 4*axisValue G k*A := by
  have hh (l) := weighted_chord hc h hG k l (P:=fun m => neck 0 m l) (0,false) (2,true)
    (by intro m u; rw [neck_read,Projection.read_zero,mul_one])
  rw [forward_chord he]
  exact chord_average (attenuate_pos _ _ _ _).le (hh l) (by rw [← attenuate_neg _ x k l]; exact hh _)

include he in
theorem side_price (k l : Grid 4) :
    attenuate G x k l * |side (evaluated x F) k l| ≤ 4*axisValue G k*A := by
  have hr (l) := weighted_chord hc h hG k l (P:=fun m => row m l) (0,false) (1,true)
    (fun m u => row_read _ m _ u)
  have hc' (l) := weighted_chord hc h hG k l (P:=fun m => col m l) (2,false) (2,true)
    (fun m u => col_read _ m _ u)
  rw [side_chord he]
  apply chord_average (attenuate_pos _ _ _ _).le
  · exact chord_average (attenuate_pos _ _ _ _).le (hr l) (by rw [← attenuate_neg _ x k l]; exact hr _)
  · exact chord_average (attenuate_pos _ _ _ _).le (hc' l) (by rw [← attenuate_neg _ x k l]; exact hc' _)

theorem turn_price (hx : radiusTime x ≤ 1) (k l : Grid 4) (i j : Fin 4) :
    attenuate G x k l * |turn (evaluated x F) (direction i j) k l| ≤ allowance*A := by
  have hh (l) : attenuate G x k l * |chord (evaluated x F) (fun n => neck n k l) (direction i j)| ≤
      allowance*A := by
    let R (u : Vertices) := Projection.read x k (u (0,false),u (2,true)) *
      Projection.read x l (u (1,false),u (0,true))
    have hr (u) : attenuate G x k l*‖R u‖ ≤ 1 := by
      unfold R
      rw [attenuate,norm_mul,mul_mul_mul_comm,read_norm]
      exact mul_le_one₀ (read_bound hG _ _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (read_gauss hG _ _ _)
    rw [← one_mul (attenuate G x k l)]
    refine chord_price_of_pair hc h zero_le_one (attenuate_pos _ _ _ _).le
      (by linarith only [allowance_lo]) (2,false) (1,true) R hr ?_ ?_
    · intro m u
      rw [neck_read,mul_comm (Projection.read x k _),mul_assoc]
    · intro p
      rw [one_mul]
      exact (Projection.test_bound _ hx p).trans (mul_le_mul_of_nonneg_right (low i j)
        (add_nonneg (Mass.pos _).le (sq_nonneg _)))
  rw [turn_chord]
  exact chord_average (attenuate_pos _ _ _ _).le (hh l) (by rw [← attenuate_neg _ x k l]; exact hh _)

end Triple
end Critical.TwoLoop.Physical.Character

