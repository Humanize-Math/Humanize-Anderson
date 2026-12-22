import Critical.TangentThirdCarry


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {μ} {D g H R L : ℝ} {a : RealAxis.HeatSymbol} {W : ℝ → Channels Ω} {V : Channels Ω}
open Set

/-- Finite concatenation of smooth heat arcs and changes. The cost
parameter counts elapsed logarithmic radius and pays for each jump in
units g³H. The heat symbol may change from one arc to the next. -/
inductive Route (μ : Measure Ω) (D g H M r : ℝ) (V : Channels Ω) :
    ℝ → Channels Ω → ℝ → Prop where
  | start : Route μ D g H M r V r V 0
  | change {x L J : ℝ} {U Y : Channels Ω}
      (previous : Route μ D g H M r V x U L) (positive : 0 ≤ J)
      (cubic : Price (radiusTime x) (J*g^3*H) (third μ Y - third μ U))
      (scalar : ‖variance μ Y - variance μ U‖ ≤ J*g^3*H) :
      Route μ D g H M r V x Y (L+J)
  | flow {x y L : ℝ} {a : RealAxis.HeatSymbol} {W : ℝ → Channels Ω}
      (previous : Route μ D g H M r V x (W x) L) (arc : Smooth μ a W D g H M x y) :
      Route μ D g H M r V y (W y) (L + (y-x))

def flowCost (D : ℝ) := loopCost D + 1

def varianceCost (D R : ℝ) := covarianceCost D (R*flowCost D) + 1

theorem flowCost_one (hd : 0 ≤ D) : 1 ≤ flowCost D :=
  le_add_of_nonneg_left (loopCost_nonneg hd)

theorem varianceCost_one (hd : 0 ≤ D) (hr : 0 ≤ R) : 1 ≤ varianceCost D R := by
  have hh := Stay.traceMass_nonneg
  have hf := zero_le_one.trans (flowCost_one hd)
  apply le_add_of_nonneg_left
  unfold covarianceCost
  positivity

theorem Route.tally {Y : Channels Ω} (h : Route μ D g H M r V t Y L)
    (hd : 0 ≤ D) (hg : 0 ≤ g) (hh : 0 ≤ H) (hm : 0 ≤ M) (hr : 0 ≤ R)
    (p : Price (radiusTime r) C (third μ V)) (hl : L ≤ R) :
    0 ≤ L ∧ r ≤ t ∧
    Price (radiusTime t) (L*flowCost D*g^3*H) (third μ Y - third μ V) ∧
    ‖variance μ Y - variance μ V‖ ≤ L*varianceCost D R*total μ r V g H M := by
  have hf := flowCost_one hd
  have hf' := zero_le_one.trans hf
  have hv := varianceCost_one hd hr
  have he := free_total (g:=g) (H:=H) μ r V hm p
  have hp := (show 0 ≤ g^3*H by positivity).trans he
  induction h with
  | start =>
    refine ⟨le_rfl,le_rfl,⟨pos _,by simp,fun k => by simp⟩,by simp⟩
  | @change x L J U Y previous hJ hc hb ih =>
    obtain ⟨hn,hs,hu,hw⟩ := ih ((le_add_of_nonneg_right hJ).trans hl)
    have hx := hc.add hu
    rw [sub_add_sub_cancel] at hx
    refine ⟨add_nonneg hn hJ,hs,hx.weaken ?_,?_⟩
    · have h₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hJ hf) (pow_nonneg hg 3)) hh
      linarith only [h₀]
    · have h₀ := mul_le_mul (le_mul_of_one_le_right hJ hv) he
        (by positivity) (hJ.trans (le_mul_of_one_le_right hJ hv))
      rw [← sub_add_sub_cancel (variance μ Y) (variance μ U) (variance μ V)]
      refine (norm_add_le _ _).trans ((add_le_add hb hw).trans ?_)
      linarith only [h₀]
  | @flow x y L a W previous arc ih =>
    have hu := sub_nonneg.mpr arc.valid
    obtain ⟨hn,hs,hj,hb⟩ := ih ((le_add_of_nonneg_right hu).trans hl)
    have h₀ : L*flowCost D + (y-x)*loopCost D ≤ (L+(y-x))*flowCost D := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) hu)
    refine ⟨add_nonneg hn hu,hs.trans arc.valid,arc.jump_forward y ⟨arc.valid,le_rfl⟩ hj h₀,?_⟩
    have h₁ := arc.variance_drift hm hs (mul_nonneg hr hf') p hj
      (h₀.trans (mul_le_mul_of_nonneg_right hl hf'))
    rw [← sub_add_sub_cancel (variance μ (W y)) (variance μ (W x)) (variance μ V)]
    refine (norm_add_le _ _).trans ((add_le_add h₁ hb).trans ?_)
    unfold varianceCost
    linarith only [mul_nonneg hu hp]

end Critical.Tangent.Cubic
