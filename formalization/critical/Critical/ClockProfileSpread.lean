import Critical.ClockProfileWeighted

/-! The cosine weight is absorbed into half of the decay rate. After integration this cancels the scale of the one-point kernel. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


variable {κ A R H : ℝ} {Y : Ends (Fin 1) → ℂ}

theorem price_exp (hκ : 0 < κ) (hw : 0 < R) (hd : 0 ≤ d) :
    R^2 + d^2 ≤ (1+(4/κ)^2)*R^2*Real.exp (κ/2*(d/R)) := by
  let t := κ/4*(d/R)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : d ≤ (4/κ)*R*Real.exp t := by
    have hu := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t))
      (show 0 ≤ 4/κ*R by positivity)
    rw [show (4/κ)*R*t = d by unfold t; field_simp; ring] at hu
    exact hu
  rw [show κ/2*(d/R) = t+t by unfold t; ring,Real.exp_add]
  have ha := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (Real.one_le_exp_iff.mpr ht) (n := 2)) (sq_nonneg R)
  linarith only [ha,pow_le_pow_left₀ hd he 2]

def fixedCharge (κ : ℝ) (k : Grid 4) := allowance k * (1+(4/κ)^2)

theorem weighted_decay (hw : radiusTime x ≤ 1) (hκ : 0 < κ) (ha : 0 ≤ A)
    (h : Spread κ w A Y) :
    Spread (κ/2) w (fixedCharge κ k*A*w^2) (weighted x k Y) := by
  intro z l j
  let p := (z (0,false),z (0,true))
  have hl : dist (z l) (z j) ≤ dist p.1 p.2 := by
    rcases l with ⟨l,c⟩
    rcases j with ⟨j,d⟩
    fin_cases l
    fin_cases j
    cases c <;> cases d <;> simp [p,dist_comm,dist_nonneg]
  have he := test_bound k hw p
  have hn := allowance_nonneg k
  have hu := he.trans (mul_le_mul_of_nonneg_left
    (price_exp hκ (Real.exp_pos _) (dist_nonneg : 0 ≤ dist p.1 p.2)) hn)
  have hh : 0 ≤ fixedCharge κ k := by unfold fixedCharge; positivity
  rw [weighted,norm_mul]
  refine (mul_le_mul hu (h z (0,false) (0,true)) (norm_nonneg _)
    ((norm_nonneg _).trans hu)).trans ?_
  change allowance k * ((1+(4/κ)^2)*w^2*Real.exp (κ/2*(dist p.1 p.2/w))) *
    (A/w^(6*1)*Real.exp (-(κ*(dist p.1 p.2/w)))) ≤ _
  rw [show allowance k * ((1+(4/κ)^2)*w^2*Real.exp (κ/2*(dist p.1 p.2/w))) *
    (A/w^(6*1)*Real.exp (-(κ*(dist p.1 p.2/w)))) =
    fixedCharge κ k*A*w^2/w^(6*1)* (Real.exp (κ/2*(dist p.1 p.2/w)) *
      Real.exp (-(κ*(dist p.1 p.2/w)))) by unfold fixedCharge; ring,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl (Real.exp_pos x).le)
    hκ.le]

theorem charged (hw : radiusTime x ≤ 1) (hκ : 0 < κ) (ha : 0 ≤ A)
    (h : Spread κ w A Y) (hH : SpatialCost (κ/2/64/16) H) :
    (∫ z, ‖weighted x k Y z‖) ≤ fixedCharge κ k*A*(1+H)^7 := by
  have hp := allowance_nonneg k
  have hh : 0 ≤ fixedCharge κ k := by unfold fixedCharge; positivity
  have hu := (weighted_decay k hw hκ ha h).integrate (by positivity)
    (by positivity) (by decide) (by decide) hH
  rw [show w^4=w^2*w^(2*1) by ring,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)] at hu
  apply le_of_mul_le_mul_right _ (show 0 < w^2 by positivity)
  rw [mul_right_comm _ _ (w^2)]
  exact hu

end Projection

end Critical.TwoLoop.Physical
