import Critical.ClockProfileInterfacePay

/-! Reserve the second half of the decay rate outside a growing spatial window. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 140000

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

def far (κ a x : ℝ) :=
  {z : Ends (Fin 1) | 16*a ≤ κ/2*(dist (z (0,false)) (z (0,true))/Real.exp x)}

theorem far_meas (κ a x : ℝ) : MeasurableSet (far κ a x) :=
  by
    letI : BorelSpace (Ends (Fin 1)) := ends_borel
    exact (isClosed_le continuous_const (show Continuous
      (fun z : Ends (Fin 1) => κ/2*(dist (z (0,false)) (z (0,true))/Real.exp x)) by fun_prop)).measurableSet

theorem far_spread (hk : 0 < κ) (ha : 0 < a) (hA : 0 ≤ A) (h : Spread κ w A Y) :
    Spread (κ/2) w (A/a^16) ((far κ a x).indicator Y) := by
  intro z l j
  by_cases hz : z ∈ far κ a x
  · rw [indicator_of_mem hz]
    let p := (z (0,false),z (0,true))
    have hl : dist (z l) (z j) ≤ dist p.1 p.2 := by
      rcases l with ⟨l,c⟩
      rcases j with ⟨j,d⟩
      fin_cases l
      fin_cases j
      cases c <;> cases d <;> simp [p,dist_comm,dist_nonneg]
    have he : a^16 ≤ Real.exp (κ*(dist p.1 p.2/w) - κ/2*(dist (z l) (z j)/w)) := by
      refine (pow_le_pow_left₀ ha.le
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a)) _).trans ?_
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      norm_num
      change 16*a ≤ κ/2*(dist p.1 p.2/w) at hz
      linarith only [hz,mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hl (Real.exp_pos x).le) hk.le]
    rw [Real.exp_sub] at he
    refine (h z (0,false) (0,true)).trans ?_
    change A/w^(6*1) * Real.exp (-(κ*(dist p.1 p.2/w))) ≤ _
    rw [Real.exp_neg,Real.exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,
      div_right_comm A (a^16)]
    generalize (κ * (dist p.1 p.2 / w)) = u at he ⊢
    generalize (κ/2 * (dist (z l) (z j)/w)) = t at he ⊢
    calc
      _ = A/w^(6*1) / Real.exp u := rfl
      _ ≤ A/w^(6*1) / (a^16 * Real.exp t) := div_le_div_of_nonneg_left (by positivity)
        (by positivity) ((le_div_iff₀ (Real.exp_pos _)).mp he)
      _ = _ := by ring
  · rw [indicator_of_not_mem hz,norm_zero]
    positivity

theorem near_weight (hw : radiusTime x ≤ 1) (hk : 0 < κ) (ha : 1 ≤ a)
    (z : Ends (Fin 1)) (hz : z ∉ far κ a x) :
    ‖test x k (z (0,false),z (0,true))‖ ≤ allowance k*(1+(32/κ)^2)*a^2*w^2 := by
  have hn := allowance_nonneg k
  let d := dist (z (0,false)) (z (0,true))
  have hd : d ≤ (32/κ)*a*w := by
    change ¬ 16*a ≤ κ/2*(d/w) at hz
    push_neg at hz
    rw [← mul_div_assoc,div_lt_iff₀ (Real.exp_pos x)] at hz
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hk]
    linarith only [hz]
  refine (test_bound k hw _).trans ?_
  have hi := pow_le_pow_left₀ (show 0 ≤ d from dist_nonneg) hd 2
  have hl := one_le_pow₀ (n := 2) ha
  change allowance k*(w^2+d^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hi hn,
    mul_le_mul_of_nonneg_left hl (mul_nonneg hn (sq_nonneg w))]

end Projection

end Critical.TwoLoop.Physical
