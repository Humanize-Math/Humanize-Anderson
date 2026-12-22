import Critical.LoopScaleAverage

/-! The two endpoints and the short initial piece are bounded at
the improved order T⁻¹, where T is the square of the scale ratio. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
def edgePrice (m : UnitTorusMollifier) :=
  (2/normal *span m)*(1 + m.bound*(4*Real.pi)^2)

theorem edge_nonneg : 0 ≤ edgePrice m := by
  have hn := normal_pos
  have hs := span_nonneg m
  have hb := density_bound m
  unfold edgePrice
  positivity

theorem edge_cost (ht : 0 < T) (hd : Short d) :
    |primitive m d T - primitive m d T⁻¹| ≤ edgePrice m / T := by
  have hi : weight m T ≤ 1/T := by
    refine (integral_mono (integrable_weight m ht) ((density_int m).mul_const (1/T))
      (fun x => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (exp_bound ht x) ht.le) (m.nonneg x))).trans_eq ?_
    rw [integral_mul_const,m.mass,one_mul]
  have hn := normal_pos
  have hs := span_nonneg m
  have hc : 0 ≤ 2/normal *span m := by positivity
  refine (abs_sub _ _).trans ((add_le_add
    ((primitive_bound m ht hd).trans (mul_le_mul_of_nonneg_left hi hc))
    ((primitive_bound m (inv_pos.mpr ht) hd).trans
      (mul_le_mul_of_nonneg_left (weight_upper m (inv_pos.mpr ht)) hc))).trans_eq ?_)
  unfold edgePrice
  ring

def price (m : UnitTorusMollifier) (C : ℝ) :=
  8192*C + spatialBill (pair m) + edgePrice (pair m)

theorem price_pos (hc : 0 < C) : 0 < price m C :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity)
    (bill_nonneg _)) (edge_nonneg _)

theorem cancel (hL : 0 < L) (hx : (pair m).radius ≤ L/2)
    (hT : 1 ≤ T) (hu : T^2 ≤ L) (hd : Short d)
    (hc : 0 < C) (hi : Summable (fun k => |change m L⁻¹ k|))
    (hb : ∑' k, |change m L⁻¹ k| ≤ L^4*C) :
    |readJet m L⁻¹ (L⁻¹^2*T) 1 d| ≤ price m C/T := by
  have hp := zero_lt_one.trans_le hT
  have hl := inv_pos.mpr hp
  have h₀ : T⁻¹ ≤ T := (inv_le_one_of_one_le₀ hT).trans hT
  have hu' : T ≤ L^2 := by
    have htL : T ≤ L := by nlinarith only [hT,hu]
    exact htL.trans (by nlinarith only [hT,htL])
  obtain ⟨hf,he⟩ := instant_interval m hp hd hi
  have hh : IntervalIntegrable (instant m L d) volume T⁻¹ T := by
    refine hf.mono_set ?_
    rw [uIcc_of_le h₀,uIcc_of_le hp.le]
    exact Icc_subset_Icc hl.le le_rfl
  have ha : |∫ t in (0:ℝ)..T⁻¹, instant m L d t| ≤ 8192*C/T := by
    rw [div_eq_mul_inv]
    exact integrate hl.le (fun t hz => (instant_price m hL hz.1 hd hi hb).trans
      (mul_le_of_le_one_right (by positivity) (hz.2.trans (inv_le_one_of_one_le₀ hT))))
  have hr : (spatialBill (pair m)*T^2/L^2)*T ≤ spatialBill (pair m)/T := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
    exact (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg T) hu 2) (bill_nonneg (pair m))])
  have hg := (average_error m hL hx hT hu' hd hi).trans hr
  rw [← he,← intervalIntegral.integral_add_adjacent_intervals
    (instant_interval m hl hd hi).1 hh,price,add_div,add_div]
  have hz := edge_cost (pair m) hp hd
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp ha,abs_le.mp hz]

end Critical.TwoLoop.Return.Difference
