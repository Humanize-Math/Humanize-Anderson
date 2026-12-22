import Critical.AnnulusFreeTile
import FixedMass.PhysicalExponentialTailIntegral

/-! Probability estimates summed over separated spatial cells incur a
fixed constant, uniformly in the even or odd number of cells per axis. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass
local instance whirlDecayGridFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlDecayGridVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 470000

variable {κ t : ℝ} {n : ℕ} [NeZero n]

noncomputable def decayBase := (exists_unitHaar_lintegral_exp_distance_le
  (show (0:ℝ) < 1 by norm_num)).choose

theorem decayBase_nn : 0 ≤ decayBase :=
  (exists_unitHaar_lintegral_exp_distance_le (show (0:ℝ) < 1 by norm_num)).choose_spec.1

def decayVolume (_h : 0 < κ) := decayBase * (κ⁻¹)^4

theorem decayVolume_nn (h : 0 < κ) : 0 ≤ decayVolume h :=
  mul_nonneg decayBase_nn (by positivity)

theorem decayVolume_bound (h : 0 < κ) (ht : 0 < t) (x : UnitTorus) :
    (∫ y : UnitTorus, Real.exp (-κ * (dist x y / t))) ≤ decayVolume h * t^4 := by
  have hc : Continuous (fun y : UnitTorus => Real.exp (-κ * (dist x y / t))) := by fun_prop
  have hi := hc.integrable_of_hasCompactSupport
    (μ:=(volume : Measure UnitTorus)) (HasCompactSupport.of_compactSpace _)
  have he := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => Real.exp_nonneg _)
  have hh := decayVolume_nn h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ decayVolume h*t^4)).mp
  rw [he]
  have hu := (exists_unitHaar_lintegral_exp_distance_le (show (0:ℝ) < 1 by norm_num)).choose_spec.2
    (show 0 < t/κ by positivity) x
  have he (y : UnitTorus) : -(1:ℝ) * (dist x y / (t/κ)) = -κ * (dist x y/t) := by
    field_simp
    exact Or.inl (mul_comm _ _)
  simp_rw [he] at hu
  refine hu.trans_eq ?_
  unfold decayVolume decayBase
  congr 1
  rw [div_eq_mul_inv,mul_pow]
  ring

def decayPrice (h : 0 < κ) := Real.exp (κ/2)*decayVolume h

theorem price_at_scale (ht : 1 ≤ t) (h : 0 < t⁻¹) :
    decayPrice h ≤ (Real.exp 1*decayBase) * t^4 := by
  have hu := inv_le_one_of_one_le₀ ht
  rw [decayPrice,decayVolume,inv_inv,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hu]))
    (mul_nonneg decayBase_nn (by positivity))

theorem decayPrice_nn (h : 0 < κ) : 0 ≤ decayPrice h :=
  mul_nonneg (Real.exp_pos _).le (decayVolume_nn h)

def separation (x : UnitTorus) (i j : Cell n) := dist (tile x i) (tile x j) / (1/(n:ℝ))

theorem separated_sum (h : 0 < κ) (x : UnitTorus) (i : Cell n) :
    (∑ j, Real.exp (-κ * separation x i j)) ≤ decayPrice h := by
  let t := 1/(n:ℝ)
  let V (y : UnitTorus) := Real.exp (-κ * (dist (tile x i) y/t))
  let S (j : Cell n) := ball (tile x j) (t/2)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := div_le_self zero_le_one (by exact_mod_cast NeZero.pos n)
  have hm (j : Cell n) : MeasurableSet (S j) := measurableSet_ball
  have hv (j : Cell n) : (volume : Measure UnitTorus).real (S j) = t^4 := by
    rw [show S j = ball (tile x j) (t/2) by rfl,Seed.ball_small _ (by positivity)
      (by linarith only [hu])]
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have he (j : Cell n) (y : UnitTorus) (hy : y ∈ S j) :
      Real.exp (-κ * separation x i j) ≤ Real.exp (κ/2)*V y := by
    have hc : dist (tile x i) y ≤ dist (tile x i) (tile x j)+t/2 := by
      refine (dist_triangle _ _ _).trans (add_le_add le_rfl ?_)
      rw [dist_comm]; exact (mem_ball.mp hy).le
    unfold V
    rw [← Real.exp_add,Real.exp_le_exp]
    have hb : dist (tile x i) y / t ≤ separation x i j + 1/2 := by
      refine (div_le_div_of_nonneg_right hc ht.le).trans_eq ?_
      change _ = dist (tile x i) (tile x j)/t + _
      rw [add_div,div_right_comm t,div_self ht.ne']
    linarith only [mul_le_mul_of_nonneg_left hb h.le]
  have hi : Integrable V :=
    (show Continuous V by unfold V; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf := hi.const_mul (Real.exp (κ/2))
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Cell n))) S := by
    intro j _ k _ hj
    exact ball_disjoint_ball ((le_of_eq (add_halves t)).trans (tile_far x j k hj))
  apply le_of_mul_le_mul_right _ (pow_pos ht 4)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j : Cell n, ∫ y in S j, Real.exp (κ/2)*V y := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hc : IntegrableOn (fun _ => Real.exp (-κ * separation x i j)) (S j) volume :=
        (integrable_const _).integrableOn
      rw [mul_comm,← hv j,← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on hc hf.integrableOn (hm j) (he j)
    _ = ∫ y in ⋃ j ∈ (Finset.univ : Finset (Cell n)), S j, Real.exp (κ/2)*V y := by
      rw [integral_finset_biUnion _ (fun j _ => hm j) hd (fun _ _ => hf.integrableOn)]
    _ ≤ ∫ y, Real.exp (κ/2)*V y := by
      exact setIntegral_le_integral hf (.of_forall fun _ => mul_nonneg
        (Real.exp_pos _).le (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [integral_const_mul,decayPrice,mul_assoc]
      exact mul_le_mul_of_nonneg_left (decayVolume_bound h ht _) (Real.exp_pos _).le

end Critical.Tangent.FreeSum
