import Critical.FastThetaToken

noncomputable section
namespace Critical.LinearFlow.Meter.Trace
open Set MeasureTheory Filter Topology PAM4D FixedMass Shield.Alarm.Mass
open scoped FixedMass
local instance fastThetaEdgesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
local notation "I" => Grid 4
variable {s t x y A B : ℝ} {a L : Coordinates.Kinetic}

def interior (J : Token) (t : ℝ) (k : I) := ∫ u in Ioc (1:ℝ) 2, 2*t^2*term J (u*t) k

def exterior (J : Token) (t : ℝ) (k : I) := 2*t*cutoffGreenSymbol t 1*term J t k

theorem interior_none (ht : 0 < t) (k : I) :
    interior none t k = 2*t*freeHeatSymbol t (massiveFrequency 1 k) *
      cutoffGreenSymbol t (massiveFrequency 1 k) := by
  let p := massiveFrequency 1 k
  have hp := massiveFrequency_pos zero_lt_one k
  rw [interior,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_const_mul]
  have h (u : ℝ) : freeHeatSymbol (u*t) p = Real.exp ((-t*p)*u) := by
    unfold freeHeatSymbol
    congr 1
    ring
  change 2*t^2*(∫ u in (1:ℝ)..2, freeHeatSymbol (u*t) p) =
    2*t * freeHeatSymbol t p * cutoffGreenSymbol t p
  simp_rw [h]
  apply mul_left_cancel₀ (show -t*p ≠ 0 from mul_ne_zero (neg_ne_zero.mpr ht.ne') hp.ne')
  rw [mul_left_comm,intervalIntegral.mul_integral_comp_mul_left,integral_exp,mul_one,
    mul_two,Real.exp_add,cutoffGreenSymbol,freeHeatSymbol]
  field_simp
  ring

variable (J : Token)

theorem slice (ht : 0 < t) : Block 1 2 (fun u k => 2*t^2*term J (u*t) k) := by
  obtain ⟨U,hu,_,hh⟩ := uniform_term J ht (show 0 < 2*t by positivity)
  have he : Block 1 2 (fun u k => term J (u*t) k) := by
    refine ⟨fun k => (term_cont J k).comp (continuous_id.mul continuous_const),U,hu,
      fun k u hu => hh k (u*t) ?_⟩
    exact ⟨le_mul_of_one_le_left ht.le hu.1,mul_le_mul_of_nonneg_right hu.2 ht.le⟩
  exact he.times _

theorem interior_block (hs : 0 < s) (ht : 0 < t) : Block s t (interior J) := by
  obtain ⟨U,hu,h₀,hh⟩ := uniform_term J hs (show 0 < 2*t by positivity)
  constructor
  · intro k
    unfold interior
    simp_rw [← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u r => 2*u^2*term J (r*u) k)
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => 2*p.1^2)).mul
      ((term_cont J k).comp (continuous_snd.mul continuous_fst))
  refine ⟨_,hu.mul_left (2*t^2),fun k u h => ?_⟩
  have hp := hs.trans_le h.1
  refine (norm_integral_le_of_norm_le_const (C := 2*t^2*U k) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*u^2)]
    exact mul_le_mul (by gcongr; exact h.2) (hh k (r*u) ⟨h.1.trans
      (le_mul_of_one_le_left hp.le hr.1.le),mul_le_mul hr.2 h.2 hp.le (by norm_num)⟩)
        (norm_nonneg _) (by positivity)
  norm_num [measureReal_def,Real.volume_Ioc]

theorem exterior_block (hs : 0 < s) (ht : 0 < t) : Block s t (exterior J) := by
  obtain ⟨U,hu,_,hh⟩ := uniform_term J hs ht
  constructor
  · exact fun k => (by unfold cutoffGreenSymbol freeHeatSymbol; fun_prop :
      Continuous (fun t => 2*t*cutoffGreenSymbol t 1)).mul (term_cont J k)
  refine ⟨_,hu.mul_left (2*t*t),fun k u h => ?_⟩
  have hp := hs.trans_le h.1
  have hc := cutoffGreenSymbol_pos hp zero_lt_one
  rw [exterior,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*u*cutoffGreenSymbol u 1)]
  refine mul_le_mul ?_ (hh k u h) (norm_nonneg _) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.2 (by norm_num))
    ((cutoffGreenSymbol_le_time zero_lt_one).trans h.2) hc.le (by positivity)

end Critical.LinearFlow.Meter.Trace
