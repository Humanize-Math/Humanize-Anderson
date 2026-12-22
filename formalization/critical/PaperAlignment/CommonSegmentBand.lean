import PaperAlignment.CommonSegmentConnected
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentBandSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentBandOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

theorem segment_normal_green (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    0 < segmentFree t a m s k ∧ segmentFree t a m s k ≤ t := by
  have hh := refSymbol_pos (segment_norm ha hm hs) k
  have he : segmentFree t a m s k = cutoffGreenSymbol t (refSymbol (segmentAt a m s) k) :=
    (eq_inv_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized ht hh)).symm
  rw [he]
  exact ⟨cutoffGreenSymbol_pos ht hh,cutoffGreenSymbol_le_time hh⟩

theorem Oscillation.segment_sum (h : Oscillation i j w t A B)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (J : Finset I) : (∑ k ∈ J, |segmentVelocity t a m s k*w k|) ≤ ‖a-m‖*shellPrice A B := by
  classical
  let r := t/8
  let c := 8*‖a-m‖*(16/t)*(t^3*B)
  let d := 512*‖a-m‖*A
  let S : Finset I := {direction i j,-direction i j}
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have he (k : I) : |segmentVelocity t a m s k*w k| ≤
      (if k ∈ S then d else 0) + c * Real.exp (-r*frequency k) := by
    by_cases hk : Switched i j k
    · have hk' : k ∈ S := by simpa [S,Switched] using hk
      rw [if_pos hk',abs_mul]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hc (Real.exp_pos _).le))
      exact mul_le_mul ((slope_contract ht
        (refSymbol_pos (segment_norm ha hm hs) k)).trans (hk.cost (a-m))) (h.1 k hk)
        (abs_nonneg _) (by positivity)
    have hk' : k ∉ S := by simpa [S,Switched] using hk
    rw [if_neg hk',zero_add]
    by_cases h₀ : k = 0
    · simp only [h₀,segmentVelocity,symbol_zero,corrSlope,zero_mul,zero_div,abs_zero]
      exact mul_nonneg hc (Real.exp_pos _).le
    have hh : freeHeatSymbol (t/4) (massiveFrequency 1 k) ≤
        Real.exp (-r*frequency k)*Real.exp (-r*frequency k) := by
      rw [freeHeatSymbol,← Real.exp_add,Real.exp_le_exp,
        show massiveFrequency 1 k = 1+frequency k from rfl]
      unfold r
      linarith only [ht]
    have hz : |segmentVelocity t a m s k| ≤ 8*‖a-m‖*cap t k := by
      simpa only [norm_neg] using slopeAt_bound ht (segment_norm ha hm hs) (-(a-m)) k
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans ?_
    unfold cap
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*‖a-m‖*(16/t))) (abs_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.2 k hk h₀) (by positivity : 0 ≤ 8*‖a-m‖*(16/t))) (Real.exp_pos _).le)
    unfold r
    ring
  refine (Finset.sum_le_sum (fun k _ => he k)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hcd : (↑(J.filter (· ∈ S)).card:ℝ) ≤ 2 := by
    have h₁ : (J.filter (· ∈ S)).card ≤ 2 := by
      refine (Finset.card_le_card (show J.filter (· ∈ S) ⊆ S from
        fun k hk => (Finset.mem_filter.mp hk).2)).trans ?_
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast h₁
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; linarith
  refine (add_le_add (mul_le_mul_of_nonneg_right hcd hd)
    (mul_le_mul_of_nonneg_left (Cube.heat_sum.choose_spec.2 hr hr' J) hc)).trans_eq ?_
  unfold c d shellPrice jetPrice r
  field_simp
  ring

variable {V Y : ℝ → I → Ω → ℝ} {C E : ℝ}

theorem Oscillation.segment_charge (h : Oscillation i j w t A B)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : HasSum (fun k => segmentVelocity t a m s k*w k) E) : |E| ≤ ‖a-m‖*shellPrice A B :=
  finite_test hh fun J => (Finset.abs_sum_le_sum_abs _ _).trans (h.segment_sum ht hu ha hm hs hA hB J)

theorem segment_low_charge (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (h : ∀ k, Switched i j k → t*|w k| ≤ R) :
    |cosine (fun k => 2*metricSymbol (-(a-m)) k*segmentFree t a m s k*w k) i j| ≤ ‖a-m‖*(1024*R) := by
  let f := fun k => 2*metricSymbol (-(a-m)) k*segmentFree t a m s k*w k
  have he (k : I) (hk : Switched i j k) : |f k| ≤ ‖a-m‖*(1024*R) := by
    have hh := segment_normal_green ht ha hm hs k
    unfold f
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos hh.1,
      mul_assoc (2 * _),show ‖a-m‖*(1024*R) = 2*(512*‖a-m‖)*R by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hk.cost (a-m)) zero_le_two)
      ((mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)).trans (h k hk))
      (mul_nonneg hh.1.le (abs_nonneg _)) (by positivity)
  have he₀ : f 0 = 0 := by simp [f,symbol_zero]
  change |cosine f i j| ≤ _
  rw [cosine,he₀,zero_sub,abs_div,abs_neg,abs_div,
    abs_of_pos (zero_lt_one.trans_le unit_range.1),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_self (by positivity) unit_range.1).trans ?_
  linarith only [he (direction i j) (Or.inl rfl),he (-direction i j) (Or.inr rfl),
    abs_add_le (f (direction i j)) (f (-direction i j))]

omit [IsProbabilityMeasure μ] in
theorem segment_projected_charge (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hv : ∀ k, Integrable (V s k) μ) (hy : ∀ k, Integrable (Y s k) μ)
    (h : ∀ k, Switched i j k → t*|mean μ (V s) k| ≤ R)
    (hc : |cosine (mean μ (Y s)) i j| ≤ ‖a-m‖*C) :
    |cosine (mean μ (remainder (a-m) (segmentFree t a m) V Y s)) i j| ≤ ‖a-m‖*(1024*R+C) := by
  have he : mean μ (remainder (a-m) (segmentFree t a m) V Y s) =
      fun k => 2*metricSymbol (-(a-m)) k*segmentFree t a m s k*mean μ (V s) k - mean μ (Y s) k := by
    funext k
    unfold mean remainder
    rw [integral_sub ((hv k).const_mul _) (hy k),integral_const_mul]
  rw [he,cosine_difference,mul_add]
  exact (abs_sub _ _).trans (add_le_add (segment_low_charge ht ha hm hs h) hc)

end Critical.LinearFlow.Meter
