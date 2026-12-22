import Critical.JointHighInitialRatio

/-! Initial-layer concentration is needed only below the first
point of the mesh. On the other branch the variable vanishes. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    {A M : ℝ} {X : ℕ → Space Ω → ℝ}

theorem first_paid (hc : 1 ≤ A)
    (hz : ∀ n, (v n).Late → ∀ z, X n z = 0)
    (he : ∀ᶠ n in atTop, ¬ (v n).Late → ∃ Y : Space Ω → ℝ,
      Nonempty (Colored (supply P) (v n).N (a.initialRatio n) A 8 Y) ∧
      ∀ t : ℝ, (supply P).real {z | t < |X n z|} = (supply P).real {z | t < |Y z|}) :
    Alarm.Paid a.visit M X (fun _ => 0) := by
  let J := |Alarm.rate M|+2
  have hj : 0 < J := by unfold J; positivity
  let C := A+20
  have ha := zero_lt_one.trans_le hc
  have hc' : 0 < C := by unfold C; positivity
  let D := Colored.coeff C J
  have hd : 0 < D := Colored.coeff_pos hc' hj
  have hs := (envelope_limit a.large a.initial_limit 7).const_mul (D*(20^4+2))
  rw [mul_zero] at hs
  refine ⟨_,hs,|Alarm.rate M|+1,by linarith only [le_abs_self (Alarm.rate M)],?_⟩
  have hr : |Alarm.rate M|+1 < J := by unfold J; linarith
  filter_upwards [he,a.large.eventually_ge_atTop 1,
    a.large.eventually (eventually_poly_mul_exp_neg_le_exp (C:=4) (p:=0) hr),
    a.large.eventually (Colored.bound (μ:=supply P) hc' hj 8)] with n hn hl ht hpay
  have hu := a.initial_pos n
  by_cases hh : (v n).Late
  · have hs : 0 ≤ D*(20^4+2)*OffBall.envelope (v n).N (a.initialRatio n) 7 := by
      have hh := Real.log_nonneg hl
      have hp := zero_lt_one.trans_le hl
      unfold OffBall.envelope
      positivity
    simp only [zero_add,hz n hh,norm_zero,not_lt.mpr hs,Set.setOf_false,measure_empty,zero_le]
  obtain ⟨Y,⟨b⟩,hy⟩ := hn hh
  have hu' : a.initialRatio n ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (a.initial_le n)
  have hv := a.initial_depth n hh
  have hC : A ≤ C := le_add_of_nonneg_right (by norm_num)
  have hh : 1+|Real.log (a.initialRatio n)| ≤ C*(1+Real.log (v n).N) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le)
      (add_nonneg zero_le_one (Real.log_nonneg hl)))
  have hb := hpay hu hh (b.inflate ha.le hC hl hu)
  rw [Real.rpow_zero,mul_one,← neg_mul (|Alarm.rate M|+1)] at ht
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [zero_add,Real.norm_eq_abs]
  change (supply P).real {z | _ < |X n z|} ≤ _
  rw [hy]
  exact (measureReal_mono (fun _ hu'' => lt_of_le_of_lt (Boot.initial_bound hd.le hl hu hu' hv)
    hu'')).trans (hb.trans ht)

end Journey
end PointCut.Look
end Critical.Shield.Method
