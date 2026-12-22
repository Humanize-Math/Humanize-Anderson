import Critical.JointScanFirstCells
import Critical.AlarmIncrementPaid

/-! The selection threshold of the initial quadratic correction
vanishes, even with arbitrarily large fixed exponential speed. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 178000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

variable {T A M : ℝ}

theorem initial_bound {l u D : ℝ} (hd : 0 ≤ D) (hl : 1 ≤ l) (hu : 0 < u) (hu' : u ≤ 1)
    (hh : 1+|Real.log u| ≤ 20*(1+Real.log l)) :
    price D l u ≤ D*(20^4+2)*envelope l u 7 := by
  have hp := Real.log_nonneg hl
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log u|) hh 4
  have h₀ : (1+|Real.log u|)^4*(1/Real.sqrt l*(1+Real.log l)^8) ≤
      20^4*((1+Real.log l)^12/Real.sqrt l) :=
    (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/Real.sqrt l*(1+Real.log l)^8)).trans_eq
      (by ring)
  have h₁ : u^3 ≤ (1+|Real.log u|)^4*u^2 :=
    (pow_le_pow_of_le_one hu.le hu' (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp)))
  simp only [price,nonlinearIncrementThreshold,one_pow,one_mul,Real.log_one,abs_zero,add_zero,
    envelope,show 7+5=12 from rfl, mul_assoc D]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have h₂ : 0 ≤ (1+Real.log l)^12/Real.sqrt l := by positivity
  have h₃ : 0 ≤ u^2*(1+|Real.log u|)^4 := by positivity
  linarith only [h₀,h₁,h₂,h₃]

theorem limit_paid {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {X : ℕ → Space Ω → ℝ} (t : Timing v) (hlen : Tendsto (length v) atTop atTop)
    (hmic : ∀ n, (v n).site.microscopic)
    (hc : 1 ≤ A)
    (he : ∀ᶠ n in atTop, ∃ Y : Space Ω → ℝ,
      Nonempty (Colored (supply P) (length v n) (ratio (v n)) A 8 Y) ∧
      ∀ t : ℝ, (supply P).real {z | t < |X n z|} = (supply P).real {z | t < |Y z|}) :
    Paid v M X (fun _ => 0) := by
  let J := |rate M| + 2
  have hj : 0 < J := by unfold J; positivity
  let C := A+20
  have ha := zero_lt_one.trans_le hc
  have hc' : 0 < C := by unfold C; positivity
  let D := Colored.coeff C J
  have hd : 0 < D := Colored.coeff_pos hc' hj
  have hs := (envelope_limit hlen (ratio_limit t) 7).const_mul (D*(20^4+2))
  rw [mul_zero] at hs
  refine ⟨_,hs,|rate M|+1,by linarith only [le_abs_self (rate M)],?_⟩
  have hr : |rate M|+1 < J := by unfold J; linarith
  filter_upwards [he,hlen.eventually_ge_atTop 1,
    hlen.eventually (eventually_poly_mul_exp_neg_le_exp (C:=4) (p:=0) hr),
    hlen.eventually (Colored.bound (μ:=supply P) hc' hj 8)] with n hn hl ht hpay
  obtain ⟨Y,⟨a⟩,hy⟩ := hn
  have hu := ratio_pos (v n)
  have hu' : ratio (v n) ≤ 1 := (div_le_one (v n).radius_pos).mpr
    ((Real.exp_le_exp.mpr (earlier (v n) 0)).trans (Scan.top_le (v := v n) 0))
  have hv : 1+|Real.log (ratio (v n))| ≤ 20*(1+Real.log (length v n)) :=
    (Scan.Base.micro (hmic n)).depth
  have hC : A ≤ C := le_add_of_nonneg_right (by norm_num)
  have hh : 1+|Real.log (ratio (v n))| ≤ C*(1+Real.log (length v n)) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le)
      (add_nonneg zero_le_one (Real.log_nonneg hl)))
  have hb := hpay hu hh (a.inflate ha.le hC hl hu)
  rw [Real.rpow_zero,mul_one,← neg_mul (|rate M|+1)] at ht
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [zero_add,Real.norm_eq_abs]
  change (supply P).real {z | _ < |X n z|} ≤ _
  rw [hy]
  exact (measureReal_mono (fun _ hu'' => lt_of_le_of_lt (initial_bound hd.le hl hu hu' hv)
    hu'')).trans (hb.trans ht)

end Critical.Shield.Alarm.OffBall.Source.Boot
