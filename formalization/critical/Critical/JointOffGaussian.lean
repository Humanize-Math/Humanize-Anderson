import Critical.JointOffMask

/-! Gaussian tails for translated initial tests. In particular a
discarded part with vanishing squared norm has arbitrarily high price. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

def shifted (i : Cutoff) (z : UnitTorus) (f : C(UnitTorus,ℝ)) (ω : Space Ω) :=
  rawTest (coupling i.strength i.ε) f (Record.Point.translateField z
    (Resampling.field φ (Seed.copy W 0) i ω))

theorem shifted_sub (i : Cutoff) (z : UnitTorus) (f g : C(UnitTorus,ℝ)) (ω : Space Ω) :
    shifted W φ i z (f-g) ω = shifted W φ i z f ω - shifted W φ i z g ω := by
  let u := Record.Point.translateField z (Resampling.field φ (Seed.copy W 0) i ω)
  have hi (a : C(UnitTorus,ℝ)) : Integrable (fun x => a x * (u x).re) :=
    (a.continuous.mul (Complex.continuous_re.comp u.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [shifted,rawTest,ContinuousMap.sub_apply,sub_mul]
  rw [integral_sub (hi f) (hi g),mul_sub]

theorem shifted_bound (i : Cutoff) (z : UnitTorus) (f : C(UnitTorus,ℝ)) (θ : ℝ) :
    let X := shifted W φ i z f
    Integrable (fun ω => Real.exp ((θ*i.length)*X ω)) (supply P) ∧
      Real.log (mgf X (supply P) (θ*i.length))/i.length ≤
        θ^2/2 * i.strength^2 * energy f := by
  let Φ := Resampling.field φ (Seed.copy W 0) i
  let μ := supply P
  have hm : Measurable Φ := Resampling.field_measurable _ _ _
  have hp : MeasurePreserving (Record.Point.translateField z) (μ.map Φ) (μ.map Φ) := by
    have hl : μ.map Φ = (Seed.product P : Measure (ℕ → Ω)).map
        (φ.sample (Seed.copy W 0) i.ε) := Resampling.field_law _ _ _
    rw [hl]
    exact φ.measurePreserving_sample_translate (Seed.copy W 0) i.positive z
  have hh : IdentDistrib Φ (Record.Point.translateField z ∘ Φ) μ μ :=
    ⟨hm.aemeasurable,(hp.measurable.comp hm).aemeasurable,
      (MeasurePreserving.comp hp (show MeasurePreserving Φ μ (μ.map Φ) from ⟨hm,rfl⟩)).map_eq.symm⟩
  let T (u : FieldSample) := Real.exp ((θ*i.length)*rawTest (coupling i.strength i.ε) f u)
  have ht := hh.comp (u := T) (measurable_const.mul (rawTest_measurable _ _)).exp
  have hv := raw_combination φ (Seed.copy W 0) i (fun _ : Unit => (1:ℝ)) (fun _ => f) θ
  simp only [Fintype.sum_unique,one_mul,one_smul] at hv
  intro X
  refine ⟨ht.integrable_snd hv.1,?_⟩
  have he : mgf X (supply P) (θ*i.length) =
      mgf (raw φ (Seed.copy W 0) i f) (supply P) (θ*i.length) := ht.integral_eq.symm
  rw [he]
  have hF := φ.norm_integral_smul_test_le i.positive f
  exact hv.2.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2)
    (show 0 ≤ θ^2/2*i.strength^2 by positivity))

theorem shifted_cheap {H a S : ℝ} (hH : 0 ≤ H) (hS : 0 ≤ S)
    (ha : Real.sqrt (2*H*S) < a) {i : ℕ → Cutoff}
    (hl : Tendsto (fun n => (i n).length) atTop atTop)
    (z : ℕ → UnitTorus) (f : ℕ → C(UnitTorus,ℝ))
    (hf : ∀ b : ℝ, S < b → ∀ᶠ n in atTop, (i n).strength^2 * energy (f n) ≤ b) :
    Cheap (supply P) (fun n => (i n).length) H
      (fun n => {ω | a < |shifted W φ (i n) (z n) (f n) ω|}) := by
  let X n := shifted W φ (i n) (z n) (f n)
  have hm (θ η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      mgf (X n) (supply P) (θ*(i n).length) ≤ Real.exp ((θ^2*S/2+η)*(i n).length) := by
    have hq : 0 < θ^2+1 := by positivity
    filter_upwards [hf (S+η/(θ^2+1)) (lt_add_of_pos_right _ (by positivity))] with n hn
    obtain ⟨hi,hg⟩ := shifted_bound W φ (i n) (z n) (f n) θ
    refine (Real.log_le_iff_le_exp (mgf_pos hi)).mp
      ((div_le_iff₀ (i n).length_pos).mp (hg.trans ?_))
    rw [mul_assoc]
    have hm := (le_div_iff₀ hq).mp (show (i n).strength^2 * energy (f n) - S ≤ η/(θ^2+1) by
      linarith only [hn])
    by_cases h : (i n).strength^2 * energy (f n) ≤ S
    · nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg θ),hη]
    nlinarith only [hm,h,hη]
  obtain ⟨b,hb,ht⟩ := eventually_twoSided_exponent_gt_cost (fun _ => supply P)
    (fun n => (i n).length) hl X hH hS ha (fun n θ => (shifted_bound W φ _ _ _ θ).1) hm
  refine ⟨b,hb,?_⟩
  filter_upwards [ht] with n hn
  have hsub : {ω | a < |X n ω|} ⊆ {ω | a ≤ |X n ω|} := fun ω h => (show a < |X n ω| from h).le
  refine (measureReal_mono (μ := supply P) hsub).trans ?_
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hn

end Critical.Shield.Alarm.OffBall


