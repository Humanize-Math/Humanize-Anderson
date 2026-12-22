import PaperAlignment.MajSeries

/-! Adding the mean of each local summand retains its own ball.
This gives the factor two for centered vector-valued observations. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))

def plusMean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (F : Pieces.Tape → ℝ) (x : Pieces.Tape) := F x + ∫ z, F z ∂tapeLaw W

theorem mean_cost (hp : 1 ≤ p) (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ p) μ) :
    Integrable (fun x => plusMean W F x ^ p) μ ∧
    moment μ p (plusMean W F) ≤ 2*moment μ p F := by
  let c := ∫ z, F z ∂μ
  have hc : 0 ≤ c := integral_nonneg hn
  have hp' := zero_lt_one.trans_le hp
  have hm' : Measurable (plusMean W F) := hm.add measurable_const
  have hn' (x) : 0 ≤ plusMean W F x := add_nonneg (hn _) hc
  have hg := mem hp' hm hn hi
  have h₀ : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨h₀⟩
  have hh : MemLp (plusMean W F) (ENNReal.ofReal p) μ := hg.add (memLp_const c)
  have he := (integrable_norm_rpow_iff hm'.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top).mpr hh
  simp only [Real.norm_of_nonneg (hn' _),ENNReal.toReal_ofReal hp'.le] at he
  refine ⟨he,?_⟩
  have hs : eLpNorm (plusMean W F) (ENNReal.ofReal p) μ ≤
      eLpNorm F (ENNReal.ofReal p) μ + eLpNorm (fun _ => c) (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hm.aestronglyMeasurable aestronglyMeasurable_const h₀
  rw [moment_norm hp' hm' hn' he,moment_norm hp' hm hn hi,eLpNorm_const' c
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,
    measure_univ,ENNReal.one_rpow,mul_one,←ofReal_norm_eq_enorm,Real.norm_of_nonneg hc,
    ←ENNReal.ofReal_add (moment_nonneg hn) hc,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (moment_nonneg hn) hc)] at hs
  rw [two_mul]
  exact hs.trans (add_le_add le_rfl (moment_mean hp hm hn hi).2)

theorem BallSeries.plus (h : BallSeries W π ρ p F a b r Y R) (hp : 2 ≤ p) :
    BallSeries W π ρ p (plusMean W F) (2*a) (2*b) (2*r)
      (fun t => plusMean W (Y t)) (plusMean W R) := by
  have hp' : 1 ≤ p := by linarith
  have hf (t) : Measurable (Y t) := h.joint.comp measurable_prodMk_left
  have he (t : Λ) := mean_cost hp' (hf t) (h.nonneg t) (h.first t)
  have he' (t : Λ) := mean_cost (by linarith : 1 ≤ 2*p) (hf t) (h.nonneg t) (h.second t)
  have hr := mean_cost hp' h.error h.error_nn h.error_int
  let Z (t : Λ) := plusMean W (Y t)
  have hm : Measurable (Function.uncurry Z) :=
    h.joint.add (h.joint.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hn (t : Λ) (x) : 0 ≤ Z t x := add_nonneg (h.nonneg t _) (integral_nonneg (h.nonneg t))
  have hi {q : ℝ} (hi : Integrable (fun t => moment μ q (Y t)) π)
      (hl : ∀ t, moment μ q (Z t) ≤ 2*moment μ q (Y t)) :
      Integrable (fun t => moment μ q (Z t)) π ∧
      (∫ t, moment μ q (Z t) ∂π) ≤ 2*∫ t, moment μ q (Y t) ∂π := by
    have hh := hi.const_mul (2:ℝ)
    have hu : Integrable (fun t => moment μ q (Z t)) π := by
      refine hh.mono' (moment_meas q hm).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (moment_nonneg (hn t))]
      exact hl _
    exact ⟨hu,(integral_mono hu hh hl).trans_eq (integral_const_mul _ _)⟩
  have ha := hi h.int_a (fun t => (he t).2)
  have hb := hi h.int_b (fun t => (he' t).2)
  refine ⟨h.measured.add measurable_const,fun _ => add_nonneg (h.positive _)
    (integral_nonneg h.positive),hm,hn,?_,fun t => (he t).1,fun t => (he' t).1,
    h.error.add measurable_const,fun _ => add_nonneg (h.error_nn _) (integral_nonneg h.error_nn),
    hr.1,ha.1,hb.1,ha.2.trans (by gcongr; exact h.bound_a),hb.2.trans (by gcongr; exact h.bound_b),
    hr.2.trans (by gcongr; exact h.bound_r),?_⟩
  · intro t
    obtain ⟨u,hu⟩ := h.ball t
    exact ⟨u,fun x y h => congrArg (· + _) (hu x y h)⟩
  have hY := sections hp' h.joint h.nonneg h.first h.int_a
  have hiF := (moment_mean hp' h.measured h.positive (h.power hp)).1
  have hiR := (moment_mean hp' h.error h.error_nn h.error_int).1
  have hh := integral_mono_ae hiF (hY.integral_prod_right.add hiR) h.major
  simp only [Pi.add_apply] at hh
  rw [integral_add hY.integral_prod_right hiR,←integral_prod_symm _ hY,integral_prod _ hY] at hh
  filter_upwards [h.major,hY.prod_left_ae] with z hz hi
  unfold plusMean
  have h₁ : Integrable (fun t => Y t z) π := hi
  have h₂ : Integrable (fun t => ∫ x, Y t x ∂μ) π := hY.integral_prod_left
  rw [integral_add h₁ h₂,add_add_add_comm]
  exact add_le_add hz hh

#print axioms BallSeries.plus
end Critical.Majorant