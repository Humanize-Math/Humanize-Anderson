import Critical.MeterTail

/-! Quadratic control of scale secants of the underlying field. -/
noncomputable section
namespace Critical.Shield.RollingNoise
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem exponential_mean {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (ht : ∀ x : ℝ, 1 ≤ x → P {ω | x < f ω} ≤ ENNReal.ofReal (1026*Real.exp (-x))) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ 1026*Real.exp 1 := by
  let A := 1026*Real.exp 1
  have ha : 0 < A := by unfold A; positivity
  have hb (x : ℝ) : P {ω | x < f ω} ≤ ENNReal.ofReal (A*Real.exp (-x)) := by
    rcases le_total x 1 with hx|hx
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold A
      rw [mul_assoc,← Real.exp_add]
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (Real.one_le_exp_iff.mpr (by linarith only [hx]))
    refine (ht x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : 1026 ≤ A :=
      le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr zero_le_one)
    exact mul_le_mul hs
      le_rfl (Real.exp_pos _).le ha.le
  have hi : IntegrableOn (fun x : ℝ => A*Real.exp (-x)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul A
  have hh : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤
      ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (A*Real.exp (-x)) := by
    rw [lintegral_eq_lintegral_meas_lt P (.of_forall hn) hf.aemeasurable]
    exact lintegral_mono hb
  refine ⟨⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr
    (hh.trans_lt hi.lintegral_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hn) hf.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hi.lintegral_lt_top.ne hh).trans_eq ?_
  rw [← integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ => A*Real.exp (-x))
    (.of_forall fun x => mul_nonneg ha.le (Real.exp_pos _).le) hi.aestronglyMeasurable,
    integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

include ha in
theorem field_square : ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : Range a),
    Integrable (fun ω => ‖φ.sample W u ω - φ.sample W v ω‖^2) P ∧
      (∫ ω, ‖φ.sample W u ω - φ.sample W v ω‖^2 ∂P) ≤ K * dist u v ^ 2 := by
  obtain ⟨K,hK,h⟩ := field_tail φ ha W
  refine ⟨K^2*(1026*Real.exp 1),by positivity,?_⟩
  intro u v
  by_cases huv : u = v
  · subst v
    simp
  let d := K*dist u v
  have hd : 0 < d := mul_pos hK (dist_pos.mpr huv)
  let f (ω) := (‖φ.sample W u ω - φ.sample W v ω‖/d)^2
  have hf : Measurable f :=
    (((φ.measurable_sample W u).sub (φ.measurable_sample W v)).norm.div_const _).pow_const _
  have ht (x : ℝ) (hx : 1 ≤ x) : P {ω | x < f ω} ≤ ENNReal.ofReal (1026*Real.exp (-x)) := by
    have hh := h u v huv (Real.sqrt x) (Real.le_sqrt_of_sq_le (by simpa using hx))
    rw [Real.sq_sqrt (zero_le_one.trans hx)] at hh
    refine le_trans (measure_mono ?_) hh
    intro ω hω
    change d * Real.sqrt x < _
    rw [mul_comm d,← lt_div_iff₀ hd]
    apply lt_of_not_ge
    intro hl
    have hb := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hd.le) hl 2
    rw [Real.sq_sqrt (zero_le_one.trans hx)] at hb
    exact not_le_of_gt (show x < f ω from hω) hb
  obtain ⟨hi,hb⟩ := exponential_mean hf (fun ω => sq_nonneg _) ht
  have he : (fun ω => ‖φ.sample W u ω - φ.sample W v ω‖^2) = fun ω => d^2*f ω :=
    funext fun ω => (by unfold f; field_simp)
  rw [he,integral_const_mul]
  exact ⟨hi.const_mul _,(mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
    (by unfold d; ring)⟩

end Critical.Shield.RollingNoise
