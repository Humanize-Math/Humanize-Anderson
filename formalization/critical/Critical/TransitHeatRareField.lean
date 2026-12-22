import Critical.MeterScaleField

/-! Quadratic scale increments on an arbitrary exceptional set. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Box
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance transitHeatRareFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

private theorem rare_mean {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    {t : ℝ} (ht : 1 ≤ t) (hP : P univ ≤ ENNReal.ofReal (Real.exp (-2*t)))
    (htail : ∀ x : ℝ, 1 ≤ x → P {ω | x < f ω} ≤ ENNReal.ofReal (1026*Real.exp (-(2*x)))) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ 1026*Real.exp (-t) := by
  let A := 1026*Real.exp (-t)
  have ha : 0 < A := by unfold A; positivity
  have hb (x : ℝ) : P {ω | x < f ω} ≤ ENNReal.ofReal (A*Real.exp (-x)) := by
    unfold A
    rw [mul_assoc, ← Real.exp_add]
    rcases le_total x t with hx|hx
    · refine (measure_mono (subset_univ _)).trans (hP.trans (ENNReal.ofReal_le_ofReal ?_))
      refine (Real.exp_le_exp.mpr (by linarith only [hx] : -2*t ≤ -t + -x)).trans ?_
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
    refine (htail x (ht.trans hx)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hx])) (by norm_num)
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

theorem field_rare : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ}, 0 < a → ∀ {R : ℝ},
    0 < R → R ≤ 1 → ∀ {u v : Range a}, Fits R u → Fits R v → ∀ {μ : Measure Ω}, μ ≤ P →
    ∀ {t : ℝ}, 1 ≤ t → μ univ ≤ ENNReal.ofReal (Real.exp (-2*t)) →
    Integrable (fun ω => ‖φ.sample W u ω - φ.sample W v ω‖^2) μ ∧
      (∫ ω, ‖φ.sample W u ω - φ.sample W v ω‖^2 ∂μ) ≤
        K*R⁻¹^12 * dist u v ^ 2 * Real.exp (-t) := by
  obtain ⟨K,hK,h⟩ := field_tail φ W
  refine ⟨2*K^2*1026,by positivity,?_⟩
  intro a ha R hr hr' u v h₀ h₀' μ hμ t ht hm
  by_cases huv : u = v
  · subst v
    simp
  let d := K*R⁻¹^6*dist u v
  have hd : 0 < d := mul_pos (by positivity) (dist_pos.mpr huv)
  let f (ω) := (‖φ.sample W u ω - φ.sample W v ω‖/d)^2/2
  have hf : Measurable f :=
    ((((φ.measurable_sample W u).sub (φ.measurable_sample W v)).norm.div_const _).pow_const _).div_const _
  have hx (x : ℝ) (hx : 1 ≤ x) : μ {ω | x < f ω} ≤ ENNReal.ofReal (1026*Real.exp (-(2*x))) := by
    have hh := h ha hr hr' h₀ h₀' huv (Real.sqrt (2*x)) (Real.le_sqrt_of_sq_le (by linarith))
    rw [Real.sq_sqrt (by linarith only [hx])] at hh
    refine le_trans (hμ _) (le_trans (measure_mono ?_) hh)
    intro ω hω
    change d * Real.sqrt (2*x) < _
    rw [mul_comm d,← lt_div_iff₀ hd]
    apply lt_of_not_ge
    intro hl
    have hb := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hd.le) hl 2
    rw [Real.sq_sqrt (by linarith only [hx])] at hb
    exact not_le_of_gt (show x < f ω from hω) (by unfold f; linarith only [hb])
  obtain ⟨hi,hb⟩ := rare_mean hf (fun ω => by unfold f; positivity) ht hm hx
  have he : (fun ω => ‖φ.sample W u ω - φ.sample W v ω‖^2) = fun ω => (2*d^2)*f ω :=
    funext fun ω => (by unfold f; field_simp; ring)
  rw [he,integral_const_mul]
  exact ⟨hi.const_mul _,(mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*d^2)).trans_eq
    (by unfold d; ring)⟩

end Critical.Shield.RollingNoise.Box
