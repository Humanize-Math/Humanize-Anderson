import Critical.MeterScaleProjection
import Critical.MeterSquare
import PAM4D.NoiseCells
import PAM4D.NoiseLinear

/-! Gaussian chaining on a unit cube controls the supremum of a
difference of fields uniformly over a compact scale interval. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Box
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)

private theorem projection (x y : Coordinates 4) :
    dist (torusProjection4 1 x) (torusProjection4 1 y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← torusProjection4_sub]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  exact (show ‖torusProjection4 1 (x-y) j‖ ≤ ‖(x-y) j‖ from
    QuotientAddGroup.norm_mk_le_norm).trans (norm_le_pi_norm _ _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

theorem field_tail : ∃ K : ℝ, 0 < K ∧ ∀ {a : ℝ}, 0 < a → ∀ {R : ℝ},
    0 < R → R ≤ 1 → ∀ {u v : Range a}, Fits R u → Fits R v → u ≠ v →
    ∀ x : ℝ, 1 ≤ x →
    P {ω | K*R⁻¹^6*dist u v*x < ‖φ.sample W u ω - φ.sample W v ω‖} ≤
      ENNReal.ofReal (1026*Real.exp (-(x^2))) := by
  obtain ⟨A,hA,h₁⟩ := single_test φ
  obtain ⟨B,hB,h₂⟩ := mixed_test φ
  let L := A+3*B+1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨66*L,by positivity,?_⟩
  intro a ha R hr hr' u v h₀ h₀' huv x hx
  let S := L*R⁻¹^6*dist u v
  have hS : 0 < S := mul_pos (by positivity) (dist_pos.mpr huv)
  let proj := torusProjection4 1
  let Y (z : Coordinates 4) := test φ ha (u,proj z) - test φ ha (v,proj z)
  let X (z : Coordinates 4) (ω : Ω) :=
    (φ.sample W u ω (proj z)).re - (φ.sample W v ω (proj z)).re
  have he (z) : X z =ᵐ[P] W.evaluate (Y z) := by
    refine EventuallyEq.trans ?_ (W.ae_evaluate_sub _ _)
    filter_upwards [φ.sample_ae W (ha.trans_le u.property.1) (proj z),
      φ.sample_ae W (ha.trans_le v.property.1) (proj z)] with ω hu hv
    unfold X
    rw [hu,hv,Complex.ofReal_re,Complex.ofReal_re]
    rfl
  have hp : Continuous proj :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hc (ω : Ω) : Continuous (fun z => X z ω) :=
    (Complex.continuous_re.comp ((φ.sample W u ω).continuous.comp hp)).sub
      (Complex.continuous_re.comp ((φ.sample W v ω).continuous.comp hp))
  have hb (z) : ‖Y z‖ ≤ S := by
    apply (h₁ ha hr hr' h₀ h₀' (proj z)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold L; linarith only [hB]) (by positivity)) dist_nonneg
  have hd (z w) (_ : dist z w < 3*(1:ℝ)) : ‖Y z - Y w‖ ≤ S/(3*1) * dist z w := by
    apply (h₂ ha hr h₀ h₀' (proj z) (proj w)).trans
    refine mul_le_mul ?_ (projection _ _) dist_nonneg (by positivity)
    rw [le_div_iff₀ (by norm_num),mul_right_comm,mul_right_comm B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold L; linarith only [hA]) (by positivity)) dist_nonneg
  refine le_trans (measure_mono ?_) (W.noiseCell4_abs_gaussian_tail Y X he hc
    zero_lt_one hS hx hb hd 0)
  intro ω hω
  have hn : 66*L*R⁻¹^6*dist u v*x < ‖φ.sample W u ω - φ.sample W v ω‖ := hω
  rw [mul_assoc (66:ℝ) L,mul_assoc (66:ℝ)] at hn
  by_contra hb'
  apply not_le_of_gt hn
  refine (ContinuousMap.norm_le _ (by have := zero_lt_one.trans_le hx; positivity)).mpr
    (fun z => ?_)
  have hz : torusRepresentative4 1 z ∈ noiseCell4 0 1 := by
    apply Set.mem_pi.mpr
    intro i _
    simpa only [torusRepresentative4,Pi.zero_apply,zero_add] using
      (AddCircle.measurableEquivIco 1 0 (z i)).2
  have hz' : |X (torusRepresentative4 1 z) ω| ≤ 66*S*x :=
    le_of_not_gt fun h => hb' ⟨_,hz,h⟩
  unfold X proj at hz'
  rw [torusProjection4_representative] at hz'
  rw [ContinuousMap.sub_apply,
    show φ.sample W u ω z - φ.sample W v ω z =
      (( (φ.sample W u ω z).re - (φ.sample W v ω z).re : ℝ) : ℂ) by
        apply Complex.ext <;> simp [φ.sample_real],Complex.norm_real,Real.norm_eq_abs]
  exact hz'

variable [IsProbabilityMeasure P]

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

theorem field_square : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ}, 0 < a → ∀ {R : ℝ},
    0 < R → R ≤ 1 → ∀ {u v : Range a}, Fits R u → Fits R v →
    Integrable (fun ω => ‖φ.sample W u ω - φ.sample W v ω‖^2) P ∧
      (∫ ω, ‖φ.sample W u ω - φ.sample W v ω‖^2 ∂P) ≤ K*R⁻¹^12 * dist u v ^ 2 := by
  obtain ⟨K,hK,h⟩ := field_tail φ W
  refine ⟨K^2*(1026*Real.exp 1),by positivity,?_⟩
  intro a ha R hr hr' u v h₀ h₀'
  by_cases huv : u = v
  · subst v
    simp
  let d := K*R⁻¹^6*dist u v
  have hd : 0 < d := mul_pos (by positivity) (dist_pos.mpr huv)
  let f (ω) := (‖φ.sample W u ω - φ.sample W v ω‖/d)^2
  have hf : Measurable f :=
    (((φ.measurable_sample W u).sub (φ.measurable_sample W v)).norm.div_const _).pow_const _
  have ht (x : ℝ) (hx : 1 ≤ x) : P {ω | x < f ω} ≤ ENNReal.ofReal (1026*Real.exp (-x)) := by
    have hh := h ha hr hr' h₀ h₀' huv (Real.sqrt x) (Real.le_sqrt_of_sq_le (by simpa using hx))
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

end Critical.Shield.RollingNoise.Box
