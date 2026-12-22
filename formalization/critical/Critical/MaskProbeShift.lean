import Critical.MaskProbe

/-! The exact small-scale identification of the distance of two translated
profiles with the corresponding Euclidean L² distance. -/

noncomputable section
namespace Critical.Shield.Pulse
open PAM4D FixedMass MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => Measure.measurePreserving_neg (volume : Measure (AddCircle (1:ℝ))))).map_eq

variable (v : Pulse)

abbrev E := Coordinates 4
abbrev H := Lp ℝ 2 (volume : Measure E)

/-- Translate the unscaled profile in Euclidean space. -/
def plane (x : E) : H :=
  Lp.compMeasurePreserving _ (Measure.measurePreserving_neg (volume : Measure E))
    (euclideanMollifierNoiseTest v.smooth.continuous.measurable v.support v.bounded.choose_spec (-x))

theorem plane_coe (x : E) : ⇑(v.plane x) =ᵐ[volume] fun z => v.p (z-x) := by
  have hm := Measure.measurePreserving_neg (volume : Measure E)
  have he := euclideanMollifierNoiseTest_coe v.smooth.continuous.measurable v.support
    v.bounded.choose_spec (-x)
  filter_upwards [Lp.coeFn_compMeasurePreserving (euclideanMollifierNoiseTest
    v.smooth.continuous.measurable v.support v.bounded.choose_spec (-x)) hm,hm.quasiMeasurePreserving.ae he]
    with y hy hh
  unfold plane
  rw [hy,Function.comp_apply,hh]
  congr 1
  abel

theorem plane_norm_sq (x : E) : ‖v.plane x‖^2 = ∫ y, v.p y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,
    ← integral_add_right_eq_self (μ := (volume : Measure E)) (fun y => v.p y ^ 2) (-x)]
  apply integral_congr_ae
  filter_upwards [v.plane_coe x] with y hy
  simp [hy,pow_two,sub_eq_add_neg]

/-- At physical scale w, translate the torus test by the projection of w x. -/
def moved {w : ℝ} (hw : 0 < w) (x : E) : UnitTorusL2 :=
  torusTranslationIsometry (torusProjection4 1 (w • x)) (v.periodized hw)

theorem moved_continuous {w : ℝ} (hw : 0 < w) : Continuous (v.moved hw) := by
  have hp : Continuous (torusProjection4 1) :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  exact (continuous_unitTorusTranslation _).comp (hp.comp (continuous_const.smul continuous_id))

theorem moved_norm {w : ℝ} (hw : 0 < w) (h : w*v.δ < 1/2) (x : E) :
    ‖v.moved hw x‖ = ‖v.plane 0‖ := by
  rw [moved,LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [v.periodized_norm_sq hw h,v.plane_norm_sq]

theorem moved_coe {w : ℝ} (hw : 0 < w) (x : E) :
    ⇑(v.moved hw x) =ᵐ[volume] fun z =>
      (torusRealMollifier 1 (v.scaled w) (z-torusProjection4 1 (w • x)) : ℂ) := by
  let a := torusProjection4 1 (w • x)
  have hm : MeasurePreserving (fun z : UnitTorus => z-a) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-a))
  filter_upwards [torusTranslationIsometry_coe a (v.periodized hw),
    hm.quasiMeasurePreserving.ae (v.periodized_coe hw)] with z hz hs
  exact hz.trans hs

private theorem sq_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : Lp ℝ 2 μ) (p q : X → ℝ) (hf : ⇑f =ᵐ[μ] p) (hg : ⇑g =ᵐ[μ] q) :
    ‖f-g‖ ^ 2 = ∫ y, (p y-q y) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg,Lp.coeFn_sub f g] with y hy hz h
  rw [h,Pi.sub_apply,hy,hz]
  simp [pow_two]

private theorem eucl_scaled {w : ℝ} (hw : 0 < w) (x y : E) :
    (∫ z, (v.scaled w (-(w • x)-z) - v.scaled w (-(w • y)-z)) ^ 2) =
      ‖v.plane x - v.plane y‖^2 := by
  rw [sq_sub _ _ _ _ (v.plane_coe x) (v.plane_coe y)]
  let F (z : E) := (v.p (z-x)-v.p (z-y))^2
  have he (z : E) : (v.scaled w (-(w • x)-z) - v.scaled w (-(w • y)-z)) ^ 2 =
      (w^4)⁻¹ * F (w⁻¹ • (-z)) := by
    have hu (a : E) : w⁻¹ • (-(w • a)-z) = w⁻¹ • (-z) - a := by
      rw [show -(w • a)-z = -z - w • a by abel,smul_sub,inv_smul_smul₀ hw.ne']
    rw [scaled,scaled,hu,hu,← mul_sub,mul_pow,inv_pow,← pow_mul]
  simp_rw [he]
  have hdim : Module.finrank ℝ E = 4 := by simp [E,Coordinates,Module.finrank_pi]
  rw [integral_const_mul,integral_neg_eq_self (fun z => F (w⁻¹ • z)),
    Measure.integral_comp_inv_smul_of_nonneg volume F hw.le,hdim,smul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]

theorem moved_dist {w : ℝ} (hw : 0 < w) (x y : E)
    (h : w * (dist x y + v.δ) < 1/2) :
    dist (v.moved hw x) (v.moved hw y) = dist (v.plane x) (v.plane y) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hR := mul_nonneg hw.le v.radius
  have hm := v.scaled_measurable w
  have hs := v.scaled_support hw
  have hb := v.scaled_bounded w
  have hT := torusRealMollifier_measurable (L := 1) le_rfl hR hm hs
  have hB := torusRealMollifier_abs_le (L := 1) le_rfl hR hs hb
  have hxy : ‖-(w • x) - -(w • y)‖ + w*v.δ < 1/2 := by
    rw [show -(w • x) - -(w • y) = -(w • x - w • y) by abel, norm_neg, ← smul_sub,norm_smul,Real.norm_of_nonneg hw.le,
      ← dist_eq_norm,← mul_add]
    exact h
  have he := congrArg (fun r : ℝ => r ^ 2)
    (periodicMollifierNoiseTest_sub_norm_eq (L := 1) le_rfl hR hm hs hb _ _ hxy)
  dsimp only at he
  rw [sq_sub _ _ _ _ (mollifierNoiseTest_coeFn hT hB _) (mollifierNoiseTest_coeFn hT hB _),
    sq_sub _ _ _ _ (euclideanMollifierNoiseTest_coe hm hs hb _)
      (euclideanMollifierNoiseTest_coe hm hs hb _)] at he
  have hau := v.eucl_scaled hw (x-y) 0
  rw [smul_sub,neg_sub,smul_zero,neg_zero] at hau
  rw [show -(w • x) - -(w • y) = w • y - w • x by abel,hau] at he
  have hsub : ‖v.plane (x-y) - v.plane 0‖ ^ 2 = ‖v.plane x - v.plane y‖ ^ 2 := by
    rw [sq_sub _ _ _ _ (v.plane_coe _) (v.plane_coe _),
      sq_sub _ _ _ _ (v.plane_coe _) (v.plane_coe _)]
    conv_rhs => rw [← integral_add_right_eq_self (μ := (volume : Measure E)) _ y]
    simp only [sub_sub_eq_add_sub,sub_zero,add_sub_cancel_right]
  rw [hsub] at he
  rw [← he,← complexL2_integral_norm_sq]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (v.moved hw x) (v.moved hw y),v.moved_coe hw x,
    v.moved_coe hw y] with z hz hx hy
  rw [hz,Pi.sub_apply,hx,hy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hu (a : E) : torusProjection4 1 (-(w • a)) - -z = z - torusProjection4 1 (w • a) := by
    change -torusProjection4 1 (w • a) - -z = _
    abel
  rw [hu,hu]

theorem scale_small (r : ℝ) : ∀ᶠ w : ℝ in 𝓝[>] 0, w * r < 1/2 := by
  have hd : Tendsto (fun w : ℝ => w*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto.mul_const r
  exact hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))

theorem plane_continuous : Continuous v.plane := by
  have hp : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  obtain ⟨w,hw,h⟩ := (hp.and (scale_small (1+v.δ))).exists
  change 0 < w at hw
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨r,hr,ha⟩ := Metric.continuous_iff.mp (v.moved_continuous hw) x ε hε
  refine ⟨min r 1,lt_min hr zero_lt_one,fun y hy => ?_⟩
  rw [← v.moved_dist hw y x (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add_right (hy.trans_le (min_le_right _ _)).le _) hw.le) h)]
  exact ha y (hy.trans_le (min_le_left _ _))

end Critical.Shield.Pulse
