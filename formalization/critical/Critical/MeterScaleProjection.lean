import Critical.MeterScaleBox

/-! The quantitative scale bounds after periodization and projection. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Box
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable (φ : UnitTorusMollifier) {a : ℝ} (ha : 0 < a)


include ha in

private theorem sum_kernel (u : Range a) (x : UnitTorus) :
    (kernel φ u x : ℂ) = ∑ i ∈ mollifierStencil 4 φ.radius,
      (realMollifierDilation4 u φ.φ (torusRepresentative4 1 x + gridPoint 1 i) : ℂ) := by
  have hx : torusRepresentative4 1 x ∈ periodCell 1 := by
    rw [periodCell_eq_pi zero_lt_one]
    exact mem_pi.mpr fun i _ => by
      simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (x i)).2
  rw [kernel,torusRealMollifier_cast,torusPeriodizedMollifier]
  exact mollifierPeriodize_eq_stencil le_rfl φ.radius_nonneg _
    (fun y hy => by rw [outside φ ha u y hy,Complex.ofReal_zero]) hx

theorem kernel_scale :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (_ha : 0 < a) {u v : Range a} {R : ℝ},
    0 < R → R ≤ 1 → Fits R u → Fits R v → ∀ x : UnitTorus,
      dist (kernel φ u x) (kernel φ v x) ≤ K*R⁻¹^6 * dist u v := by
  obtain ⟨K,hK,h⟩ := single φ
  refine ⟨(mollifierStencil 4 φ.radius).card*K,by positivity,fun {a} ha {u v R} hr hr' hu hv x => ?_⟩
  rw [← Complex.isometry_ofReal.dist_eq,dist_eq_norm,sum_kernel φ ha,sum_kernel φ ha,
    ← Finset.sum_sub_distrib,mul_assoc,mul_assoc]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Complex.ofReal_sub,Complex.norm_real]
  exact (h hr hr' hu hv _).trans_eq (by ring)

theorem single_test : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (ha : 0 < a) {u v : Range a} {R : ℝ},
    0 < R → R ≤ 1 → Fits R u → Fits R v → ∀ x : UnitTorus,
    ‖test φ ha (u,x) - test φ ha (v,x)‖ ≤ K*R⁻¹^6 * dist u v := by
  obtain ⟨K,hK,h⟩ := kernel_scale φ
  let V := (measureUnivNNReal (volume : Measure UnitTorus) : ℝ) ^ ((2:ℝ≥0∞).toReal)⁻¹
  refine ⟨V*K,by unfold V; positivity,fun {a} ha {u v R} hr hr' hu hv x => ?_⟩
  rw [mul_assoc V,mul_assoc V]
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [Lp.coeFn_sub (test φ ha (u,x)) (test φ ha (v,x)),test_apply φ ha (u,x),
    test_apply φ ha (v,x)] with z hz hp hq
  rw [hz,Pi.sub_apply,hp,hq,← dist_eq_norm]
  exact h ha hr hr' hu hv _

theorem mixed_kernel : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (_ha : 0 < a) {u v : Range a} {R : ℝ},
    0 < R → Fits R u → Fits R v → ∀ x y : UnitTorus,
    dist (kernel φ u x - kernel φ v x) (kernel φ u y - kernel φ v y) ≤
      K*R⁻¹^6 * dist u v * dist x y := by
  obtain ⟨K,hK,h⟩ := double φ
  refine ⟨2*(mollifierStencil 4 φ.radius).card*K,by positivity,fun {a} ha {u v R} hr hu hv x y => ?_⟩
  let f (z : Coordinates 4) := realMollifierDilation4 u φ.φ z - realMollifierDilation4 v φ.φ z
  let A : ℝ≥0 := ⟨K*R⁻¹^6*dist u v,by positivity⟩
  have hR : LipschitzWith A f := lipschitzWith_iff_dist_le_mul.mpr (h hr hu hv)
  have hC : LipschitzWith A (fun x => (f x:ℂ)) :=
    Complex.isometry_ofReal.lipschitz.comp hR |>.weaken (by simp)
  have hf (z) (hz : φ.radius < ‖z‖) : (f z:ℂ) = 0 := by
    rw [show f z = 0 by unfold f; rw [outside φ ha u z hz,outside φ ha v z hz,sub_self],
      Complex.ofReal_zero]
  have hLip := torusPeriodizedMollifier_lipschitz (L := 1) le_rfl φ.radius_nonneg hC hf
  have he (z : UnitTorus) : ((kernel φ u z - kernel φ v z : ℝ) : ℂ) =
      torusPeriodizedMollifier 1 (fun t => (f t:ℂ)) z := by
    have hz : torusRepresentative4 1 z ∈ periodCell 1 := by
      rw [periodCell_eq_pi zero_lt_one]
      exact mem_pi.mpr fun i _ => by
        simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco 1 0 (z i)).2
    rw [Complex.ofReal_sub,sum_kernel φ ha,sum_kernel φ ha,← Finset.sum_sub_distrib,
      torusPeriodizedMollifier,mollifierPeriodize_eq_stencil le_rfl φ.radius_nonneg _ hf hz]
    simp only [f,Complex.ofReal_sub]
  rw [← Complex.isometry_ofReal.dist_eq,he,he]
  refine (hLip.dist_le_mul x y).trans_eq ?_
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,A,NNReal.coe_mk]
  ring

theorem mixed_test : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (ha : 0 < a) {u v : Range a} {R : ℝ},
    0 < R → Fits R u → Fits R v → ∀ x y : UnitTorus,
    ‖(test φ ha (u,x) - test φ ha (v,x)) - (test φ ha (u,y) - test φ ha (v,y))‖ ≤
      K*R⁻¹^6 * dist u v * dist x y := by
  obtain ⟨K,hK,h⟩ := mixed_kernel φ
  let V := (measureUnivNNReal (volume : Measure UnitTorus) : ℝ) ^ ((2:ℝ≥0∞).toReal)⁻¹
  refine ⟨V*K,by unfold V; positivity,fun {a} ha {u v R} hr hu hv x y => ?_⟩
  rw [mul_assoc V,mul_assoc V,mul_assoc V]
  apply Lp.norm_le_of_ae_bound (by positivity)
  let f := test φ ha
  filter_upwards [Lp.coeFn_sub (f (u,x)-f (v,x)) (f (u,y)-f (v,y)),
    Lp.coeFn_sub (f (u,x)) (f (v,x)),Lp.coeFn_sub (f (u,y)) (f (v,y)),
    test_apply φ ha (u,x),test_apply φ ha (v,x),test_apply φ ha (u,y),test_apply φ ha (v,y)]
      with z h₀ h₁ h₂ h₃ h₄ h₅ h₆
  dsimp only [f] at h₀ h₁ h₂
  rw [h₀,Pi.sub_apply,h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,h₅,h₆,← dist_eq_norm]
  exact (h ha hr hu hv (x-z) (y-z)).trans_eq (by rw [dist_sub_right])

end Critical.Shield.RollingNoise.Box
