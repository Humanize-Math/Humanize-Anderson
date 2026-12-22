import Critical.AlarmPlateLimit
import FixedMass.PhysicalTruncation
import FixedMass.ScreeningRareSupport

/-! Scale-correct Lipschitz bounds for the deterministic convolution
in the mask, uniform over the spatial decision and the sample. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory
open scoped ENNReal NNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

theorem density_lip (d : Density) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ x y z,
    |d.ρ hw (x,z)-d.ρ hw (y,z)| ≤ C/w^5 * dist x y := by
  obtain ⟨D,hD,h⟩ := d.φ.exists_lipschitz_bound
  refine ⟨2*(mollifierStencil 4 1).card*D, by positivity, ?_⟩
  intro w hw hw' x y z
  let f := realMollifierDilation4 w d.φ.φ
  let K : ℝ≥0 := ⟨D/w^5, by positivity⟩
  have hl : LipschitzWith K f := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro u v
    rw [Real.dist_eq]
    change |(w^4)⁻¹*d.φ.φ (w⁻¹ • u)-(w^4)⁻¹*d.φ.φ (w⁻¹ • v)| ≤ D/w^5 * dist u v
    rw [← mul_sub, abs_mul,abs_of_pos (by positivity : 0 < (w^4)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (h _ _) (by positivity)).trans ?_
    rw [dist_smul₀,Real.norm_of_nonneg (by positivity : 0 ≤ w⁻¹)]
    exact le_of_eq (by rw [div_eq_mul_inv]; simp only [← inv_pow]; ring)
  have hc : LipschitzWith K (fun x => (f x : ℂ)) :=
    Complex.isometry_ofReal.lipschitz.comp hl |>.weaken (by simp)
  have hs (x : Coordinates 4) (hx : 1 < ‖x‖) : (f x : ℂ) = 0 := by
    have hu := (mul_le_of_le_one_right hw.le d.small).trans hw'
    unfold f
    rw [realMollifierDilation4_support hw d.φ.support x (hu.trans_lt hx), Complex.ofReal_zero]
  have hL := torusPeriodizedMollifier_lipschitz (L:=1) le_rfl zero_le_one hc hs
  have he := hL.dist_le_mul (x-z) (y-z)
  rw [dist_sub_right,dist_eq_norm] at he
  rw [d.formula,d.formula,torusRealMollifier,torusRealMollifier, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (he.trans ?_)
  simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,K,NNReal.coe_mk]
  exact le_of_eq (by ring)

variable {Z : Type} [MeasurableSpace Z]

private theorem density_integrable (d : Density) {w : ℝ} (hw : 0 < w)
    (b : Choice Z) (ω : Z) (x : UnitTorus) :
    Integrable (fun z => d.ρ hw (x,z) * b.F ω z) (volume : Measure UnitTorus) := by
  have hf : Measurable (b.F ω) := b.measurable.comp measurable_prodMk_left
  refine (integrable_const ‖d.kernel hw‖).mono'
    (((d.continuous hw).measurable.comp measurable_prodMk_left).mul hf).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [norm_mul, Real.norm_of_nonneg (b.range ω z).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (b.range ω z).2).trans
    ((d.kernel hw).norm_coe_le_norm (x-z))

theorem smooth_range (d : Density) {w : ℝ} (hw : 0 < w)
    (b : Choice Z) (ω : Z) (x : UnitTorus) : b.smooth d hw ω x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun z => mul_nonneg (d.nonneg _ _ _) (b.range ω z).1),?_⟩
  have hd : Continuous (fun z => d.ρ hw (x,z)) :=
    (d.continuous hw).comp (continuous_const.prodMk continuous_id)
  rw [← d.unit hw x]
  exact integral_mono (density_integrable d hw b ω x) (hd.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (fun z => mul_le_of_le_one_right (d.nonneg _ _ _) (b.range ω z).2)

theorem smooth_lip (d : Density) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → ∀ (b : Choice Z) (ω : Z) (x y : UnitTorus),
    |b.smooth d hw ω x-b.smooth d hw ω y| ≤ C/w * dist x y := by
  obtain ⟨D,hD,h⟩ := density_lip d
  refine ⟨32*D, by positivity, ?_⟩
  intro w hw hw' b ω x y
  let B (a : UnitTorus) := Metric.closedBall a w
  let F (z : UnitTorus) := d.ρ hw (x,z)*b.F ω z - d.ρ hw (y,z)*b.F ω z
  have he : ∀ z, z ∉ B x ∪ B y → F z = 0 := by
    intro z hz
    have hx : w < dist x z := by
      rw [dist_comm]; exact lt_of_not_ge (fun h => hz (.inl h))
    have hy : w < dist y z := by
      rw [dist_comm]; exact lt_of_not_ge (fun h => hz (.inr h))
    simp only [F,d.support hw x z hx,d.support hw y z hy,zero_mul,sub_self]
  have hm (a : UnitTorus) : (volume : Measure UnitTorus).real (B a) ≤ (2*w)^4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (unitTorus_volume_closedBall_le a hw.le)
  unfold Choice.smooth
  rw [← integral_sub (density_integrable d hw b ω x) (density_integrable d hw b ω y),
    ← Real.norm_eq_abs,← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (norm_setIntegral_le_of_norm_le_const (C:=D/w^5 * dist x y)
    (measure_lt_top _ _) ?_).trans ?_
  · intro z _
    unfold F
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (b.range ω z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b.range ω z).2).trans (h hw hw' x y z)
  · refine (mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans
      (add_le_add (hm x) (hm y))) (by positivity)).trans ?_
    exact le_of_eq (by field_simp; ring)

end Critical.Shield.Alarm
