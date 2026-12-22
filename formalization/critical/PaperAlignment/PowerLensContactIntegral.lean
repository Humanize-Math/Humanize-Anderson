import PaperAlignment.PowerLensContactCost

/-! A positive weighted integral preserves the moment order. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α Γ : Type} [MeasurableSpace α] [MeasurableSpace Γ]
  {μ : Measure α} [IsFiniteMeasure μ] {ρ : Measure Γ} [IsFiniteMeasure ρ]
  {V : α → Γ → ℝ} {a : ℝ} {p : ℕ}

theorem contact_integrate (hp : p ≠ 0) (ha : 0 ≤ a)
    (hm : ∀ π : Measure Γ, IsProbabilityMeasure π →
      AEStronglyMeasurable (Function.uncurry V) (μ.prod π))
    (hb : ∀ t, Bound μ p (fun z => V z t) a) :
    Bound μ p (fun z => ∫ t, V z t ∂ρ) (ρ.real univ*a) := by
  by_cases hz : ρ univ = 0
  · have hρ : ρ = 0 := Measure.measure_univ_eq_zero.mp hz
    simpa [hρ] using (Bound.zero (μ:=μ) (p:=p) (H:=ℝ))
  let π := (ρ univ)⁻¹ • ρ
  have ht := measure_ne_top ρ univ
  letI : IsProbabilityMeasure π := ⟨by
    simp only [π,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hz ht]⟩
  have hρ : ρ univ • π = ρ := by
    rw [show π = (ρ univ)⁻¹ • ρ from rfl,smul_smul,ENNReal.mul_inv_cancel hz ht,one_smul]
  have hl := (Bound.sections hp ha (hm π inferInstance) hb).avg hp
  have hu := hl.scale (ρ.real univ)
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] at hu
  have he (z : α) : (∫ t, V z t ∂ρ) = ρ.real univ • (∫ t, V z t ∂π) := by
    exact (congrArg (fun m => ∫ t, V z t ∂m) hρ.symm).trans
      (integral_smul_measure (V z) (ρ univ))
  simpa only [he,Function.uncurry_apply_pair] using hu

theorem contact_weighted (hp : p ≠ 0) (ha : 0 ≤ a) {w : Γ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hwm : Measurable w) (hwi : Integrable w ρ)
    (hm : ∀ π : Measure Γ, IsProbabilityMeasure π →
      AEStronglyMeasurable (Function.uncurry V) (μ.prod π))
    (hb : ∀ t, Bound μ p (fun z => V z t) a) :
    Bound μ p (fun z => ∫ t, w t * V z t ∂ρ) ((∫ t, w t ∂ρ)*a) := by
  let π := ρ.withDensity (fun t => ENNReal.ofReal (w t))
  letI : IsFiniteMeasure π := isFiniteMeasure_withDensity_ofReal hwi.hasFiniteIntegral
  have he : π.real univ = ∫ t, w t ∂ρ := by
    unfold Measure.real π
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hw) hwm.aestronglyMeasurable]
  have hf (z : α) : (∫ t, V z t ∂π) = ∫ t, w t * V z t ∂ρ := by
    unfold π
    rw [integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hw _),smul_eq_mul]
  simpa only [he,hf] using (contact_integrate (ρ:=π) hp ha hm hb)

end Critical.Shield.Method.Vary.Gauge.Board
end

