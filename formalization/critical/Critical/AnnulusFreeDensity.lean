import Critical.AnnulusFreeScaleLaw

/-! A scalar 128-moment bound integrated against a finite density. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 370000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {B : ℝ} {Y : Γ → Ω → ℝ} {W : Γ → ℝ}

theorem density_bill [SFinite μ]
    {U : Set Γ} (hu : MeasurableSet U)
    (hw : Measurable W) (hnn : ∀ t, 0 ≤ W t) (hi : Integrable W ν)
    (hm : Measurable (Function.uncurry Y)) (hn : 0 ≤ B)
    (hy : ∀ t ∈ U, Bill μ (Y t) B) :
    Bill μ (fun z => ∫ t in U, W t * Y t z ∂ν) ((∫ t, W t ∂ν)*B) := by
  let D := fun t => ENNReal.ofReal (W t)
  let ρ := ν.withDensity D
  have he : ρ Set.univ = ENNReal.ofReal (∫ t, W t ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn)]
    simp only [ρ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,D]
  haveI : IsFiniteMeasure ρ := by
    constructor
    rw [he]
    exact ENNReal.ofReal_lt_top
  have hb : ρ.real U ≤ ∫ t, W t ∂ν := by
    refine (measureReal_mono (μ:=ρ) (Set.subset_univ U)).trans_eq ?_
    rw [Measure.real,he,ENNReal.toReal_ofReal (integral_nonneg hnn)]
  have heq (z : Ω) : (∫ t in U, W t * Y t z ∂ν) = ∫ t in U, Y t z ∂ρ := by
    unfold ρ D
    rw [
      setIntegral_withDensity_eq_setIntegral_toReal_smul hw.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hu]
    simp only [ENNReal.toReal_ofReal (hnn _),smul_eq_mul]
  simp_rw [heq]
  refine average_scaled (Y:=Y) hu hm (mul_nonneg (integral_nonneg hnn) hn) fun t ht => ?_
  exact ((hy t ht).scale (ρ.real U)).mono
    (mul_le_mul_of_nonneg_right ((abs_of_nonneg measureReal_nonneg).le.trans hb) hn)

def Envelope (μ : Measure Ω) (F : Ω → ℝ) (ε : ℝ) : Prop :=
  ∃ G, Bill μ G ε ∧ ∀ᵐ z ∂μ, F z ≤ G z

theorem Envelope.nn {F : Ω → ℝ} {ε : ℝ} (h : Envelope μ F ε) : 0 ≤ ε :=
  h.choose_spec.1.nn

end Critical.Tangent.FreeSum
