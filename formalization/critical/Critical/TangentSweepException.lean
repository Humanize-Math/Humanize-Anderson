import Critical.TangentDuoCrudeTotal
import Critical.AnnulusEvenExcess

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Set
open scoped ENNReal

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} [IsProbabilityMeasure μ] {f : α → V} {C D T : ℝ} {S E : Set α}

theorem Capped.sweep_exclusion (hS : MeasurableSet S) (hE : MeasurableSet E)
    (hs : Capped (μ.restrict (S ∩ Eᶜ)) 128 f C)
    (hf : Capped μ 128 f D) (ht : 0 ≤ T) (he : μ.real E ≤ Real.exp (-256*T)) :
    eLpNorm f 32 (μ.restrict S) ≤ ENNReal.ofReal (C + D * Real.exp (-T)) := by
  have h₁ : Capped (μ.restrict (S ∩ Eᶜ)) 32 f C := by
    obtain ⟨Y,hY,hy⟩ := hs
    have hu := hY.shorten (by decide : 32 ≤ 128) (by decide) Set.univ
    rw [Measure.restrict_univ,Measure.real_def,Measure.restrict_apply_univ] at hu
    refine ⟨Y,hu.mono (mul_le_of_le_one_right hY.pos ?_),hy⟩
    exact Real.rpow_le_one (by positivity)
      (by rw [←Measure.real_def];exact measureReal_le_one) (by norm_num)
  have h₂ : Capped (μ.restrict E) 32 f (D * Real.exp (-T)) := by
    obtain ⟨Y,hY,hy⟩ := hf
    have hu := hY.shorten (by decide : 32 ≤ 128) (by decide) E
    refine ⟨Y,hu.mono (mul_le_mul_of_nonneg_left ?_ hY.pos),ae_mono Measure.restrict_le_self hy⟩
    refine (Real.rpow_le_rpow measureReal_nonneg he (by norm_num :
      (0:ℝ) ≤ 1/(32:ℕ)-1/(128:ℕ))).trans ?_
    rw [←Real.exp_mul,Real.exp_le_exp]
    norm_num
    linarith only [ht]
  obtain ⟨Y,hY,hy⟩ := Capped.crude_total (by decide) hS hE h₁ h₂
  have hu : ∀ᵐ z ∂μ.restrict S, ‖f z‖ ≤ ‖Y z‖ := hy.mono fun z hz => hz.trans (le_abs_self _)
  exact (eLpNorm_mono_ae hu).trans (by simpa using hY.upper)

end Critical.Tangent.Even
