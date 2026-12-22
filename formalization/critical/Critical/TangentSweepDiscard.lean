import Critical.TangentDuoCrudeTotal
import Critical.AnnulusEvenExcess

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Set
open scoped ENNReal

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} [IsFiniteMeasure μ] {f : α → V} {C D T : ℝ} {S E : Set α}

theorem Capped.sweep_discard (hE : MeasurableSet E)
    (hs : Capped (μ.restrict Eᶜ) 32 f C)
    (hf : Capped μ 128 f D) (ht : 0 ≤ T) (he : μ.real E ≤ Real.exp (-256*T)) :
    eLpNorm f 32 μ ≤ ENNReal.ofReal (C + D * Real.exp (-T)) := by
  have h₂ : Capped (μ.restrict E) 32 f (D * Real.exp (-T)) := by
    obtain ⟨Y,hY,hy⟩ := hf
    have hu := hY.shorten (by decide : 32 ≤ 128) (by decide) E
    refine ⟨Y,hu.mono (mul_le_mul_of_nonneg_left ?_ hY.pos),ae_mono Measure.restrict_le_self hy⟩
    refine (Real.rpow_le_rpow measureReal_nonneg he (by norm_num :
      (0:ℝ) ≤ 1/(32:ℕ)-1/(128:ℕ))).trans ?_
    rw [←Real.exp_mul,Real.exp_le_exp]
    norm_num
    linarith only [ht]
  have h₁ : Capped (μ.restrict (univ ∩ Eᶜ)) 32 f C := by simpa using hs
  have hh := Capped.crude_total (by decide) MeasurableSet.univ hE h₁ h₂
  rw [Measure.restrict_univ] at hh
  obtain ⟨Y,hY,hy⟩ := hh
  have hu : ∀ᵐ z ∂μ, ‖f z‖ ≤ ‖Y z‖ := hy.mono fun z hz => hz.trans (le_abs_self _)
  exact (eLpNorm_mono_ae hu).trans (by simpa using hY.upper)

end Critical.Tangent.Even
