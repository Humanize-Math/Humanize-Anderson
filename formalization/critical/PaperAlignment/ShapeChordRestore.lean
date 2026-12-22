import PaperAlignment.ShapeChordSample
import Critical.SeedStart

/-! Convex coupling survives restoration of the independent constant
mode. Failure of the clamp can be paid at the two endpoint profiles. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Filter Topology Modes Set
open scoped FixedMass
open TwoLoop.Return.FinitePart Critical.Shape
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {h B β : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (i : Cutoff)
local notation "μ" => (normalProduct P : Measure (Ω × ℝ))

theorem field_segment :
    ∀ᵐ z ∂μ, Resampling.field (segment φ ψ h hh) W i z =
      (1-h) • Resampling.field φ W i z + h • Resampling.field ψ W i z := by
  have he : ∀ᵐ z ∂μ, (segment φ ψ h hh).sample W i.ε z.1 = shapeNoise φ ψ W i.ε h z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (sample_segment φ ψ i.positive hh W)
  filter_upwards [he] with z hz
  simp only [Resampling.field,residual,hz,shapeNoise,sub_smul,one_smul,smul_add,smul_sub]
  abel

theorem changed_segment (hB : 0 ≤ B) :
    (μ).real (changed (segment φ ψ h hh) W B i) ≤
      (μ).real (changed φ W B i) + (μ).real (changed ψ W B i) := by
  refine le_trans ?_ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [field_segment φ ψ W hh i] with z hz
  intro hbad
  by_contra hb
  obtain ⟨h₁,h₂⟩ := not_or.mp hb
  apply hbad
  apply (clampedPotential_eq_iff hB _).mpr
  intro x
  have h₃ := (clampedPotential_eq_iff hB _).mp (not_not.mp h₁) x
  have h₄ := (clampedPotential_eq_iff hB _).mp (not_not.mp h₂) x
  rw [hz,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
    Complex.add_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [mul_add,mul_left_comm _ (1-h),mul_left_comm _ h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul h,abs_of_nonneg (sub_nonneg.mpr hh.2),abs_of_nonneg hh.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hh.2))
    (mul_le_mul_of_nonneg_left h₄ hh.1)).trans_eq (by ring)

end Critical.Seed
end