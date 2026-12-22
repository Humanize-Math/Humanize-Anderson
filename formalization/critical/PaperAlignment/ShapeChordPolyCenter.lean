import PaperAlignment.ShapeChordPolyInt

/-! Exact seven-point recovery of the variance of a cubic family. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {F : ℝ → Ω → ℂ} {u : Ω → Fin 4 → ℂ}
local notation "μ" => (P : Measure Ω)

theorem poly_center
    (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Trajectory.centeredRead P (F t) =ᵐ[μ] fun z =>
      eval (fun i => u z i - ∫ w, u w i ∂μ) t := by
  filter_upwards [he t ht] with z hz
  rw [Trajectory.centeredRead,hz,poly_mean he hi ht]
  simp only [eval,mul_sub,Finset.sum_sub_distrib]

theorem poly_square
    (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun z => ‖Trajectory.centeredRead P (F t) z‖^2) μ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ z, ‖Trajectory.centeredRead P (F t) z‖^2 ∂μ) =
      ∑ i, weight t i * ∫ z, ‖Trajectory.centeredRead P (F (point i)) z‖^2 ∂μ := by
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    filter_upwards [poly_center he hi ht,
      ae_all_iff.mpr (fun i => poly_center he hi (point_range i))] with z hz hu
    rw [hz,square]
    exact Finset.sum_congr rfl fun i _ => by rw [hu i]
  · exact fun i _ => (hh _ (point_range i)).const_mul _

end Critical.Shield.Method.Vary.ShapeGauges.Six
end