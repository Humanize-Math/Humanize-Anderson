import PaperAlignment.ShapeChordPolyDerivative

/-! The derivative of the centered second moment is twice the real
covariance. Finite interpolation justifies the exchange exactly. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {F : ℝ → Ω → ℂ} {u : Ω → Fin 4 → ℂ} {D : Ω → ℂ} {t : ℝ}
local notation "μ" => (P : Measure Ω)

theorem exchange (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ)
    (hd : D =ᵐ[μ] fun z => speed (u z) t) :
    Integrable D μ ∧ (∫ z, D z ∂μ) = ∑ j, (slope j t:ℂ)*∫ z, F (point j) z ∂μ := by
  have hh : D =ᵐ[μ] fun z => ∑ j, (slope j t:ℂ)*F (point j) z := by
    filter_upwards [hd,ae_all_iff.mpr (fun j => he _ (point_range j))] with z hz hv
    rw [hz,speed]
    exact Finset.sum_congr rfl fun j _ => by rw [hv j]
  have h₀ (j) (_ : j ∈ Finset.univ) : Integrable (fun z => (slope j t:ℂ)*F (point j) z) μ :=
    (hi _ (point_range j)).const_mul _
  refine ⟨(integrable_finset_sum _ h₀).congr hh.symm,?_⟩
  rw [integral_congr_ae hh,integral_finset_sum _ h₀]
  simp_rw [integral_const_mul]

theorem exchange_mass (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ)
    (hd : D =ᵐ[μ] fun z => speed (u z) t) (S : ℝ) :
    rate (fun x => S*(∫ z, F x z ∂μ).re) t = S*(∫ z, D z ∂μ).re := by
  rw [(exchange he hi hd).2,Complex.re_sum,Finset.mul_sum]
  simp only [rate,Complex.re_ofReal_mul,mul_left_comm S]

theorem speed_sub (u v : Fin 4 → ℂ) (t : ℝ) :
    speed (fun i => u i-v i) t = speed u t - speed v t := by
  simp only [speed,eval,mul_sub,Finset.sum_sub_distrib]

theorem exchange_center (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ)
    (hd : D =ᵐ[μ] fun z => speed (u z) t) :
    Trajectory.centeredRead P D =ᵐ[μ] fun z =>
      speed (fun i => u z i - ∫ w, u w i ∂μ) t := by
  filter_upwards [hd] with z hz
  rw [Trajectory.centeredRead,hz,(exchange he hi hd).2,speed_sub]
  exact congrArg (speed (u z) t - ·) (Finset.sum_congr rfl fun j _ =>
    congrArg ((slope j t:ℂ)* ·) (poly_mean he hi (point_range j)))

theorem exchange_covariance (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun z => ‖Trajectory.centeredRead P (F t) z‖^2) μ)
    (hd : D =ᵐ[μ] fun z => speed (u z) t) (ht : t ∈ Icc (0:ℝ) 1) :
    rate (fun s => ∫ z, ‖Trajectory.centeredRead P (F s) z‖^2 ∂μ) t =
      2 * ∫ z, ⟪Trajectory.centeredRead P (F t) z,Trajectory.centeredRead P D z⟫_ℝ ∂μ := by
  unfold rate
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum]
  · apply integral_congr_ae
    filter_upwards [poly_center he hi ht,exchange_center he hi hd,
      ae_all_iff.mpr fun i => poly_center he hi (point_range i)] with z hz hv h₁
    rw [hz,hv,← speed_square]
    exact Finset.sum_congr rfl fun i _ => by rw [h₁ i]
  · exact fun i _ => (hh _ (point_range i)).const_mul _

end Critical.Shield.Method.Vary.ShapeGauges.Six
end