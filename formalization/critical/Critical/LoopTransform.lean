import Critical.LoopBlend
import PAM4D.HeatFourier

/-! The two real-position convolutions yield the Fourier factor
(C²+C)/2 in the normalization of the manuscript. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}
open scoped ComplexConjugate
variable (ξ : X)

def twisted (m : UnitTorusMollifier) (ξ x : X) : ℂ :=
  (m.φ x : ℂ) * spatialCharacter ξ x

def transform (m : UnitTorusMollifier) (ξ : X) := ∫ x, twisted m ξ x

theorem norm_twisted (x : X) : ‖twisted m ξ x‖ = m.φ x := by
  rw [twisted,norm_mul,spatialCharacter_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (m.nonneg x)]

theorem twisted_int : Integrable (twisted m ξ) := by
  refine (density_int m).mono' ?_ (Eventually.of_forall fun x => (norm_twisted m ξ x).le)
  exact ((Complex.continuous_ofReal.measurable.comp m.smooth.continuous.measurable).mul
    (spatialCharacter_measurable ξ)).aestronglyMeasurable

theorem transform_norm : ‖transform m ξ‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_twisted,m.mass]

theorem transform_conj : conj (transform m ξ) = transform m ξ := by
  have he (x : X) : conj (spatialCharacter ξ x) = spatialCharacter ξ (-x) := by
    unfold spatialCharacter
    rw [← Complex.exp_conj]
    simp [map_mul,Finset.sum_neg_distrib]
  unfold transform
  rw [← integral_conj,← integral_neg_eq_self (twisted m ξ) volume]
  apply integral_congr_ae
  filter_upwards with x
  rw [twisted,twisted,map_mul,Complex.conj_ofReal,he,m.even]

theorem pair_formula : transform (pair m) ξ = transform m ξ ^ 2 := by
  have he (x : X) : twisted (pair m) ξ x = convolution (twisted m ξ) (twisted m ξ)
      (ContinuousLinearMap.mul ℂ ℂ) volume x := by
    unfold twisted
    change ((convolution m.φ m.φ (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ) * _ = _
    rw [convolution_mul,convolution_mul,← integral_complex_ofReal,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    have hh := spatialCharacter_add ξ y (x-y)
    rw [show y+(x-y) = x by abel] at hh
    rw [Complex.ofReal_mul,hh]
    ring
  unfold transform
  simp_rw [he]
  rw [integral_convolution _ (twisted_int m ξ) (twisted_int m ξ),sq]
  rfl

end Critical.TwoLoop.Return
