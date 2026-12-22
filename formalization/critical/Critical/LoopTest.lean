import Critical.LoopSeries
import Critical.LoopSpectrum

/-! Termwise testing against the mollifier uses absolute summability
at fixed positive heat time, with no decay assumption on its transform. -/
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

variable {L : ℝ}

theorem multiplier_pos (hL : 0 < L) (t : ℝ) (k : Grid 4) :
    0 < multiplier L t k := by unfold multiplier;positivity

theorem multiplier_sum (hL : 0 < L) (ht : 0 < t) :
    Summable (multiplier L t) := by
  refine ((heat_series hL ht 0).summable.norm).congr fun k => ?_
  rw [norm_mul,spatialCharacter_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (multiplier_pos hL t k).le]

theorem test_series (hL : 0 < L) (ht : 0 < t) :
    HasSum (fun k : Grid 4 =>
      (multiplier L t k : ℂ) * transform m (periodicFrequency L k))
      ((∫ x, m.φ x * periodHeat4Real L t x : ℝ) : ℂ) := by
  let F (k : Grid 4) (x : X) := (multiplier L t k : ℂ) * twisted m (periodicFrequency L k) x
  have hi (k : Grid 4) : Integrable (F k) := (twisted_int m _).const_mul _
  have hn : Summable (fun k => ∫ x, ‖F k x‖) := by
    refine (multiplier_sum hL ht).congr fun k => ?_
    unfold F
    simp_rw [norm_mul,norm_twisted,integral_const_mul,m.mass,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (multiplier_pos hL t k).le]
  have hh (x : X) : (∑' k, F k x) = ((m.φ x * periodHeat4Real L t x : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    refine HasSum.tsum_eq ?_
    refine ((heat_series hL ht x).mul_left (m.φ x : ℂ)).congr_fun fun k => ?_
    exact mul_left_comm _ _ _
  have hs := hasSum_integral_of_summable_integral_norm hi hn
  simp_rw [hh,integral_complex_ofReal] at hs
  refine hs.congr_fun fun k => ?_
  rw [transform,← integral_const_mul]

theorem two_test (hL : 0 < L) (ht : 0 < t) :
    HasSum (fun k : Grid 4 => multiplier L t k *
      (((spectrum m (periodicFrequency L k))^2+spectrum m (periodicFrequency L k))/2))
      (∫ x, (blend m).φ x * periodHeat4Real L t x) := by
  apply Complex.hasSum_ofReal.mp
  refine (test_series (blend m) hL ht).congr_fun fun k => ?_
  rw [blend_formula,Complex.ofReal_mul]

end Critical.TwoLoop.Return
