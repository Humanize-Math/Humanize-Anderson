import PaperAlignment.WaveAverageTgeom

/-! Three unanchored displacements are integrated exactly by Haar
invariance. At radius R the resulting factor is R¹². -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}

open Contact
local instance : SecondCountableTopology Edge := inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
local instance : OpensMeasurableSpace Edge := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => Contact.endpointVolume
local notation "ρ₂" => (Contact.endpointVolume.prod Contact.endpointVolume)

theorem radial_integral (c w : ℝ) :
    (∫ p, threeRadial c w p ∂ρ₂) = (∫ x, radialProfile (pairRate c) w x)^3 := by
  let d := radialProfile (pairRate c) w
  let s := ∫ x, d x
  have hd : Continuous d := by unfold d radialProfile; fun_prop
  have hi : Continuous (threeRadial c w) := by
    change Continuous (fun p : Two => d (p.1.2-p.1.1) *
      (d (p.2.1-p.1.1) * d (p.2.2-p.1.1)))
    fun_prop
  have he (z : UnitTorus) : (∫ x, d (x-z)) = s := by
    simp_rw [sub_eq_add_neg,integral_add_right_eq_self]
    rfl
  have h₀ (z : Edge) : (∫ p, threeRadial c w (z,p) ∂νₑ) = d (z.2-z.1) * (s*s) := by
    change (∫ p : Edge, d (z.2-z.1)*(d (p.1-z.1)*d (p.2-z.1)) ∂νₑ) = _
    rw [integral_const_mul,endpointVolume,integral_prod_mul (fun x => d (x-z.1))
      (fun x => d (x-z.1)),he]
  have h₁ : Integrable (fun z : Edge => d (z.2-z.1)) νₑ :=
    (hd.comp (continuous_snd.sub continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [h₀]
  rw [integral_mul_const,integral_prod _ h₁]
  simp_rw [he]
  change (∫ _ : UnitTorus, s) * (s*s) = s^3
  rw [integral_const,measureReal_univ_eq_one,one_smul]
  ring

theorem wave_weighted_integral {V : Ξ → Edge → ℂ}
    (h : Waves.Kernel.Field Q V) (hc : 0 < c) (hw : 0 < w) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : (∫ x, radialProfile (pairRate c) w x) ≤ B*w^4)
    (hd : ∀ p : Two, ‖cov Q V p‖ ≤ C/w^12*Real.exp (-(c*(diameter p/w)))) :
    Waves.Kernel.Weighted Q V w (C * amplification c * B^3) := by
  let m := C/w^12*amplification c
  have hm : 0 ≤ m := by unfold m amplification;positivity
  have he (p : Two) : Waves.Kernel.massCost Q V w p ≤ m*threeRadial c w p := by
    refine (mul_le_mul_of_nonneg_left (hd p) (by positivity :
      0 ≤ (1+Waves.Kernel.diameter p/w)^4)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (three_cost hc hw p)
      (by positivity : 0 ≤ C/w^12)).trans_eq (mul_assoc _ _ _).symm
  have hi : Integrable (threeRadial c w) ρ₂ := by
    have hh : Continuous (threeRadial c w) := by unfold threeRadial radialProfile; fun_prop
    exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (Waves.Kernel.massCost Q V w) ρ₂ := by
    have hh : Continuous (fun z : Two => (1+Waves.Kernel.diameter z/w)^4) := by
      unfold Waves.Kernel.diameter;fun_prop
    refine (hi.const_mul m).mono' (hh.aestronglyMeasurable.mul
      h.regular.covariance.integral_prod_right.norm.1) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by unfold Waves.Kernel.massCost; positivity)]
    exact he z
  refine ⟨hj,(integral_mono hj (hi.const_mul m) he).trans ?_⟩
  rw [integral_const_mul,radial_integral]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg (fun _ => (Real.exp_pos _).le)) hb 3) hm).trans_eq ?_
  unfold m
  field_simp
  ring

end Critical.Shield.Reset.Comparison
end
