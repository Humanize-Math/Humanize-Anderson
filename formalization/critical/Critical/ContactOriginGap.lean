import Critical.ContactOriginPrice

/-! The unsigned part of a covariance not accounted for by its mass.
Comparison with any nonnegative profile costs at most twice the L¹
error of the profile. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory Trajectory.FirstContact.Contact
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableAdd Edge :=
  ⟨fun z => (measurable_fst.const_add z.1).prodMk (measurable_snd.const_add z.2),
    fun z => (measurable_fst.add_const z.1).prodMk (measurable_snd.add_const z.2)⟩
local instance : endpointVolume.IsAddLeftInvariant := by
  unfold endpointVolume
  exact Measure.prod.instIsAddLeftInvariant
set_option maxHeartbeats 370000
local notation "ν" => endpointVolume
local notation "ρ" => (endpointVolume.prod endpointVolume)

def deficit (z : ℂ) := ‖z‖ - z.re

theorem deficit_nonneg (z : ℂ) : 0 ≤ deficit z := sub_nonneg.mpr (Complex.re_le_norm _)

theorem deficit_le (z : ℂ) {a : ℝ} (ha : 0 ≤ a) : deficit z ≤ 2*‖z-(a:ℂ)‖ := by
  have h := norm_add_le (z-(a:ℂ)) (a:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg ha] at h
  have h' := (le_abs_self (-(z-(a:ℂ)).re)).trans
    ((abs_neg _).le.trans (Complex.abs_re_le_norm _))
  rw [Complex.sub_re,Complex.ofReal_re] at h'
  unfold deficit
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {F : Ω → Edge → ℂ}

def pairDeficit (Q : ProbabilityMeasure Ω) (F : Ω → Edge → ℂ) :=
  ∫ y : UnitTorus, ∫ p, deficit (cov Q F ((0,y),p)) ∂ν

theorem StationaryField.signed_price (h : StationaryField Q F) (hr : Regular ν Q F) :
    (∫ p, ‖cov Q F p‖ ∂ρ) = (∫ p, cov Q F p ∂ρ).re + pairDeficit Q F := by
  have hi : Integrable (cov Q F) ρ := hr.covariance.integral_prod_right
  have hj : Integrable (fun p => (cov Q F p).re) ρ := hi.re
  have hh : Integrable (fun p => deficit (cov Q F p)) ρ := hi.norm.sub hj
  have he : (∫ p, deficit (cov Q F p) ∂ρ) = pairDeficit Q F := by
    rw [integral_prod _ hh]
    apply anchor_one hh.integral_prod_left
    intro z p
    change (∫ q, deficit (cov Q F (move z p,q)) ∂ν) = ∫ q, deficit (cov Q F (p,q)) ∂ν
    rw [← integral_add_left_eq_self (μ := ν) (fun q => deficit (cov Q F (move z p,q))) (z,z)]
    exact integral_congr_ae (.of_forall fun q => congrArg deficit (h.covariance z (p,q)))
  rw [← he,deficit_integral hi hj]
  abel
where
  deficit_integral {f : Two → ℂ} (hi : Integrable f ρ) (hj : Integrable (fun p => (f p).re) ρ) :
      (∫ p, deficit (f p) ∂ρ) = (∫ p, ‖f p‖ ∂ρ) - (∫ p, f p ∂ρ).re := by
    unfold deficit
    rw [integral_sub hi.norm hj,show (∫ p, (f p).re ∂ρ) = (∫ p, f p ∂ρ).re from integral_re hi]

end Critical.Stay.Source.EndpointKernel
