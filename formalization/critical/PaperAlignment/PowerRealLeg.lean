import Critical.ContactLeg
import PaperAlignment.PowerRealGreen

noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance realLegFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {δ t : ℝ} (a : Contact Ω δ)

def legSymbol (t : ℝ) (k : Grid 4) :=
  freeHeatSymbol t (frequency k) / cutoffGreenSymbol a.S (a.a.ω k)

theorem leg_bound (ht : 0 < t) (hu : t/2 ≤ a.S) (k : Grid 4) :
    ‖(a.legSymbol t k : ℂ)‖ ≤ Real.exp (t/2) * (t/2)⁻¹ := by
  have hp := a.a.pos k
  have hz := half_pos ht
  have h₁ := cutoffGreenSymbol_pos a.positive hp
  have h₂ := cutoffGreenSymbol_pos hz hp
  have h₃ : cutoffGreenSymbol (t/2) (a.a.ω k) ≤ cutoffGreenSymbol a.S (a.a.ω k) := by
    unfold cutoffGreenSymbol freeHeatSymbol
    apply div_le_div_of_nonneg_right _ hp.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hu]) hp.le)
  have he : freeHeatSymbol t (frequency k) ≤ Real.exp (t/2) * freeHeatSymbol (t/2) (a.a.ω k) := by
    unfold freeHeatSymbol
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (a.a.upper k) ht.le]
  rw [legSymbol,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (freeHeatSymbol_pos _ _).le h₁.le)]
  refine (div_le_div_of_nonneg_right he h₁.le).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le h₂ h₃).trans ?_
  refine le_trans (b := correctionSymbol (t/2) (a.a.ω k)) ?_ (correctionSymbol_le_inv_time hz hp)
  exact (div_eq_iff h₂.ne').mpr (by rw [mul_comm,cutoffGreenSymbol_mul_correctionSymbol hz hp]) |>.le

/-- K⁻¹ composed with a positive amount of isotropic heat. -/
def physicalLeg (ht : 0 < t) (hu : t/2 ≤ a.S) : UnitTorusOperator :=
  torusFourierMultiplier _ (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (half_pos ht).le))
    (a.leg_bound ht hu)

theorem leg_short (ht : 0 < t) (hu : t/2 ≤ a.S) (f : UnitTorusL2) :
    a.physicalLeg ht hu (a.a.shortGreen a.s f) = torusFourierHeat t ht.le f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [physicalLeg,shortGreen,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    torusFourierHeat_repr,← mul_assoc,← Complex.ofReal_mul,legSymbol,
    show time a.s = a.S from rfl,div_mul_cancel₀ _ (cutoffGreenSymbol_pos a.positive (a.a.pos _)).ne']
  rw [torusHeatSymbol,freeHeatSymbol,Complex.ofReal_exp]
  change Complex.exp (↑(-t*squareSum (periodicFrequency 1 k))) * _ = _
  push_cast
  ring

theorem short_leg (ht : 0 < t) (hu : t/2 ≤ a.S) (f : UnitTorusL2) :
    a.a.shortGreen a.s (a.physicalLeg ht hu f) = torusFourierHeat t ht.le f := by
  rw [← a.leg_short ht hu]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [physicalLeg,shortGreen,torusFourierMultiplier_repr]
  ring

theorem heat_short (ht : 0 < t) (f : UnitTorusL2) :
    torusFourierHeat t ht.le (a.a.shortGreen a.s f) =
      a.a.shortGreen a.s (torusFourierHeat t ht.le f) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [shortGreen,torusFourierMultiplier_repr,torusFourierHeat_repr]
  ring

end Critical.Trajectory.FirstContact.Contact
end
