import PaperAlignment.StayOuter

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology Setup
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance commonPhiDetuneRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiDetuneRateSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
open scoped ContDiff
open PaperAlignment.StayOuter
open Readout

open private rate from Critical.StayOuter

private theorem scale_rate {A E F S G Y R : ℝ} (hR : 1 ≤ R) (he : 0 ≤ E)
    (hy : 0 ≤ Y) (hg : 0 < G) (hs : 0 < S) :
    A + ((2*E + 2*F/(G/R)^2)/S + 1/(G/R)*Y) ≤
      A + ((2*(R^2*E) + 2*(R^2*F)/G^2)/S + 1/G*(R^2*Y)) := by
  have hp := zero_lt_one.trans_le hR
  have hR' : R ≤ R^2 := by rw [sq]; exact le_mul_of_one_le_left hp.le hR
  have heq : 2*F/(G/R)^2 = 2*(R^2*F)/G^2 := by field_simp; ring
  have hy' : 1/(G/R)*Y = 1/G*(R*Y) := by field_simp
  rw [heq,hy']
  refine add_le_add le_rfl (add_le_add (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl) hs.le) ?_)
  · exact le_mul_of_one_le_left he (hR.trans hR')
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR' hy) (by positivity)

/-- The spectral separation in the residual test can be divided by
any fixed factor. Both error terms still vanish with the same damping. -/
theorem detune_rate (f : UnitTorusL2) {C R : ℝ} (hc : 0 < C) (hR : 1 ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ i, Record.Corridor N i →
      let g := coupling i.strength i.ε
      let G := g^2/(2*i.ε^2)
      g^(5/4:ℝ)/g*boundaryGaussianFirstAbs +
        ((2*(64*C*g^(7/4:ℝ)) + 2*(64*C*g^(43/8:ℝ)/i.ε^4)/(G/R)^2)/g^(5/4:ℝ) +
          1/(G/R)*‖f‖^2) < δ := by
  filter_upwards [rate (R • f) (R^2*C) hδ] with N hn
  intro i hi g G
  have hp := zero_lt_one.trans_le hR
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := i.positive
  have hG : 0 < G := by unfold G; positivity
  have hh := hn i hi
  simp only [norm_smul,Real.norm_of_nonneg hp.le,mul_pow] at hh
  refine lt_of_le_of_lt (scale_rate hR (by positivity) (sq_nonneg ‖f‖) hG (by positivity)) ?_
  rw [show R^2*(64*C*g^(7/4:ℝ)) = 64*(R^2*C)*g^(7/4:ℝ) by ring,
    show R^2*(64*C*g^(43/8:ℝ)/i.ε^4) = 64*(R^2*C)*g^(43/8:ℝ)/i.ε^4 by ring]
  exact hh

end Critical.Trajectory.FirstContact.Outer
