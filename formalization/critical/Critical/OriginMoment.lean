import Critical.OriginFourth

/-! Simultaneous convergence for any heat time. The mass and variance
are taken on the same Gaussian space and on the same finite set. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


open Tangent.Origin

def scaledMean (Q : KineticMatrix) (τ g q c : ℝ) (s : Finset (Fin 4 → ℤ)) :=
  τ*(∫ x, cubicRaw φ W i Q τ g q c s x ∂μ).re

theorem scaled_limit (hs : Summable (TwoLoop.Return.first φ i.ε τ Q)) (g q c : ℝ) :
    Tendsto (scaledMean φ W i Q τ g q c) atTop
      (𝓝 (τ * (q * sumI φ i.ε τ Q - (c-1)))) := by
  have he : scaledMean φ W i Q τ g q c = fun s =>
      τ*(q*(∑ k ∈ s, TwoLoop.Return.first φ i.ε τ Q k) - (c-1)) := by
    funext s
    rw [scaledMean,(raw_mean φ W i g q c s).2,Complex.ofReal_re,constant,second_eq]
  rw [he]
  exact ((hs.hasSum.const_mul q).sub_const (c-1)).const_mul _

theorem corrected_limit (hg : g^2=q) (c : ℝ)
    (hs : Summable (TwoLoop.Return.first φ i.ε τ Q))
    (hz : HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q)) :
    Tendsto (corrected φ W i Q τ g q c) atTop
      (𝓝 (q+q^2*sumZ φ i.ε τ Q+4*q*(1-Real.exp (-τ))*(q*sumI φ i.ε τ Q-(c-1)))) := by
  have hf := fourth_sum φ W i hs hz
  have hw := ((hf.comp square_exhaustion).const_mul (q^2) |>.const_add q).sub_const
    (4*q*greenAt Q τ 0*(c-1))
  have he : corrected φ W i Q τ g q c = _ := funext (corrected_fourth (Q := Q) (τ := τ) φ W i hg c)
  rw [he]
  convert hw using 2
  rw [sumI,green_zero]
  ring

end Critical.Trajectory.FirstContact.Outer
