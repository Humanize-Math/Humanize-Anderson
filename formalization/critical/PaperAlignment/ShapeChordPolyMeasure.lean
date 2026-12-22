import PaperAlignment.ShapeChordPolyDense
import PaperAlignment.ShapeChordPolyExchange
import PaperAlignment.ShapeChordPolyMoment

/-! The two exact physical moments of the inserted derivative. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolyMeasureOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Set RealAxis.HeatSymbol Shield.Alarm.Mass
open Critical.Shape (sample_segment shapeNoise)
open TwoLoop.Return.FinitePart
open Critical.Shield.Method.Vary.ShapeGauges
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  (g c a : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {Q : KineticMatrix}
  (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ)
local notation "μ" => (P : Measure Ω)
local notation "k₀" => y.a.shortGreen y.s
local notation "ρ" => segment φ ψ t ht
local notation "d₀" => freeNoise (ρ) W i g
local notation "d₁" => freeNoise φ W i g
local notation "d₂" => freeNoise ψ W i g
local notation "series₀" => Critical.Shield.Method.Vary.ShapeGauges.Six.series φ ψ W i hQ y.S g
  (c-t*(a/y.S)) (a/y.S)

open Trajectory (centeredRead)
local notation "D₀" => shapeTrial (ρ) φ ψ W i y g c a
local notation "X₀" => diagValue (ρ) W i hQ y.S g (g^2) c 0
local notation "M₀" => Six.mass φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S)
local notation "V₀" => Six.variance φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S)

include hy in
theorem field_moments :
    Integrable (D₀) μ ∧ Six.rate (M₀) t = y.S*(∫ z, (D₀) z ∂μ).re ∧
    Six.rate (V₀) t = 2*∫ z, ⟪centeredRead P (X₀) z,centeredRead P (D₀) z⟫_ℝ ∂μ := by
  let F := Six.full φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S)
  have he := fun x (hx : x ∈ Icc (0:ℝ) 1) =>
    Six.coupled φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S) hx
  have hi := fun x (_ : x ∈ Icc (0:ℝ) 1) =>
    (Six.measured φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S) y.positive x).1
  have hh := fun x (_ : x ∈ Icc (0:ℝ) 1) =>
    (Six.measured φ ψ W i hQ y.S g (c-t*(a/y.S)) (a/y.S) y.positive x).2
  have hd := field_derivative φ ψ W i y g c a ht hQ hy
  have hx : F t = (X₀) := by
    unfold F Six.full
    rw [Mixing.along_eq φ ψ ht,sub_add_cancel]
  refine ⟨(Six.exchange he hi hd).1,Six.exchange_mass he hi hd _,?_⟩
  rw [← hx]
  exact Six.exchange_covariance he hi hh hd ht

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end