import Critical.WardQuadratic
import Critical.WardVariance
import Critical.LoopMomentLimit

/-! Explicit error for the centered cubic polynomial in the
variance. This is the degree-six term left out of the fourth-order
calculation, including the two scalar insertions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardEquationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardEquationProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
open Wick

def cubicApprox (Q : KineticMatrix) (τ g q c : ℝ) (s : Finset I) :=
  centeredCubic g q (-2*greenAt Q τ 0*(c-1))
    (ξ φ W i 0) (quadraticSum φ W i Q τ s) (cubicSum φ W i Q τ s)

def varianceActual (Q : KineticMatrix) (τ g q c : ℝ) (s : Finset I) :=
  ∫ x, ‖cubicApprox φ W i Q τ g q c s x‖^2 ∂μ

theorem scalar_square (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (c : ℝ) :
    (-2*greenAt Q τ 0*(c-1))^2 ≤ 4*(τ*(c-1))^2 := by
  have hp : 0 < matrixSymbol Q 0 := (matrixHeat Q hQ).pos _
  have hh : 0 ≤ greenAt Q τ 0 := (cutoffGreenSymbol_pos ht hp).le
  have hu : greenAt Q τ 0 ≤ τ := cutoffGreenSymbol_le_time hp
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hu 2) (sq_nonneg (c-1))
  linarith only [hs]

theorem cubic_variance {g : ℝ} (hg : g^2=p.q)
    (hQ : matrixCube Q (1/8)) (hs : Summable (covariance φ i.ε)) (c : ℝ) (s : Finset I) :
    let τ := p.microscopicSquare
    let V := varianceActual φ W i Q τ g p.q c s
    0 ≤ V-variancePoly φ W i p Q c s ∧
    V-variancePoly φ W i p Q c s ≤
      30*p.q^3*τ^4*(∑' j, covariance φ i.ε j)^2+8*p.q*(τ*(c-1))^2 := by
  intro τ V
  have ht : 0 < τ := Real.exp_pos _
  obtain ⟨hi,hb⟩ := cubic_bound φ W i ht hQ hs s
  obtain ⟨E,he,hu,hh⟩ := variance_expansion (unit_corr φ W i)
    (second_moment (Q := Q) (τ := τ) φ W i s) (Corr.of_diag hi rfl)
    (unit_cubic φ W i s) (unit_quadratic φ W i s) (cubic_quadratic φ W i s)
    hg (-2*greenAt Q τ 0*(c-1))
  have hz : V-variancePoly φ W i p Q c s = p.q*E := by
    have hc := hh.diag
    rw [combined_moment] at hc
    change V = _ at hc
    rw [hc,variancePoly]
    unfold τ
    ring
  rw [hz]
  refine ⟨mul_nonneg p.hq.le he,?_⟩
  have hd := mul_le_mul_of_nonneg_left hb (sq_nonneg p.q)
  have hc := scalar_square ht hQ c
  exact (mul_le_mul_of_nonneg_left (hu.trans (add_le_add
    (by linarith only [hd] : _ ≤ 30*p.q^2*τ^4*(∑' j, covariance φ i.ε j)^2)
    (by linarith only [hc] : _ ≤ 8*(τ*(c-1))^2))) p.hq.le).trans_eq (by ring)

end Critical.Trajectory.FirstContact.Outer
