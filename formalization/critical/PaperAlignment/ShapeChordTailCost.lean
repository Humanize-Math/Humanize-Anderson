import Critical.OriginBeamWick
import Critical.OriginRemove

/-! A direct degree-six bound for the full-field variance along the
affine mass correction. It does not differentiate the cutoff. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return
variable {Q : KineticMatrix} {τ g q c : ℝ}
open Ward Wick

def shapeTail (g τ c M : ℝ) :=
  g^2 * (2*(g^2)^2*(15*τ^4*M^2)+2*(4*(τ*(c-1))^2))

theorem shape_six (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (s : Finset (Fin 4 → ℤ)) :
    |varianceActual φ W i Q τ g (g^2) c s - corrected φ W i Q τ g (g^2) c s| ≤
      shapeTail g τ c (∑' j, covariance φ i.ε j) := by
  let r := -2*greenAt Q τ 0*(c-1)
  have ha := unit_corr φ W i
  obtain ⟨hi,hc⟩ := cubic_bound φ W i ht hQ hf s
  obtain ⟨E,_,he,hh⟩ := (Corr.of_diag hi rfl).square_bound ha
    (unit_cubic φ W i s).flip (g^2) r
  rw [corrected,sub_sub_cancel,abs_of_nonneg (by positivity)]
  unfold cubicTail
  rw [hh.diag,shapeTail]
  rw [mul_one] at he
  exact mul_le_mul_of_nonneg_left (he.trans (add_le_add
    (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul_of_nonneg_left (scalar_square ht hQ c) (by norm_num)))) (sq_nonneg _)

def shapeMass (hQ : matrixCube Q (1/8)) (τ g c : ℝ) :=
  τ*(∫ z, diagValue φ W i hQ τ g (g^2) c 0 z ∂μ).re

def shapeVariance (hQ : matrixCube Q (1/8)) (τ g c : ℝ) :=
  ∫ z, ‖Trajectory.centeredRead P (diagValue φ W i hQ τ g (g^2) c 0) z‖^2 ∂μ

theorem shape_physical (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (hs : Summable (TwoLoop.Return.first φ i.ε τ Q))
    (hz : HasSum (lattice φ i.ε τ Q) (sumZ φ i.ε τ Q)) (g c : ℝ) :
    shapeMass φ W i hQ τ g c = τ*(g^2*sumI φ i.ε τ Q-(c-1)) ∧
    |shapeVariance φ W i hQ τ g c - (g^2+(g^2)^2*sumZ φ i.ε τ Q +
      4*Tangent.Origin.zeroWeight τ*g^2*shapeMass φ W i hQ τ g c)| ≤
        shapeTail g τ c (∑' j, covariance φ i.ε j) := by
  have hh := raw_dominated φ W i hQ ht g (g^2) c
  have hm : shapeMass φ W i hQ τ g c = τ*(g^2*sumI φ i.ε τ Q-(c-1)) :=
    tendsto_nhds_unique ((Complex.continuous_re.continuousAt.tendsto.comp hh.mean).const_mul τ)
      (scaled_limit φ W i hs g (g^2) c)
  refine ⟨hm,?_⟩
  have he := (Tangent.Origin.full_limit (i:=i) (φ:=φ) W hQ ht g (g^2) c).sub
    (corrected_limit φ W i (g:=g) rfl c hs hz)
  rw [hm,show (4*Tangent.Origin.zeroWeight τ*g^2)*(τ*(g^2*sumI φ i.ε τ Q-(c-1))) =
      4*g^2*(1-Real.exp (-τ))*(g^2*sumI φ i.ε τ Q-(c-1)) by
    unfold Tangent.Origin.zeroWeight
    field_simp
    ring]
  exact le_of_tendsto' he.abs (shape_six φ W i ht hQ hf)

end Critical.Trajectory.FirstContact.Outer
end