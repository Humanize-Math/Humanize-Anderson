import Critical.WardCubic
import Critical.WardCorr

/-! The centered quadratic term is orthogonal to the entire odd
part of the expansion. Orthogonality holds for each pair of labels. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardOrthogonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardOrthogonalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem unit_corr : Corr μ (ξ φ W i 0) (ξ φ W i 0) 1 := by
  constructor <;> simp only [ξ_conj,neg_zero]
  · exact ξ_two_integrable _ _ _ _ _
  change (rawCov φ W i 0 0).re = 1
  simp [raw_origin]

theorem cubic_corr (v : I × I) :
    Corr μ (ξ φ W i 0) (triple φ W i v) (triple_pair φ W i v.1 v.2) := by
  constructor <;> simp only [ξ_conj,neg_zero,triple,← mul_assoc]
  · exact ξ_four_integrable _ _ _ _ _ _ _
  rfl

theorem remove_mean {Y Z : Ω → ℂ}
    (hi : Integrable (fun x => conj (Y x)) μ)
    (hy : (∫ x, conj (Y x) ∂μ) = 0)
    (hj : Integrable (fun x => conj (Y x) * Z x) μ)
    (hz : (∫ x, conj (Y x) * Z x ∂μ) = 0) (b : ℂ) :
    Corr μ Y (fun x => Z x - b) 0 := by
  constructor <;> simp_rw [mul_sub]
  · exact hj.sub (hi.mul_const _)
  rw [integral_sub hj (hi.mul_const _),integral_mul_const,hy,hz,zero_mul,sub_zero,Complex.zero_re]

def second (j : I) := centeredPair P (monomial φ W i 0) j

theorem unit_second (j : I) : Corr μ (ξ φ W i 0) (second φ W i j) 0 := by
  unfold second centeredPair
  apply remove_mean
  · simp only [ξ_conj,neg_zero]
    simpa [Fin.prod_univ_succ] using integrable_modes φ W i ![0]
  · simp only [ξ_conj,neg_zero,odd_one]
  · simp only [ξ_conj,monomial,neg_zero,zero_sub]
    simpa [Fin.prod_univ_succ,mul_assoc] using integrable_modes φ W i ![0,j,-j]
  simp only [ξ_conj,monomial,neg_zero,zero_sub,← mul_assoc,odd_three]

theorem cubic_second (v : I × I) (j : I) :
    Corr μ (triple φ W i v) (second φ W i j) 0 := by
  unfold second centeredPair
  apply remove_mean
  · simp only [triple,map_mul,ξ_conj]
    simpa [Fin.prod_univ_succ,mul_assoc] using
      integrable_modes φ W i ![-(-v.1),-(v.1-v.2),-v.2]
  · simp only [triple,map_mul,ξ_conj,odd_three]
  · simp only [triple,map_mul,ξ_conj,monomial,zero_sub]
    simpa [Fin.prod_univ_succ,mul_assoc] using
      integrable_modes φ W i ![-(-v.1),-(v.1-v.2),-v.2,j,-j]
  simp only [triple,map_mul,ξ_conj,monomial,← mul_assoc,odd_five]

end Critical.Trajectory.FirstContact.Outer
