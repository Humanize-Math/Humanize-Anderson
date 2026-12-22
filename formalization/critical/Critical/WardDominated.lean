import Critical.WardExhaustion
import Critical.WardMajorant
import Critical.WardShift

/-! Spectral exhaustion at fixed positive microscopic time in
the original probability space. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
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

def returnEnvelope (Q : KineticMatrix) (τ g q c : ℝ) (l : I) (x : Ω) :=
  returnCost τ g q c (greenAt Q τ l) * (1+‖φ.sample W i.ε x‖)^3

theorem return_dominated (h : matrixCube Q (1/8)) (ht : 0 < τ) (g q c : ℝ) (l : I) :
    Exhaustion.Dominated P (partialValue φ W i Q τ g q c l)
      (diagValue φ W i h τ g q c l) (returnEnvelope φ W i Q τ g q c l) := by
  refine ⟨fun s => (partial_mean φ W i g q c l s).1,returnValue_limit φ W i h ht g q c l,
    fun s x => return_le φ W i ht g q c l x (partialResponse_le φ W i h ht l s x),?_,?_⟩
  · exact (φ.integrable_one_add_sample_norm_pow W i.positive 3).const_mul _
  · simp only [returnEnvelope,mul_pow,← pow_mul]
    exact (φ.integrable_one_add_sample_norm_pow W i.positive 6).const_mul _

theorem raw_dominated (h : matrixCube Q (1/8)) (ht : 0 < τ) (g q c : ℝ) :
    Exhaustion.Dominated P (cubicRaw φ W i Q τ g q c)
      (diagValue φ W i h τ g q c 0) (returnEnvelope φ W i Q τ g q c 0) := by
  have he : partialValue φ W i Q τ g q c 0 = cubicRaw φ W i Q τ g q c :=
    funext fun s => funext (return_zero φ W i g q c s)
  rw [← he]
  exact return_dominated φ W i h ht g q c 0

theorem diag_mean (h : matrixCube Q (1/8)) (ht : 0 < τ) (g q c : ℝ) (l : I) :
    HasSum (fun j => q * (greenAt Q τ (j+l)*covariance φ i.ε j))
      ((∫ x, diagValue φ W i h τ g q c l x ∂μ).re + (c-1)) := by
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    (return_dominated φ W i h ht g q c l).mean
  simp only [Function.comp_def,(partial_mean φ W i g q c l _).2,Complex.ofReal_re,
    staticValue] at hh
  have hs : HasSum (fun j => q * (greenAt Q τ j * covariance φ i.ε (j-l)))
      ((∫ x, diagValue φ W i h τ g q c l x ∂μ).re + (c-1)) := by
    have hc := hh.add_const (c-1)
    simp only [sub_add_cancel,Finset.mul_sum] at hc
    exact hc
  refine ((Equiv.addRight l).hasSum_iff.mpr hs).congr_fun fun j => ?_
  simp

end Critical.Trajectory.FirstContact.Outer
