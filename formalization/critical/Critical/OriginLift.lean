import Critical.OriginMixed
import Critical.OriginSquare
import Critical.OriginStep

/-! Comparison of the cubic-square and mixed contributions
using the same bound at the two cutoffs. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


open Tangent.Origin

theorem Envelope.reverse (p : Envelope φ i j h M w) : Envelope φ j i h M w :=
  ⟨p.regular,p.large,p.second,p.first,fun k => by rw [abs_sub_comm];exact p.step k,
    fun k => by rw [abs_sub_comm];exact p.uniform k⟩

variable (W) (p : Envelope φ i j h M w) (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (r : Finset Freq)
include p ht hQ

theorem cross_step :
    Tangent.Origin.Step h (crossSum φ W i Q τ r) (crossSum φ W j Q τ r)
      (3*τ^2*(∑' k, w k)) := by
  rw [mixed_eq,mixed_eq]
  have hb (i : Cutoff) (hi : ∀ k, covariance φ i.ε k ≤ w k) :
      |mixed Q τ r (covariance φ i.ε)| ≤ 3*τ^2*(∑' k,w k) := by
    refine (mixed_bound ht hQ p.regular p.pos zero_le_one (a := covariance φ i.ε) ?_ r).trans_eq
      (by rw [mul_one])
    intro k
    rw [abs_of_nonneg (covariance_nn _ _ _),one_mul]
    exact hi k
  refine ⟨hb i p.first,hb j p.second,?_⟩
  rw [mixed_sub]
  exact (mixed_bound ht hQ p.regular p.pos (abs_nonneg h) p.step r).trans_eq (by ring)

theorem square_step (hh : h ≠ 0) :
    Tangent.Origin.Step h (thirdSquare φ W i Q τ r) (thirdSquare φ W j Q τ r)
      (15*(2+M)*(τ^2*(∑' k,w k))^2) := by
  have he : 15*τ^4*(∑' k, w k)^2 ≤ 15*(2+M)*(τ^2*(∑' k,w k))^2 := by
    have hm : 1 ≤ 2+M := by linarith only [p.large]
    exact (le_mul_of_one_le_left (by positivity) hm).trans_eq (by ring)
  exact ⟨(third_size W p ht hQ r).trans he,(third_size W p.reverse ht hQ r).trans he,
    (third_step W p ht hQ r hh).trans_eq (by ring)⟩

omit p ht hQ in
theorem tail_identity (q c : ℝ) :
    q*(∫ x, ‖cubicTail φ W i Q τ q c r x‖^2 ∂μ) =
      Step.sixth q (-2*greenAt Q τ 0*(c-1))
        (thirdSquare φ W i Q τ r) (crossSum φ W i Q τ r) := by
  have hi := (gram_int (r ×ˢ r) (cubicWeight Q τ) _ (triple_integrable φ W i)).1
  have hc : Corr μ (cubicSum φ W i Q τ r) (cubicSum φ W i Q τ r)
      (thirdSquare φ W i Q τ r) := Corr.of_diag hi rfl
  have hh := hc.square (unit_corr φ W i) (unit_cubic φ W i r).flip q (-2*greenAt Q τ 0*(c-1))
  rw [cubicTail,hh.diag,Step.sixth,mul_one]

end Wick

end Critical.Trajectory.FirstContact.Outer
