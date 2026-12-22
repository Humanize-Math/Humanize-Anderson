import Critical.WardExact
import Critical.OriginWick

/-! The discarded term of degree six is itself the squared norm
of the cubic correction. This identity holds for any finite set of
frequencies and any heat time. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Wick
open MeasureTheory
set_option maxHeartbeats 160000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A B C : Ω → ℂ} {b c d g q : ℝ}

theorem variance_sub_square (h : Corr μ A A 1) (k : Corr μ B B b) (l : Corr μ C C c)
    (hj : Corr μ A C d) (hb : Corr μ A B 0) (hc : Corr μ C B 0)
    (hg : g^2 = q) (r : ℝ) :
    (∫ x, ‖centeredCubic g q r A B C x‖^2 ∂μ) -
      q*(∫ x, ‖linearPair q r C A x‖^2 ∂μ) = q+q^2*(b+2*d)+2*q*r := by
  have hh := l.square h hj.flip q r
  have ha := h.square hh (hj.combine h q r) 1 1
  have hz := (hb.flip.combine (hc.flip.combine hb.flip q r) 1 1).flip
  rw [centeredCubic,(ha.square k hz g q).diag,hh.diag,hg]
  ring

end Critical.Trajectory.FirstContact.Outer.Wick
end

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


def cubicTail (Q : KineticMatrix) (τ q c : ℝ) (s : Finset (Fin 4 → ℤ)) :=
  linearPair q (-2*greenAt Q τ 0*(c-1)) (cubicSum φ W i Q τ s) (ξ φ W i 0)

def corrected (Q : KineticMatrix) (τ g q c : ℝ) (s : Finset (Fin 4 → ℤ)) :=
  varianceActual φ W i Q τ g q c s - q * ∫ x, ‖cubicTail φ W i Q τ q c s x‖^2 ∂μ

theorem corrected_fourth (hg : g^2=q) (c : ℝ) (s : Finset (Fin 4 → ℤ)) :
    corrected φ W i Q τ g q c s =
      q + q^2*(∑ j ∈ s ×ˢ s, fourthTerm φ W i Q τ j) - 4*q*greenAt Q τ 0*(c-1) := by
  have hi := (Wick.gram_int (s ×ˢ s) (cubicWeight Q τ) _ (Wick.triple_integrable φ W i)).1
  have hh := variance_sub_square (unit_corr φ W i)
    (second_moment (Q := Q) (τ := τ) φ W i s) (Corr.of_diag hi rfl)
    (unit_cubic φ W i s) (unit_quadratic φ W i s) (cubic_quadratic φ W i s)
    hg (-2*greenAt Q τ 0*(c-1))
  rw [combined_moment] at hh
  exact hh.trans (by ring)

end Critical.Trajectory.FirstContact.Outer
