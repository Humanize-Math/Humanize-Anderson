import PaperAlignment.ShapeChordPolyRate
import PaperAlignment.ShapeChordPolyCenter
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Polynomial interpolation commutes with the derivative of the norm square. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

open scoped InnerProductSpace

def speed (u : Fin 4 → ℂ) (t : ℝ) :=
  ∑ j, (slope j t:ℂ)*eval u (point j)

theorem scalar_complex (u : Fin 4 → ℂ) (t : ℝ) :
    eval u t = ∑ j, (weight t j:ℂ) * eval u (point j) := by
  simp only [eval,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun k (i : Fin 4) => (weight t k:ℂ) *
    (((point k^i.val:ℝ):ℂ)*u i))]
  have hh (i : Fin 4) : ∑ k, (weight t k:ℂ) * ((point k^i.val:ℝ):ℂ) = ((t^i.val:ℝ):ℂ) := by
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using
      congrArg Complex.ofReal (monomial t ⟨i.val,by omega⟩)
  simp only [← mul_assoc,← Finset.sum_mul,hh]

theorem speed_eq (u : Fin 4 → ℂ) (t : ℝ) : HasDerivAt (eval u) (speed u t) t := by
  have hh : eval u = fun s => ∑ j, (weight s j:ℂ) * eval u (point j) :=
    funext (scalar_complex u)
  unfold speed slope
  refine HasDerivAt.congr_of_eventuallyEq
    (HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) =>
      (((smooth i).differentiable (by simp)) t).hasDerivAt.ofReal_comp.mul_const (eval u (point i)))) ?_
  exact Filter.EventuallyEq.of_eq hh

theorem speed_square (u : Fin 4 → ℂ) (t : ℝ) :
    ∑ i, slope i t * ‖eval u (point i)‖^2 = 2*⟪eval u t,speed u t⟫_ℝ := by
  have hh : blend (fun s => ‖eval u s‖^2) = fun s => ‖eval u s‖^2 :=
    funext fun s => (square u s).symm
  have hd := change (fun s => ‖eval u s‖^2) t
  rw [hh] at hd
  exact hd.unique (speed_eq u t).norm_sq

end Critical.Shield.Method.Vary.ShapeGauges.Six
end