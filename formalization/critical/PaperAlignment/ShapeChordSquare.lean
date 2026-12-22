import PaperAlignment.ShapeChordSextic

/-! Interpolate the actual norm square, including the sixth-order
remainder. The interpolation does not require the coefficients to be real. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

def eval (u : Fin 4 → ℂ) (t : ℝ) : ℂ := ∑ i, ((t^i.val:ℝ):ℂ)*u i

theorem eval_explicit (u : Fin 4 → ℂ) (t : ℝ) :
    eval u t = u 0+t*u 1+(t:ℂ)^2*u 2+(t:ℂ)^3*u 3 := by
  norm_num [eval,Fin.sum_univ_succ]
  ring_nf
  rfl

theorem bilinear (u v : Fin 4 → ℝ) (t : ℝ) :
    (∑ i, t^i.val*u i) * (∑ j, t^j.val*v j) =
    ∑ k, weight t k * ((∑ i, point k^i.val*u i)*(∑ j, point k^j.val*v j)) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun k (j : Fin 4) => ∑ i : Fin 4, weight t k *
    (point k^i.val*u i * (point k^j.val*v j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (f:=fun k (i : Fin 4) => weight t k *
    (point k^i.val*u i * (point k^j.val*v j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := congrArg (· * (u i*v j)) (monomial t ⟨i.val+j.val,by omega⟩)
  simp only [Finset.sum_mul,pow_add] at hh
  refine Eq.trans (by ring) (Eq.trans hh.symm ?_)
  exact Finset.sum_congr rfl fun k _ => by ring

theorem square (u : Fin 4 → ℂ) (t : ℝ) :
    ‖eval u t‖^2 = ∑ k, weight t k * ‖eval u (point k)‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,eval,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_add,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (bilinear (fun i => (u i).re) (fun i => (u i).re) t)
    (bilinear (fun i => (u i).im) (fun i => (u i).im) t)

end Critical.Shield.Method.Vary.ShapeGauges.Six
end