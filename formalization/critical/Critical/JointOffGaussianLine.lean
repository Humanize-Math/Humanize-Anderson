import Critical.DecayDifferences

/-! The residual heat connector has Fourier symbol
exp[-r²(D_G - |ξ|²/4)] after two outer factors at time r²/8.
On each lattice line the shifted Gaussian retains decay in all
four real coordinates, uniformly throughout the kinetic cube. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Gaussian
open PAM4D FixedMass MeasureTheory Modes Decay.MatrixLine
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {G : KineticMatrix}

def profile (G : KineticMatrix) (r : ℝ) (k : Grid 4) : ℂ :=
  (Real.exp (-(r^2)*(matrixSymbol G k - frequency k/4)):ℂ)

def arc (G : KineticMatrix) (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) : ℂ :=
  Complex.exp (-arg G a (base p i) (axis i) z +
    ((∑ j ∈ Finset.univ.erase i, p j^2 : ℝ) + z^2)/4)

theorem entire (G : KineticMatrix) (a : ℝ) (p : Coordinates 4) (i : Fin 4) (z : ℂ) :
    AnalyticAt ℂ (arc G a p i) z := by
  have ha : AnalyticAt ℂ (arg G a (base p i) (axis i)) z :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))
  unfold arc
  simp only [div_eq_mul_inv]
  exact (ha.neg.add ((analyticAt_const.add (analyticAt_id.pow 2)).mul analyticAt_const)).cexp

theorem norm_arc (hG : matrixCube G (1/8)) {a : ℝ} (ha : 0 ≤ a)
    (p : Coordinates 4) (i : Fin 4) (z : ℂ) (hz : |z.im| ≤ 1/8) :
    ‖arc G a p i z‖ ≤ Real.exp 1*Real.exp (-(squareSum (base p i + z.re • axis i))/4) := by
  have he : (arg G a (base p i) (axis i) z).re =
      a + matrixForm G (base p i + z.re • axis i) - matrixForm G (axis i)*z.im^2 := by
    rw [arg,expand]
    simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hd : matrixForm G (axis i) ≤ 2 := (hG.elliptic _).2.trans (by rw [axis_sq]; norm_num)
  have hc : z.im^2 ≤ (1/8:ℝ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hu := (hG.elliptic (base p i + z.re • axis i)).1
  unfold arc
  rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp,Complex.add_re,Complex.neg_re,he]
  have hr (u : ℝ) : (((u:ℂ)+z^2)/4).re = (u+z.re^2-z.im^2)/4 := by
    rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    simp only [pow_two,Complex.add_re,Complex.mul_re,Complex.ofReal_re]
    ring
  rw [hr,sq_update]
  rw [sq_update] at hu
  linarith only [hu,ha,hc,mul_le_mul_of_nonneg_right hd (sq_nonneg z.im)]

theorem scaled (G : KineticMatrix) (r : ℝ) (i : Fin 4) (k : Grid 4) :
    let p : Coordinates 4 := r • periodicFrequency 1 k
    arc G (r^2) p i (p i:ℂ) = profile G r k := by
  intro p
  have he : matrixForm G p = r^2*matrixForm G (periodicFrequency 1 k) := by
    simp only [p,matrixForm,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hp : (∑ j ∈ Finset.univ.erase i, p j^2) + (p i)^2 = r^2*frequency k := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    simp only [p,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    rfl
  rw [arc,arg_real,reset,Function.update_eq_self,he,profile,Complex.ofReal_exp]
  rw [← Complex.ofReal_pow,← Complex.ofReal_add,hp]
  unfold matrixSymbol
  push_cast
  ring_nf

end Critical.Shield.Alarm.OffBall.Gaussian
