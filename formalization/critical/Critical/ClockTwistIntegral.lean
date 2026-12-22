import Critical.ClockTwistConv

/-! The integrated translated heat trace and its uniform lattice discrepancy. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist



theorem convolution_integral (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    (∫ q in (0:ℝ)..1, κ/(1+q)^2 * gauss G t (q/(1+q)) k) =
      κ/2 * cutoff (arg G t k /2) := by
  let f (q : ℝ) := 2*q/(1+q)
  let g (q : ℝ) := κ/2*Real.exp (-q*(arg G t k/2))
  let p (q : ℝ) := 2/(1+q)^2
  have hd (q : ℝ) (hq : q ∈ uIcc (0:ℝ) 1) : HasDerivAt f (p q) q := by
    rw [uIcc_of_le zero_le_one] at hq
    have := hq.1
    have he := hasDerivAt_id' q
    convert (he.const_mul 2).div (he.const_add 1) (by positivity) using 1
    unfold p
    ring
  have hp : ContinuousOn p (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div ((continuousOn_const.add (continuousOn_id' _)).pow 2)
      (fun q hq => by have := hq.1; positivity)
  have he := intervalIntegral.integral_comp_mul_deriv hd hp (by unfold g; fun_prop : Continuous g)
  rw [show f 0 = 0 by norm_num [f],show f 1 = 1 by norm_num [f]] at he
  rw [cutoff,← intervalIntegral.integral_const_mul,← show _ = (∫ q in (0:ℝ)..1,
    κ/2*Real.exp (-q*(arg G t k/2))) from he]
  apply intervalIntegral.integral_congr
  intro q _
  simp only [Function.comp_apply,g,f,p,gauss]
  rw [show -(2*q/(1+q))*(arg G t k/2) = -(q/(1+q))*arg G t k by ring]
  ring

def kernel (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  gauss G t 1 l * cutoff (arg G t (l+k))

def residue (G : KineticMatrix) (t : ℝ) (k : Grid 4) :=
  wt G t * (∑' l, kernel G t k l) - κ/2 * cutoff (arg G t k / 2)

theorem integrated (r : Rule G t d) (k : Grid 4) :
    Approx (wt G t) (kernel G t k) (κ/2 * cutoff (arg G t k / 2)) (2000*d^2) := by
  let f (l : Grid 4) (q : ℝ) := gauss G t 1 l * gauss G t q (l+k)
  let g (q : ℝ) := κ/(1+q)^2 * gauss G t (q/(1+q)) k
  have hg : ContinuousOn g (Icc 0 1) := by
    have hn (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : 1+q ≠ 0 := by have := hq.1; positivity
    have hn' (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : (1+q)^2 ≠ 0 := pow_ne_zero _ (hn q hq)
    unfold g gauss
    fun_prop (disch := assumption)
  have hh (l : Grid 4) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : |f l q| ≤ gauss G t 1 l := by
    rw [abs_of_pos (show 0 < f l q from mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.1) (arg_nonneg r.wide r.time _)))
  have he := Approx.integral (f:=f) zero_le_one (by intro l; unfold f gauss; fun_prop)
    hg r.ordinary.summable hh (fun q hq => conv_rule r hq k)
  rw [mul_one,show (∫ q in (0:ℝ)..1, g q) = _ from convolution_integral G t k] at he
  simpa only [kernel,cutoff,f,gauss,intervalIntegral.integral_const_mul] using he

end Twist
end Critical.TwoLoop.Quadrature
