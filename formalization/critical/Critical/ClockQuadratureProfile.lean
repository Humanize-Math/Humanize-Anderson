import Critical.ClockQuadratureLog

/-! The two smoothed-slot functions of the projected covariance.
The auxiliary q integral removes the apparent singularity at s = 0. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set

def cutoff (x : ℝ) := ∫ q in (0:ℝ)..1, Real.exp (-q*x)
def halfJ (x : ℝ) := ∫ s in (0:ℝ)..(1/2), (cutoff (s*x) - 1)/s

theorem kernel_difference (x s : ℝ) (hs : 0 < s) :
    (1-cutoff (s*x))/s = ∫ q in (0:ℝ)..1, (1-q)*x*Real.exp (-(q*s)*x) := by
  let f (q : ℝ) := Real.exp (-q*(s*x))
  let g (q : ℝ) := (1-q)*x*Real.exp (-(q*s)*x)
  have hc : Continuous f := by unfold f; fun_prop
  have hd : Continuous g := by unfold g; fun_prop
  have he (q : ℝ) :
      HasDerivAt (fun u => (1-u)*f u) (-(f q+s*g q)) q := by
    have hu := hasDerivAt_id' q
    convert (hu.const_sub 1).mul (hu.neg.mul_const (s*x)).exp using 1
    unfold f g
    rw [show -(q*s)*x = -q*(s*x) by ring]
    ring
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => (1-u)*f u) (a := 0) (b := 1) (fun q _ => he q)
    ((hc.add (continuous_const.mul hd)).neg.intervalIntegrable _ _)
  dsimp only at hk
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((continuous_const.mul hd).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    sub_self,zero_mul,sub_zero,one_mul,show f 0 = 1 by simp [f]] at hk
  change (1-(∫ q in (0:ℝ)..1, f q))/s = ∫ q in (0:ℝ)..1, g q
  exact (div_eq_iff hs.ne').mpr (by linarith only [hk])

theorem leg_eq (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    leg G t k = gauss G t 1 k * cutoff (arg G t k) := by
  rw [leg,cutoff,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  unfold gauss
  rw [← Real.exp_add]
  congr 1
  ring

theorem tilted_eq (G D : KineticMatrix) (t : ℝ) (k : Grid 4) :
    tilted G D t k = arg D t k * leg G t k := by
  unfold tilted leg insertion
  rw [intervalIntegral.integral_const_mul]

theorem log_eq (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    logarithmic G t k = (-gauss G t 1 k)*halfJ (arg G t k) := by
  rw [logarithmic,halfJ,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun s hs => ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hs
  rw [neg_mul,← mul_neg,← neg_div,neg_sub,kernel_difference _ s hs.1,
    ← intervalIntegral.integral_const_mul,damp]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  unfold insertion gauss
  rw [show -(1+q*s)*arg G t k = -1*arg G t k + -(q*s)*arg G t k by ring, Real.exp_add]
  ring

/-- 1+b W¹(0,p;-p,0) in physical coordinates. D is the unnormalized displacement b Z. -/
def profile (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :=
  let x := arg G t k
  1 + b*κ*(2*(1-cutoff x)+3*halfJ x) - 2*arg D t k*cutoff x

theorem profile_eq (G D : KineticMatrix) (t b : ℝ) (k : Grid 4) :
    gauss G t 1 k * profile G D t b k =
      gauss G t 1 k + b*κ*(2*(gauss G t 1 k-leg G t k)-3*logarithmic G t k)
        - 2*tilted G D t k := by
  rw [tilted_eq,leg_eq,log_eq,profile]
  ring

end Critical.TwoLoop.Quadrature

