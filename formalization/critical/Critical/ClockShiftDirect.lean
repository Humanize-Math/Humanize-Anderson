import Critical.ClockShiftPrice

/-! The Wdirect covariance with slots (k,l;−l,−k) and its centered difference. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 450000
variable {G D : KineticMatrix} {k l : Grid 4} {t b ρ : ℝ}

def direct (G D : KineticMatrix) (t b : ℝ) (k l : Grid 4) :=
  let x := arg G t l
  let y := arg G t k
  1+b*κ*(2*(1-cutoff x)+2*(1-cutoff y)+2*halfJ (arg G t (l+k))+
    halfJ (arg G t (l-k)))-2*arg D t l*cutoff x-2*arg D t k*cutoff y

theorem arg_neg (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    arg G t (-k) = arg G t k := by
  simp only [arg,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem direct_zero (G D : KineticMatrix) (t b : ℝ) (l : Grid 4) :
    direct G D t b 0 l = profile G D t b l := by
  have he (A : KineticMatrix) : arg A t 0 = 0 := by
    simp [arg,matrixForm,periodicFrequency,gridPoint]
  have hc : cutoff 0 = 1 := by simp [cutoff]
  simp only [direct,profile,zero_add,add_zero,sub_zero,he,hc]
  ring

theorem difference (hs : ∀ i j, G i j = G j i) (D : KineticMatrix) (t b : ℝ)
    (k l : Grid 4) :
    (direct G D t b k l+direct G D t b (-k) l)/2-direct G D t b 0 l =
      correction (arg G t l) (arg G t k) (cross G t k l) t b (axisValue D k) := by
  rw [direct_zero]
  simp only [direct,profile,sub_neg_eq_add,← sub_eq_add_neg,arg_neg,
    arg_add hs,arg_sub hs,correction,shiftedJ,show arg D t k = t*axisValue D k from rfl]
  ring

def jet (G D : KineticMatrix) (t b : ℝ) (k l : Grid 4) :=
  ((direct G D t b k l + direct G D t b (-k) l)/2-direct G D t b 0 l)/t

theorem jet_error (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hD : ∀ i j, |D i j| ≤ 2) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) (ht : t = ρ^2) (hb : |b| ≤ 1) (l : Grid 4) :
    |gauss G t 1 l*jet G D t b k l-derivative G D t b k l| ≤
      43200000000*ρ*gauss G t (1/2) l := by
  have hp : 0 < t := by rw [ht]; positivity
  obtain ⟨_,hu,_⟩ := axisMatrix_bounds hG hk
  have h₁ := arg_nonneg hG hp (l+k)
  have h₂ := arg_nonneg hG hp (l-k)
  rw [arg_add hs] at h₁
  rw [arg_sub hs] at h₂
  have ha := correction_error (arg_nonneg hG hp l) hρ hr ht (arg_nonneg hG hp k)
    (show arg G t k ≤ 192*t by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu hp.le)
    ((cross_bound hG hs hρ ht k l).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hu) hρ.le)) h₁ h₂ (axisValue_bound hD hk) hb
  have he : Real.exp (-(arg G t l)) = gauss G t 1 l := by simp [gauss]
  have hf : Real.exp (-(arg G t l/2)) = gauss G t (1/2) l := by
    rw [gauss,show -(arg G t l/2) = -(1/2)*arg G t l by ring]
  rw [he,hf] at ha
  have hu' : gauss G t 1 l * (b*κ*(arg G t k+3*evenSlope
      (arg G t l) (arg G t k) (cross G t k l))-2*t*axisValue D k) =
        t*derivative G D t b k l := by
    rw [derivative,show arg G t k = t*axisValue G k from rfl]
    have hi := evenSlope_eq G t k l
    rw [show arg G t k = t*axisValue G k from rfl] at hi
    linarith only [congrArg (fun x => b*κ*x) hi]
  rw [hu'] at ha
  rw [jet,difference hs,← mul_div_assoc,div_sub' hp.ne',abs_div,abs_of_pos hp,
    div_le_iff₀ hp]
  linarith only [ha]

end Critical.TwoLoop.Quadrature

