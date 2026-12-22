import Critical.ClockAxisMatrix

/-! The derivative of the angular covariance leg, including both translated quadratic terms. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 550000

variable {G D : KineticMatrix} {k : Grid 4} {t d q b : ℝ}

def slopeEntry (G : KineticMatrix) (t : ℝ) (k l : Grid 4) (q : ℝ) :=
  (q-1)/2*(axisValue G k*gauss G t (1+q*(1/2)) l -
    q*16384*insertion G (axisMatrix G k) t (1+q*(1/2)) l)

def slope (G : KineticMatrix) (t : ℝ) (k l : Grid 4) :=
  ∫ q in (0:ℝ)..1, slopeEntry G t k l q

def derivative (G D : KineticMatrix) (t b : ℝ) (k l : Grid 4) :=
  b*κ*(axisValue G k*gauss G t 1 l + 3*slope G t k l) -
    2*axisValue D k*gauss G t 1 l

namespace Rule
variable (r : Rule G t d)
include r

omit r in
theorem slope_weights (hq : q ∈ Icc 0 1) :
    |(q-1)/2| ≤ 1 ∧ |q*16384| ≤ 16384 := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [hq.1,hq.2]

theorem slope_sum (hk : squareSum (periodicFrequency 1 k) ≤ 128) (hq : q ∈ Icc 0 1) :
    Approx (wt G t) (fun l => slopeEntry G t k l q)
      ((-axisValue G k/4)*((1-q)*(κ*4/(2*(1+q*(1/2))^3)))) (220000000*d) := by
  obtain ⟨hl,hu,ha⟩ := axisMatrix_bounds r.wide hk
  have hp := r.step
  have hv : 1 ≤ 1+q*(1/2) := by linarith only [hq.1]
  have hw : 1+q*(1/2) ≤ 2 := by linarith only [hq.2]
  have he := (((r.main hv hw).scale (axisValue G k)).sub
    ((r.quadratic ha (axisMatrix_symm G k) hv hw).scale (q*16384))).scale ((q-1)/2)
  rw [axisMatrix_trace r.positive] at he
  have h₀ := he.mono (show _ ≤ 220000000*d by
    rw [abs_of_nonneg hl]
    refine (mul_le_of_le_one_left (by positivity) (slope_weights hq).1).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,
      mul_le_mul_of_nonneg_right (slope_weights hq).2 hp.le,hp])
  convert h₀ using 1
  have := hq.1
  field_simp
  ring

theorem slope_integral (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    Approx (wt G t) (slope G t k) (-(κ*axisValue G k)/6) (220000000*d) := by
  obtain ⟨hl,hu,ha⟩ := axisMatrix_bounds r.wide hk
  let H (l : Grid 4) := 192*gauss G t 1 l + 16384*|insertion G (axisMatrix G k) t 1 l|
  have hs : Summable H := (r.ordinary.summable.mul_left _).add
    ((r.quadratic ha (axisMatrix_symm G k) le_rfl (by norm_num)).summable.abs.mul_left _)
  have he (l : Grid 4) (q : ℝ) (hq : q ∈ Icc 0 1) : |slopeEntry G t k l q| ≤ H l := by
    obtain ⟨h₁,h₂⟩ := slope_weights hq
    have hm := r.mono (show 1 ≤ 1+q*(1/2) by linarith only [hq.1]) l
    have hg (v : ℝ) : 0 < gauss G t v l := Real.exp_pos _
    rw [slopeEntry,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h₁).trans ((abs_sub _ _).trans ?_)
    unfold H insertion
    rw [abs_mul,abs_of_nonneg hl,abs_of_pos (hg _),abs_mul,abs_mul (arg _ _ _),abs_mul (arg _ _ _),abs_of_pos (hg _),
      abs_of_pos (hg _)]
    exact add_le_add (mul_le_mul hu hm (hg _).le (by norm_num))
      (mul_le_mul h₂ (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (hg _).le) (by norm_num))
  have hc := (continuousOn_const (c := -axisValue G k/4)).mul
    (damp_cont (by norm_num : (0:ℝ) ≤ 1/2))
  have hi := Approx.integral zero_le_one
    (fun l => by unfold slopeEntry insertion gauss; fun_prop : ∀ l, Continuous (slopeEntry G t k l))
    hc hs he (fun _ hq => r.slope_sum hk hq)
  rw [intervalIntegral.integral_const_mul,damp_integral (by norm_num : (0:ℝ) ≤ 1/2),mul_one] at hi
  convert hi using 1
  ring

theorem derivative_sum (hD : ∀ i j, |D i j| ≤ 2)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) (hb : |b| ≤ 1) :
    Approx (wt G t) (derivative G D t b k)
      ((κ^2*b*axisValue G k-4*κ*axisValue D k)/2) (670000000*d) := by
  obtain ⟨hl,hu,_⟩ := axisMatrix_bounds r.wide hk
  have hp := r.step
  have he := ((((r.ordinary.scale (axisValue G k)).add ((r.slope_integral hk).scale 3)).scale
    (b*κ)).sub (r.ordinary.scale (2*axisValue D k)))
  have hh : |b*κ| ≤ 1 := by
    rw [abs_mul,abs_of_pos κ_pos]
    exact (mul_le_of_le_one_left κ_pos.le hb).trans κ_le
  have hv := he.mono (show _ ≤ 670000000*d by
    rw [abs_of_nonneg hl,abs_mul 2]
    norm_num
    have h₁ := mul_le_of_le_one_left
      (show 0 ≤ axisValue G k*(2000*d)+3*(220000000*d) by positivity) hh
    linarith only [h₁,mul_le_mul_of_nonneg_right hu hp.le,
      mul_le_mul_of_nonneg_right (axisValue_bound hD hk) hp.le,hp])
  convert hv using 1
  ring

end Rule
end Critical.TwoLoop.Quadrature

