import Critical.ClockCubic

/-! The two microscopic expansions and the backwards scalar
equation also supply the a priori closeness of the variance.
No separate variance-closeness assumption is used. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}

variable {q b t y M Z E : ℝ}

private theorem insertion (ht : 0 < t) (hd : 0 < D) (hu : D ≤ 1) (hb : 0 < b)
    (hy : |y-t*M| ≤ q*E/24) (hm : |y+D/8*b| ≤ q*E/24) :
    |(1-Real.exp (-t))*M| ≤ b/8+q*E/12 := by
  obtain ⟨hl,hh,_⟩ := Endpoint.CubicTest.zero_mode ht
  have he : |(1-Real.exp (-t))*M| ≤ |t*M| := by
    rw [abs_mul,abs_mul,abs_of_pos hl,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  refine he.trans (abs_le.mpr ?_)
  constructor <;> linarith only [abs_le.mp hy,abs_le.mp hm,
    mul_le_mul_of_nonneg_right hu hb.le,mul_pos hd hb,hb]

private theorem preliminary (ht : 0 < t) (hd : 0 < D) (hu : D ≤ 1) (hb : 0 < b)
    (hq : 0 < q) (hy : |y-t*M| ≤ q*E/24) (hm : |y+D/8*b| ≤ q*E/24)
    (hv : |b-(q+q^2*Z+4*q*(1-Real.exp (-t))*M)| ≤ q^2*E/6) :
    |b-q| ≤ q^2*|Z| + q*b/2 + q^2*E/2 := by
  have hi := insertion ht hd hu hb hy hm
  let c := q+q^2*Z+4*q*(1-Real.exp (-t))*M
  have hc : |c-q| ≤ q^2*|Z| + 4*q*(b/8+q*E/12) := by
    unfold c
    rw [show ∀ a d : ℝ, q+a+4*q*d*M-q = a+4*q*(d*M) by intros;ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < 4*q)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by positivity))
  have hr : |b-c| ≤ q^2*E/6 := hv
  linarith only [abs_sub_le b c q,hc,hr]

theorem variance_close (ht : 0 < t) (hd : 0 < D) (hu : D ≤ 1) (hb : 0 < b)
    (hq : 0 < q) (hs : q ≤ 1/12) (hf : q ≤ E/24) (hz : q*|Z| ≤ E/24)
    (hy : |y-t*M| ≤ q*E/24) (hm : |y+D/8*b| ≤ q*E/24)
    (hv : |b-(q+q^2*Z+4*q*(1-Real.exp (-t))*M)| ≤ q^2*E/6) :
    D*|b-q| ≤ q*E/3 := by
  have hp : 0 ≤ E := by linarith only [hf,hq]
  have h₁ := mul_le_mul_of_nonneg_left hz hq.le
  have h₂ := mul_le_mul_of_nonneg_left hf hq.le
  have h₃ := mul_le_mul_of_nonneg_right hs (mul_nonneg hq.le hp)
  have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (b-q)) hq.le
  have h₅ := mul_le_mul_of_nonneg_right hs (abs_nonneg (b-q))
  refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans ?_
  linarith only [h₁,h₂,h₃,h₄,h₅,preliminary ht hd hu hb hq hy hm hv,mul_nonneg hq.le hp]

end Critical.TwoLoop.Return
