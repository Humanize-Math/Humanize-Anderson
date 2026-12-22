import Critical.ClockProfileMicro

/-! Recover the lower endpoint in the original coordinates. The
microscopic variance expansion, finite part and kinetic Hessian are
specified before division by the initial variance. -/
noncomputable section
namespace Critical.TwoLoop.Profile
set_option maxHeartbeats 420000

variable {i C N K δ D L q A : ℝ}

structure Start (s : Schedule i C N K δ) (D L q A : ℝ) where
  size : Size C K N δ
  microscopic : -L < s.time 0
  stop : s.time s.n < 0
  start : s.time 0+L ≤ C*Real.log N
  tiny : 2*s.time 0 ≤ -N
  const : |A| ≤ C
  pos : 0 < D
  upper : D ≤ C
  lower : 1 ≤ D*C
  variance : 0 < q
  scale : q ≤ C/N
  b : ℝ
  actual : 0 < b
  cap : b ≤ C/N
  micro : Microscopic b q D A (Real.exp (2*s.time 0)) (s.time 0+L) C (N^(-δ))
  V : Matrix (Fin 4) (Fin 4) ℝ
  determinant : (s.node 0).clock i = Real.sqrt ((1+V).det)/(D*b)
  entries : ∀ i j, |V i j| ≤ C*b
  trace : |V.trace-D*b/4| ≤ C*b*N^(-δ)

namespace Start
variable {s : Schedule i C N K δ} (p : Start s D L q A)

def point : Endpoint where
  run := s.run
  D := D
  q := q
  A := A
  L := L
  U := (p.b-q)/q^2
  b₀ := p.b
  e := (p.b-q)/q^2 - D*(s.time 0 + L) - A + D/2
  r := min ((s.node 0).clock i) (1/(D*q))
  microscopic := p.microscopic
  macroscopic := p.stop
  hq := p.variance
  hD := p.pos
  hU := by change _ = D*(s.time 0 + L) + _ - _ + _; ring
  hsmall := by
    have hq := p.variance
    rw [show 1+q*((p.b-q)/q^2)=p.b/q by field_simp; ring]
    exact div_pos p.actual p.variance
  hlow := by have := p.variance; field_simp
  hr := lt_min (zero_lt_one.trans_le ((s.node 0).large s.ctrl))
    (div_pos zero_lt_one (mul_pos p.pos p.variance))
  hra := min_le_left _ _
  hry := min_le_right _ _

theorem cap_small : p.b ≤ C*N^(-δ) := by
  refine p.cap.trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left p.size.lower (zero_le_one.trans p.size.unit)

theorem trace_test : p.point.TraceTest K (N^(-δ)) := by
  have hc : 0 < C := zero_lt_one.trans_le p.size.unit
  have hb := p.actual
  have hd := p.pos
  have hn := zero_lt_one.trans_le p.size.large
  have he : 512*C^3 ≤ K*D := by
    linarith only [mul_le_mul_of_nonneg_left p.size.limit hd.le,
      mul_le_mul_of_nonneg_left p.lower (by positivity : 0 ≤ 512*C^3)]
  have he' : C ≤ K*D := by
    linarith only [he,hc,pow_le_pow_right₀ p.size.unit (show 1 ≤ 3 by decide)]
  refine ⟨p.V,C*p.b,p.determinant,by positivity,?_,p.entries,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp p.cap) hc.le,p.size.scale]
  · change |p.V.trace-D*p.b/4| ≤ K*N^(-δ)*(D*p.b)
    exact p.trace.trans (by linarith only [mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ p.b*N^(-δ))])
  · change (C*p.b)^2 ≤ K*N^(-δ)*(D*p.b)/512
    linarith only [mul_le_mul_of_nonneg_left p.cap_small (by positivity : 0 ≤ 512*C^2*p.b),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ p.b*N^(-δ))]

theorem lattice_bound (hlog : C*(Real.log N+2) ≤ N*N^(-δ)) :
    q*|p.micro.Z| ≤ C^2*N^(-δ) := by
  have hc : 0 < C := zero_lt_one.trans_le p.size.unit
  have hn := zero_lt_one.trans_le p.size.large
  have ha : N^(-δ) ≤ 1 := (Real.rpow_le_rpow_of_exponent_le p.size.large
    (neg_nonpos.mpr p.size.positive.le)).trans_eq (Real.rpow_zero N)
  have he : |p.micro.Z| ≤ C*(N*N^(-δ)) := by
    have h₀ : 0 ≤ s.time 0+L := by linarith only [p.microscopic]
    have h₁ := mul_le_mul p.upper p.start h₀ hc.le
    have h₂ := mul_nonneg p.pos.le h₀
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp p.micro.lattice,abs_le.mp p.const,h₁,h₂,
      mul_le_mul_of_nonneg_left hlog hc.le,mul_le_mul_of_nonneg_left ha hc.le,
      mul_le_mul_of_nonneg_left p.size.unit hc.le,hc]
  exact (mul_le_mul p.scale he (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

end Start
end Critical.TwoLoop.Profile
