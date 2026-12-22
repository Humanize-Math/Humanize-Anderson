import Critical.AlarmMeanBackward

/-! Scale bookkeeping for the mean and variance dynamics. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Set
set_option maxHeartbeats 850000

variable {N H a b d v I T Z u K x y : ℝ}

theorem coarse_product (hn : 0 < N) (hh : 0 ≤ H) (hu : H ≤ 1) (ha : a ≤ H/Real.sqrt N)
    (hb : b ≤ H/Real.sqrt N) (hb' : 0 ≤ b) : a*b ≤ H/N := by
  refine (mul_le_mul ha hb hb' (by positivity)).trans ?_
  rw [← sq,div_pow,Real.sq_sqrt hn.le]
  exact div_le_div_of_nonneg_right (by nlinarith only [hh,hu]) hn.le

theorem coarse_small (hn : 1 ≤ N) (hh : 0 ≤ H) : H/Real.sqrt N ≤ H :=
  div_le_self hh (Real.one_le_sqrt.mpr hn)

theorem flow_budget (hn : 0 < N) (hh : 0 ≤ H) (hu : H ≤ 1)
    (ha : |a| ≤ H/Real.sqrt N) (hb : b ≤ H/Real.sqrt N) (hb' : 0 ≤ b)
    (hd : |d| ≤ 1) (hv : |v-I| ≤ H)
    (hz : |Z| ≤ H/N+H*Real.exp (-u)) (ht : |T| ≤ H/N) :
    |(2*a+2*d*a^2+2*v*b+Z)-2*a-2*I*b| ≤
      12*H/N + 12*H*Real.exp (-u) + 12*H*b ∧
    |2*T + 8*d*a*b| ≤ 12*H/N := by
  have h₀ : a^2 ≤ H/N := by
    simpa only [← sq,sq_abs] using coarse_product hn hh hu ha ha (abs_nonneg _)
  have h₁ : |d*a^2| ≤ H/N := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    exact (mul_le_of_le_one_left (sq_nonneg _) hd).trans h₀
  have h₂ : |(v-I)*b| ≤ H*b := by
    rw [abs_mul,abs_of_nonneg hb']
    exact mul_le_mul_of_nonneg_right hv hb'
  have h₃ : |d*a*b| ≤ H/N := by
    rw [abs_mul,abs_mul,abs_of_nonneg hb']
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hd) hb').trans
      (coarse_product hn hh hu ha hb hb')
  have hp := div_nonneg hh hn.le
  have hq := mul_nonneg hh hb'
  have hr := mul_nonneg hh (Real.exp_pos (-u)).le
  rw [mul_div_assoc]
  constructor
  · obtain ⟨hl,hu'⟩ := abs_le.mp h₁
    obtain ⟨hm,hv'⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith only [hl,hm,(abs_le.mp hz).1,hp,hq,hr],
      by linarith only [hu',hv',(abs_le.mp hz).2,hp,hq,hr]⟩
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₃).1,(abs_le.mp ht).1,hp],
      by linarith only [(abs_le.mp h₃).2,(abs_le.mp ht).2,hp]⟩

def meanScale (K B : ℝ) := 2*(B + 4 + 3*K)

theorem meanScale_lower {B : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) :
    1 ≤ meanScale K B := by unfold meanScale; linarith only [hk,hb]

theorem backward_budget {B m : ℝ} (hn : 0 < N) (hh : 0 ≤ H) (hk : 0 ≤ K) (hu : 0 ≤ B)
    (ha : |a| ≤ H) (hb : b ≤ B/N) (hd : |d-1| ≤ 1/N)
    (hm : m ≤ K*N)
    (he : |a + I*b| ≤ H*b +
      (3*(H/N) + H*Real.exp (-x) + H*Real.exp (-y)+3*m*(H/N/N))) :
    |2*d*a + 2*I*b| ≤ meanScale K B*H/N + meanScale K B*H*Real.exp (-x) +
      meanScale K B*H*Real.exp (-y) := by
  have h₁ : |(d-1)*a| ≤ H/N := by
    rw [abs_mul]
    exact (mul_le_mul hd ha (abs_nonneg a) (by positivity)).trans_eq (by ring)
  have h₂ : H*b ≤ B*(H/N) :=
    (mul_le_mul_of_nonneg_left hb hh).trans_eq (by ring)
  have h₃ : m*(H/N/N) ≤ K*(H/N) :=
    (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by field_simp; ring)
  have h₅ (z : ℝ) : 2*H*Real.exp (-z) ≤ meanScale K B*H*Real.exp (-z) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold meanScale; linarith only [hk,hu]) hh) (Real.exp_pos _).le
  rw [mul_div_assoc]
  have h₆ : meanScale K B*(H/N) = 2*(B*(H/N)+4*(H/N)+3*(K*(H/N))) := by
    unfold meanScale
    ring
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h₁).1,h₂,h₃,h₆,(abs_le.mp he).1,h₅ x,h₅ y]
  · linarith only [(abs_le.mp h₁).2,h₂,h₃,h₆,(abs_le.mp he).2,h₅ x,h₅ y]

end Critical.Shield.Alarm.Mass
