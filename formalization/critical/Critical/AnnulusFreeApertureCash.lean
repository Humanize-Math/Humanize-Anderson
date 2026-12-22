import Critical.AnnulusFreeShortage

noncomputable section
namespace Critical.Tangent.FreeSum
open Real
set_option maxHeartbeats 560000

variable {N A P c g n Q H B θ : ℝ}

theorem aperture_rare (hn : 64 ≤ N) (ha : N ≤ A)
    (hp : 0 ≤ P) (hg : 1 ≤ g*A) (hc : 1 ≤ c)
    (h₀ : 0 ≤ n) (hu : n ≤ exp A) :
    let M := exp ((P+18)*A)
    let D := exp (-256*((P+62)*A))
    n^4 * (3*(sqrt (D*M/(c/8*g/2))*M)) ≤ g/(2*N^8) := by
  intro M D
  have hn' : 0 < N := by linarith
  have hA := hn'.trans_le ha
  have hg' : 0 < g := pos_of_mul_pos_left (zero_lt_one.trans_le hg) hA.le
  have hc' := zero_lt_one.trans_le hc
  have he : A ≤ exp A := by linarith only [add_one_le_exp A]
  have he' : 16 ≤ exp A := by linarith only [hn,ha,he]
  have hm : 0 < M := exp_pos _
  have hd : 0 < D := exp_pos _
  have hi : (c/8*g/2)⁻¹ ≤ exp (2*A) := by
    refine le_trans (b:=16*A) ?_ ?_
    · rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith only [hg,mul_le_mul_of_nonneg_right hc (mul_pos hg' hA).le]
    rw [two_mul,exp_add]
    exact mul_le_mul he' he hA.le (exp_pos A).le
  have hs : sqrt (D*M/(c/8*g/2)) ≤ exp (-((P+41)*A)) := by
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ D*M)).trans ?_
    unfold D M
    rw [←exp_add,←exp_add,←exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith only [hA,mul_nonneg hp hA.le]
  refine le_trans (b:=exp (-(18*A))) ?_ ?_
  · refine (mul_le_mul (pow_le_pow_left₀ h₀ hu 4)
      (mul_le_mul (show 3 ≤ exp A by linarith only [he'])
        (mul_le_mul_of_nonneg_right hs hm.le) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    unfold M
    rw [←exp_nat_mul,←exp_add,←exp_add,←exp_add]
    congr 1
    push_cast
    ring
  have hs' : 2*N^8*A ≤ exp (18*A) := by
    refine (mul_le_mul (mul_le_mul (show 2 ≤ exp A by linarith only [he'])
      (pow_le_pow_left₀ hn'.le (ha.trans he) 8) (by positivity) (exp_pos A).le)
      he hA.le (by positivity)).trans ?_
    rw [←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
    push_cast
    linarith
  rw [exp_neg,le_div_iff₀ (by positivity),←div_eq_inv_mul,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs' hg'.le)
  nlinarith only [mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 2*N^8)]

theorem aperture_rate {p a : ℝ} (hn : 64 ≤ N) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (hp' : p ≤ N) (hQ : Q ≤ g/N^11)
    (ha : a ≤ g/(2*N^8)) : (2*Q)*p+a ≤ g/N^8 := by
  have hn' : 0 < N := by linarith
  have hf : 2*Q*p ≤ g/(2*N^8) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ) ≤ 2)) hp' hp
      (by positivity)).trans ?_
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show 4 ≤ N^2 by nlinarith only [hn])
      (show 0 ≤ g*N^9 by positivity)]
  linarith only [show g/(2*N^8) = g/N^8/2 by ring,hf,ha]

theorem aperture_scale {p a : ℝ} (hn : 64 ≤ N) (hg : 0 ≤ g)
    (hh : 0 ≤ H) (hb : 0 ≤ B) (hb' : B ≤ 2*N*H)
    (hu : (2*Q)*p+a ≤ g/N^8) :
    (2*Q*B)*p+a*B ≤ g*H/N^6/4 := by
  have hn' : 0 < N := by linarith
  rw [show (2*Q*B)*p+a*B = (2*Q*p+a)*B by ring]
  refine (mul_le_mul hu hb' hb (by positivity)).trans ?_
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (show 8 ≤ N by linarith only [hn])
    (show 0 ≤ g*H*N^7 by positivity)]

end Critical.Tangent.FreeSum
