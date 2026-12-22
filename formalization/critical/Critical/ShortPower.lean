import Critical.ShortLimit
import Critical.ShortRate

/-! Scale bookkeeping in the localized estimate of Section 13.
The inverse in the error term costs (d/w)². Two factors of w/d
survive. The middle term of the smoothed resolvent has two exterior
factors of size 1 + M² with M = N^(1/50). -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1000000

def fee (K : ℝ) := 2+3*K+4*K^3

theorem fee_one {K : ℝ} (hK : 0 ≤ K) : 1 ≤ fee K := by
  unfold fee
  linarith only [hK,pow_nonneg hK 3]

theorem middle_cost {N K : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K) :
    (K*(1+(N^(1/50:ℝ))^2))*(K*N^(-2/5:ℝ))*(K*(1+(N^(1/50:ℝ))^2))
      ≤ 4*K^3*N^(-1/50:ℝ) := by
  have hn := zero_lt_one.trans_le hN
  have hu : 1 ≤ N^(1/50:ℝ) := Real.one_le_rpow hN (by norm_num)
  have he : 1 + (N^(1/50:ℝ))^2 ≤ 2*(N^(1/50:ℝ))^2 := by
    linarith only [one_le_pow₀ (n := 2) hu]
  calc
    _ ≤ (K*(2*(N^(1/50:ℝ))^2))*(K*N^(-2/5:ℝ))*(K*(2*(N^(1/50:ℝ))^2)) := by gcongr
    _ = 4*K^3*((N^(1/50:ℝ))^4*N^(-2/5:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
        (by positivity)

theorem coupling_lower {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {φ : UnitTorusMollifier}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {N D ξ a : ℝ} (b : Record.Band φ W N D ξ a) :
    1/(2*N) ≤ b.p.g^2 := by
  have he : b.p.i.y = 2*Real.pi^2*(b.p.g⁻¹)^2 := b.p.i.reciprocal
  have hn := zero_lt_one.trans_le b.param.hn
  have hg := sq_pos_of_pos b.p.g_positive
  have hp : 1 ≤ 2*Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
  rw [inv_pow,← div_eq_mul_inv] at he
  rw [div_le_iff₀ (by positivity : 0 < 2*N),mul_comm]
  exact hp.trans ((div_le_iff₀ hg).mp (he.symm.trans_le b.p.size.upper))

def Paid (N K δ w d : ℝ) : Prop :=
  w/d ≤ 1/2*(N⁻¹)^2 ∧ K^2/(10*δ)*(w/d)^2 ≤ 1/2*(N⁻¹)^2

theorem eventually_paid {β r δ : ℝ} (h : β < r) (K : ℝ) :
    ∀ᶠ N in atTop, Paid N K δ (Real.exp (-r*N)) (Real.exp (-(β*N))) := by
  filter_upwards [exp_payment 1 (r-β) (by linarith) 2 (show (0:ℝ)<1/2 by norm_num),
    exp_payment (K^2/(10*δ)) (2*(r-β)) (by linarith) 2 (show (0:ℝ)<1/2 by norm_num)]
    with N he hf
  unfold Paid
  rw [← Real.exp_sub,show -r*N - -(β*N) = -(r-β)*N by ring,
    ← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-(r-β)*N) = -(2*(r-β))*N by push_cast; ring]
  exact ⟨by simpa only [one_mul] using he,hf⟩

theorem Paid.tail {N K δ w d g : ℝ} (h : Paid N K δ w d) (hn : 1 ≤ N)
    (hg : 1/(2*N) ≤ g^2) :
    w/d ≤ N^(-1/50:ℝ)*g^2 ∧ K^2/(10*δ)*(w/d)^2 ≤ N^(-1/50:ℝ)*g^2 := by
  have hp := zero_lt_one.trans_le hn
  have he : 1/2*(N⁻¹)^2 ≤ N^(-1/50:ℝ)*g^2 := by
    rw [show 1/2*(N⁻¹)^2 = N^(-1:ℝ)*(1/(2*N)) by rw [Real.rpow_neg_one]; field_simp; ring]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hg
      (by positivity) (by positivity)
  exact ⟨h.1.trans he,h.2.trans he⟩

theorem defect_cost {K δ w d f R e : ℝ} (hd : 0 < d) (hw : 0 < w) (hδ : 0 < δ)
    (hk : 0 ≤ K) (hf : f ≤ K) (hr : R ≤ (d/w)^2/(10*δ)) (he : e ≤ K*(w/d)^4)
    (hr₀ : 0 ≤ R) (he₀ : 0 ≤ e) :
    f * (R * e) ≤ K^2/(10*δ)*(w/d)^2 := by
  refine (mul_le_mul hf (mul_le_mul hr he he₀ (by positivity))
    (mul_nonneg hr₀ he₀) hk).trans_eq ?_
  field_simp
  ring

end Critical.ShortTest
