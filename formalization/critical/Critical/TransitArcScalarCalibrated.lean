import Critical.TransitArcScalarVelocity


noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Tangent Tangent.Origin Set
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
set_option maxHeartbeats 440000

namespace EarlyRows
variable {N g b σ l μ H : ℝ} {F T : Bloc →ₗ[ℝ] ℝ} {L : MatrixData}


open LinearFlow Cubic.Feed
variable {K δ : ℝ} {a : Coordinates.Kinetic}

theorem calibrated (h : EarlyRows N g b F T)
    (hn : Wide N) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hx : N*g^2 ∈ Icc (2:ℝ) 64) (hf : |F (0,μ,2*g*l,σ • L)| ≤ tangentSize (root N) σ)
    (ha : ‖a‖ ≤ Meter.radius) (hH : Meter.LeadingBounds H)
    (hk : H ≤ K) (hk' : 102401 ≤ K) (hp : 8*K^6 ≤ root N) (hd : δ < 1/200) :
    let d := Meter.leading a
    let e := Meter.leadingMark a L
    |Scalar.clock N d e b (T (0,μ,2*g*l,σ • L)/σ) -
      Scalar.clock N d e (g^2) (2*g*l/σ)| ≤ N^(-(2*δ)) := by
  intro d e
  have hN := zero_lt_one.trans_le hn.1
  have hg := h.positive
  have ht : 1 ≤ root N := by linarith only [hn.2.1]
  have ht' := zero_lt_one.trans_le ht
  have h₀ : 1 ≤ g * Real.sqrt N := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hN.le]
    linarith only [hx.1]
  have h₁ : |l| ≤ 800*σ*g := by
    have hu := origin_slope hl hs
    refine hu.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hN)).mpr ?_)
    rw [mul_assoc (800*σ)]
    exact le_mul_of_one_le_right (by positivity) h₀
  let v := T (0,μ,2*g*l,σ • L)/σ
  let v₀ := 2*g*l/σ
  have h₂ : 25000*g^2/root N^4 ≤ 1/(N*root N^2) := by
    have h₃ : 25000*(N*g^2) ≤ root N^2 := by
      have hh := le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0)
      linarith only [hh,hn.2.1,hx.2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (root N))]
  have hv : |v-v₀| ≤ 1/(N*root N^2) := (h.response ht hs hL h₁ hf).trans h₂
  have hb : |b-g^2| ≤ 1/(N*root N^2) := by
    refine h.value.trans (le_trans ?_ h₂)
    have h₃ : g^2/root N^5 ≤ g^2/root N^4 :=
      div_le_div_of_nonneg_left (sq_nonneg g) (by positivity) (pow_le_pow_right₀ ht (by decide))
    have h₄ : 0 ≤ g^2/root N^4 := by positivity
    simp only [div_eq_mul_inv] at h₃ h₄ ⊢
    linarith only [h₃,h₄]
  have hu : 1/(N*root N^2) ≤ 1/N :=
    one_div_le_one_div_of_le hN (le_mul_of_one_le_right hN.le (one_le_pow₀ ht))
  have hg' : 1/H ≤ N*g^2 := (one_div_le_one_div_of_le zero_lt_one hH.1).trans
    (by linarith only [hx.1])
  have hb' : 1/H ≤ N*b := by
    have hh := (abs_le.mp (hb.trans hu)).1
    have hi := mul_le_mul_of_nonneg_left hh hN.le
    rw [mul_neg,mul_one_div_cancel hN.ne'] at hi
    have hhi := one_div_le_one_div_of_le zero_lt_one hH.1
    linarith only [hi,hhi,hx.1]
  have hv₀ : |v₀| ≤ 102400/N := by
    unfold v₀
    rw [abs_div,abs_of_pos hs,abs_mul,abs_of_pos (by positivity : 0 < 2*g)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hs.le).trans ?_
    rw [div_le_div_iff₀ hs hN]
    linarith only [mul_le_mul_of_nonneg_right hx.2 hs.le]
  have hv' : |v| ≤ K/N := by
    have hh := abs_sub_le v v₀ 0
    rw [sub_zero,sub_zero] at hh
    refine (hh.trans (add_le_add (hv.trans hu) hv₀)).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hk']) hN.le
  exact Scalar.close_start hn.1 hd (hH.range ha hL hN hb') (hH.range ha hL hN hg')
    hk hp hv' (hv₀.trans (div_le_div_of_nonneg_right (by linarith only [hk']) hN.le)) hb hv

end EarlyRows
end Critical.Shield.Method.Vary.Gauge
