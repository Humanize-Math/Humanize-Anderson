import Critical.LinearLifts
import Critical.AlarmBridgeTangents

/-! Corollary secant on real scales and for a fixed arbitrary reading matrix.
Both original endpoint measurements, including the cost of the temporary
mass replacements, are kept in the final estimate. -/
noncomputable section
namespace Critical.LinearFlow
open Filter Set Secant Coordinates
open scoped NNReal Interval
set_option maxHeartbeats 370000
variable {K δ κ N : ℝ}

theorem Joined.real_estimate (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {x z : Fast} {m : Kinetic} {y : ℝ} {G : Kinetic},
      Joined x z m y G K N δ κ →
      Chain x z (Secant.normalize N y G) (factor K * N ^ (-δ) * Secant.weight N y G)
        (Real.exp (-(4*κ)*N)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(5:ℕ))
    (4*κ) (by positivity)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (1:ℝ)] with N hN hn
  rw [Real.rpow_natCast] at hN
  rintro x z m y G ⟨k,u,f,θ,hx,hz,hl,hs,h⟩
  refine ⟨k,u,f,θ,fun _ => Real.exp (-(8*κ)*N),hx,hz,hs,?_,?_⟩
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      show -(8*κ)*N = -(4*κ)*N + -(4*κ)*N by ring,Real.exp_add,← mul_assoc]
    have hu := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-(4*κ)*N)).le
    rw [mul_assoc] at hu
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hu.trans hN.le)
  intro i hi
  obtain ⟨hθ,hf,he⟩ := h i hi
  have hw : 0 ≤ Secant.weight N y G := by
    have := zero_lt_one.trans_le hn
    unfold Secant.weight
    positivity
  refine ⟨hθ,?_,he⟩
  rw [show θ i * (factor K * N ^ (-δ) * Secant.weight N y G) =
    factor K * N ^ (-δ) * (θ i * Secant.weight N y G) by ring]
  exact hf.piece (zero_lt_one.trans_le hK) hn hδ (mul_nonneg hθ hw)

theorem secant (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ N in atTop, ∀ (m : Kinetic) (G₁ G₂ U₁ U₂ : Kinetic) (y₁ y₂ Y₁ Y₂ : ℝ),
      Line (Secant.normalize N Y₁ U₁) (Secant.normalize N Y₂ U₂) m (y₂-y₁) (G₂-G₁) K N δ κ →
      ‖(U₂-U₁)-(G₂-G₁)‖ + N⁻¹*|(Y₂-Y₁)-(y₂-y₁)| ≤
        2*factor K*N^(-δ)*(‖G₂-G₁‖ + N⁻¹*|y₂-y₁|) + Real.exp (-(4*κ)*N) := by
  filter_upwards [Joined.real_estimate hK hδ hk, eventually_ge_atTop (2:ℝ)] with N h hn
  intro m G₁ G₂ U₁ U₂ y₁ y₂ Y₁ Y₂ hp
  have ht := Secant.sec (h hp.joined)
  have hn' : 0 < N := by linarith only [hn]
  simp only [Secant.normalize,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn',Secant.weight] at ht
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ = |(Y₂-Y₁)-(y₂-y₁)| + N * ‖(U₂-U₁)-(G₂-G₁)‖ := by field_simp; ring
    _ ≤ 2 * (factor K * N ^ (-δ) * (|y₂-y₁| + N * ‖G₂-G₁‖) + Real.exp (-(4*κ)*N)) := ht
    _ = N * (2*factor K*N^(-δ)*(‖G₂-G₁‖ + N⁻¹*|y₂-y₁|)) +
        2*Real.exp (-(4*κ)*N) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_add N (2*factor K*N^(-δ)*_)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)

end Critical.LinearFlow
