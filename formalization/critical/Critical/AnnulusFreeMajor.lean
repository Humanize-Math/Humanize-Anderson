import Critical.AnnulusFreeGrading

/-! The Green defect estimate with the output normalizations used in
the pointwise tangent scheme. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open MeasureTheory
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (H X T : E →L[ℂ] E) {l r u v p q g h : E}

theorem majorize (hs : ∀ i j, ⟪H i,j⟫_ℂ = ⟪i,H j⟫_ℂ)
    (hx : ∀ i j, ⟪X i,j⟫_ℂ = ⟪i,X j⟫_ℂ)
    (hl : H u = l + X g) (hr : H p = r + X h)
    {Q a c t s y : ℝ} (ht : 0 < t) (hst : 0 < s) (hy : |y| ≤ 1) (hq : s/t ≤ Q)
    (hk : ‖g‖ ≤ Q) (hk' : ‖h‖ ≤ Q)
    (hna : 0 ≤ a) (hnc : 0 ≤ c)
    (ha : ‖u-v‖ ≤ 4*(s/t)*a) (hc : ‖p-q‖ ≤ 4*(s/t)*c) :
    ‖((s^3:ℝ):ℂ) * (((y^2:ℝ):ℂ) * (⟪l,T r⟫_ℂ - ⟪H v,T (H q)⟫_ℂ))‖ ≤
      Q^3 * (4*Q*((t*a)*(t^2*‖H (T (H p))‖) + (t*c)*(t^2*‖H (T.adjoint (H v))‖)) +
      Q*(t^3*‖X (T r)‖ + t^3*‖X (T.adjoint (H u))‖)) := by
  have hn := (div_pos hst ht).le.trans hq
  have hp := estimate H X T hs hx hl hr ht.le hk hk'
    (ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (by norm_num)) hna))
    (hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq (by norm_num)) hnc))
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Complex.norm_real,Real.norm_eq_abs,abs_pow]
  have hy' : |y|^2 ≤ 1 :=
    (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans_eq (one_pow _)
  have he := pow_le_pow_left₀ hst.le ((div_le_iff₀ ht).mp hq) 3
  rw [mul_pow] at he
  refine (mul_le_mul he (mul_le_of_le_one_left (norm_nonneg _) hy')
    (by positivity) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G X₀ Y S T₀ : Ω → ℝ} {K N θ M : ℝ}

theorem Room.pay (u : Room N θ K) {D : Ω → ℂ}
    (hh : 0 ≤ M)
    (hl : Suppressed μ F X₀ (fee N) (small N) M)
    (hr : Suppressed μ G Y (fee N) (small N) M)
    (hs : Window μ S (fee N*(small N*M)))
    (ht : Window μ T₀ (fee N*(small N*M)))
    (he : ∀ᵐ z ∂μ, ‖D z‖ ≤ fee N^3 *
      (4*fee N*(F z * X₀ z + G z * Y z) + fee N*(S z + T₀ z))) :
    eLpNorm D 128 μ ≤ ENNReal.ofReal (N^(1/5000:ℝ)*N^(-1/8:ℝ)*M/8) := by
  have hp : 0 < N := zero_lt_one.trans_le u.positive
  have hn : 0 ≤ small N := by unfold small; positivity
  exact (GreenSum.pay ((by norm_num : (1:ℝ) ≤ 256).trans u.large) hn hh hl hr hs ht he).trans
    (ENNReal.ofReal_le_ofReal (u.budget hh))

end Critical.Tangent.GreenSum
