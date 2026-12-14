import FixedMass.PhysicalSmallThresholdGridApproximation

/-! The grid approximation in the small-threshold rough bound holds
simultaneously for all positive-gap potentials. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eventually_exists_physicalSmallThreshold_actual_anchoredNet {m δ α B strength loss : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B) (hstrength : 0 < strength)
    (hLoss : 0 < loss) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {r z : ℝ} {k₀ : ℕ},
      0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/r →
      1 ≤ k₀ → roughThreshold strength L k₀ ≤ z → z ≤ 1 →
      ∀ o : UnitTorus,
      ∃ (I : Type) (inst : Fintype I) (x y : I → UnitTorus),
        ((@Fintype.card I inst) : ℝ) ≤ C*L^32 ∧
        (∀ i, dist (x i) (y i)/r ≤ (B+2)*(1+|Real.log z|)) ∧
        (∀ i, dist (x i) o ≤ 3*r) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (U : ScreeningPotentialSection Ω) (ω : Ω) (hr : 0 < r),
        physicalScreeningGapAt m hm hr δ (U.operator ω) →
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let ht := mul_pos hα (sq_pos_of_pos hr)
        let V := effectivePotential K (U.operator ω)
        ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus, dist a b/r < B*(1+|Real.log z|) → ∃ i,
          physicalRoughKernelEnvelope ht r V a b ≤ physicalRoughKernelEnvelope ht r V (x i) (y i)+loss*z := by
  obtain ⟨A,γ,hA,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨D,hD,hMod⟩ := exists_physicalHeatKernel_spatial_modulus_of_gap hm hδ hα
  obtain ⟨C,hC,hCard⟩ := eventually_physicalSmallThreshold_grid_card_le hB hstrength
  refine ⟨C,hC,?_⟩
  have hCost : 0 ≤ (D+16*A)/(4*loss) := by positivity
  filter_upwards [hCard,eventually_ge_atTop (1:ℝ),
    eventually_physicalSmallThreshold_grid_spacing hB hCost hstrength] with L hCount hL hSpace
  intro r z k₀ hr hr₁ hπ hTime hLr hk₀ hz hz₁ o
  obtain ⟨I,inst,x,y,hN,hDistGrid,hAnchor,hCover⟩ :=
    exists_physicalSmallThreshold_grid_nearPairs_anchored (z := z) hr hr₁ hL hB o
  refine ⟨I,inst,x,y,hN.trans (hCount hk₀ hz hz₁),hDistGrid,hAnchor,?_⟩
  intro Ω _ U ω hr' hGap K ht V a ha b hb
  obtain ⟨i,hx,hy⟩ := hCover a ha b hb.le
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR : r/L^3 ≤ r := div_le_self hr.le (one_le_pow₀ hL)
  have hDist : dist a (x i)/r+dist b (y i)/r ≤ 2/L^3 := by
    have h := add_le_add (div_le_div_of_nonneg_right hx hr.le) (div_le_div_of_nonneg_right hy hr.le)
    exact h.trans_eq (by field_simp [hr.ne',hL₀.ne'] <;> ring)
  have hDiff := hMod hr hr₁ hπ hTime hLr U ω hGap a b (x i) (y i) (hx.trans hR) (hy.trans hR)
  have hBound : r^6*‖physicalHeatSmoothedKernel ht V (x i,y i)‖ ≤ A := by
    have h := hDecay hr hr₁ hπ hTime U ω hGap (x i) (y i)
    have hExp : Real.exp (-γ*(dist (x i) (y i)/r)) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hr.le))
    have h₀ := mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_right (by positivity) hExp)) (sq_nonneg (r^3))
    change (r^3)^2*‖physicalHeatSmoothedKernel ht V (x i,y i)‖ ≤ (r^3)^2*(A*r⁻¹^6) at h₀
    rw [← pow_mul,show (3*2:ℕ) = 6 by decide] at h₀
    have hCancel : r^6*(A*r⁻¹^6) = A := by
      rw [mul_left_comm,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,mul_one]
    rwa [hCancel] at h₀
  refine ⟨i,?_⟩
  have hError := mul_le_mul_of_nonneg_left (hSpace hk₀ hz hz₁) (show 0 ≤ 4*loss by positivity)
  have hErrorEq : 4*loss * ((D+16*A)/(4*loss)*(1+B*(1+|Real.log z|)+2/L^3)^16*(2/L^3)) =
      (D+16*A)*(1+B*(1+|Real.log z|)+2/L^3)^16*(2/L^3) := by
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hLoss.ne')]
  rw [hErrorEq, show 4*loss*(z/4) = loss*z by ring] at hError
  exact (physicalRoughKernelEnvelope_le_nearby ht hr (show 0 ≤ B*(1+|Real.log z|) by positivity)
    (show 0 ≤ 2/L^3 by positivity) hA hD V a b (x i) (y i) hb.le hDist hBound
    (hDiff.trans (mul_le_mul_of_nonneg_left hDist hD))).trans
      (add_le_add_left hError _)

theorem eventually_exists_physicalSmallThreshold_actual_nearNet {m δ α B strength : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B) (hstrength : 0 < strength) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {r z : ℝ} {k₀ : ℕ},
      0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/r →
      1 ≤ k₀ → roughThreshold strength L k₀ ≤ z → z ≤ 1 →
      ∀ o : UnitTorus,
      ∃ (I : Type) (inst : Fintype I) (x y : I → UnitTorus),
        ((@Fintype.card I inst) : ℝ) ≤ C*L^32 ∧
        (∀ i, dist (x i) (y i)/r ≤ (B+2)*(1+|Real.log z|)) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (U : ScreeningPotentialSection Ω) (ω : Ω) (hr : 0 < r),
        physicalScreeningGapAt m hm hr δ (U.operator ω) →
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let ht := mul_pos hα (sq_pos_of_pos hr)
        let V := effectivePotential K (U.operator ω)
        ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus, dist a b/r < B*(1+|Real.log z|) → ∃ i,
          physicalRoughKernelEnvelope ht r V a b ≤ physicalRoughKernelEnvelope ht r V (x i) (y i)+z/4 := by
  obtain ⟨C,hC,h⟩ := eventually_exists_physicalSmallThreshold_actual_anchoredNet hm hδ hα hB hstrength
    (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨C,hC,h.mono ?_⟩
  intro L hL r z k₀ hr hr₁ hπ hTime hLr hk₀ hz hz₁ o
  obtain ⟨I,inst,x,y,hN,hNear,_,hA⟩ := hL hr hr₁ hπ hTime hLr hk₀ hz hz₁ o
  refine ⟨I,inst,x,y,hN,hNear,?_⟩
  intro Ω _ U ω hr' hGap K ht V a ha b hb
  obtain ⟨i,hi⟩ := hA U ω hr' hGap a ha b hb
  exact ⟨i,by simpa only [one_div,mul_comm (4:ℝ)⁻¹,← div_eq_mul_inv] using hi⟩

theorem eventually_exists_physicalSmallThreshold_actual_net {m δ α B strength : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B) (hstrength : 0 < strength) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {r z : ℝ} {k₀ : ℕ},
      0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/r →
      1 ≤ k₀ → roughThreshold strength L k₀ ≤ z → z ≤ 1 →
      ∀ o : UnitTorus,
      ∃ (I : Type) (inst : Fintype I) (x y : I → UnitTorus),
        ((@Fintype.card I inst) : ℝ) ≤ C*L^32 ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (U : ScreeningPotentialSection Ω) (ω : Ω) (hr : 0 < r),
        physicalScreeningGapAt m hm hr δ (U.operator ω) →
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let ht := mul_pos hα (sq_pos_of_pos hr)
        let V := effectivePotential K (U.operator ω)
        ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus, dist a b/r < B*(1+|Real.log z|) → ∃ i,
          physicalRoughKernelEnvelope ht r V a b ≤ physicalRoughKernelEnvelope ht r V (x i) (y i)+z/4 := by
  obtain ⟨C,hC,h⟩ := eventually_exists_physicalSmallThreshold_actual_nearNet hm hδ hα hB hstrength
  refine ⟨C,hC,h.mono ?_⟩
  intro L hL r z k₀ hr hr₁ hπ hTime hLr hk₀ hz hz₁ o
  obtain ⟨I,inst,x,y,hN,_,hA⟩ := hL hr hr₁ hπ hTime hLr hk₀ hz hz₁ o
  exact ⟨I,inst,x,y,hN,hA⟩

end FixedMass
