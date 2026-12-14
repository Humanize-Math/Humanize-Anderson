import FixedMass.ScaledScreenedKernelLocalAgreement
import FixedMass.PhysicalRoughGapMoments

/-! A common local potential controls the full rough norm of the
difference of the two physical effective kernels. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalRoughKernelSupremum_sub_le {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V W : UnitTorusOperator) (x : UnitTorus) :
    physicalRoughKernelSupremum ht r (V-W) x ≤
      physicalRoughKernelSupremum ht r V x + physicalRoughKernelSupremum ht r W x := by
  refine (physicalRoughKernelSupremum_le_iff ht hr (V-W) x).2 fun y hy z ↦ ?_
  have hV := (physicalRoughKernelSupremum_le_iff ht hr V x).1 le_rfl y hy z
  have hW := (physicalRoughKernelSupremum_le_iff ht hr W x).1 le_rfl y hy z
  have hDiff : physicalHeatSmoothedKernel ht (V-W) (y,z) =
      physicalHeatSmoothedKernel ht V (y,z) - physicalHeatSmoothedKernel ht W (y,z) := by
    simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
  unfold physicalRoughKernelEnvelope at hV hW ⊢
  rw [hDiff]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add hV hW

set_option maxHeartbeats 1300000 in
theorem exists_physicalRoughKernelSupremum_local_agreement {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r R : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      r ≤ R / (64 * Real.pi) →
      ∀ (U W : ScreeningPotentialSection Ω) (ω η : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (W.operator η) →
      ∀ x : UnitTorus,
      (∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall x R →
        W.value (η,w) = U.value (ω,w)) →
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      physicalRoughKernelSupremum ht r
        (effectivePotential K (U.operator ω) - effectivePotential K (W.operator η)) x ≤
          C * Real.exp (-γ*(R/r)) := by
  obtain ⟨D,g,hD,hg,hDecay⟩ := exists_scaledScreenedKernelSlot_decay hm hδ hα
  obtain ⟨_,A,j,_,hA,hj,hCompare⟩ := exists_scaledScreenedKernelSlot_local_agreement hm hδ hα
  let γ := min g (j/2) / 2
  have hγ : 0 < γ := half_pos (lt_min hg (half_pos hj))
  have hγg : 2*γ ≤ g := by dsimp only [γ]; nlinarith only [min_le_left g (j/2)]
  have hγj : 2*γ ≤ j/2 := by dsimp only [γ]; nlinarith only [min_le_right g (j/2)]
  let B := 2*D + A
  let M := (1 + (16+1)/γ)^(16 : ℕ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M*B,γ,mul_nonneg hM hB,hγ,?_⟩
  intro Ω _ r R hr hr₁ hπ hTime hRadius U W ω η hU hW x hAgree K ht
  let V := effectivePotential K (U.operator ω) - effectivePotential K (W.operator η)
  have hR : 0 < R := (le_div_iff₀ (by positivity : 0 < 64*Real.pi)).1 hRadius |>.trans_lt'
    (by positivity)
  have hR₂ : r ≤ (R/2)/(32*Real.pi) := by convert hRadius using 1; ring
  have hrR : 2*r ≤ R/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 64*Real.pi)).1 hRadius
    have hπ₁ := mul_le_mul_of_nonneg_right Real.two_le_pi hr.le
    nlinarith only [h,hπ₁,hr.le]
  apply (physicalRoughKernelSupremum_le_iff ht hr V x).2
  intro y hy z
  have hLocal : ∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall y (R/2) →
      W.value (η,w) = U.value (ω,w) := hAgree.mono fun w hw hyw ↦ hw (Metric.mem_closedBall.mpr <|
        (dist_triangle w y x).trans <| add_le_of_le_sub_right <| by
          have h₁ := Metric.mem_closedBall.mp hyw
          have h₂ := (Metric.mem_closedBall.mp hy).trans hrR
          linarith only [h₁,h₂])
  let Y := scaledScreenedKernelSlot hm hr hα false U y z ω - scaledScreenedKernelSlot hm hr hα false W y z η
  let d := dist y z/r
  let b := R/r
  have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have hb : 0 ≤ b := div_nonneg hR.le hr.le
  have hD₁ : ‖Y‖ ≤ (2*D) * Real.exp (-g*d) := by
    refine ((norm_sub_le _ _).trans (add_le_add (hDecay hr hr₁ hπ hTime false U ω hU y z)
      (hDecay hr hr₁ hπ hTime false W η hW y z))).trans_eq ?_
    dsimp only [d]
    ring
  have hD₂ : ‖Y‖ ≤ B * Real.exp (-(2*γ)*d) := hD₁.trans (mul_le_mul
    (le_add_of_nonneg_right hA) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγg) hd))
    (Real.exp_nonneg _) hB)
  have hL₁ := (hCompare hr hr₁ hπ hTime hR₂ false U W ω η hU hW y z).2.2 hLocal
  have hL₂ : ‖Y‖ ≤ B * Real.exp (-(2*γ)*b) := by
    refine hL₁.trans (mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ 2*D))
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hB)
    rw [show -j * (R/2/r) = -(j/2)*b by dsimp only [b]; ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hγj) hb
  have hJoint : ‖Y‖ ≤ B * Real.exp (-γ*d) * Real.exp (-γ*b) := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg Y) (by positivity) (n := 2) (by decide)).1
    calc
      ‖Y‖ ^ 2 ≤ (B * Real.exp (-(2*γ)*d)) * (B * Real.exp (-(2*γ)*b)) := by
        rw [pow_two]
        exact mul_le_mul hD₂ hL₂ (norm_nonneg _) (by positivity)
      _ = _ := by
        simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
        rw [show (2 : ℝ)*(-γ*d) = -(2*γ)*d by ring, show (2 : ℝ)*(-γ*b) = -(2*γ)*b by ring]
        ring
  have hY : ‖Y‖ = r^6 * ‖physicalHeatSmoothedKernel ht V (y,z)‖ := by
    unfold Y scaledScreenedKernelSlot scaledEffectiveKernelSlot
    simp only [Bool.false_eq_true,if_false,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 6)]
    simp only [physicalHeatSmoothedKernel, V, K, ContinuousLinearMap.sub_apply, inner_sub_right]
  have hPoly : (1+d) ^ 16 ≤ M * Real.exp (γ*d) := by
    simpa only [M,Nat.cast_ofNat] using one_add_pow_le_scaled_exp hγ hd 16
  unfold physicalRoughKernelEnvelope
  have hValue : r^6 * (1+d)^16 * ‖physicalHeatSmoothedKernel ht V (y,z)‖ = (1+d)^16 * ‖Y‖ := by
    rw [hY]
    ring
  rw [hValue]
  refine (mul_le_mul hPoly hJoint (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (M*Real.exp (γ*d))*(B*Real.exp (-γ*d)*Real.exp (-γ*b)) =
    (M*B)*((Real.exp (γ*d)*Real.exp (-γ*d))*Real.exp (-γ*b)) by ring,
    ← Real.exp_add, show γ*d + -γ*d = 0 by ring, Real.exp_zero,one_mul]

end FixedMass
