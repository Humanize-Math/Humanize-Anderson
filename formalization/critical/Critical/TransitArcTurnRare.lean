import Critical.AnnulusEvenExcess
import Critical.TangentFlowSpaceHolder
import Critical.TangentFlowGuardSlot

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open MeasureTheory Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s b A σ : ℝ} {X Y Z : Ω → ℂ} {E : Set Ω}

set_option maxHeartbeats 365000

theorem sparse_second (hb : 0 ≤ b*A)
    (hm : MeasurableSet E) (he : μ.real E ≤ Real.exp (-(8*(2*b))*A))
    (hu : Capped μ 4 X (σ*Real.exp (b*A)/s^3))
    (hv : Capped μ 4 Y (σ*Real.exp (b*A)/s^3))
    (hq : Capped μ 4 (Eᶜ.indicator (Y-X)) (σ*Real.exp (-(2*(2*b))*A)/s^3))
    (hs : 0 < s) (hσ : 0 ≤ σ) :
    Capped μ 2 (Y-X) (3*(σ*Real.exp (-(3*b)*A)/s^3)) := by
  let L := σ*Real.exp (b*A)/s^3
  obtain ⟨G,hG,hg⟩ := hv.sub hu (by decide)
  have he' : (μ.real E)^(1/((2:ℕ):ℝ)-1/((4:ℕ):ℝ)) ≤ Real.exp (-(2*(2*b))*A) := by
    refine (Real.rpow_le_rpow measureReal_nonneg he (by norm_num :
      (0:ℝ) ≤ 1/((2:ℕ):ℝ)-1/((4:ℕ):ℝ))).trans_eq ?_
    rw [← Real.exp_mul]
    norm_num
    ring_nf
  have ht : Capped μ 2 (E.indicator (Y-X)) ((L+L)*Real.exp (-(2*(2*b))*A)) := by
    refine ⟨_,(((hG.shorten (by decide : 2 ≤ 4) (by decide) E).mono
      (mul_le_mul_of_nonneg_left he' hG.pos)).indicator hm),?_⟩
    filter_upwards [hg] with z hz
    by_cases h : z ∈ E
    · simpa only [Set.indicator_of_mem h] using hz
    simp [Set.indicator_of_not_mem h]
  have hw := ht.add (Moments.limit hq (by decide : 2 ≤ 4)) (by decide)
  have hi : (fun z => E.indicator (Y-X) z + Eᶜ.indicator (Y-X) z) = Y-X := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [hi] at hw
  refine hw.mono ?_
  have h₀ : Real.exp (-(2*(2*b))*A) ≤ Real.exp (-(3*b)*A) :=
    Real.exp_le_exp.mpr (by linarith only [hb])
  have h₁ : L * Real.exp (-(2*(2*b))*A) = σ*Real.exp (-(3*b)*A)/s^3 := by
    unfold L
    rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
    ring_nf
  rw [add_mul,h₁]
  linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ hσ)
    (show 0 ≤ s^3 by positivity)]

end Critical.Tangent.Cubic.Warm
