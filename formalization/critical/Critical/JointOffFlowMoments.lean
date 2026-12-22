import Critical.JointOffRoughTail

/-! All moment orders needed by the cell concentration bound,
with one logarithmic price and one linear-in-order price. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {b c a t w z₀ z₁ A D H L B C S : ℝ} {M : Test} {x y : UnitTorus}

theorem square_price (hl : 1 ≤ L) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (k p : ℕ) (hz : z₀^2 ≤ S*(1+Real.log L)^k/L) :
    B*(z₀+C*Real.sqrt (2*p : ℕ)/Real.sqrt L)^2 ≤ scalar (B*(2*S+4*C^2)) L k p := by
  let t := C*Real.sqrt (2*p : ℕ)/Real.sqrt L
  have hl' : 0 < L := zero_lt_one.trans_le hl
  have ht : t^2 = 2*C^2*(p:ℝ)/L := by
    unfold t
    rw [div_pow,mul_pow,Real.sq_sqrt hl'.le,Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have he : (z₀+t)^2 ≤ 2*(S*(1+Real.log L)^k/L)+4*C^2*p/L := by
    simp only [div_eq_mul_inv] at ht hz ⊢
    nlinarith only [sq_nonneg (z₀-t),ht,hz]
  have hlog := Real.log_nonneg hl
  refine (mul_le_mul_of_nonneg_left he hb).trans ?_
  unfold scalar
  have h₁ : 0 ≤ B*(4*C^2)*(1+Real.log L)^k/L := by positivity
  have h₂ : 0 ≤ B*(2*S)*p/L := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem flow_moments (hc : 0 < c) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) (hs : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {T : Type} [MeasurableSpace T] {Y : Z → T} {F : T → Test}
      {t w L z₀ : ℝ} {V : Z → UnitTorusOperator} (ht : 0 < t), 0 < w → 1 ≤ L →
      0 ≤ z₀ → z₀ ≤ z₁ → (∀ f, Measurable (fun z => V z f)) →
      (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) → RoughWindow μ V ht w L z₀ z₁ a A →
      Measurable Y → Measurable (joint F) → (∀ z, F (Y z) = raw ht (V z)) →
      (∀ u x y, |F u (x,y)| ≤ H*w⁻¹^6*edge b w x y) →
      ∀ (k : ℕ), z₀^2 ≤ S*(1+Real.log L)^k/L → ∀ {M : Test}, Link M w D c →
      Moments μ Y (triple M ∘ F) w L B k := by
  have hb' := loss_nonneg b
  obtain ⟨C,hC,hwin⟩ := window (mul_nonneg hh hb') hz₁ ha hA
  obtain ⟨B,hB,henv⟩ := triple_envelope hc hb hd hh
  refine ⟨B*(2*S+4*C^2),by positivity,?_⟩
  intro Z _ μ _ T _ Y F t w L z₀ V ht hw hl hz hzz hv hsym htail hy hf he hu k hprice M hm x y p hp
  let J := triple M ∘ F
  have hm' : Measurable (joint (J ∘ Y)) :=
    (triple_measurable hf M).comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt J Y w x y) :=
    (measurable_physicalKernelScaleEnvelope hw _ hm').comp (measurable_const.prodMk measurable_id)
  let R (u : UnitTorus) (z : Z) := row ht w (H*loss b) (V z) u
  have hbound : ∀ᵐ z ∂μ, |envelopeAt J Y w x y z| ≤ B*(R x z * R y z) := by
    filter_upwards with z
    change |w^6*(1+dist x y/w)^16*triple M (F (Y z)) (x,y)| ≤ _
    rw [he z]
    exact henv hw ht hm (V z) (hsym z) (by rw [← he z]; exact hu _) x y
  have hvar (u) := hwin ht hw (zero_lt_one.trans_le hl) hz hzz hv htail u (2*p)
    (Nat.mul_pos (by decide) hp)
  obtain ⟨hi,hp'⟩ := integral_abs_pow_le_of_local_envelope_product μ hF hB hbound p
    (hvar x).1 (hvar y).1 (hvar x).2 (hvar y).2
  exact ⟨hi,hp'.trans (pow_le_pow_left₀ (mul_nonneg hB (sq_nonneg _))
    (square_price hl hB hs k p hprice) p)⟩

end Critical.Shield.Alarm.OffBall.Source
