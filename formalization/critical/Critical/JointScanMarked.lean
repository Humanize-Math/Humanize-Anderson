import Critical.JointScanCross

/-! All moment orders of the normalized ordinary–marked cross term. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 185000


variable {b c a t w z₀ z₁ A D H L B C S : ℝ} {M : Test} {x y : UnitTorus}

theorem mixed_power {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {X Y F : Z → ℝ} {p : ℕ} (hp : 0 < p) (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hx : ∀ z, 0 ≤ X z) (hy : ∀ z, 0 ≤ Y z) (hf : Measurable F)
    (h : ∀ z, |F z| ≤ B*(X z+Y z))
    (h₁ : Integrable (fun z => X z ^ p) μ) (h₂ : Integrable (fun z => Y z ^ p) μ)
    (h₃ : (∫ z, X z ^ p ∂μ) ≤ A^p) (h₄ : (∫ z, Y z ^ p ∂μ) ≤ A^p) :
    Integrable (fun z => |F z| ^ p) μ ∧ (∫ z, |F z| ^ p ∂μ) ≤ (4*B*A)^p := by
  have hh (z) : |F z|^p ≤ (2*B)^p*(X z^p+Y z^p) := by
    have hu : B*(X z+Y z) ≤ 2*B*max (X z) (Y z) := by
      have hh := add_le_add (le_max_left (X z) (Y z)) (le_max_right (X z) (Y z))
      linarith only [mul_le_mul_of_nonneg_left hh hb]
    have he := pow_le_pow_left₀ (abs_nonneg _) ((h z).trans hu) p
    rw [mul_pow] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases max_choice (X z) (Y z) with hm|hm
    · rw [hm]; exact le_add_of_nonneg_right (pow_nonneg (hy z) p)
    · rw [hm]; exact le_add_of_nonneg_left (pow_nonneg (hx z) p)
  have hi : Integrable (fun z => (2*B)^p*(X z^p+Y z^p)) μ :=
    (h₁.add h₂).const_mul _
  have hf' : Integrable (fun z => |F z|^p) μ := hi.mono' (hf.abs.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (by positivity : 0 ≤ |F z|^p)]; exact hh z)
  refine ⟨hf',(integral_mono hf' hi hh).trans ?_⟩
  rw [integral_const_mul,integral_add h₁ h₂]
  have ht : (2:ℝ) ≤ 2^p := by simpa using
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ p from hp))
  have hs : A^p+A^p ≤ 2^p*A^p := by
    rw [← two_mul]; exact mul_le_mul_of_nonneg_right ht (by positivity)
  refine (mul_le_mul_of_nonneg_left ((add_le_add h₃ h₄).trans hs)
    (by positivity : 0 ≤ (2*B)^p)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

theorem marked_price (hB : 0 ≤ B) (hC : 0 < C) (hs : 0 ≤ S) (hl : 1 ≤ L)
    (hprice : z₀ ≤ S*Increment.small L 8) (p : ℕ) :
    4*B*(z₀+C*Real.sqrt p/Real.sqrt L) ≤ 4*B*(S+C)*amount L (1/Real.sqrt L) p := by
  rw [mul_assoc (4*B) (S+C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold amount
  have hu₁ := mul_nonneg hC.le (Increment.small_nonneg hl 8)
  have hu₂ : 0 ≤ S*(1/Real.sqrt L * Real.sqrt p) := by positivity
  simp only [div_eq_mul_inv] at hu₂ ⊢
  linarith only [hu₁,hu₂,hprice]


private theorem cross_transfer {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {T : Type} [MeasurableSpace T] {Y : Z → T} {F : T → Test}
    (hw : 0 < w) (hl : 1 ≤ L) (hz : 0 ≤ z₀) (hB : 0 ≤ B) (hC : 0 < C) (hs : 0 ≤ S)
    (hy : Measurable Y) (hf : Measurable (joint F)) (hprice : z₀ ≤ S*Increment.small L 8)
    (R : UnitTorus → Z → ℝ) (hr : ∀ u z, 0 ≤ R u z)
    (hbound : ∀ z x y, |w^6*(1+dist x y/w)^16*F (Y z) (x,y)| ≤ B*(R x z + R y z))
    (hvar : ∀ u, ∀ p : ℕ, 0 < p → Integrable (fun z => R u z ^ p) μ ∧
        (∫ z, R u z ^ p ∂μ) ≤ (z₀ + C*Real.sqrt p/Real.sqrt L)^p) :
    Moments μ Y F w L (4*B*(S+C)) (1/Real.sqrt L) := by
  intro x y p hp
  have hm' : Measurable (joint (F ∘ Y)) :=
    hf.comp (measurable_fst.prodMk (hy.comp measurable_snd))
  have hF : Measurable (envelopeAt F Y w x y) :=
    (measurable_physicalKernelScaleEnvelope hw _ hm').comp (measurable_const.prodMk measurable_id)
  have hq : 0 ≤ z₀+C*Real.sqrt p/Real.sqrt L := by positivity
  obtain ⟨hi,hp'⟩ := mixed_power (μ := μ) hp hB hq (hr x) (hr y) hF (fun z => hbound z x y)
    (hvar x p hp).1 (hvar y p hp).1 (hvar x p hp).2 (hvar y p hp).2
  exact ⟨hi,hp'.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hq)
    (marked_price hB hC hs hl hprice p) p)⟩

theorem cross_moments (hc : 0 < c) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) (hs : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {T : Type} [MeasurableSpace T] {Y : Z → T} {F G : T → Test}
      {t w L z₀ : ℝ} {V : Z → UnitTorusOperator} (ht : 0 < t), 0 < w → 1 ≤ L →
      0 ≤ z₀ → z₀ ≤ z₁ → (∀ f, Measurable (fun z => V z f)) →
      (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) → RoughWindow μ V ht w L z₀ z₁ a A →
      Measurable Y → Measurable (joint F) → Measurable (joint G) →
      (∀ z, F (Y z) = raw ht (V z)) →
      (∀ u x y, |F u (x,y)| ≤ H*w⁻¹^6*edge b w x y) →
      (∀ u x y, |G u (x,y)| ≤ H*w⁻¹^6*edge b w x y) →
      z₀ ≤ S*Increment.small L 8 → ∀ {M : Test}, Link M w D c →
      Moments μ Y (fun u => triple M (F u + G u) - triple M (F u) - triple M (G u))
        w L B (1/Real.sqrt L) := by
  have hb' := loss_nonneg b
  obtain ⟨C,hC,hwin⟩ := window (mul_nonneg hh hb') hz₁ ha hA
  obtain ⟨B,hB,henv⟩ := cross_envelope hc hb hd hh
  refine ⟨4*B*(S+C),by positivity,?_⟩
  intro Z _ μ _ T _ Y F G t w L z₀ V ht hw hl hz hzz hv hsym htail hy hf hg he hu hu' hprice M hm
  let R (u : UnitTorus) (z : Z) := row ht w (H*loss b) (V z) u
  refine cross_transfer hw hl hz hB hC hs hy (cross_measurable hf hg M) hprice R
    (fun u z => row_nonneg ht hw (mul_nonneg hh hb') (V z) u) ?_
    (hwin ht hw (zero_lt_one.trans_le hl) hz hzz hv htail)
  intro z x y
  rw [he z]
  have hF : ∀ x y, |raw ht (V z) (x,y)| ≤ H*w⁻¹^6*edge b w x y := by
    rw [← he z]
    exact hu (Y z)
  exact henv hw ht hm (V z) (G (Y z)) (hsym z) hF (hu' (Y z)) x y

end Critical.Shield.Alarm.OffBall.Source.Mark
