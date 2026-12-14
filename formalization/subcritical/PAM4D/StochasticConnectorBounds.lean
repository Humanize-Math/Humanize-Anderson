import PAM4D.StochasticConnectorHierarchy

/-!
# Joint integrability of sample products at a spatial connector
-/

open MeasureTheory

noncomputable section
namespace PAM4D

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} {μ : Measure Λ}
  {B : Ω → ℝ} {hB : ∀ ω, 1 ≤ B ω}

/-- Polynomial sample growth of both daughters supplies the precise
joint integrability against fixed sample multipliers. -/
theorem momentEnvelope_weighted_connector_integrable
    (hPow : ∀ n : ℕ, Integrable (fun ω ↦ B ω ^ n) P)
    {H : Λ → ℂ} (hMH : Measurable H) (hIH : Integrable H μ)
    {L R : Λ × Ω → ℂ} (hML : Measurable L) (hMR : Measurable R)
    {l r : ℝ} (hl : 0 ≤ l) {m n : ℕ}
    (hL : ∀ z, ‖L z‖ ≤ l * B z.2 ^ m) (hR : ∀ z, ‖R z‖ ≤ r * B z.2 ^ n)
    (q : momentEnvelopeAlgebra B hB) :
    Integrable (fun z : Λ × Ω ↦ q.1 z.2 * (L z * H z.1 * R z)) (μ.prod P) := by
  have hq : MomentEnveloped B q.1 := q.2
  obtain ⟨hMq, a, ha, k, hk⟩ := hq
  let c := a * l * r
  have hM : Measurable (fun z : Λ × Ω ↦ q.1 z.2 * (L z * H z.1 * R z)) :=
    (hMq.comp measurable_snd).mul ((hML.mul (hMH.comp measurable_fst)).mul hMR)
  have hI : Integrable (fun z : Λ × Ω ↦ ‖H z.1‖ * (c * B z.2 ^ (k + m + n))) (μ.prod P) :=
    hIH.norm.mul_prod ((hPow _).const_mul c)
  refine hI.mono' hM.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hBp : 0 ≤ B z.2 := zero_le_one.trans (hB z.2)
  have hlr : ‖L z‖ * ‖R z‖ ≤ (l * B z.2 ^ m) * (r * B z.2 ^ n) :=
    mul_le_mul (hL z) (hR z) (norm_nonneg _) (mul_nonneg hl (pow_nonneg hBp _))
  rw [norm_mul, norm_mul, norm_mul]
  calc
    _ = ‖H z.1‖ * (‖q.1 z.2‖ * (‖L z‖ * ‖R z‖)) := by ring
    _ ≤ ‖H z.1‖ * ((a * B z.2 ^ k) * ((l * B z.2 ^ m) * (r * B z.2 ^ n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hk z.2) hlr
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ha (pow_nonneg hBp _)))
        (norm_nonneg _)
    _ = _ := by simp only [c, pow_add]; ring

end PAM4D
