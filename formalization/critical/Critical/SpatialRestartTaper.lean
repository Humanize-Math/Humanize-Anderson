import Critical.SpatialRestartSlotsRMS
import Critical.AnnulusFrozenAllowance


noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartTaperUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω Γ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [mΓ : MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {ρ a b r e : ℝ} {Y : Γ → (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {W}


set_option maxHeartbeats 230000
variable {π : Measure Γ} [IsFiniteMeasure π]

variable {S : Set Γ} {δ : ℝ} {w : Γ → ℝ}

/-- Spatial decay can be discarded within the cutoff. The portion
outside the cutoff has only the exponentially small price. -/
def tapered (π : Measure Γ) (w : Γ → ℝ) (f : Γ → ℝ) :=
  Real.sqrt (∫ t, w t * ‖f t‖^2 ∂π)

omit [IsFiniteMeasure π] in
theorem tapered_split (hs : MeasurableSet S) (hw : ∀ t, w t ≤ 1) (hd : 0 ≤ δ)
    (ht : ∀ t ∉ S, w t ≤ δ^2) {f : Γ → ℝ} (hf : MemLp f 2 π) :
    tapered π w f ≤ spatialRMS (π.restrict S) f + δ * spatialRMS π f := by
  let G t := ‖f t‖^2
  have hg : Integrable G π := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  let x := ∫ t in S, G t ∂π
  let y := ∫ t, G t ∂π
  have hx : 0 ≤ x := integral_nonneg fun _ => sq_nonneg _
  have hy : 0 ≤ y := integral_nonneg fun _ => sq_nonneg _
  have ha : (∫ t, w t * G t ∂π) ≤ x + δ^2*y := by
    by_cases h : Integrable (fun t => w t * G t) π
    · have h₁ := hg.indicator hs
      have h₂ := hg.const_mul (δ^2)
      unfold x y
      rw [←integral_indicator hs,←integral_const_mul,←integral_add h₁ h₂]
      apply integral_mono h (h₁.add h₂)
      intro t
      rw [Pi.add_apply]
      by_cases hu : t ∈ S
      · rw [indicator_of_mem hu]
        have hv : 0 ≤ G t := sq_nonneg _
        exact (mul_le_of_le_one_left hv (hw t)).trans
          (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hv))
      rw [indicator_of_not_mem hu,zero_add]
      exact mul_le_mul_of_nonneg_right (ht t hu) (sq_nonneg _)
    rw [integral_undef h]
    positivity
  change Real.sqrt _ ≤ Real.sqrt x + δ * Real.sqrt y
  refine (Real.sqrt_le_sqrt ha).trans ((Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩)
  rw [add_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

omit [StandardBorelSpace Ω] in
theorem Allowance.tapered (h : Allowance W ρ 128
    (fun z => spatialRMS (π.restrict S) (fun t => Y t z)) a b r e)
    (hs : MeasurableSet S) (hw : ∀ t, w t ≤ 1) (hd : 0 ≤ δ)
    (ht : ∀ t ∉ S, w t ≤ δ^2)
    (hm : Measurable (Function.uncurry Y)) {C : ℝ} (hc : 0 ≤ C)
    (hy : ∀ t, Bound ν₀ 128 (Y t) C) :
    Allowance W ρ 128 (fun z => Pieces.tapered π w (fun t => Y t z)) a b r
      (e+δ*(Real.sqrt (π.real univ)*C)) := by
  obtain ⟨F,Q,hF,hQ,he⟩ := h
  let R z := spatialRMS π (fun t => Y t z)
  have hR : Bound ν₀ 128 R (Real.sqrt (π.real univ)*C) :=
    Bound.rms (F:=fun z : (ℕ → Ω) × Γ => Y z.2 z.1) (ρ:=π) (p:=64)
      (by decide) hc (hm.comp measurable_swap).aestronglyMeasurable hy
  have hD := hQ.norm.add (hR.scale δ) (by decide)
  rw [Real.norm_of_nonneg hd] at hD
  refine ⟨F,_,hF,hD,?_⟩
  filter_upwards [he,spatialRMS_mem (π:=π) hm hy] with z hz hu
  simp only [Pieces.tapered,spatialRMS,R,smul_eq_mul] at hz ⊢
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hz
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg _))),
    ←add_assoc]
  exact (tapered_split hs hw hd ht hu).trans (add_le_add hz le_rfl)

end Critical.Tangent.Even.Pieces
