import Critical.AnnulusFreeTwinAverage
import Critical.AnnulusFreeAperturePrice

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
set_option maxHeartbeats 550000

variable {Ω : Type} {E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Ω → E →L[ℝ] ℝ} {M c δ : ℝ} {S : Set Ω}

open PAM4D FixedMass Metric Cylindrical.Channel
open scoped FixedMass
local instance whirlConditionedBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {l : ℕ} {r : Regions UnitTorus μ} {H : Set Ω} {x : UnitTorus} {R : ℝ}

theorem twin_clip (hm : r.info (closedBall x R) ≤ m₀)
    {G : Ω → (Directions l) →L[ℝ] ℝ}
    (hi : Integrable G μ) (hS : MeasurableSet S) (hh : ∀ᵐ z ∂μ, z ∈ H)
    (hc : 0 ≤ c) (hM : c ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ z, ‖G z‖ ≤ M)
    (hg : ∀ᵐ z ∂μ, z ∉ S → ‖G z‖ ≤ c/2)
    (h : ∀ᵐ z ∂Twin.law μ hm, z.1 ∉ S → z.2 ∉ S → ∀ u,
      |G z.1 (beams l x R u) - G z.2 (beams l x R u)| ≤ δ * ‖beams l x R u‖) :
    ∀ᵐ z ∂μ, ∀ u,
      |G z (beams l x R u) - apertureField μ r H x R c G z u| ≤
        δ*‖beams l x R u‖ + 2*M*(flaw S z + μ[flaw S | r.info (closedBall x R)] z)*‖u‖ := by
  let D := μ[G | r.info (closedBall x R)]
  let ρ := μ[flaw S | r.info (closedBall x R)]
  let P := beams l x R
  have hm' := hc.trans hM
  filter_upwards [twin_average hm hi hS hc hδ hf hg P h,hh,hg] with z hz hz' hgz
  obtain ⟨ha,hb,hl⟩ := hz
  change 0 ≤ ρ z at ha
  change ‖D z‖ ≤ c/2 + M*ρ z at hb
  intro u
  change |G z (P u) - apertureField μ r H x R c G z u| ≤
    δ*‖P u‖ + 2*M*(flaw S z + ρ z)*‖u‖
  have hp : ‖P u‖ ≤ ‖u‖ := ((P.le_of_opNorm_le (beam_norm l x R)) u).trans (one_mul _).le
  by_cases hs : z ∈ S
  · rw [flaw,indicator_of_mem hs,←Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := ((G z).le_of_opNorm_le (hf z) (P u)).trans
      (mul_le_mul_of_nonneg_left hp hm')
    have h₂ := (apertureField μ r H x R c G z).le_of_opNorm_le
      ((aperture_bound hc z).trans hM) u
    refine (add_le_add h₁ h₂).trans ?_
    linarith only [mul_nonneg hδ (norm_nonneg (P u)),
      mul_nonneg (mul_nonneg hm' ha) (norm_nonneg u)]
  rw [flaw,indicator_of_not_mem hs,zero_add]
  by_cases hd : ‖D z‖ ≤ c
  · have he : apertureField μ r H x R c G z u = D z (P u) := by
      unfold apertureField
      dsimp only
      rw [if_pos (show z ∈ H ∧ ‖D z‖ ≤ c from ⟨hz',hd⟩)]
      rfl
    rw [he]
    exact (hl hs u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity)))
  have he : apertureField μ r H x R c G z = 0 := if_neg fun ht => hd ht.2
  rw [he,ContinuousLinearMap.zero_apply,sub_zero,←Real.norm_eq_abs]
  refine ((G z).le_of_opNorm_le (hgz hs) (P u)).trans ?_
  exact (mul_le_mul (by nlinarith only [hc,hd,hb] : c/2 ≤ 2*M*ρ z) hp
    (norm_nonneg _) (by positivity)).trans (le_add_of_nonneg_left (by positivity))

end Critical.Tangent.FreeSum
