import Critical.AnnulusFreeTwinMeter
import Critical.AnnulusFreeTwinClip
import Critical.AnnulusFreeBill

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter Even Even.Pieces
open scoped ENNReal ProbabilityTheory Classical
open PAM4D FixedMass Metric Cylindrical.Channel
open scoped FixedMass
local instance whirlConditionedPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b M c δ B : ℝ} {S : Set Ω}
    {l : ℕ} {r : Regions UnitTorus μ} {H : Set Ω} {x : UnitTorus} {R : ℝ}
    {G : Ω → (Directions l) →L[ℝ] ℝ} {Y : Ω → Directions l}
local notation "P₀" => beams l x R

/-- Decompose the cost into the spatial tail, the locally observed motion,
and the two conditional copies of the exceptional event. -/
theorem twin_price (hm : r.info (closedBall x R) ≤ m₀)
    (hi : Integrable G μ) (hS : MeasurableSet S) (hh : ∀ᵐ z ∂μ, z ∈ H)
    (hc : 0 ≤ c) (hM : c ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ z, ‖G z‖ ≤ M)
    (hg : ∀ᵐ z ∂μ, z ∉ S → ‖G z‖ ≤ c/2)
    (h : ∀ᵐ z ∂Twin.law μ hm, z.1 ∉ S → z.2 ∉ S → ∀ u,
      |G z.1 ((P₀) u) - G z.2 ((P₀) u)| ≤ δ * ‖(P₀) u‖)
    (ha : 0 ≤ a) (hs : μ.real S ≤ a^256)
    (hy : Bound μ 256 Y b)
    {V : Ω → ℝ} (hv : Bill μ V (2*δ*B))
    (hV : ∀ᵐ z ∂μ, δ*‖(P₀) (Y z)‖ ≤ V z ∧
      (z ∉ S → |G z (Y z - (P₀) (Y z))| + δ*‖(P₀) (Y z)‖ ≤ V z)) :
    eLpNorm (fun z => G z (Y z) - apertureField μ r H x R c G z (Y z)) 128 μ ≤
      ENNReal.ofReal (2*δ*B + 2*M*(2*a+a)*b) := by
  have he := twin_clip hm hi hS hh hc hM hδ hf hg h
  have hm' := hc.trans hM
  have hp := twin_penalty hm hS ha hs hm' hy
  have hv' : Bound μ 128 V (2*δ*B) :=
    ⟨hv.nn,hv.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hv.bound⟩
  have htotal := (hv'.add hp (by decide)).upper
  simp only [Nat.cast_ofNat] at htotal
  refine (eLpNorm_mono_ae ?_).trans htotal
  filter_upwards [hV,he] with z h₁ h₂
  have hb : |G z (Y z - (P₀) (Y z))| + δ*‖(P₀) (Y z)‖ ≤
      V z + 2*M*flaw S z*‖Y z‖ := by
    by_cases hz : z ∈ S
    · have h₃ : ‖(P₀) (Y z)‖ ≤ ‖Y z‖ :=
        ((P₀).le_of_opNorm_le (beam_norm _ _ _) _).trans (one_mul _).le
      have h₄ := ((G z).le_of_opNorm_le (hf z) (Y z - (P₀) (Y z))).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (le_refl _) h₃)) hm')
      rw [Real.norm_eq_abs] at h₄
      rw [flaw,indicator_of_mem hz]
      linarith only [h₄,h₁.1]
    rw [flaw,indicator_of_not_mem hz,mul_zero,zero_mul,add_zero]
    exact h₁.2 hz
  simp only [Real.norm_eq_abs,Pi.add_apply]
  refine le_trans (abs_sub_le _ (G z ((P₀) (Y z))) _) (le_trans ?_ (le_abs_self _))
  rw [←map_sub]
  linarith only [hb,h₂ (Y z)]

end Critical.Tangent.FreeSum
