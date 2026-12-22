import Critical.AnnulusFrozenPieces
import Critical.AnnulusEvenCore
import Critical.Majorant

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenSquareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

variable {Λ Δ : Type} [MeasurableSpace Λ] [MeasurableSpace Δ]
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure π] [IsProbabilityMeasure ξ]

def root (ξ : Measure Δ) (f : Δ → ℝ) :=
  Real.sqrt (∫ t, ‖f t‖^2 ∂ξ)

omit [IsProbabilityMeasure ξ] in
theorem root_nn (f : Δ → ℝ) : 0 ≤ root ξ f := Real.sqrt_nonneg _

theorem root_meas {Z : α → Δ → ℝ} (hz : Measurable (Function.uncurry Z)) :
    Measurable (fun t => root ξ (Z t)) :=
  Real.continuous_sqrt.measurable.comp
    (hz.norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable

theorem root_minkowski {X R : Δ → ℝ} {Y : Λ → Δ → ℝ}
    (hx : Measurable X) (hi : Integrable (fun z => ‖X z‖^2) ξ)
    (hr : Measurable R) (hj : Integrable (fun z => ‖R z‖^2) ξ)
    (hy : Measurable (Function.uncurry Y)) (hn : ∀ t z, 0 ≤ Y t z)
    (hk : Integrable (fun z : Λ × Δ => ‖Y z.1 z.2‖^2) (π.prod ξ))
    (hu : ∀ᵐ z ∂ξ, ‖X z‖ ≤ (∫ t, Y t z ∂π) + ‖R z‖) :
    root ξ X ≤ (∫ t, root ξ (Y t) ∂π) + root ξ R := by
  let S := {t : Λ | Integrable (fun z => ‖Y t z‖^2) ξ}
  have hs : MeasurableSet S := measurableSet_integrable
    ((hy.norm.pow_const (2:ℕ)).stronglyMeasurable)
  have he : ∀ᵐ t ∂π, t ∈ S := hk.prod_right_ae
  classical
  let F (t : Λ) := if t ∈ S then Y t else fun _ => 0
  have hf : Measurable (Function.uncurry F) := by
    have hh : Function.uncurry F = (Prod.fst ⁻¹' S : Set (Λ × Δ)).indicator
        (Function.uncurry Y) := by
      ext z
      by_cases h : z.1 ∈ S <;> simp [Function.uncurry,F,h]
    exact hh ▸ hy.indicator (hs.preimage measurable_fst)
  have hm : Integrable (fun t => root ξ (Y t)) π := by
    refine ((integrable_const (1:ℝ)).add hk.integral_prod_left).mono'
      (root_meas hy).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (root_nn _)]
    let b := ∫ z, ‖Y t z‖^2 ∂ξ
    have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
    change Real.sqrt b ≤ 1 + b
    nlinarith [Real.sq_sqrt hb]
  have h := Majorant.minkowski (P := ξ) (M := π) (p := 2)
    (X := fun z => ‖X z‖) (R := fun z => ‖R z‖)
    (Y := F) (B := fun t => root ξ (Y t))
    (by norm_num) hx.norm (fun z => norm_nonneg _)
      (by simpa only [Real.rpow_two] using hi)
    hf (fun t z => by unfold F; split; exact hn t z; exact le_rfl)
    (fun t => by
      by_cases ht : t ∈ S
      · change Integrable (fun z => ‖Y t z‖^2) ξ at ht
        simpa only [F,if_pos (show t ∈ S from ht),Real.rpow_two,Real.norm_of_nonneg (hn t _)] using ht
      simp only [F,if_neg ht,Real.rpow_two,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact integrable_zero _ _ _)
    hr.norm (fun z => norm_nonneg _) (by simpa only [Real.rpow_two] using hj)
    (fun t => by
      by_cases ht : t ∈ S
      · simp only [Majorant.moment,root,F,if_pos ht,Real.rpow_two,
          Real.norm_of_nonneg (hn t _),Real.sqrt_eq_rpow,le_refl]
      simp only [Majorant.moment,F,if_neg ht,Real.rpow_two,zero_pow (by decide : (2:ℕ) ≠ 0),
        integral_zero,Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)]
      exact root_nn _)
    hm (by
      filter_upwards [hu] with z hz
      have hh : (∫ t, F t z ∂π) = ∫ t, Y t z ∂π :=
        integral_congr_ae (he.mono fun t ht => by simp only [F,if_pos ht])
      rwa [hh])
  simpa only [Majorant.moment,root,Real.rpow_two,Real.sqrt_eq_rpow] using h

end Pieces
end Critical.Tangent.Even
