import Critical.TransitArcScalarBook
import PAM4D.TaggedRootedCovariance

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered
open Warm (leg leg_pos slots scale)

variable [Fintype ι]
variable (μ) (s : ℝ) (V : Channels Ω) (p q : ι → I)

theorem legs_prod :
    (∏ i, ((leg s (p i) : ℂ)*leg s (q i))) = (tube s p q : ℂ) := by
  simp only [tube,Complex.ofReal_prod,Complex.ofReal_mul]

theorem raw_scale :
    ‖raw μ (nodes (slots s V) p q)‖ = tube s p q * ‖raw μ (nodes V p q)‖ := by
  have he : raw μ (nodes (slots s V) p q) =
      (tube s p q : ℂ) * raw μ (nodes V p q) := by
    rw [← legs_prod]
    exact uvOrderedCumulant_mul_slots
      (fun i => (leg s (p i):ℂ)*leg s (q i)) (fun i => (V (p i) (q i)).value)
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tube_pos _ _ _).le]

variable [DecidableEq ι]

theorem linear_scale :
    ‖linear μ (nodes (slots s V) p q)‖ = tube s p q * ‖linear μ (nodes V p q)‖ := by
  have he : linear μ (nodes (slots s V) p q) =
      (tube s p q : ℂ) * linear μ (nodes V p q) := by
    rw [← legs_prod,linear,linear,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold markedAt
    rw [← uvOrderedCumulant_mul_slots]
    apply congrArg (uvOrderedCumulant μ)
    funext j
    by_cases hj : j = i
    · simp only [if_pos hj]; rfl
    simp only [if_neg hj]
    rfl
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tube_pos _ _ _).le]

variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq ι] [DecidableEq α] in
theorem raw_reindex (e : α ≃ ι) (X : ι → Slot Ω) :
    raw μ (X ∘ e) = raw μ X := uvOrderedCumulant_reindex e (values X)

theorem linear_reindex (e : α ≃ ι) (X : ι → Slot Ω) :
    linear μ (X ∘ e) = linear μ X := by
  unfold linear
  apply Fintype.sum_equiv e
  intro i
  change _ = uvOrderedCumulant μ (select X (e i))
  rw [← uvOrderedCumulant_reindex e]
  unfold markedAt
  apply congrArg (uvOrderedCumulant μ)
  funext j
  simp only [select,Function.comp_apply,e.injective.eq_iff]

end Ordered
end Critical.Tangent.Cubic
