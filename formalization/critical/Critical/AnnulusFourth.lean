import Critical.AnnulusScalarLaw
import Critical.AnnulusAvgMoments
import Critical.AnnulusRawCost

/-! Fourth moment after summing the lattice and averaging the uniform offset. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularFourthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

namespace Motion
variable {Γ I : Type} [MeasurableSpace Γ] (b : Motion Ω Γ I H)
  {ρ : Measure Γ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

local notation "ν₀" => μ.prod ρ
open Cylindrical

def unitCost (x : ℝ) := (1 + |x|)^4

theorem unitCost_meas : Measurable unitCost :=
  (measurable_const.add measurable_id.abs).pow_const 4

theorem unitCost_finite : Integrable unitCost γ := by
  have hh := Channel.standard_moments 4
  have he := ((memLp_const (1:ℝ)).add hh.norm).integrable_norm_pow (p:=4) (by decide)
  refine he.congr (.of_forall fun x => ?_)
  change ‖(1+‖x‖:ℝ)‖^4 = _
  rw [Real.norm_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))]
  rfl

omit [MeasurableSpace Γ] [IsProbabilityMeasure μ] in
private theorem average_fourth {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → H} (hi : Integrable f ν)
    (hs : Integrable (fun t => ‖f t‖^4) ν) :
    ‖∫ t, f t ∂ν‖^4 ≤ ∫ t, ‖f t‖^4 ∂ν := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 4).trans ?_
  exact (convexOn_pow 4).map_integral_le (continuous_id.pow 4).continuousOn
    isClosed_Ici (.of_forall fun _ => norm_nonneg _) hi.norm hs

theorem aggregate_fourth {D : ℝ}
    (hi : Integrable (fun p : Ω × Γ => b.raw p.2 p.1) ν₀)
    (hu : Integrable (fun p : Ω × Γ => ‖b.raw p.2 p.1‖^4) ν₀)
    (hb : (∫ p : Ω × Γ, ‖b.raw p.2 p.1‖^4 ∂ν₀) ≤ D) :
    Integrable (fun z => ‖b.average ρ z‖^4) μ ∧ (∫ z, ‖b.average ρ z‖^4 ∂μ) ≤ D := by
  have he : ∀ᵐ z ∂μ, ‖b.average ρ z‖^4 ≤ ∫ t, ‖b.raw t z‖^4 ∂ρ := by
    filter_upwards [hi.prod_right_ae,hu.prod_right_ae] with z hz ht
    exact average_fourth hz ht
  have hm : AEStronglyMeasurable (b.average ρ) μ := hi.aestronglyMeasurable.integral_prod_right'
  have hc : Integrable (fun z => ‖b.average ρ z‖^4) μ :=
    hu.integral_prod_left.mono' (hm.norm.pow 4) (he.mono fun _ hz => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hz)
  exact ⟨hc,(integral_mono_ae hc hu.integral_prod_left he).trans
    ((integral_prod _ hu).symm.le.trans hb)⟩

omit [NormedSpace ℝ H] in
theorem finite_fourth {ι : Type} (s : Finset ι) (V : ι → H) :
    ‖∑ i ∈ s, V i‖^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, ‖V i‖^4 := by
  have h₁ : ‖∑ i ∈ s, V i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖V i‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have h₂ : (∑ i ∈ s, ‖V i‖^2)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (‖V i‖^2)^2 :=
    sq_sum_le_card_mul_sum_sq
  have hh := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  rw [mul_pow,← pow_mul] at hh
  simp only [← pow_mul] at h₂
  exact hh.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring))

end Motion
end Critical.Tangent

