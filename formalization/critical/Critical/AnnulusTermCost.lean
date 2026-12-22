import Critical.AnnulusSquareCost

/-! The exact price of a weighted local pair is controlled by its input variance. -/
noncomputable section
namespace Critical.Tangent
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal FixedMass InnerProductSpace
local instance annularTermFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω H : Type} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure Ω} {Y N : Ω → ℝ} {a : H} {U : Ω → H}
local notation "γ" => gaussianReal 0 1

theorem Region.pair_square (b : Region μ Y N U) (hr : b.Regular) (hs : UnitSecond)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) (ha : ‖a‖ = 1) (c : ℝ) :
    Integrable (fun z => ‖c • (Y z • a - N z • U z)‖^2) μ ∧
      (∫ z, ‖c • (Y z • a - N z • U z)‖^2 ∂μ) ≤
        (2*(1+Turn.stop^2))*c^2*(∫ z, Y z ^ 2 ∂μ) := by
  obtain ⟨hu,hb⟩ := b.primitive_square hr hs hi
  have hh := (((b.test_square hr).1.add hu).const_mul (2*c^2))
  have hm : AEStronglyMeasurable (fun z => ‖c • (Y z • a - N z • U z)‖^2) μ :=
    (aestronglyMeasurable_const.smul
      ((hr.1.aestronglyMeasurable.smul aestronglyMeasurable_const).sub
        (hr.2.1.aestronglyMeasurable.smul hr.2.2.1))).norm.pow 2
  have he : ∀ z, ‖c • (Y z • a - N z • U z)‖^2 ≤
      2*c^2*(Y z^2 + N z^2 * ‖U z‖^2) := by
    intro z
    rw [norm_smul c,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm (2:ℝ) (c^2),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    have hq : ∀ x y : ℝ, (x+y)^2 ≤ 2*(x^2+y^2) := fun x y => by nlinarith [sq_nonneg (x-y)]
    refine (hq _ _).trans_eq ?_
    rw [norm_smul,norm_smul,ha,mul_one,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have ht := hh.mono' hm (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he z)
  refine ⟨ht,(integral_mono ht hh he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (b.test_square hr).1 hu]
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hb) (by positivity : 0 ≤ 2*c^2)).trans_eq ?_
  ring

namespace Motion
variable {Γ I : Type} (b : Motion Ω Γ I H) (μ : Measure Ω)

def amount (t : Γ) (p : I × I) :=
  (2*(1+Turn.stop^2))*(-b.weight t p.1 p.2/b.denom t p.1)^2*
    (∫ z, b.localY t p.1 z ^ 2 ∂μ)

def expense (t : Γ) := ((b.active t).card:ℝ) * ∑ p ∈ b.active t, b.amount μ t p

end Motion
end Critical.Tangent

