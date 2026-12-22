import Critical.TangentFlowSpaceRegion


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSpaceWireFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance ovSpaceWireProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Wire
open Cluster
variable [Fintype ι] {X : ι → (ℕ → Ω) → ℂ}
  (hw : ∀ i, Wire W (X i) (x i,y i) δ ε)
  (hn : Fintype.card ι ≤ 4)

private theorem shrink {Z : (ℕ → Ω) → ℂ} (hm : Measurable Z)
    (hn : Fintype.card ι ≤ 4) :
    eLpNorm Z (Fintype.card ι) ν₀ ≤ eLpNorm Z 4 ν₀ :=
  eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hn) hm.aestronglyMeasurable

include hw hn in
theorem distant (hR : 0 < R) (hd : δ ≤ R) (he : 0 ≤ ε R)
    (a b : ι) (u v : Bool) (hf : Slots.span ι * R ≤
      dist (if u then x a else y a) (if v then x b else y b)) :
    ‖uvOrderedCumulant ν₀ X‖ ≤ Cluster.cost ι * ε R := by
  classical
  have hm : ∀ i, Measurable (X i) := fun i => (hw i).meas
  have ht (i : ι) : eLpNorm (X i) (Fintype.card ι) ν₀ ≤ 1 :=
    (shrink (hm i) hn).trans (hw i).bound
  have hk : cumulantWeightSum ι ≤ Cluster.cost ι :=
    le_mul_of_one_le_left (cumulantWeightSum_nonneg _) (by simp)
  by_cases hu : ε R ≤ 1
  · rw [Slots.span,mul_assoc] at hf
    rcases long_argument_or_exists_separated_split_of_far_endpoints x y a b u v
      (by positivity : 0 < 2*R) hf with ⟨i,hi⟩|⟨L,hL,hb,hl⟩
    · let f (j : ι) := if j = i then ε R else 1
      have hy (j : ι) : eLpNorm (X j) (Fintype.card ι) ν₀ ≤ ENNReal.ofReal (f j) := by
        by_cases h : j = i
        · subst j
          simp only [f,if_true]
          exact (shrink (hm i) hn).trans ((hw i).long R hd (by
            change 2*R ≤ dist (x i) (y i)
            linarith only [hR,hi]))
        simpa only [f,if_neg h,ENNReal.ofReal_one] using ht j
      refine (norm_uvOrderedCumulant_le_of_slotLpBounds X hm f (fun i => ?_) hy).trans ?_
      · unfold f; split <;> positivity
      rw [show (∏ j, f j) = ε R by simp [f]]
      exact mul_le_mul_of_nonneg_right hk he
    choose Y hy hy' hy₁ hy₂ using fun i => (hw i).keep R hd
    have hm' : ∀ i, Measurable (Y i) :=
      fun i => (hy i).mono (rawInfo _ _).le le_rfl
    have hg : ∀ i ∈ L, ∀ k ∉ L, 8*R ≤ dist (x i) (x k) :=
      fun i h k h' => by linarith only [hl i h k h']
    have hv := norm_uvOrderedCumulant_le_of_indepFun_approximation X Y hm hm' hy'
      L ⟨a,hL⟩ ⟨b,hb⟩ (regions hR L hg hy) he hu
      (fun i => (shrink (hm' i) hn).trans (by rw [ENNReal.ofReal_one]; exact hy₁ i))
      (fun i => (shrink ((hm i).sub (hm' i)) hn).trans (hy₂ i))
    rw [one_pow,mul_one,← mul_assoc] at hv
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ he)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (cumulantWeightSum_nonneg _)
  have hc := norm_uvOrderedCumulant_le_of_slotLpBounds X hm (fun _ => 1)
    (fun _ => zero_le_one) (fun i => by rw [ENNReal.ofReal_one]; exact ht i)
  rw [Finset.prod_const_one,mul_one] at hc
  exact hc.trans (hk.trans (le_mul_of_one_le_right (Cluster.cost_nonneg _) (le_of_not_ge hu)))

end Wire

end Warm

end Critical.Tangent.Cubic
