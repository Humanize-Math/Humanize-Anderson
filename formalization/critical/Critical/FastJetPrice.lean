import Critical.FastColumnMixed

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastJetPriceSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastJetPriceOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

theorem normal_green (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    0 < free t a s k ∧ free t a s k ≤ t := by
  have hh := refSymbol_pos (line_norm ha hs) k
  have he : free t a s k = cutoffGreenSymbol t (refSymbol (line a s) k) :=
    (eq_inv_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized ht hh)).symm
  rw [he]
  exact ⟨cutoffGreenSymbol_pos ht hh,cutoffGreenSymbol_le_time hh⟩

theorem slope_contract {y q : ℝ} (ht : 0 < t) (hy : 0 < y) : |corrSlope t y q| ≤ |q| := by
  have h₁ : 1 ≤ t*(y+correctionSymbol t y) :=
    (cutoffGreenSymbol_mul_regularized ht hy).symm.trans_le
      (mul_le_mul_of_nonneg_right (cutoffGreenSymbol_le_time hy)
        (add_pos hy (correctionSymbol_pos ht hy)).le)
  have h₂ : t*correctionSymbol t y ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ ht).mp ((correctionSymbol_le_inv_time ht hy).trans_eq (one_div _).symm)
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht hy))
  rw [corrSlope,abs_div,abs_of_pos hp,abs_mul,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    constructor <;> linarith only [h₁,h₂,Real.add_one_le_exp (t*y),hp])) (abs_nonneg _)

theorem direction_cost (a : Coordinates.Kinetic) (i j : Fin 4) :
    |metricSymbol (-a) (direction i j)| ≤ 512*‖a‖ := by
  have hh : frequency (direction i j) ≤ 128 := direction_bound i j
  refine (symbol_cost (-a) _).trans ?_
  rw [norm_neg]
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg a)]

def Switched (i j : Fin 4) (k : I) : Prop :=
  k = direction i j ∨ k = -direction i j

theorem Switched.cost {k : I} (h : Switched i j k) (a : Coordinates.Kinetic) :
    |metricSymbol (-a) k| ≤ 512*‖a‖ := by
  rcases h with rfl | rfl
  · exact direction_cost a i j
  rw [symbol_even]
  exact direction_cost a i j

/-- Separate the two diagonal frequencies of the shifted columns before
taking the four-dimensional Gaussian sum. -/
def Oscillation (i j : Fin 4) (w : I → ℝ) (t A B : ℝ) : Prop :=
  (∀ k, Switched i j k → |w k| ≤ A) ∧
  ∀ k, ¬ Switched i j k → k ≠ 0 → Real.exp (-(t/8)*frequency k)*|w k| ≤ t^3*B

def shellPrice (A B : ℝ) := 1024*A + jetPrice*B

theorem Oscillation.sum (h : Oscillation i j w t A B)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (J : Finset I) : (∑ k ∈ J, |refVelocity t a s k*w k|) ≤ ‖a‖*shellPrice A B := by
  classical
  let r := t/8
  let c := 8*‖a‖*(16/t)*(t^3*B)
  let d := 512*‖a‖*A
  let S : Finset I := {direction i j,-direction i j}
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have he (k : I) : |refVelocity t a s k*w k| ≤
      (if k ∈ S then d else 0) + c * Real.exp (-r*frequency k) := by
    by_cases hk : Switched i j k
    · have hk' : k ∈ S := by simpa [S,Switched] using hk
      rw [if_pos hk',abs_mul]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hc (Real.exp_pos _).le))
      exact mul_le_mul ((slope_contract ht
        (refSymbol_pos (line_norm ha hs) k)).trans (hk.cost a)) (h.1 k hk)
        (abs_nonneg _) (by positivity)
    have hk' : k ∉ S := by simpa [S,Switched] using hk
    rw [if_neg hk',zero_add]
    by_cases h₀ : k = 0
    · simp only [h₀,refVelocity,symbol_zero,corrSlope,zero_mul,zero_div,abs_zero]
      exact mul_nonneg hc (Real.exp_pos _).le
    have hh : freeHeatSymbol (t/4) (massiveFrequency 1 k) ≤
        Real.exp (-r*frequency k)*Real.exp (-r*frequency k) := by
      rw [freeHeatSymbol,← Real.exp_add,Real.exp_le_exp,
        show massiveFrequency 1 k = 1+frequency k from rfl]
      unfold r
      linarith only [ht]
    have hz : |refVelocity t a s k| ≤ 8*‖a‖*cap t k := by
      simpa only [norm_neg] using slopeAt_bound ht (line_norm ha hs) (-a) k
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans ?_
    unfold cap
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*‖a‖*(16/t))) (abs_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.2 k hk h₀) (by positivity : 0 ≤ 8*‖a‖*(16/t))) (Real.exp_pos _).le)
    unfold r
    ring
  refine (Finset.sum_le_sum (fun k _ => he k)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hcd : (↑(J.filter (· ∈ S)).card:ℝ) ≤ 2 := by
    have h₁ : (J.filter (· ∈ S)).card ≤ 2 := by
      refine (Finset.card_le_card (show J.filter (· ∈ S) ⊆ S from
        fun k hk => (Finset.mem_filter.mp hk).2)).trans ?_
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast h₁
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; linarith
  refine (add_le_add (mul_le_mul_of_nonneg_right hcd hd)
    (mul_le_mul_of_nonneg_left (Cube.heat_sum.choose_spec.2 hr hr' J) hc)).trans_eq ?_
  unfold c d shellPrice jetPrice r
  field_simp
  ring

end Critical.LinearFlow.Meter

