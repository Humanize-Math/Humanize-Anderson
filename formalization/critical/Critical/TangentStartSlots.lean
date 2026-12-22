import Critical.TangentStartGaussian

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartSlotsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartSlotsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


local notation "e" => torusOperatorMode 1
local notation "B₁" => torusOperatorFourierBasis 1

structure Slots (T : Ω → Op) (s D : ℝ) : Prop where
  nn : 0 ≤ D
  pair : ∀ j k : I, ∃ a : ℂ, ‖a‖ ≤ D * weight s j * weight s k ∧
    Couples W (fun z => ⟪e j,T z (e k)⟫_ℂ) (a • e (k-j))

def column (s : ℝ) (f : H) (k : I) := ‖(B₁).repr f k‖ * weight s k

theorem single_sum (u : Finset I) (x : I → H) (m : I → ℝ)
    (h : ∀ k ∈ u, ‖x k‖ ≤ m k) :
    ‖∑ k ∈ u, x k‖ ≤ ∑ k ∈ u, m k :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum h)

variable {s : ℝ} {T : Ω → Op} {W}
namespace Slots
theorem row (h : Slots W T s D) (hs : 0 < s) (j : I) (u : Finset I) (hb : 0 ≤ B)
    (hu : ∑ k ∈ u, (column s g k)^2 ≤ B^2) :
    ∃ r : H, ‖r‖ ≤ D * weight s j * B ∧
      Couples W (fun z => ∑ k ∈ u, (B₁).repr g k * ⟪e j,T z (e k)⟫_ℂ) r := by
  choose a ha h' using h.pair j
  refine ⟨∑ k ∈ u, ((B₁).repr g k * a k) • e (k-j),?_,?_⟩
  · have hj : 0 ≤ weight s j := zero_le_one.trans (weight_one hs _)
    have hd := h.nn
    apply le_of_sq_le_sq _ (by positivity)
    rw [diagonal_norm,mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul,← mul_pow]
    have hk : 0 ≤ weight s k := zero_le_one.trans (weight_one hs _)
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (ha k) (norm_nonneg _)).trans_eq (by unfold column;ring)) _
  · simp_rw [mul_smul]
    exact Couples.sum u fun k => (h' k).mul _

def part (u : Finset I) (v : H) := ∑ k ∈ u, (B₁).repr v k • e k

theorem part_pair (u : Finset I) (f g : H) (M : Op) :
    ⟪part u f,M (part u g)⟫_ℂ = ∑ j ∈ u, conj ((B₁).repr f j) *
      ∑ k ∈ u, (B₁).repr g k * ⟪e j,M (e k)⟫_ℂ := by
  rw [part,part,sum_inner,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [inner_smul_left,inner_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [map_smul,inner_smul_right])

theorem truncation (h : Slots W T s D) (hs : 0 < s) (u : Finset I) (hb : 0 ≤ B)
    (hf : ∑ j ∈ u, column s f j ≤ A) (hg : ∑ k ∈ u, (column s g k)^2 ≤ B^2) :
    ∃ r : H, ‖r‖ ≤ D * A * B ∧
      Couples W (fun z => ⟪part u f,T z (part u g)⟫_ℂ) r := by
  choose a ha h' using fun j => h.row hs j u hb hg
  refine ⟨∑ j ∈ u, conj ((B₁).repr f j) • a j,?_,?_⟩
  · refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf h.nn) hb))
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (ha j) (norm_nonneg _)).trans_eq (by unfold column;ring)
  · simp_rw [part_pair]
    exact Couples.sum (W := W) u
      (U := fun j z => conj ((B₁).repr f j) * ∑ k ∈ u, (B₁).repr g k * ⟪e j,T z (e k)⟫_ℂ)
      (F := fun j => conj ((B₁).repr f j) • a j) fun j => (h' j).mul _

end Slots
end Critical.Trajectory.FirstContact.Outer.Start
