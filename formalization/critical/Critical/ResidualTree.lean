import Critical.ResidualEnvelope

/-! The volume factor of a single cell pays for the whole sum
over roots. No power of the total number of cells remains. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsTreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsTreeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}


theorem tree_sum {ι : Type} [Fintype ι] (g : ι → ι → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (ha : 0 ≤ A) (hr : ∀ i, ∑ j, g i j ≤ A) (i : ι) :
    (∑ j, ∑ k, ∑ l, g i j * g i k * g k l) ≤ A^3 := by
  have hh (j k) : ∑ l, g i j * g i k * g k l ≤ g i j * g i k * A := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hr k) (mul_nonneg (hg _ _) (hg _ _))
  have hl (j) : (∑ k, ∑ l, g i j * g i k * g k l) ≤ g i j * A * A := by
    refine (Finset.sum_le_sum (fun k _ => hh j k)).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i) (hg _ _)) ha
  refine (Finset.sum_le_sum (fun j _ => hl j)).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,show A^3 = A*A*A by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr i) ha) ha

theorem full_sum (p : Seed.Cover w) (hw : 0 < w) (hu : w ≤ 1) (hl : 0 < L)
    (hk : 0 < κ) (ha : 0 ≤ A)
    (f : Fin p.n × Fin p.n → Fin p.n × Fin p.n → ℝ)
    (hf : ∀ i j k l, f (i,j) (k,l) ≤ w^4*A*
      (edge w L κ (p.center i) (p.center j) * edge w L κ (p.center i) (p.center k) *
        edge w L κ (p.center k) (p.center l))) :
    (∑ i, ∑ j, f i j) ≤ A*(row L κ)^3 := by
  let g (i j) := edge w L κ (p.center i) (p.center j)
  have hr := row_nn L κ
  have hh (i : Fin p.n) : (∑ j, ∑ k, ∑ l, f (i,j) (k,l)) ≤ w^4*A*(row L κ)^3 := by
    refine (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ =>
      Finset.sum_le_sum (fun l _ => hf i j k l)))).trans ?_
    have ht := tree_sum g (fun _ _ => edge_nn _ _ _ _ _) hr
      (fun j => row_bound p hw hu hl hk _) i
    simp only [← Finset.mul_sum] at ht ⊢
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  simp_rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha (p.number hw hu))
    (pow_nonneg hr 3)

end Residual

end Critical.Trajectory.FirstContact.Outer
