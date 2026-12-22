import Critical.ResidualCov

/-! Exact finite variance decomposition for complex-valued
observations without a reality assumption on individual cells. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsSquareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsSquareTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {ι : Type} [Fintype ι] {L : ι → Ω → ℂ}

theorem square_sum (h : ∀ i, RMS P (L i) A) (he : ∀ z, X z = ∑ i, L i z) :
    (∫ z, ‖centeredRead P X z‖^2 ∂μ) ≤
      ∑ i, ∑ j, ‖covar P (L i) (L j)‖ := by
  let G (i) := centeredRead P (L i)
  have hc (z) : centeredRead P X z = ∑ i, G i z := by
    unfold G centeredRead
    simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => (h i).int),Finset.sum_sub_distrib]
  have hi (i j) : Integrable (fun z => G i z * conj (G j z)) μ :=
    ((h i).center.pair (h j).center).1
  have hh (i) : Integrable (fun z => ∑ j, G i z * conj (G j z)) μ :=
    integrable_finset_sum _ (fun j _ => hi i j)
  have hr (z) : (↑(‖centeredRead P X z‖^2) : ℂ) = ∑ i, ∑ j, G i z * conj (G j z) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hc,map_sum,Finset.sum_mul_sum]
  have hu : (↑(∫ z, ‖centeredRead P X z‖^2 ∂μ) : ℂ) =
      ∑ i, ∑ j, covar P (L i) (L j) := by
    rw [← integral_complex_ofReal]
    simp_rw [hr]
    rw [integral_finset_sum _ (fun i _ => hh i)]
    exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hi i j)
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,hu]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

end Residual

end Critical.Trajectory.FirstContact.Outer
