import PaperAlignment.CommonPhiRadial
import PaperAlignment.CommonPhiTail

/-! The cutoff removes exponentially little mass for every matrix in
the full elliptic cube. This is the L¹ estimate before projection. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiLossFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}


theorem heatTime (ht : 0 < t) (hn : 0 < n) : 0 < t/n^2 :=
  div_pos ht (sq_pos_of_pos hn)

def loss (n : ℝ) := 8*Real.exp (-(n^2)/12800)

theorem weight_bound (t : ℝ) (x : X) : weight t x ∈ Icc (0:ℝ) 1 :=
  radial_range _ _

theorem unspent (t : ℝ) (x : X) : 1 - weight t x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (weight_bound t x).2,sub_le_self 1 (weight_bound t x).1⟩

namespace Basis
variable (b : Basis G)

theorem discarded (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (hn : 0 < n) :
    (∫ x, 1-weight t x ∂b.law (heatTime ht hn)) ≤ loss n := by
  let μ := b.law (heatTime ht hn)
  let A (j : Fin 4) := {x : X | Real.sqrt t/40 < ‖x j‖}
  let E := ⋃ j, A j
  have hm : MeasurableSet E := MeasurableSet.iUnion (fun j =>
    measurableSet_lt measurable_const (measurable_pi_apply j).norm)
  have he (x : X) : 1-weight t x ≤ E.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ E
    · rw [indicator_of_mem h];exact (unspent t x).2
    rw [indicator_of_not_mem h,weight_one ht hu x
      (fun j => le_of_not_gt fun hj => h (mem_iUnion.mpr ⟨j,hj⟩)),sub_self]
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator hm
  refine (integral_mono_of_nonneg (.of_forall fun x => (unspent t x).1) hi
    (.of_forall he)).trans ?_
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one]
  refine (measureReal_iUnion_fintype_le (μ:=μ) A).trans ((Finset.sum_le_sum
    (fun j _ => b.tail (heatTime ht hn) hG (R:=Real.sqrt t/40) (by positivity) j)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,loss,
    div_pow,Real.sq_sqrt ht.le]
  have hh : -(t/40^2)/(8*(t/n^2)) = -(n^2)/12800 := by field_simp;ring
  rw [hh]
  norm_num
  ring_nf
  exact le_rfl

#print axioms discarded
end Basis
end Critical.Shield.Prescribed.Phi
