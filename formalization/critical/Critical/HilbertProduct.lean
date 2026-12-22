import Critical.Nuclear

/-! A trace-class bound for a bounded insertion between two square
summable smoothing factors, in the finite approximation definition of
the nuclear norm used here. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter ShortTest
open scoped ENNReal FixedMass InnerProductSpace InnerProduct Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

section
variable {ι : Type*} (e : HilbertBasis ι ℂ UnitTorusL2)

def ColumnBound (T : UnitTorusOperator) (B : ℝ) :=
  ∀ s : Finset ι, ∑ i ∈ s, ‖T (e i)‖^2 ≤ B

variable {e} {T S : UnitTorusOperator} {B D : ℝ}

theorem ColumnBound.left (h : ColumnBound e T B) (hS : ‖S‖ ≤ 1) :
    ColumnBound e (S*T) B := by
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h s)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hS)

theorem ColumnBound.adjoint (h : ColumnBound e T B) :
    ColumnBound e T.adjoint B := by
  intro s
  have hh (i : ι) : HasSum (fun j => ‖⟪e i,T (e j)⟫_ℂ‖^2) (‖T.adjoint (e i)‖^2) := by
    have hh := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal)
      (e.repr (T.adjoint (e i)))
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
      HilbertBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right] at hh
    simpa only [norm_inner_symm (e i)] using hh
  refine hasSum_le_of_sum_le (hasSum_sum (s := s) (fun i _ => hh i)) fun t => ?_
  exact (Finset.sum_le_sum (fun j _ => e.orthonormal.sum_inner_products_le (T (e j)))).trans
    (h t)

/-- Hilbert–Schmidt product estimate. The arithmetic mean is convenient
when both factors have the same energy bound. -/
theorem ColumnBound.product (h : ColumnBound e T B) (k : ColumnBound e S D) :
    NuclearTail (T.adjoint * S) ((B+D)/2) 0 := by
  let u := fun i => T.adjoint (e i)
  let v := fun i => S.adjoint (e i)
  let F := fun i => rank (u i) (v i)
  let d := fun i => ‖u i‖ * ‖v i‖
  have hd (s : Finset ι) : ∑ i ∈ s, d i ≤ (B+D)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),Finset.sum_mul]
    refine le_trans ?_ (add_le_add (h.adjoint s) (k.adjoint s))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change ‖u i‖ * ‖v i‖ * 2 ≤ ‖u i‖^2 + ‖v i‖^2
    linarith only [sq_nonneg (‖u i‖ - ‖v i‖)]
  have hs : Summable d := summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _)
    (norm_nonneg _)) hd
  have hf : Summable F := Summable.of_norm_bounded d hs fun i =>
    (norm_rank _ _).le
  have he : ∑' i, F i = T.adjoint * S := by
    apply ContinuousLinearMap.ext
    intro x
    have hp := (ContinuousLinearMap.apply ℂ UnitTorusL2 x).hasSum hf.hasSum
    refine hp.unique ?_
    have ht := T.adjoint.hasSum (e.hasSum_repr (S x))
    refine ht.congr_fun ?_
    intro i
    symm
    change T.adjoint (e.repr (S x) i • e i) = ⟪S.adjoint (e i),x⟫_ℂ • T.adjoint (e i)
    rw [map_smul,HilbertBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_left]
  apply NuclearTail.of_approx
  intro ε hε
  have ht := hf.hasSum
  rw [he] at ht
  obtain ⟨s,hclose⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  rw [dist_comm,dist_eq_norm] at hclose
  exact ⟨_,hclose.le,(NuclearTail.sum s F d (fun _ _ => rank_tail _ _)).mono (hd s) le_rfl⟩

theorem ColumnBound.insert (h : ColumnBound e T B) (hS : ‖S‖ ≤ 1) :
    NuclearTail (T.adjoint*S*T) B 0 := by
  rw [mul_assoc]
  simpa only [add_self_div_two] using h.product (h.left hS)
end
end Critical
