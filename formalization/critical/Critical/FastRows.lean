import Critical.FastProbe
import Critical.FastRawLip

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastprobeFastRawLipSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
local instance fastRowsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {L : ℝ≥0} {b : ℝ → Modes.Sample Ω}

def reading (μ : Measure Ω) (N t : ℝ) (d : Modes.Sample Ω) (x : Coordinates.Kinetic) :=
  raw μ N x (ordinary d t x)

structure Track (b : ℝ → Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (M : ℝ) (L : ℝ≥0) : Prop where
  safe : ∀ u ∈ Icc (0:ℝ) 1, Safe (b u) t a M
  lip : ∀ s ∈ Icc (0:ℝ) 1, ∀ z,
    LipschitzOnWith L (fun u => reaction (b u) t (line a s) z) (Icc 0 1)

theorem entry_le (e : E₀) (he : ‖e‖ = 1) (T : Op) : |entry e T| ≤ ‖T‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [he,one_mul]
  simpa only [he,mul_one] using T.le_opNorm e

theorem entry_sub (e : E₀) (R S : Op) : entry e (R-S) = entry e R - entry e S := by
  rw [entry,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  rfl

theorem entry_cont (e : E₀) : Continuous (entry e) :=
  Complex.continuous_re.comp ((innerSL ℂ e).continuous.comp
    (ContinuousLinearMap.apply ℂ E₀ e).continuous)

theorem ordinary_meas (h : Secure d t x M) (k : I) : Measurable (ordinary d t x k) :=
  (measurable_const.mul ((entry_cont _).measurable.comp h.measurable)).sub_const _

def rowOf (h : ∀ u ∈ Icc (0:ℝ) 1, Secure (b u) t x M)
    (hL : ∀ z, LipschitzOnWith L (fun u => reaction (b u) t x z) (Icc 0 1)) (k : I) :
    Row (fun u => ordinary (b u) t x k) where
  bound := (refSum t x k)^2*M + |refSum t x k|
  nonneg := by have := (h 0 (left_mem_Icc.mpr zero_le_one)).amount; positivity
  size u hu z := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one k)
      _).trans ((h u hu).solve z).2) (sq_nonneg _)
  meas _ hu := ordinary_meas (h _ hu) k
  cont z := (continuousOn_const.mul ((entry_cont _).comp_continuousOn
    (hL z).continuousOn)).sub continuousOn_const
  L := ⟨(refSum t x k)^2*L, by positivity⟩
  lip z := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have he := (hL z).dist_le_mul _ hu _ hv
    rw [dist_eq_norm] at he
    rw [Real.dist_eq,ordinary,ordinary,diagonal,diagonal,sub_sub_sub_cancel_right,
      ← mul_sub,abs_mul,← entry_sub,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ((entry_le _
      ((torusOperatorMode_orthonormal 1).norm_eq_one k) _).trans he)
      (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm

def Track.rows (h : Track b t a M L) (hs : s ∈ Icc (0:ℝ) 1) (k : I) :
    Row (fun u => ordinary (b u) t (line a s) k) :=
  rowOf (fun _ hu => h.safe _ hu s hs) (h.lip s hs) k

end Critical.LinearFlow.Meter

