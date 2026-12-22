import Critical.FastReading
import Critical.LoopTensor

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology
open scoped NNReal
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ A B s t : ℝ} {a : Kinetic}

open PAM4D Trajectory.Body TwoLoop.Return.Difference
local notation "I" => Grid 4

def cosine (u : I → ℝ) (i j : Fin 4) :=
  (u 0 - (u (direction i j) + u (-direction i j))/2) / unit

def ten (u : I → ℝ) : Kinetic :=
  fun k => extract (cosine u) (locate k).choose (locate k).choose_spec.choose

theorem ten_add (u v : I → ℝ) : ten (u+v) = ten u + ten v := by
  ext k
  simp only [ten,extract,cosine,Pi.add_apply]
  split <;> ring

theorem ten_bound (u : I → ℝ)
    (h : ∀ i j, |cosine u i j| ≤ B/2) : ‖ten u‖ ≤ B := by
  have hp : 0 ≤ B := by linarith only [h 0 0,abs_nonneg (cosine u 0 0)]
  rw [pi_norm_le_iff_of_nonneg hp]
  intro k
  rw [ten,Real.norm_eq_abs,extract]
  generalize (locate k).choose_spec.choose = j
  generalize (locate k).choose = i
  split
  · exact (h i i).trans (half_le_self hp)
  rw [abs_le]
  constructor <;> linarith only [hp,abs_le.mp (h i i),abs_le.mp (h j j),abs_le.mp (h i j)]

def metricSymbol (a : Kinetic) (k : I) :=
  Modes.matrixForm (Matrix.of fun i j => a (index i j)) (periodicFrequency 1 k)

theorem symbol_zero (a : Kinetic) : metricSymbol a 0 = 0 := by
  simp [metricSymbol,Modes.matrixForm,periodicFrequency,gridPoint]

theorem symbol_even (a : Kinetic) (k : I) : metricSymbol a (-k) = metricSymbol a k := by
  simp [metricSymbol,Modes.matrixForm,periodicFrequency,gridPoint]

theorem axis_symbol (a : Kinetic) (i : Fin 4) :
    metricSymbol a (axis i) = unit*a (index i i) := by
  simp [metricSymbol,Modes.matrixForm,freq_axis,mul_ite,ite_mul,unit]
  ring

theorem two_symbol (a : Kinetic) (i j : Fin 4) :
    metricSymbol a (axis i+axis j) =
      unit*(a (index i i)+2*a (index i j)+a (index j j)) := by
  have he (k : Fin 4) : periodicFrequency 1 (axis i+axis j) k =
      periodicFrequency 1 (axis i) k + periodicFrequency 1 (axis j) k := by
    simp [periodicFrequency,gridPoint,mul_add]
  have hs : index j i = index i j := by
    unfold index
    apply congrArg
    exact Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _))
  simp only [metricSymbol,Modes.matrixForm,Matrix.of_apply,he,freq_axis,mul_add,
    add_mul,Finset.sum_add_distrib]
  simp [mul_ite,ite_mul,hs,unit]
  ring

theorem symbol_extract (a : Kinetic) (i j : Fin 4) :
    extract (cosine (metricSymbol a)) i j = -a (index i j) := by
  have h : unit ≠ 0 := (zero_lt_one.trans_le unit_range.1).ne'
  simp only [extract,cosine,symbol_zero,symbol_even,direction,if_true,axis_symbol]
  split
  · subst j
    field_simp
    ring
  · rw [two_symbol]
    field_simp
    ring

theorem cancels (a : Kinetic) : ten (metricSymbol a) = -a := by
  ext k
  rw [ten,symbol_extract,(locate k).choose_spec.choose_spec,Pi.neg_apply]

end Critical.LinearFlow.Meter

