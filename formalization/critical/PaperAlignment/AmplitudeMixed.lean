import Critical.TangentThermalGauge
import Critical.TangentFourthEven

/-! Recover the scalar first-frequency convention without identifying a
mixed second difference with an odd derivative. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
variable {f : Grid 4 → ℝ} {i j : Fin 4} {s t g a : ℝ}

structure AxisSymmetry (f : Grid 4 → ℝ) : Prop where
  axes : ∀ i, f (axis i) = f (axis 0)
  signs : ∀ i j, i ≠ j → f (axis i - axis j) = f (axis i + axis j)

def axisRead : MatrixData →ₗ[ℝ] ℝ := LinearMap.proj (Trajectory.Body.index 0 0)

theorem tensor_entry (f : Grid 4 → ℝ) (h : i ≤ j) :
    tensor (project f) i j = TwoLoop.Physical.matrix f i j := by
  let k : Record.Upper := ⟨(i,j),h⟩
  have he : Trajectory.Body.index i j = indices k := by
    unfold Trajectory.Body.index
    simp only [min_eq_left h,max_eq_right h]
    rfl
  change project f (Trajectory.Body.index i j) = _
  rw [he]
  change TwoLoop.Physical.matrix f (indices.symm (indices k)).1.1
    (indices.symm (indices k)).1.2 = _
  rw [Equiv.symm_apply_apply]

theorem tensor_diag (he : ∀ k, f (-k) = f k) (i : Fin 4) :
    tensor (project f) i i = (f 0 - f (axis i)) / unit := by
  rw [tensor_entry f le_rfl]
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,
    if_true,TwoLoop.Physical.diff,direction,he,add_self_div_two]

theorem axis_read (he : ∀ k, f (-k) = f k) :
    axisRead (project f) = (f 0 - f (axis 0)) / unit := tensor_diag he 0

theorem axis_cancel (he : ∀ k, f (-k) = f k) (hf : AxisSymmetry f)
    (hz : axisRead (project f) = 0) (i : Fin 4) :
    tensor (project f) i i = 0 := by
  rwa [tensor_diag he,hf.axes,← axis_read he]

theorem bowl_minus (G : KineticMatrix) (i j : Fin 4) :
    bowl G (axis i-axis j) = -((G i i-G i j-G j i+G j j)*unit) := by
  have he (l) : periodicFrequency 1 (axis i-axis j) l =
      periodicFrequency 1 (axis i) l - periodicFrequency 1 (axis j) l := by
    simp [periodicFrequency,gridPoint,mul_sub]
  simp only [bowl,matrixForm,he,freq_axis]
  simp [sub_eq_add_neg,mul_add,add_mul,mul_ite,ite_mul,
    Finset.sum_add_distrib,unit]
  ring

theorem frequency_minus (h : i ≠ j) : frequency (axis i - axis j) = 2*unit := by
  have hh := bowl_minus 1 i j
  rw [bowl,matrixForm_one] at hh
  simpa [Matrix.one_apply,h,h.symm,one_add_one_eq_two] using (neg_injective hh :
    squareSum (periodicFrequency 1 (axis i-axis j)) = _)

theorem mixed_remainder (he : ∀ k, f (-k) = f k) (hf : AxisSymmetry f)
    (hz : axisRead (project f) = 0) (h : i < j) :
    Fourth.remainder f (axis i - axis j) = -4*unit*tensor (project f) i j := by
  have hu := zero_lt_one.trans_le unit_range.1
  have h₀ (l : Fin 4) : f (axis l) = f 0 := by
    have hh := axis_cancel he hf hz l
    rw [tensor_diag he,div_eq_zero_iff] at hh
    exact (sub_eq_zero.mp (hh.resolve_right hu.ne')).symm
  have hk := tensor_entry f h.le
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract,if_neg h.ne,
    TwoLoop.Physical.diff,direction,if_true,he,add_self_div_two,h₀,sub_self,zero_div,sub_zero] at hk
  rw [Fourth.remainder,hf.signs i j h.ne,bowl_minus,axis_cancel he hf hz,
    axis_cancel he hf hz,tensor_symm _ j i,hk]
  field_simp
  ring

#print axioms mixed_remainder
end Critical.Amplitude
