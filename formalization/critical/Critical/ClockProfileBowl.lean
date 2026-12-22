import Critical.ClockProfileDirectional

/-! The finite difference against the reference quadratic form has normalized trace exactly one. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference

def bowl (G : KineticMatrix) (k : Grid 4) := -(matrixForm G (periodicFrequency 1 k))

theorem bowl_zero : bowl G 0 = 0 := by
  simp [bowl,matrixForm,periodicFrequency,gridPoint]

theorem bowl_even (k : Grid 4) : bowl G (-k) = bowl G k := by
  simp only [bowl,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]

theorem bowl_axis (i : Fin 4) : bowl G (axis i) = -(G i i * unit) := by
  simp [bowl,matrixForm,freq_axis,unit,mul_ite,mul_assoc,pow_two]

theorem bowl_two (i j : Fin 4) : bowl G (axis i+axis j) =
    -((G i i+G i j+G j i+G j j)*unit) := by
  have he (l) : periodicFrequency 1 (axis i+axis j) l =
      periodicFrequency 1 (axis i) l + periodicFrequency 1 (axis j) l := by
    simp [periodicFrequency,gridPoint,mul_add]
  simp [bowl,matrixForm,he,freq_axis,mul_add,add_mul,mul_ite,ite_mul,
    Finset.sum_add_distrib,unit]
  ring

theorem bowl_matrix (hs : ∀ i j, G i j = G j i) : matrix (bowl G) = G := by
  have hu := zero_lt_one.trans_le unit_range.1
  have h (i : Fin 4) : diff (bowl G) i i = G i i := by
    simp only [diff,direction,if_true,bowl_even,bowl_zero,bowl_axis,add_self_div_two,
      zero_sub,neg_neg,mul_div_cancel_right₀ _ hu.ne']
  ext i j
  simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract,h]
  split
  · subst j
    rfl
  · rename_i hne
    simp only [diff,direction,if_neg hne,bowl_even,bowl_zero,bowl_two,add_self_div_two,
      zero_sub,neg_neg,mul_div_cancel_right₀ _ hu.ne',hs j i]
    ring

theorem bowl_trace (hs : ∀ i j, G i j = G j i) (hg : 0 < Real.sqrt G.det) :
    trace G (bowl G) = 1 := by
  rw [trace,bowl_matrix hs,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp hg).ne')]
  norm_num

theorem trace_scale (G : KineticMatrix) (f : Grid 4 → ℝ) (c : ℝ) :
    trace G (fun k => c*f k) = c*trace G f := by
  have he : matrix (fun k => c*f k) = c • matrix f := by
    ext i j
    simp only [matrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Critical.Coordinates.extract,diff]
    split <;> ring
  rw [trace,he,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,trace]
  ring

def predictor (G : KineticMatrix) (F : Grid 4 → ℝ) (m : ℝ) (k : Grid 4) :=
  2*m^2*bowl G k+4*m*F k

theorem predictor_trace (hs : ∀ i j, G i j = G j i) (hg : 0 < Real.sqrt G.det)
    (F : Grid 4 → ℝ) (m : ℝ) :
    trace G (predictor G F m) = 2*m^2+4*m*trace G F := by
  unfold predictor
  rw [trace_add,trace_scale,trace_scale,bowl_trace hs hg,mul_one]

end Critical.TwoLoop.Physical
