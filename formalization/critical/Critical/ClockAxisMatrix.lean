import Critical.ClockCubicError

/-! The rank-one matrix encoding the angular derivative of a translated heat leg. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Matrix Return.Difference

def axisValue (G : KineticMatrix) (k : Grid 4) :=
  matrixForm G (periodicFrequency 1 k)

def axisMatrix (G : KineticMatrix) (k : Grid 4) : KineticMatrix :=
  let v := G *ᵥ periodicFrequency 1 k
  Matrix.of (fun i j => v i * v j / 16384)

theorem axisMatrix_symm (G : KineticMatrix) (k : Grid 4) (i j : Fin 4) :
    axisMatrix G k i j = axisMatrix G k j i := by
  simp only [axisMatrix,Matrix.of_apply,mul_comm]

theorem axisMatrix_form (G : KineticMatrix) (k : Grid 4) (x : Fin 4 → ℝ) :
    matrixForm (axisMatrix G k) x = (x ⬝ᵥ (G *ᵥ periodicFrequency 1 k))^2/16384 := by
  unfold matrixForm
  simp only [axisMatrix,Matrix.of_apply,sq,dotProduct,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {G D : KineticMatrix} {k : Grid 4}

theorem axisMatrix_trace (hg : 0 < Real.sqrt G.det) (k : Grid 4) :
    (G⁻¹*axisMatrix G k).trace = axisValue G k/16384 := by
  let x := periodicFrequency 1 k
  let v := G *ᵥ x
  have he : G⁻¹ *ᵥ v = x := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mp hg).ne'),Matrix.one_mulVec]
  have hh (i : Fin 4) : (G⁻¹ * axisMatrix G k) i i = x i * v i / 16384 := by
    have hc : ∑ j, G⁻¹ i j * v j = x i := congrFun he i
    rw [Matrix.mul_apply,← hc,Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change G⁻¹ i j * (v j * v i / 16384) = _
    ring
  simp only [Matrix.trace,Matrix.diag_apply,hh,axisValue,matrixForm,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [v,x,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem axisMatrix_bounds (hG : matrixCube G (1/8))
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    0 ≤ axisValue G k ∧ axisValue G k ≤ 192 ∧ ∀ i j, |axisMatrix G k i j| ≤ 2 := by
  obtain ⟨hl,hu⟩ := hG.elliptic (periodicFrequency 1 k)
  refine ⟨(div_nonneg (squareSum_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans hl,
    hu.trans (by linarith only [hk]),?_⟩
  let x := periodicFrequency 1 k
  have h₀ (i : Fin 4) : |x i| ≤ 16 := by
    have hx : (x i)^2 ≤ squareSum x :=
      Finset.single_le_sum (f := fun i => (x i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    have hm : (x i)^2 ≤ 128 := hx.trans hk
    nlinarith only [hm,sq_abs (x i)]
  have he (i j) : |G i j| ≤ 2 := by
    have hh := hG i j
    rw [Matrix.one_apply] at hh
    split_ifs at hh <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp hh]
  have h₁ (i : Fin 4) : |(G *ᵥ x) i| ≤ 128 := by
    change |∑ j, G i j * x j| ≤ 128
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 4, (2:ℝ)*16 := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (he i j) (h₀ j) (abs_nonneg _) (by norm_num)
      _ = 128 := by norm_num
  intro i j
  change |(G *ᵥ x) i * (G *ᵥ x) j / 16384| ≤ 2
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16384)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (h₁ i) (h₁ j) (abs_nonneg _) (by norm_num)) (by norm_num)).trans (by norm_num)

theorem axisValue_bound (hD : ∀ i j, |D i j| ≤ 2)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) : |axisValue D k| ≤ 1024 := by
  have he := matrixForm_change (G := D) (H := 0) (by norm_num : (0:ℝ) ≤ 2)
    (fun i j => by simpa using hD i j) (periodicFrequency 1 k)
  rw [show matrixForm 0 (periodicFrequency 1 k) = 0 by simp [matrixForm],sub_zero] at he
  exact he.trans (by linarith only [hk])

end Critical.TwoLoop.Quadrature

