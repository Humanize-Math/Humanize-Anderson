import Critical.ClockQuadratureBase

/-! Unit lattice cell comparison, including the normalization of Lebesgue measure. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Matrix MeasureTheory Set
open scoped Matrix Function
variable {G : KineticMatrix} {b d : ℝ} {k : Grid 4} {x : Fin 4 → ℝ}

def point (k : Grid 4) (i : Fin 4) : ℝ := k i

def cell (k : Grid 4) : Set (Fin 4 → ℝ) :=
  Set.pi Set.univ (fun i => Ico (point k i) (point k i + 1))

theorem cell_measurable (k : Grid 4) : MeasurableSet (cell k) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

theorem cell_volume (k : Grid 4) : volume (cell k) = 1 := by
  rw [cell,volume_pi_pi]
  simp [Real.volume_Ico]

theorem cell_mem (x : Fin 4 → ℝ) (k : Grid 4) :
    x ∈ cell k ↔ (fun i => ⌊x i⌋) = k := by
  simp only [cell,point,mem_pi,mem_univ,forall_const,mem_Ico,
    funext_iff,Int.floor_eq_iff]

theorem cells : ⋃ k, cell k = univ := by
  ext x
  simp only [mem_iUnion,cell_mem,mem_univ,iff_true]
  exact ⟨_,rfl⟩

theorem disjoint_cells : Pairwise (Disjoint on cell) := by
  intro i j hij
  exact disjoint_left.mpr fun x hi hj => hij
    (((cell_mem x i).mp hi).symm.trans ((cell_mem x j).mp hj))

theorem calibration_sum (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) :
    HasSum (fun k : Grid 4 => ∫ x in cell k, Real.exp (-b*matrixForm G x))
      ((Real.pi/b)^2 / Real.sqrt G.det) := by
  have ha := hasSum_integral_iUnion cell_measurable disjoint_cells
    (integrable hg hG hs hb).integrableOn
  rwa [cells,setIntegral_univ,calibrated hg hG hs hb] at ha

theorem near_cell (hG : matrixCube G (1/8)) (hx : x ∈ cell k) :
    matrixForm G (point k - x) ≤ 6 := by
  refine (hG.elliptic _).2.trans ?_
  have h : squareSum (point k - x) ≤ ∑ _ : Fin 4, (1:ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : point k i ≤ x i ∧ x i < point k i + 1 := hx i (mem_univ _)
    simp only [Pi.sub_apply]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi.1) (sub_nonneg.mpr hi.2.le),hi.2]
  norm_num at h
  linarith only [h]

private theorem elementary (p q : ℝ) (hd : 0 < d) (hu : d ≤ 1) :
    |d*(p^2-q^2)| ≤ d^2*q^2+2*(p-q)^2 := by
  have he := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (p-q))
  rw [abs_le]
  constructor
  · linarith only [he,sq_nonneg (d*q + (p-q)),mul_nonneg hd.le (sq_nonneg (p-q))]
  · linarith only [he,sq_nonneg (d*q - (p-q))]

theorem compare_form (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hx : x ∈ cell k) (hd : 0 < d) (hu : d ≤ 1) :
    |matrixForm G (point k) - matrixForm G x| ≤ d*matrixForm G x + 12/d := by
  have hn := near_cell hG hx
  obtain ⟨B,rfl⟩ := gram hG hs
  rw [gram_form,mulVec_sub] at hn
  rw [gram_form,gram_form]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = |∑ i, d*((B *ᵥ point k) i ^ 2 - (B *ᵥ x) i ^ 2)| := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, abs_mul,abs_of_pos hd]
      rfl
    _ ≤ ∑ i, (d^2 * (B *ᵥ x) i ^ 2+2*((B *ᵥ point k) i - (B *ᵥ x) i)^2) := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => elementary _ _ hd hu)
    _ = d^2 * squareSum (B *ᵥ x) + 2*squareSum (B *ᵥ point k - B *ᵥ x) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      rw [mul_add,mul_div_cancel₀ _ hd.ne']
      linarith only [hn]

end Critical.TwoLoop.Quadrature

