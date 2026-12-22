import Critical.ClockBinaryTests

/-! Calibration of the Gaussian trace on translated reciprocal lattices. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes Matrix MeasureTheory Set
open scoped Matrix Function
variable {G : KineticMatrix} {b d : ℝ} {k : Grid 4} {x : Fin 4 → ℝ}


namespace Twist

variable (u : Fin 4 → ℝ)

theorem shifted (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) :
    Integrable (fun x => Real.exp (-b*matrixForm G (x+u))) :=
  ((measurePreserving_add_right volume u).integrable_comp
    (integrable hg hG hs hb).aestronglyMeasurable).mpr (integrable hg hG hs hb)

theorem calibration_sum (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) :
    HasSum (fun k : Grid 4 => ∫ x in cell k, Real.exp (-b*matrixForm G (x+u)))
      ((Real.pi/b)^2 / Real.sqrt G.det) := by
  have ha := hasSum_integral_iUnion cell_measurable disjoint_cells
    (shifted u hg hG hs hb).integrableOn
  rw [cells,setIntegral_univ,
    integral_add_right_eq_self (fun x => Real.exp (-b*matrixForm G x)) u,calibrated hg hG hs hb] at ha
  exact ha

private theorem elementary (p q : ℝ) (hd : 0 < d) (hu : d ≤ 1) :
    |d*(p^2-q^2)| ≤ d^2*q^2+2*(p-q)^2 := by
  have he := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (p-q))
  rw [abs_le]
  constructor
  · linarith only [he,sq_nonneg (d*q + (p-q)),mul_nonneg hd.le (sq_nonneg (p-q))]
  · linarith only [he,sq_nonneg (d*q - (p-q))]

theorem compare_form (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hx : x ∈ cell k) (hd : 0 < d) (hu : d ≤ 1) :
    |matrixForm G (point k+u) - matrixForm G (x+u)| ≤ d*matrixForm G (x+u) + 12/d := by
  have hn : matrixForm G ((point k + u) - (x+u)) ≤ 6 := by
    rw [add_sub_add_right_eq_sub]
    exact near_cell hG hx
  obtain ⟨B,rfl⟩ := gram hG hs
  rw [gram_form,mulVec_sub] at hn
  rw [gram_form,gram_form]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = |∑ i, d*((B *ᵥ (point k+u)) i ^ 2 - (B *ᵥ (x+u)) i ^ 2)| := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, abs_mul,abs_of_pos hd]
      rfl
    _ ≤ ∑ i, (d^2 * (B *ᵥ (x+u)) i ^ 2+2*((B *ᵥ (point k+u)) i - (B *ᵥ (x+u)) i)^2) := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => elementary _ _ hd hu)
    _ = d^2 * squareSum (B *ᵥ (x+u)) + 2*squareSum (B *ᵥ (point k+u) - B *ᵥ (x+u)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      rw [mul_add,mul_div_cancel₀ _ hd.ne']
      linarith only [hn]

theorem cell_bounds (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) (hd : 0 < d) (hu : d < 1)
    (k : Grid 4) :
    Real.exp (-(12*b/d)) * (∫ x in cell k, Real.exp (-(b*(1+d))*matrixForm G (x+u))) ≤
      Real.exp (-b*matrixForm G (point k+u)) ∧
    Real.exp (-b*matrixForm G (point k+u)) ≤
      Real.exp (12*b/d) * (∫ x in cell k, Real.exp (-(b*(1-d))*matrixForm G (x+u))) := by
  let y := Real.exp (-b*matrixForm G (point k+u))
  have hy : IntegrableOn (fun _ => y) (cell k) := integrableOn_const.mpr
    (Or.inr (by rw [cell_volume]; norm_num))
  have he : (∫ _ in cell k, y) = y := by
    rw [setIntegral_const,Measure.real,cell_volume,ENNReal.toReal_one,one_smul]
  constructor
  · rw [← integral_const_mul]
    refine le_trans ?_ he.le
    apply setIntegral_mono_on
      ((shifted u hg hG hs (by positivity : 0 < b*(1+d))).const_mul _).integrableOn hy
      (cell_measurable k)
    intro x hx
    dsimp only [y]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu' := mul_le_mul_of_nonneg_left (abs_le.mp (compare_form u hG hs hx hd hu.le)).2 hb.le
    linarith only [hu',show 12*b/d = b*(12/d) by ring]
  · rw [← integral_const_mul]
    refine le_trans he.ge ?_
    have hp : 0 < b*(1-d) := mul_pos hb (sub_pos.mpr hu)
    apply setIntegral_mono_on hy ((shifted u hg hG hs hp).const_mul _).integrableOn
      (cell_measurable k)
    intro x hx
    dsimp only [y]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu' := mul_le_mul_of_nonneg_left (abs_le.mp (compare_form u hG hs hx hd hu.le)).1 hb.le
    linarith only [hu',show 12*b/d = b*(12/d) by ring]

theorem lattice (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) (hd : 0 < d) (hu : d < 1) :
    Summable (fun k : Grid 4 => Real.exp (-b*matrixForm G (point k+u))) ∧
    Real.exp (-(12*b/d)) * ((Real.pi/(b*(1+d)))^2 / Real.sqrt G.det) ≤
      (∑' k, Real.exp (-b*matrixForm G (point k+u))) ∧
    (∑' k, Real.exp (-b*matrixForm G (point k+u))) ≤
      Real.exp (12*b/d) * ((Real.pi/(b*(1-d)))^2 / Real.sqrt G.det) := by
  have hl := (calibration_sum u hg hG hs (by positivity : 0 < b*(1+d))).mul_left
    (Real.exp (-(12*b/d)))
  have ht := (calibration_sum u hg hG hs (mul_pos hb (sub_pos.mpr hu))).mul_left
    (Real.exp (12*b/d))
  have ha := cell_bounds u hg hG hs hb hd hu
  have hw := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => (ha k).2)
    ht.summable
  refine ⟨hw,?_,?_⟩
  · rw [← hl.tsum_eq]
    exact hl.summable.tsum_le_tsum (fun k => (ha k).1) hw
  · rw [← ht.tsum_eq]
    exact hw.tsum_le_tsum (fun k => (ha k).2) ht.summable

end Twist
end Critical.TwoLoop.Quadrature
