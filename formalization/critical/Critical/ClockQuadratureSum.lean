import Critical.ClockQuadratureCell

/-! Upper and lower Riemann sums for the anisotropic heat trace. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory
variable {G : KineticMatrix} {b d : ℝ} {k : Grid 4}

theorem cell_bounds (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) (hd : 0 < d) (hu : d < 1)
    (k : Grid 4) :
    Real.exp (-(12*b/d)) * (∫ x in cell k, Real.exp (-(b*(1+d))*matrixForm G x)) ≤
      Real.exp (-b*matrixForm G (point k)) ∧
    Real.exp (-b*matrixForm G (point k)) ≤
      Real.exp (12*b/d) * (∫ x in cell k, Real.exp (-(b*(1-d))*matrixForm G x)) := by
  let y := Real.exp (-b*matrixForm G (point k))
  have hy : IntegrableOn (fun _ => y) (cell k) := integrableOn_const.mpr
    (Or.inr (by rw [cell_volume]; norm_num))
  have he : (∫ _ in cell k, y) = y := by
    rw [setIntegral_const,Measure.real,cell_volume,ENNReal.toReal_one,one_smul]
  constructor
  · rw [← integral_const_mul]
    refine le_trans ?_ he.le
    apply setIntegral_mono_on
      ((integrable hg hG hs (by positivity : 0 < b*(1+d))).const_mul _).integrableOn hy
      (cell_measurable k)
    intro x hx
    dsimp only [y]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu' := mul_le_mul_of_nonneg_left (abs_le.mp (compare_form hG hs hx hd hu.le)).2 hb.le
    linarith only [hu',show 12*b/d = b*(12/d) by ring]
  · rw [← integral_const_mul]
    refine le_trans he.ge ?_
    have hp : 0 < b*(1-d) := mul_pos hb (sub_pos.mpr hu)
    apply setIntegral_mono_on hy ((integrable hg hG hs hp).const_mul _).integrableOn
      (cell_measurable k)
    intro x hx
    dsimp only [y]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu' := mul_le_mul_of_nonneg_left (abs_le.mp (compare_form hG hs hx hd hu.le)).1 hb.le
    linarith only [hu',show 12*b/d = b*(12/d) by ring]

theorem lattice (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hs : ∀ i j, G i j = G j i) (hb : 0 < b) (hd : 0 < d) (hu : d < 1) :
    Summable (fun k : Grid 4 => Real.exp (-b*matrixForm G (point k))) ∧
    Real.exp (-(12*b/d)) * ((Real.pi/(b*(1+d)))^2 / Real.sqrt G.det) ≤
      (∑' k, Real.exp (-b*matrixForm G (point k))) ∧
    (∑' k, Real.exp (-b*matrixForm G (point k))) ≤
      Real.exp (12*b/d) * ((Real.pi/(b*(1-d)))^2 / Real.sqrt G.det) := by
  have hl := (calibration_sum hg hG hs (by positivity : 0 < b*(1+d))).mul_left
    (Real.exp (-(12*b/d)))
  have ht := (calibration_sum hg hG hs (mul_pos hb (sub_pos.mpr hu))).mul_left
    (Real.exp (12*b/d))
  have ha := cell_bounds hg hG hs hb hd hu
  have hw := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => (ha k).2)
    ht.summable
  refine ⟨hw,?_,?_⟩
  · rw [← hl.tsum_eq]
    exact hl.summable.tsum_le_tsum (fun k => (ha k).1) hw
  · rw [← ht.tsum_eq]
    exact hw.tsum_le_tsum (fun k => (ha k).2) ht.summable

end Critical.TwoLoop.Quadrature

