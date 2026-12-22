import PaperAlignment.ShapeBubbleSlope

/-! Seven fixed shapes recover the degree-six square of the cubic field. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

def weight (t : ℝ) : Fin 7 → ℝ :=
  ![(6*t-1)*(6*t-2)*(6*t-3)*(6*t-4)*(6*t-5)*(6*t-6)/720,
    (6*t-0)*(6*t-2)*(6*t-3)*(6*t-4)*(6*t-5)*(6*t-6)/(-120),
    (6*t-0)*(6*t-1)*(6*t-3)*(6*t-4)*(6*t-5)*(6*t-6)/48,
    (6*t-0)*(6*t-1)*(6*t-2)*(6*t-4)*(6*t-5)*(6*t-6)/(-36),
    (6*t-0)*(6*t-1)*(6*t-2)*(6*t-3)*(6*t-5)*(6*t-6)/48,
    (6*t-0)*(6*t-1)*(6*t-2)*(6*t-3)*(6*t-4)*(6*t-6)/(-120),
    (6*t-0)*(6*t-1)*(6*t-2)*(6*t-3)*(6*t-4)*(6*t-5)/720]

def point (i : Fin 7) : ℝ := (i.val:ℝ)/6

theorem point_range (i : Fin 7) : point i ∈ Icc (0:ℝ) 1 := by
  have h : (i.val:ℝ) ≤ 6 := by exact_mod_cast (show i.val ≤ 6 by omega)
  exact ⟨by unfold point; positivity, (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
    (by simpa using h)⟩

theorem smooth (i : Fin 7) : ContDiff ℝ ∞ (fun t => weight t i) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => 6*t) := contDiff_const.mul contDiff_id
  have he (n : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => 6*t-n) := h.sub contDiff_const
  fin_cases i <;> simp [weight]
  · exact (((((((he 1).mul (he 2)).mul (he 3)).mul (he 4)).mul (he 5)).mul (he 6))).div_const 720
  · exact ((((((h.mul (he 2)).mul (he 3)).mul (he 4)).mul (he 5)).mul (he 6))).div_const (-120)
  · exact ((((((h.mul (he 1)).mul (he 3)).mul (he 4)).mul (he 5)).mul (he 6))).div_const 48
  · exact ((((((h.mul (he 1)).mul (he 2)).mul (he 4)).mul (he 5)).mul (he 6))).div_const (-36)
  · exact ((((((h.mul (he 1)).mul (he 2)).mul (he 3)).mul (he 5)).mul (he 6))).div_const 48
  · exact ((((((h.mul (he 1)).mul (he 2)).mul (he 3)).mul (he 4)).mul (he 6))).div_const (-120)
  · exact ((((((h.mul (he 1)).mul (he 2)).mul (he 3)).mul (he 4)).mul (he 5))).div_const 720

def slope (i : Fin 7) (t : ℝ) := deriv (fun s => weight s i) t

theorem bounded :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0:ℝ) 1, ∑ i, |slope i t| ≤ K := by
  let f (t : ℝ) := ∑ i, |slope i t|
  have h : Continuous f := continuous_finset_sum _ (fun i _ =>
    ((smooth i).continuous_deriv (by simp)).abs)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h.continuousOn
  exact ⟨max 1 (f x), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun _ ht => (hx ht).trans (le_max_right _ _)⟩

set_option maxHeartbeats 5400000 in
theorem monomial (t : ℝ) (i : Fin 7) :
    ∑ j, weight t j * (point j)^i.val = t^i.val := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,weight,point] <;> ring

end Critical.Shield.Method.Vary.ShapeGauges.Six
end