import FixedMass.PhysicalCoarsePolynomialWeight

/-! Polynomial convolution of the inner nonlinear kernel factors in
v9, §5.2, on the actual unit torus and in the current physical radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNonlinearWeight (r d : ℝ) : ℝ := ((1+d/r)^16)⁻¹

theorem physicalNonlinearWeight_nonneg (r d : ℝ) : 0 ≤ physicalNonlinearWeight r d := by
  unfold physicalNonlinearWeight
  positivity

theorem continuous_physicalNonlinearWeight_dist {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : UnitTorus × UnitTorus ↦ physicalNonlinearWeight r (dist p.1 p.2)) := by
  unfold physicalNonlinearWeight
  have hD := continuous_fst.dist (continuous_snd : Continuous (Prod.snd : UnitTorus × UnitTorus → UnitTorus))
  exact ((continuous_const.add (hD.div_const r)).pow 16).inv₀ (fun p ↦ by
    have h := dist_nonneg (x := p.1) (y := p.2)
    positivity)

theorem physicalNonlinearWeight_le_coarsePolynomialWeight {r : ℝ} (hr : 0 < r) (x : UnitTorus) :
    physicalNonlinearWeight r ‖x‖ ≤ coarsePolynomialWeight r x := by
  unfold physicalNonlinearWeight coarsePolynomialWeight
  have h₀ : 0 ≤ ‖x‖/r := div_nonneg (norm_nonneg _) hr.le
  have h₁ : 1 ≤ 1+‖x‖/r := le_add_of_nonneg_right h₀
  have h₂ : 1+(‖x‖/r)^2 ≤ (1+‖x‖/r)^2 := by nlinarith only [h₀]
  apply inv_anti₀ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) h₂ 6).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ h₁ (by decide)

private theorem physicalNonlinearWeight_le_of_two_mul {r a b : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 2*b) :
    physicalNonlinearWeight r b ≤ (2:ℝ)^16*physicalNonlinearWeight r a := by
  have hD : 1+a/r ≤ 2*(1+b/r) := by
    have hh := div_le_div_of_nonneg_right h hr.le
    rw [mul_div_assoc] at hh
    linarith only [hh]
  have hPow := pow_le_pow_left₀ (show 0 ≤ 1+a/r by positivity) hD 16
  unfold physicalNonlinearWeight
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_pow] using hPow)

theorem physicalNonlinearWeight_mul_le {r : ℝ} (hr : 0 < r) (x y z : UnitTorus) :
    physicalNonlinearWeight r (dist x z)*physicalNonlinearWeight r (dist z y) ≤
      (2:ℝ)^16*physicalNonlinearWeight r (dist x y) *
        (physicalNonlinearWeight r (dist x z)+physicalNonlinearWeight r (dist z y)) := by
  rcases le_total (dist x z) (dist z y) with h | h
  · have hD : dist x y ≤ 2*dist z y := by linarith only [dist_triangle x z y,h]
    have hW := physicalNonlinearWeight_le_of_two_mul hr dist_nonneg dist_nonneg hD
    exact (mul_le_mul_of_nonneg_left hW (physicalNonlinearWeight_nonneg _ _)).trans
      ((show _ = (2:ℝ)^16*physicalNonlinearWeight r (dist x y)*physicalNonlinearWeight r (dist x z) by ring).trans_le
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (physicalNonlinearWeight_nonneg _ _))
          (mul_nonneg (by positivity) (physicalNonlinearWeight_nonneg _ _))))
  · have hD : dist x y ≤ 2*dist x z := by linarith only [dist_triangle x z y,h]
    have hW := physicalNonlinearWeight_le_of_two_mul hr dist_nonneg dist_nonneg hD
    exact (mul_le_mul_of_nonneg_right hW (physicalNonlinearWeight_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (physicalNonlinearWeight_nonneg _ _))
        (mul_nonneg (by positivity) (physicalNonlinearWeight_nonneg _ _)))

set_option maxHeartbeats 850000 in
theorem exists_integral_physicalNonlinearWeight_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → ∀ x : UnitTorus,
      (∫ y, physicalNonlinearWeight r (dist x y)) ≤ B*r^4 := by
  obtain ⟨B,hB,hI⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨B,hB,?_⟩
  intro r _ hr x
  let W (y : UnitTorus) := physicalNonlinearWeight r ‖y‖
  have hWC : Continuous W := by
    have h := (continuous_physicalNonlinearWeight_dist hr).comp
      (continuous_id.prodMk (continuous_const (y := (0:UnitTorus))))
    simpa only [Function.comp_def,dist_zero_right,W,id_eq] using h
  have hWI : Integrable W := hWC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hShift := MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight (-x))
    (measurePreserving_add_right (volume : Measure UnitTorus) (-x)) W
  have hEq : (fun y ↦ physicalNonlinearWeight r (dist x y)) = fun y ↦ W ((MeasurableEquiv.addRight (-x)) y) := by
    funext y
    rw [dist_comm,dist_eq_norm]
    exact congrArg (physicalNonlinearWeight r) (congrArg norm (sub_eq_add_neg y x))
  rw [hEq,hShift]
  exact (integral_mono hWI ((continuous_coarsePolynomialWeight (L := 1) r).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (physicalNonlinearWeight_le_coarsePolynomialWeight hr)).trans (hI hr)

set_option maxHeartbeats 850000 in
theorem exists_integral_physicalNonlinearWeight_convolution_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → ∀ x y : UnitTorus,
      (∫ z, physicalNonlinearWeight r (dist x z)*physicalNonlinearWeight r (dist z y)) ≤
        B*r^4*physicalNonlinearWeight r (dist x y) := by
  obtain ⟨B,hB,hI⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨(2:ℝ)^17*B,by positivity,?_⟩
  intro r _ hr x y
  let W := physicalNonlinearWeight r
  let A (z : UnitTorus) := W (dist x z)
  let C (z : UnitTorus) := W (dist z y)
  let F (z : UnitTorus) := A z*C z
  let ν : Measure UnitTorus := volume
  let K := (2:ℝ)^16*W (dist x y)
  have hXA : Continuous (fun z : UnitTorus ↦ (x,z)) := (continuous_const (y := x)).prodMk continuous_id
  have hYC : Continuous (fun z : UnitTorus ↦ (z,y)) := continuous_id.prodMk (continuous_const (y := y))
  let g (p : UnitTorus × UnitTorus) := W (dist p.1 p.2)
  have hg : Continuous g := continuous_physicalNonlinearWeight_dist (r := r) hr
  have hAC : Continuous A := show Continuous (g ∘ fun z : UnitTorus ↦ (x,z)) from hg.comp hXA
  have hCC : Continuous C := show Continuous (g ∘ fun z : UnitTorus ↦ (z,y)) from hg.comp hYC
  have hAI : Integrable A ν := hAC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCI : Integrable C ν := hCC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFI : Integrable F ν := (hAC.mul hCC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKI : Integrable (fun z ↦ K*(A z+C z)) ν := (hAI.add hCI).const_mul K
  have hK : 0 ≤ K := mul_nonneg (by positivity) (physicalNonlinearWeight_nonneg _ _)
  have hA : (∫ z, A z ∂ν) ≤ B*r^4 := hI hr x
  have hIntC : (∫ z, C z ∂ν) ≤ B*r^4 := by
    change (∫ z, W (dist z y) ∂ν) ≤ _
    rw [show (fun z : UnitTorus ↦ W (dist z y)) = fun z ↦ W (dist y z) from
      funext (fun z ↦ congrArg W (dist_comm z y))]
    exact hI hr y
  have hPoint (z : UnitTorus) : F z ≤ K*(A z+C z) := physicalNonlinearWeight_mul_le hr x y z
  change (∫ z, F z ∂ν) ≤ _
  calc
    _ ≤ ∫ z, K*(A z+C z) ∂ν := integral_mono hFI hKI hPoint
    _ = K*((∫ z, A z ∂ν)+(∫ z, C z ∂ν)) := by rw [integral_const_mul,integral_add hAI hCI]
    _ ≤ K*(B*r^4+B*r^4) := mul_le_mul_of_nonneg_left (add_le_add hA hIntC) hK
    _ = _ := by dsimp only [K,W]; ring

end FixedMass
