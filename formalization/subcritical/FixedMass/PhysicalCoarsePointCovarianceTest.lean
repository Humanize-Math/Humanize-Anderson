import FixedMass.PhysicalCoarsePointTensorUnit
import FixedMass.PhysicalCoarseCovarianceBounds

/-! The diagonal-restricted point heat tests satisfy the actual anchored
covariance approximation uniformly in the point separation. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem abs_anchoredCoarseCovarianceTest_sub_diagonal_le_of_weighted_shift
    {r B C : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ψ : C(UnitTorus × UnitTorus, ℝ))
    (hBound : ∀ a b, ‖ψ (a,b)‖ ≤ (B/r^2)*coarsePolynomialWeight r a)
    (hShift : ∀ a b a' b', dist a a' ≤ r → dist b b' ≤ r →
      |ψ (a',b')-ψ (a,b)| ≤ (C/r^2)*coarsePolynomialWeight r a*(dist a a'/r+dist b b'/r))
    (x : UnitTorus) (z : Fin 3 → UnitTorus) :
    |anchoredCoarseCovarianceTest ψ univ x z-ψ (x,x)^2| ≤
      ((2*B^2+3*B*C)/r^4)*coarsePolynomialWeight r x*(uvVertexDiameter (Fin.cons 0 z)/r) := by
  let d := uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z)
  let w := coarsePolynomialWeight r x
  let a := ψ (x,x+z 0)
  let b := ψ (x+z 1,x+z 2)
  let c := ψ (x,x)
  let F := B/r^2
  let G := C/r^2
  have hF : 0 ≤ F := div_nonneg hB (sq_nonneg _)
  have hG : 0 ≤ G := div_nonneg hC (sq_nonneg _)
  have hd : 0 ≤ d := uvVertexDiameter_nonneg _
  have hw : 0 ≤ w := coarsePolynomialWeight_nonneg _
  have hA : |a| ≤ F*w := by simpa only [Real.norm_eq_abs] using hBound x (x+z 0)
  have hB' : |b| ≤ F :=
    ((by simpa only [Real.norm_eq_abs] using hBound (x+z 1) (x+z 2) :
      |b| ≤ F*coarsePolynomialWeight r (x+z 1))).trans
      (mul_le_of_le_one_right hF (coarsePolynomialWeight_le_one _))
  have hC' : |c| ≤ F*w := by simpa only [Real.norm_eq_abs] using hBound x x
  have hC₀ : |c| ≤ F := hC'.trans (mul_le_of_le_one_right hF (coarsePolynomialWeight_le_one _))
  have hD (j : Fin 3) : dist x (x+z j) ≤ d := by
    rw [dist_comm,show dist (x+z j) x = dist (z j) 0 by simpa only [add_zero] using dist_add_left x (z j) 0]
    let v : Fin 4 → UnitTorus := Fin.cons 0 z
    change dist (v j.succ) (v 0) ≤ uvVertexDiameter v
    unfold uvVertexDiameter
    exact Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ dist (v p.1) (v p.2)) (Finset.mem_univ (j.succ,0))
  have hUpper : |a*b-c^2| ≤ (2*F^2+3*F*G)*w*(d/r) := by
    by_cases h : d ≤ r
    · have hAC : |a-c| ≤ G*w*(d/r) := by
        have h₀ := hShift x x x (x+z 0) (by simp [hr.le]) ((hD 0).trans h)
        rw [dist_self,zero_div,zero_add] at h₀
        exact h₀.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hD 0) hr.le) (by positivity))
      have hBC : |b-c| ≤ G*w*(2*(d/r)) := by
        have h₀ := hShift x x (x+z 1) (x+z 2) ((hD 1).trans h) ((hD 2).trans h)
        have h₁ := add_le_add (div_le_div_of_nonneg_right (hD 1) hr.le) (div_le_div_of_nonneg_right (hD 2) hr.le)
        exact h₀.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))
      rw [show a*b-c^2 = (a-c)*b+c*(b-c) by ring]
      have h₀ := abs_add ((a-c)*b) (c*(b-c))
      rw [abs_mul,abs_mul] at h₀
      refine h₀.trans ((add_le_add (mul_le_mul hAC hB' (abs_nonneg _) (by positivity))
        (mul_le_mul hC₀ hBC (abs_nonneg _) hF)).trans ?_)
      have hd' : 0 ≤ d/r := div_nonneg hd hr.le
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg F) hw) hd']
    · have h₁ : 1 ≤ d/r := (one_le_div hr).2 (le_of_not_ge h)
      have hCrude : |a*b-c^2| ≤ 2*F^2*w := by
        have h₀ := abs_sub (a*b) (c^2)
        rw [abs_mul,pow_two,abs_mul] at h₀
        rw [pow_two c]
        exact h₀.trans ((add_le_add (mul_le_mul hA hB' (abs_nonneg _) (by positivity))
          (mul_le_mul hC' hC₀ (abs_nonneg _) (by positivity))).trans_eq
            (show F*w*F+F*w*F = 2*F^2*w by ring))
      refine hCrude.trans ((le_mul_of_one_le_right (by positivity) h₁).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 3*F*G)) hw)
        (div_nonneg hd hr.le)
  simp only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true]
  refine hUpper.trans_eq ?_
  dsimp only [F,G]
  field_simp [hr.ne'] <;> ring

set_option maxHeartbeats 1300000 in
theorem exists_physicalClippedPointHeatTensor_covariance_test {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
      ∀ {r s t : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r), 2*Real.sqrt (4*T) ≤ 1/r →
      ∀ (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T) (y : UnitTorus),
      let ψ := physicalClippedPointHeatTensor hr (hτ.trans_le hs.1) (hτ.trans_le ht.1) y
      (∀ a b, ‖ψ (a,b)‖ ≤ (B/r^2)*coarsePolynomialWeight r a) ∧ ‖ψ‖ ≤ B/r^2 ∧
      (∀ z : Fin 3 → UnitTorus,
        (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z-ψ (x,x)^2|) ≤
          (B/r)*uvVertexDiameter (Fin.cons 0 z)) ∧
      (∫ a : UnitTorus, ψ (a,a)^2) ≤ D := by
  obtain ⟨B,C,D,hB,hC,hD,hψ⟩ := exists_physicalClippedPointHeatTensor_bounds hτ hT
  obtain ⟨E,hE,hIntegrate⟩ := exists_integral_coarsePolynomialWeight_unit_le
  let G := max B ((2*B^2+3*B*C)*E)
  have hG : 0 ≤ G := hB.trans (le_max_left _ _)
  refine ⟨G,D,hG,hD,?_⟩
  intro r s t _ hr hL hs ht y ψ
  obtain ⟨hBounds,hShift,hDiag⟩ := hψ hr hL hs ht y
  have hQ (a b : UnitTorus) : ‖ψ (a,b)‖ ≤ (G/r^2)*coarsePolynomialWeight r a :=
    (hBounds a b).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (coarsePolynomialWeight_nonneg _))
  have hNorm : ‖ψ‖ ≤ G/r^2 := (ContinuousMap.norm_le ψ (show 0 ≤ G/r^2 by positivity)).2
    (fun z ↦ (hQ z.1 z.2).trans (mul_le_of_le_one_right (by positivity) (coarsePolynomialWeight_le_one _)))
  refine ⟨hQ,hNorm,?_,hDiag⟩
  intro z
  let d := uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z)
  let K := ((2*B^2+3*B*C)/r^4)*(d/r)
  have hK : 0 ≤ K := by dsimp only [K]; have := uvVertexDiameter_nonneg (Fin.cons 0 z); positivity
  have hA : Integrable (fun x : UnitTorus ↦ |anchoredCoarseCovarianceTest ψ univ x z-ψ (x,x)^2|) := by
    have h₀ : Continuous (fun x : UnitTorus ↦ ψ (x,x+z 0)) := ψ.continuous.comp
      (continuous_id.prodMk (continuous_id.add continuous_const))
    have h₁ : Continuous (fun x : UnitTorus ↦ ψ (x+z 1,x+z 2)) := ψ.continuous.comp
      ((continuous_id.add continuous_const).prodMk (continuous_id.add continuous_const))
    have h₂ : Continuous (fun x : UnitTorus ↦ ψ (x,x)) := ψ.continuous.comp (continuous_id.prodMk continuous_id)
    have h : Integrable (fun x : UnitTorus ↦ |ψ (x,x+z 0)*ψ (x+z 1,x+z 2)-ψ (x,x)^2|)
        (volume : Measure UnitTorus) :=
      ((h₀.mul h₁).sub (h₂.pow 2)).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true] using h
  have hW : Integrable (fun a : UnitTorus ↦ K*coarsePolynomialWeight r a) :=
    (continuous_const.mul (continuous_coarsePolynomialWeight r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ a : UnitTorus, K*coarsePolynomialWeight r a := by
      refine integral_mono hA hW ?_
      intro a
      exact (abs_anchoredCoarseCovarianceTest_sub_diagonal_le_of_weighted_shift hr hB hC ψ hBounds hShift a z).trans_eq (by
        dsimp only [K,d]; ring)
    _ ≤ K*(E*r^4) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hIntegrate hr) hK
    _ = ((2*B^2+3*B*C)*E)/r*d := by dsimp only [K]; field_simp [hr.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hr.le)
      (uvVertexDiameter_nonneg _)

end FixedMass
