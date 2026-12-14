import FixedMass.PhysicalCoarseDilatedHeatBounds

/-! Integrated covariance error and amplitude majorants for the full
sum of normalized physical tensor tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem lipschitzWith_coarseTensor {I : Type*} [Fintype I]
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (F K : I → ℝ≥0)
    (hF : ∀ i, LipschitzWith (F i) (f i)) (hK : ∀ i, LipschitzWith (K i) (k i)) :
    let b := ∑ i, |a i| * ((F i : ℝ)*‖k i‖ + ‖f i‖*(K i : ℝ))
    LipschitzWith ⟨b,Finset.sum_nonneg fun i _ ↦ by positivity⟩ (physicalCoarseTensorTest a f k) := by
  intro b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(∑ i, a i*f i x.1*k i x.2) - (∑ i, a i*f i y.1*k i y.2)‖ ≤ b*dist x y
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  dsimp only [b]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h₁ := (hF i).dist_le_mul x.1 y.1
  have h₂ := (hK i).dist_le_mul x.2 y.2
  rw [dist_eq_norm] at h₁ h₂
  have hD₁ : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hD₂ : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hx : a i*f i x.1*k i x.2 - a i*f i y.1*k i y.2 =
      a i * ((f i x.1-f i y.1)*k i x.2 + f i y.1*(k i x.2-k i y.2)) := by ring
  rw [hx,norm_mul,Real.norm_eq_abs]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ‖f i x.1-f i y.1‖ * ‖k i x.2‖ + ‖f i y.1‖ * ‖k i x.2-k i y.2‖ := by
      simpa only [norm_mul] using norm_add_le ((f i x.1-f i y.1)*k i x.2) (f i y.1*(k i x.2-k i y.2))
    _ ≤ ((F i : ℝ)*dist x y)*‖k i‖ + ‖f i‖*((K i : ℝ)*dist x y) := add_le_add
      (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_left hD₁ (F i).coe_nonneg)) ((k i).norm_coe_le_norm _)
        (norm_nonneg _) (by positivity))
      (mul_le_mul ((f i).norm_coe_le_norm _) (h₂.trans (mul_le_mul_of_nonneg_left hD₂ (K i).coe_nonneg))
        (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
theorem physicalCoarseTensorTest_dilated_bounds {I : Type*} [Fintype I] {r : ℝ} (hr : 0 < r)
    (a B D M : I → ℝ) (P Q : I → ℝ≥0) (f k : I → C(UnitTorus, ℝ))
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i) (hM : ∀ i, 0 ≤ M i)
    (hLocal : ∀ i x, ‖f i x‖ ≤ B i * coarsePolynomialWeight r x)
    (hf : ∀ i, ‖f i‖ ≤ B i) (hk : ∀ i, ‖k i‖ ≤ D i)
    (hInt : ∀ i, (∫ x, ‖f i x‖) ≤ r^4 * M i)
    (hP : ∀ i, LipschitzWith ⟨(P i : ℝ)/r,div_nonneg (P i).coe_nonneg hr.le⟩ (f i))
    (hQ : ∀ i, LipschitzWith ⟨(Q i : ℝ)/r,div_nonneg (Q i).coe_nonneg hr.le⟩ (k i)) :
    let a' := fun i ↦ r⁻¹^2*a i
    let ψ := physicalCoarseTensorTest a' f k
    let A₀ := ∑ i, |a i| * B i * D i
    let A₁ := ∑ i, |a i| * M i * (Q i : ℝ)
    let A₂ := ∑ i, |a i| * M i * D i
    let A₃ := ∑ i, |a i| * ((P i : ℝ)*D i + B i*(Q i : ℝ))
    (∀ x y, ‖ψ (x,y)‖ ≤ (A₀/r^2) * coarsePolynomialWeight r x) ∧ ‖ψ‖ ≤ A₀/r^2 ∧
      (∀ z : Fin 3 → UnitTorus, (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
        ((A₀*A₁ + A₃*A₂)/r) * uvVertexDiameter (Fin.cons 0 z)) ∧
      (∀ (x : UnitTorus) (z : Fin 3 → UnitTorus), ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤
        (A₀^2/r^4) * coarsePolynomialWeight r x) := by
  intro a' ψ A₀ A₁ A₂ A₃
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun i _ ↦ by have := hB i; have := hD i; positivity
  have hAbs (i : I) : |a' i| = |a i|/r^2 := by
    dsimp only [a']
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,div_eq_mul_inv,mul_comm]
  have hPt (x y : UnitTorus) : ‖ψ (x,y)‖ ≤ (A₀/r^2)*coarsePolynomialWeight r x := by
    refine (norm_physicalCoarseTensorTest_le a' f k x y).trans ?_
    dsimp only [A₀]
    rw [Finset.sum_div,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hAbs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hLocal i x) (by positivity)) (hk i) (norm_nonneg _)
      (by have := hB i; have := coarsePolynomialWeight_nonneg (r := r) x; positivity)).trans_eq (by ring)
  have hS : ‖ψ‖ ≤ A₀/r^2 := (ContinuousMap.norm_le _ (by positivity)).2 fun p ↦
    (hPt p.1 p.2).trans (mul_le_of_le_one_right (by positivity) (coarsePolynomialWeight_le_one p.1))
  refine ⟨hPt,hS,?_,?_⟩
  · intro z
    let F (i : I) : ℝ≥0 := ⟨(P i : ℝ)/r,div_nonneg (P i).coe_nonneg hr.le⟩
    let K (i : I) : ℝ≥0 := ⟨(Q i : ℝ)/r,div_nonneg (Q i).coe_nonneg hr.le⟩
    let c := ∑ i, |a' i| * ((F i : ℝ)*‖k i‖ + ‖f i‖*(K i : ℝ))
    let c₁ := ∑ i, |a' i| * (∫ x, ‖f i x‖)*(K i : ℝ)
    let c₂ := ∑ i, |a' i| * (∫ x, ‖f i x‖)*‖k i‖
    have hc₁₀ : 0 ≤ c₁ := Finset.sum_nonneg fun i _ ↦ by
      have h : 0 ≤ (∫ x, ‖f i x‖) := integral_nonneg (fun x ↦ norm_nonneg (f i x))
      positivity
    have hc₁ : c₁ ≤ r*A₁ := by
      dsimp only [c₁,A₁,K]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hAbs]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hInt i) (by positivity)) (by positivity)).trans_eq
        (by field_simp [hr.ne'] <;> ring_nf <;> simp)
    have hc₂ : c₂ ≤ r^2*A₂ := by
      dsimp only [c₂,A₂]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hAbs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hInt i) (by positivity)) (hk i) (norm_nonneg _)
        (by have := hM i; positivity)).trans_eq (by field_simp [hr.ne']; ring)
    have hc : c ≤ A₃/r^3 := by
      dsimp only [c,A₃,F,K]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hAbs]
      exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hk i) (by positivity))
        (mul_le_mul_of_nonneg_right (hf i) (by positivity))) (by positivity)).trans_eq
        (by field_simp [hr.ne'] <;> ring_nf <;> simp)
    have hc₀ : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ by positivity
    have hLip := lipschitzWith_coarseTensor a' f k F K hP hQ
    have hOsc := integral_physicalCoarseTensorTest_diagonal_oscillation_le a' f k K hQ hLip z
    change (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
      (‖ψ‖*c₁+c*c₂)*_ at hOsc
    refine hOsc.trans (mul_le_mul_of_nonneg_right ?_ (uvVertexDiameter_nonneg _))
    have hc₂₀ : 0 ≤ c₂ := Finset.sum_nonneg fun i _ ↦ by
      have h : 0 ≤ (∫ x, ‖f i x‖) := integral_nonneg (fun x ↦ norm_nonneg (f i x))
      positivity
    exact (add_le_add (mul_le_mul hS hc₁ hc₁₀ (by positivity))
      (mul_le_mul hc hc₂ hc₂₀ (hc₀.trans hc))).trans_eq
        (by field_simp [hr.ne']; ring)
  · intro x z
    exact (mul_le_mul (hPt x (x+z 0)) (ψ.norm_coe_le_norm _) (norm_nonneg _)
      (by have := coarsePolynomialWeight_nonneg (r := r) x; positivity)).trans
      ((mul_le_mul_of_nonneg_left hS (by have := coarsePolynomialWeight_nonneg (r := r) x; positivity)).trans_eq
        (by field_simp [hr.ne']; ring))

end FixedMass
