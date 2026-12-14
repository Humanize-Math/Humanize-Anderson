import FixedMass.PhysicalCoarseCovarianceBounds

/-! Integrated diagonal oscillation and the strip majorant for the
finite sum of tensor tests in v9, §5.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {I : Type*} [Fintype I]

def physicalCoarseTensorTest (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) : C(UnitTorus × UnitTorus, ℝ) :=
  ⟨fun p ↦ ∑ i, a i * f i p.1 * k i p.2,
    continuous_finset_sum _ (fun i _ ↦
      (continuous_const.mul ((f i).continuous.comp continuous_fst)).mul ((k i).continuous.comp continuous_snd))⟩

theorem norm_physicalCoarseTensorTest_le (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (x y : UnitTorus) :
    ‖physicalCoarseTensorTest a f k (x,y)‖ ≤ ∑ i, |a i| * ‖f i x‖ * ‖k i‖ := by
  change ‖∑ i, a i * f i x * k i y‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul,norm_mul,Real.norm_eq_abs (a i)]
  exact mul_le_mul_of_nonneg_left ((k i).norm_coe_le_norm y) (by positivity)

theorem physicalCoarseTensorTest_strip_majorant (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) :
    let ψ := physicalCoarseTensorTest a f k
    let w (x : UnitTorus) := ‖ψ‖ * ∑ i, |a i| * ‖f i x‖ * ‖k i‖
    Integrable w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ (x : UnitTorus) (z : Fin 3 → UnitTorus), ‖ψ (x,x+z 0)‖ * ‖ψ (x+z 1,x+z 2)‖ ≤ w x := by
  intro ψ w
  have hW : Continuous w := continuous_const.mul (continuous_finset_sum _ fun i _ ↦
    (continuous_const.mul (f i).continuous.norm).mul continuous_const)
  refine ⟨hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),fun x ↦ ?_,fun x z ↦ ?_⟩
  · dsimp only [w]
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ by positivity)
  · exact (mul_le_mul (norm_physicalCoarseTensorTest_le a f k x (x+z 0))
      (ψ.norm_coe_le_norm _) (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ by positivity)).trans_eq (mul_comm _ _)

private theorem coarseDist_to_anchor_le {r : Fin 3 → UnitTorus} (i : Fin 3) :
    dist (r i) 0 ≤ uvVertexDiameter (Fin.cons 0 r) := by
  let w : Fin 4 → UnitTorus := Fin.cons 0 r
  change dist (w i.succ) (w 0) ≤ uvVertexDiameter w
  exact Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ dist (w p.1) (w p.2)) (Finset.mem_univ (i.succ,0))

set_option maxHeartbeats 850000 in
theorem integral_physicalCoarseTensorTest_diagonal_oscillation_le
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (K : I → ℝ≥0)
    (hK : ∀ i, LipschitzWith (K i) (k i)) {K₀ : ℝ≥0} (hK₀ : LipschitzWith K₀ (physicalCoarseTensorTest a f k))
    (z : Fin 3 → UnitTorus) :
    let ψ := physicalCoarseTensorTest a f k
    let A₁ := ∑ i, |a i| * (∫ x, ‖f i x‖) * (K i : ℝ)
    let A₂ := ∑ i, |a i| * (∫ x, ‖f i x‖) * ‖k i‖
    (∫ x : UnitTorus, |anchoredCoarseCovarianceTest ψ univ x z - ψ (x,x)^2|) ≤
      (‖ψ‖*A₁ + (K₀ : ℝ)*A₂) * uvVertexDiameter (Fin.cons 0 z) := by
  intro ψ A₁ A₂
  let d := uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 z)
  have hd : 0 ≤ d := uvVertexDiameter_nonneg _
  let w (h : I → ℝ) (x : UnitTorus) := ∑ i, |a i| * ‖f i x‖ * h i
  have hW (h : I → ℝ) : Continuous (w h) := continuous_finset_sum _ fun i _ ↦
    (continuous_const.mul (f i).continuous.norm).mul continuous_const
  have hIntW (h : I → ℝ) : (∫ x, w h x) = ∑ i, |a i| * (∫ x, ‖f i x‖) * h i := by
    dsimp only [w]
    rw [integral_finset_sum _ (fun i _ ↦
      ((f i).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _ |>.mul_const _)]
    simp only [integral_mul_const,integral_const_mul]
  have hFirst (x : UnitTorus) : ‖ψ (x,x+z 0)-ψ (x,x)‖ ≤ w (fun i ↦ K i) x * d := by
    change ‖(∑ i, a i * f i x * k i (x+z 0)) - ∑ i, a i * f i x * k i x‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [w]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul,norm_mul,Real.norm_eq_abs (a i),mul_assoc (|a i| * ‖f i x‖)]
    have hDist : dist (x+z 0) x ≤ d := by
      rw [show dist (x+z 0) x = dist (z 0) 0 by simpa only [add_zero] using dist_add_left x (z 0) 0]
      exact coarseDist_to_anchor_le 0
    exact mul_le_mul_of_nonneg_left ((hK i).dist_le_mul (x+z 0) x |>.trans
      (mul_le_mul_of_nonneg_left hDist (K i).coe_nonneg)) (by positivity)
  have hSecond (x : UnitTorus) : ‖ψ (x+z 1,x+z 2)-ψ (x,x)‖ ≤ (K₀ : ℝ)*d := by
    refine (hK₀.dist_le_mul (x+z 1,x+z 2) (x,x)).trans (mul_le_mul_of_nonneg_left ?_ K₀.coe_nonneg)
    rw [Prod.dist_eq, show dist (x+z 1) x = dist (z 1) 0 by simpa only [add_zero] using dist_add_left x (z 1) 0,
      show dist (x+z 2) x = dist (z 2) 0 by simpa only [add_zero] using dist_add_left x (z 2) 0]
    exact max_le (coarseDist_to_anchor_le 1) (coarseDist_to_anchor_le 2)
  let G (x : UnitTorus) := ‖ψ‖ * (w (fun i ↦ K i) x) * d + w (fun i ↦ ‖k i‖) x * (K₀ : ℝ) * d
  have hGC : Continuous G := ((continuous_const.mul (hW _)).mul continuous_const).add
    (((hW _).mul continuous_const).mul continuous_const)
  have hG (x : UnitTorus) : |ψ (x,x+z 0)*ψ (x+z 1,x+z 2) - ψ (x,x)^2| ≤ G x := by
    have hEq : ψ (x,x+z 0)*ψ (x+z 1,x+z 2) - ψ (x,x)^2 =
        (ψ (x,x+z 0)-ψ (x,x))*ψ (x+z 1,x+z 2) + ψ (x,x)*(ψ (x+z 1,x+z 2)-ψ (x,x)) := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,← Real.norm_eq_abs]
    have hW₀ : 0 ≤ w (fun i ↦ K i) x := Finset.sum_nonneg fun i _ ↦ by positivity
    refine (add_le_add (mul_le_mul (hFirst x) (ψ.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg hW₀ hd))
      (mul_le_mul (norm_physicalCoarseTensorTest_le a f k x x) (hSecond x) (norm_nonneg _) ?_)).trans_eq ?_
    · exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · dsimp only [G]
      ring
  simp only [anchoredCoarseCovarianceTest,mem_univ,and_self,if_true]
  have hAC : Continuous (fun x ↦ |ψ (x,x+z 0)*ψ (x+z 1,x+z 2) - ψ (x,x)^2|) :=
    (((ψ.continuous.comp (continuous_id.prodMk (continuous_id.add continuous_const))).mul
      (ψ.continuous.comp ((continuous_id.add continuous_const).prodMk (continuous_id.add continuous_const)))).sub
        ((ψ.continuous.comp (continuous_id.prodMk continuous_id)).pow 2)).abs
  refine (integral_mono (hAC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hGC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hG).trans_eq ?_
  have hWI (h : I → ℝ) : Integrable (w h) := (hW h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only [G]
  rw [integral_add (((hWI _).const_mul _).mul_const _) (((hWI _).mul_const _).mul_const _)]
  simp only [integral_mul_const,integral_const_mul,hIntW,A₁,A₂,d]
  ring

end FixedMass
