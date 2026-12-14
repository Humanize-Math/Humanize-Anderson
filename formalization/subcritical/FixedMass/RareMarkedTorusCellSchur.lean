import FixedMass.RareMarkedBlockSchur
import FixedMass.ScreeningWeightedSchur
import FixedMass.ScreeningGridComponents

/-! The cell commutator bound on the actual unit-torus Hilbert space. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rareTorusCellIndicator_norm_le (E : Set UnitTorus) (z : UnitTorus) :
    ‖E.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz,norm_one]
  · rw [indicator_of_not_mem hz,norm_zero]
    exact zero_le_one

def rareTorusCellProjection (E : Set UnitTorus) (hE : MeasurableSet E) : UnitTorusOperator :=
  boundedTorusMultiplication (a := E.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hE).aestronglyMeasurable
    (.of_forall (rareTorusCellIndicator_norm_le E))

theorem rareTorusCellProjection_coe (E : Set UnitTorus) (hE : MeasurableSet E) (f : UnitTorusL2) :
    ⇑(rareTorusCellProjection E hE f) =ᵐ[(volume : Measure UnitTorus)] E.indicator f := by
  have h := boundedTorusMultiplication_coe
    (a := E.indicator (fun _ => (1 : ℂ))) (measurable_const.indicator hE).aestronglyMeasurable
    (M := 1) (.of_forall (rareTorusCellIndicator_norm_le E)) f
  refine h.mono fun z hz => ?_
  change rareTorusCellProjection E hE f z = _ at hz
  rw [hz]
  by_cases hzE : z ∈ E
  · simp only [indicator_of_mem hzE,one_mul]
  · simp only [indicator_of_not_mem hzE,zero_mul]

theorem rareTorusCellProjection_eq_restrict (E : Set UnitTorus) (hE : MeasurableSet E) (f : UnitTorusL2) :
    rareTorusCellProjection E hE f = restrictedTorusL2 E hE f :=
  Lp.ext ((rareTorusCellProjection_coe E hE f).trans (MemLp.coeFn_toLp _).symm)

theorem rareTorusCellProjection_idempotent (E : Set UnitTorus) (hE : MeasurableSet E) :
    rareTorusCellProjection E hE*rareTorusCellProjection E hE = rareTorusCellProjection E hE := by
  ext f : 1
  let P := rareTorusCellProjection E hE
  change P (P f) = P f
  apply Lp.ext
  filter_upwards [rareTorusCellProjection_coe E hE (P f),rareTorusCellProjection_coe E hE f] with x h₁ h₂
  change P (P f) x = P f x
  rw [h₁]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
  · rw [indicator_of_not_mem hx,h₂,indicator_of_not_mem hx]

theorem rareTorusCellProjection_commute_mul (E : Set UnitTorus) (hE : MeasurableSet E)
    (χ : C(UnitTorus, ℂ)) :
    rareTorusCellProjection E hE*torusMultiplication χ =
      torusMultiplication χ*rareTorusCellProjection E hE := by
  ext f : 1
  let P := rareTorusCellProjection E hE
  let M := torusMultiplication χ
  change P (M f) = M (P f)
  apply Lp.ext
  filter_upwards [rareTorusCellProjection_coe E hE (M f),rareTorusCellProjection_coe E hE f,
    torusMultiplication_coe χ f,torusMultiplication_coe χ (P f)] with x h₁ h₂ h₃ h₄
  change P (M f) x = M (P f) x
  rw [h₁,h₄,h₂]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx,indicator_of_mem hx,h₃]
  · rw [indicator_of_not_mem hx,indicator_of_not_mem hx,mul_zero]

theorem rareTorusCellProjection_norm_mul_sub_le (E : Set UnitTorus) (hE : MeasurableSet E)
    (χ : C(UnitTorus, ℂ)) (c : ℂ) {A : ℝ} (hA : 0 ≤ A) (hχ : ∀ x ∈ E, ‖χ x-c‖ ≤ A) :
    ‖(torusMultiplication χ-c • 1)*rareTorusCellProjection E hE‖ ≤ A := by
  refine ContinuousLinearMap.opNorm_le_bound _ hA fun f => ?_
  let P := rareTorusCellProjection E hE
  let M := torusMultiplication χ
  change ‖M (P f)-c • P f‖ ≤ A*‖f‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rareTorusCellProjection_coe E hE f,torusMultiplication_coe χ (P f),
    Lp.coeFn_sub (M (P f)) (c • P f),Lp.coeFn_smul c (P f)] with x hP hM h₁ h₂
  change ‖(M (P f)-c • P f) x‖ ≤ A*‖f x‖
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,hM,hP,smul_eq_mul,← sub_mul,norm_mul]
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hχ x hx) (norm_nonneg _)
  · rw [indicator_of_not_mem hx,norm_zero,mul_zero]
    positivity

theorem rareTorusCellProjection_sum_sq {I : Type*} [Fintype I] (E : I → Set UnitTorus)
    (hE : ∀ i, MeasurableSet (E i)) (hCover : ⋃ i,E i = univ)
    (hDisj : Pairwise fun i j => Disjoint (E i) (E j)) (f : UnitTorusL2) :
    (∑ i,rareTorusCellProjection (E i) (hE i) f) = f ∧
      (∑ i,‖rareTorusCellProjection (E i) (hE i) f‖ ^ (2 : ℕ)) = ‖f‖ ^ (2 : ℕ) := by
  classical
  let p (i : I) := rareTorusCellProjection (E i) (hE i) f
  have hPoint (x : UnitTorus) : ∃ i, x ∈ E i ∧ ∀ j, j ≠ i → x ∉ E j := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i,E i from hCover ▸ mem_univ x)
    exact ⟨i,hi,fun j hji hj => (disjoint_left.mp (hDisj hji)) hj hi⟩
  have hPE : ∀ᵐ x ∂(volume : Measure UnitTorus), ∀ i, p i x = (E i).indicator f x :=
    eventually_all.2 (fun i => rareTorusCellProjection_coe (E i) (hE i) f)
  refine ⟨?_,?_⟩
  · simp_rw [rareTorusCellProjection_eq_restrict]
    exact sum_restrictedTorusL2_of_disjoint_cover E hE (fun x => (hPoint x).imp (fun _ hi => hi.1)) hDisj f
  · simp_rw [← complexL2_integral_norm_sq]
    rw [← integral_finset_sum _ (fun i _ =>
      (Lp.memLp (p i)).integrable_norm_pow (p := 2) (by decide))]
    apply integral_congr_ae
    filter_upwards [hPE] with x hx
    obtain ⟨i,hi,hi'⟩ := hPoint x
    change (∑ j,‖p j x‖^(2 : ℕ)) = ‖f x‖^(2 : ℕ)
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [hx,indicator_of_not_mem (hi' j hj),norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)])
      (fun hi₀ => (hi₀ (Finset.mem_univ i)).elim),hx,indicator_of_mem hi]

theorem rareTorus_commutator_le_of_cells {I : Type*} [Fintype I]
    (E : I → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i)) (hCover : ⋃ i,E i = univ)
    (hDisj : Pairwise fun i j => Disjoint (E i) (E j)) (z : I → UnitTorus)
    {r : ℝ} (hr : 0 < r) (hCell : ∀ i, E i ⊆ Metric.closedBall (z i) r)
    (χ : C(UnitTorus, ℂ)) (K : ℝ≥0) (hχ : LipschitzWith K χ)
    (W : UnitTorusOperator) (q : I → I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hBlock : ∀ i j, ‖rareTorusCellProjection (E i) (hE i)*W*rareTorusCellProjection (E j) (hE j)‖ ≤ q i j)
    (hRow : ∀ i, (∑ j,(2+dist (z i) (z j)/r)*q i j) ≤ C)
    (hCol : ∀ j, (∑ i,(2+dist (z i) (z j)/r)*q i j) ≤ C) :
    ‖torusMultiplication χ*W-W*torusMultiplication χ‖ ≤ (K : ℝ)*r*C := by
  let P (i : I) := rareTorusCellProjection (E i) (hE i)
  let M := torusMultiplication χ
  let A := M*W-W*M
  let Q (i j : I) := ((K : ℝ)*r)*((2+dist (z i) (z j)/r)*q i j)
  have hR : 0 ≤ (K : ℝ)*r := mul_nonneg K.coe_nonneg hr.le
  have hId (i : I) := rareTorusCellProjection_idempotent (E i) (hE i)
  have hComm (i : I) := rareTorusCellProjection_commute_mul (E i) (hE i) χ
  have hSum (x : UnitTorusL2) := rareTorusCellProjection_sum_sq E hE hCover hDisj x
  have hLoc (i : I) : ‖(M-χ (z i) • 1)*P i‖ ≤ (K : ℝ)*r := by
    refine rareTorusCellProjection_norm_mul_sub_le (E i) (hE i) χ (χ (z i)) hR fun x hx => ?_
    exact ((by
      rw [← dist_eq_norm]
      exact hχ.dist_le_mul x (z i) : ‖χ x-χ (z i)‖ ≤ K*dist x (z i))).trans
      (mul_le_mul_of_nonneg_left (hCell i hx) K.coe_nonneg)
  refine norm_le_of_blockSchur P hId (fun x => (hSum x).1) (fun x => (hSum x).2)
    A Q (mul_nonneg hR hC) ?_ ?_ ?_
  · intro i j
    have h := norm_block_commutator_le P hId M W hComm (fun i => χ (z i))
      (fun _ => (K : ℝ)*r) hLoc i j
    have hD : ‖χ (z i)-χ (z j)‖ ≤ K*dist (z i) (z j) := by
      rw [← dist_eq_norm]
      exact hχ.dist_le_mul _ _
    have hQ : 0 ≤ q i j := (norm_nonneg _).trans (hBlock i j)
    refine h.trans ((mul_le_mul (add_le_add_left hD _) (hBlock i j) (norm_nonneg _)
      (by positivity)).trans_eq ?_)
    dsimp [Q]
    field_simp [hr.ne']
    ring
  · intro i
    dsimp [Q]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hRow i) hR
  · intro j
    dsimp [Q]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCol j) hR

end FixedMass
