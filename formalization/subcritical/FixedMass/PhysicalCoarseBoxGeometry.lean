import FixedMass.PhysicalCoarseMesh
import FixedMass.ScreeningBoxStripCount
import FixedMass.ScreeningCellColouring

/-! Periodic core boxes and a fixed strip colouring at the mesh used
in v9, §5.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitCoarseBoxCellEquiv (n m : ℕ) :
    ((Fin 4 → Fin n) × (Fin 4 → Fin m)) ≃ (Fin 4 → Fin (n*m)) where
  toFun p j := finProdFinEquiv (p.1 j,p.2 j)
  invFun u := (fun j ↦ (finProdFinEquiv.symm (u j)).1,fun j ↦ (finProdFinEquiv.symm (u j)).2)
  left_inv p := by
    apply Prod.ext <;> funext j <;> simp only [Equiv.symm_apply_apply]
  right_inv u := by
    funext j
    change finProdFinEquiv ((finProdFinEquiv.symm (u j)).1,(finProdFinEquiv.symm (u j)).2) = u j
    rw [Prod.mk.eta,Equiv.apply_symm_apply]

private theorem unitCoarseBoxCellCentre_coordinate (n m : ℕ) (u : Fin 4 → Fin n) (i : Fin 4 → Fin m)
    (j : Fin 4) :
    unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (u,i)) j =
      (((((u j).val : ℝ)*(m : ℝ)+(i j).val+1/2)/((n*m : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  unfold unitCoarseGridCentre torusProjection4
  congr 1
  simp only [unitCoarseBoxCellEquiv,Equiv.coe_fn_mk,finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul]
  ring

private theorem unitCircle_lift_le_radius {v c ρ : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v < 1)
    (hc₀ : ρ < c) (hc₁ : c+ρ < 1)
    (h : dist (v : AddCircle (1 : ℝ)) (c : AddCircle (1 : ℝ)) ≤ ρ) :
    c-ρ ≤ v ∧ v ≤ c+ρ := by
  change v ∈ (fun v : ℝ ↦ (v : AddCircle (1 : ℝ))) ⁻¹' Metric.closedBall (c : AddCircle (1 : ℝ)) ρ at h
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at h
  obtain ⟨k,hk⟩ := mem_iUnion.1 h
  have hAbs : |v - (c+(k : ℝ))| ≤ ρ := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,zsmul_eq_mul,mul_one] using hk
  have hEnds := abs_le.mp hAbs
  have hk₀ : k = 0 := by
    by_contra hk'
    rcases lt_or_gt_of_ne hk' with hk' | hk'
    · have hInt : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith only [hInt,hEnds.2,hc₁,hv₀]
    · have hInt : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith only [hInt,hEnds.1,hc₀,hv₁]
  simp only [hk₀,Int.cast_zero,add_zero] at hEnds
  exact ⟨by linarith only [hEnds.1],by linarith only [hEnds.2]⟩

set_option maxHeartbeats 850000 in
theorem unitCoarseCore_retainedBall_subset_box {n m s : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin 4 → Fin n) (i : Fin 4 → Fin m) (hi : screeningBoxInterior m s i)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ (s : ℝ)/((n*m : ℕ) : ℝ)) :
    Metric.closedBall (unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (u,i))) ρ ⊆
      unitCoarseGridSource n u := by
  intro y hy
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hN : 0 < ((n*m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  apply (mem_unitCoarseGridSource_iff u y).2
  intro j
  let v := torusRepresentative4 1 y j
  let a := ((u j).val : ℝ)/(n : ℝ)
  let b := (((u j).val : ℝ)+1)/(n : ℝ)
  let c := (((u j).val : ℝ)*(m : ℝ)+(i j).val+1/2)/((n*m : ℕ) : ℝ)
  have hv : (v : AddCircle (1 : ℝ)) = y j := congrFun (torusProjection4_representative 1 y) j
  have hvMem := torusRepresentative_coordinate_mem y j
  have hDist := (dist_pi_le_iff hρ₀).1 (Metric.mem_closedBall.mp hy) j
  rw [unitCoarseBoxCellCentre_coordinate,← hv] at hDist
  have hA : 0 ≤ a := by dsimp only [a]; positivity
  have hB : b ≤ 1 := (div_le_iff₀ hn₀).2 (by simpa only [one_mul] using
    (show ((u j).val : ℝ)+1 ≤ (n : ℝ) by exact_mod_cast (Nat.succ_le_of_lt (u j).isLt)))
  have hi₀ : (s : ℝ) ≤ (i j).val := by exact_mod_cast (hi j).1
  have hi₁ : ((i j).val : ℝ)+(s : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hi j).2
  have hLeft : a + ρ < c := by
    apply (add_le_add_left hρ a).trans_lt
    have hAN : a * ((n*m : ℕ) : ℝ) = ((u j).val : ℝ)*(m : ℝ) := by
      dsimp only [a]
      push_cast
      field_simp [hn₀.ne']
      ring
    dsimp only [c]
    rw [lt_div_iff₀ hN,add_mul,hAN,div_mul_cancel₀ _ hN.ne']
    linarith only [hi₀]
  have hRight : c + ρ < b := by
    apply (add_le_add_left hρ c).trans_lt
    have hBN : b * ((n*m : ℕ) : ℝ) = (((u j).val : ℝ)+1)*(m : ℝ) := by
      dsimp only [b]
      push_cast
      field_simp [hn₀.ne']
      ring
    apply lt_of_mul_lt_mul_right ?_ hN.le
    rw [add_mul,hBN,div_mul_cancel₀ _ hN.ne']
    rw [div_mul_cancel₀ _ hN.ne']
    linarith only [hi₁]
  have hyLift := unitCircle_lift_le_radius hvMem.1 hvMem.2
    ((le_add_of_nonneg_left hA).trans_lt hLeft) (hRight.trans_le hB) hDist
  exact ⟨by linarith only [hLeft,hyLift.1],hyLift.2.trans_lt hRight⟩

set_option maxHeartbeats 850000 in
theorem unitCoarseBox_centres_dist_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin 4 → Fin n) (i : Fin 4 → Fin m) :
    dist (unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (u,i))) (unitScreeningGridCentre n u) ≤ 1/(n : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hN : 0 < ((n*m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  apply (dist_pi_le_iff (by positivity)).2
  intro j
  rw [unitCoarseBoxCellCentre_coordinate]
  let a := ((u j).val : ℝ)/(n : ℝ)
  let c := (((u j).val : ℝ)*(m : ℝ)+(i j).val+1/2)/((n*m : ℕ) : ℝ)
  change dist (c : AddCircle (1 : ℝ)) (a : AddCircle (1 : ℝ)) ≤ _
  rw [dist_eq_norm,← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  have hDiff : c-a = (((i j).val : ℝ)+1/2)/((n*m : ℕ) : ℝ) := by
    dsimp only [c,a]
    push_cast
    field_simp [hn₀.ne',hm₀.ne'] <;> ring
  rw [Real.norm_eq_abs,hDiff,abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ hN hn₀,one_mul]
  have hi : ((i j).val : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (i j).isLt
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hi hn₀.le,hn₀]

theorem exists_unitCoarseBox_strip_colouring {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {ρ : ℝ} (hρ : ρ ≤ 1/(n : ℝ)) :
    ∃ c : (Fin 4 → Fin n) → Fin (9^4), ∀ u v, u ≠ v → c u = c v →
      Disjoint (⋃ i : Fin 4 → Fin m, Metric.closedBall (unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (u,i))) ρ)
        (⋃ i : Fin 4 → Fin m, Metric.closedBall (unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (v,i))) ρ) := by
  obtain ⟨c,hc⟩ := exists_unitScreeningGrid_colouring hn 4
  refine ⟨c,fun u v huv hcv ↦ ?_⟩
  have hSub (u : Fin 4 → Fin n) :
      (⋃ i : Fin 4 → Fin m, Metric.closedBall (unitCoarseGridCentre (n*m) (unitCoarseBoxCellEquiv n m (u,i))) ρ) ⊆
        Metric.closedBall (unitScreeningGridCentre n u) (2/(n : ℝ)) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    apply Metric.mem_closedBall.2
    refine (dist_triangle x _ _).trans ((add_le_add (Metric.mem_closedBall.mp hi)
      (unitCoarseBox_centres_dist_le hn hm u i)).trans ?_)
    exact (add_le_add_right hρ _).trans_eq (by rw [← add_div]; norm_num)
  exact (disjoint_screeningGrid_balls_of_colour c hc huv hcv
    (show (2/(n : ℝ)) + 2/(n : ℝ) ≤ (4 : ℝ)/(n : ℝ) by rw [← add_div]; norm_num)).mono (hSub u) (hSub v)

end FixedMass
