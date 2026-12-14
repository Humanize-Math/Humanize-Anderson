import FixedMass.PhysicalCandidateGrid
import FixedMass.PhysicalNonlinearScheduleGeometry

/-! Two ordinary finite torus grids cover the actual region used in the
small-threshold rough event. Their size is polynomial in the log scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000 in
theorem exists_physicalSmallThreshold_grid {r L z B : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 1 ≤ L)
    (hB : 0 ≤ B) (o : UnitTorus) :
    ∃ (I : Type) (inst : Fintype I) (x y : I → UnitTorus),
      ((@Fintype.card I inst) : ℝ) ≤ (11*(2+B*(1+|Real.log z|))*L^3)^8 ∧
      ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus, dist a b/r ≤ B*(1+|Real.log z|) →
        ∃ i, dist a (x i) ≤ r/L^3 ∧ dist b (y i) ≤ r/L^3 := by
  let e := r/L^3
  let H := 2+B*(1+|Real.log z|)
  let R := H*r
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have he : 0 < e := div_pos hr (pow_pos hL₀ 3)
  have her : e ≤ r := div_le_self hr.le (one_le_pow₀ hL)
  have hH : 2 ≤ H := le_add_of_nonneg_right (by positivity)
  have hR : 2*r ≤ R := mul_le_mul_of_nonneg_right hH hr.le
  obtain ⟨N,J,_,_,_,hCover,hCard⟩ := exists_unitScreeningGrid_local_cover he (her.trans hr₁)
    (her.trans ((by linarith only [hr.le] : r ≤ 2*r).trans hR)) o
  let I := {i // i ∈ J} × {i // i ∈ J}
  let x (i : I) := unitScreeningGridCentre N i.1.val
  let y (i : I) := unitScreeningGridCentre N i.2.val
  refine ⟨I,inferInstance,x,y,?_,?_⟩
  · have hJ : (J.card:ℝ) ≤ (11*H*L^3)^4 := by
      have hEq : R/e = H*L^3 := by dsimp only [R,e]; field_simp [hr.ne',hL₀.ne'] <;> ring
      simpa only [hEq,mul_assoc] using hCard
    change (Fintype.card ({i // i ∈ J} × {i // i ∈ J}) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    exact (mul_le_mul hJ hJ (Nat.cast_nonneg _) (by positivity : 0 ≤ (11*H*L^3)^4)).trans_eq (by ring)
  · intro a ha b hb
    have hAO : a ∈ Metric.closedBall o R := Metric.closedBall_subset_closedBall hR ha
    have hBO : b ∈ Metric.closedBall o R := by
      have hBA : dist b a ≤ B*(1+|Real.log z|)*r := by
        rw [dist_comm b a]
        exact (div_le_iff₀ hr).mp hb
      exact Metric.mem_closedBall.mpr ((dist_triangle b a o).trans
        ((add_le_add hBA (Metric.mem_closedBall.mp ha)).trans_eq (by dsimp only [R,H]; ring)))
    obtain ⟨i,hi,hia⟩ := hCover a hAO
    obtain ⟨j,hj,hjb⟩ := hCover b hBO
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),Metric.mem_closedBall.mp hia,Metric.mem_closedBall.mp hjb⟩

theorem exists_physicalSmallThreshold_grid_nearPairs_anchored {r L z B : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 1 ≤ L) (hB : 0 ≤ B) (o : UnitTorus) :
    ∃ (I : Type) (inst : Fintype I) (x y : I → UnitTorus),
      ((@Fintype.card I inst) : ℝ) ≤ (11*(2+B*(1+|Real.log z|))*L^3)^8 ∧
      (∀ i, dist (x i) (y i)/r ≤ (B+2)*(1+|Real.log z|)) ∧
      (∀ i, dist (x i) o ≤ 3*r) ∧
      ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus, dist a b/r ≤ B*(1+|Real.log z|) →
        ∃ i, dist a (x i) ≤ r/L^3 ∧ dist b (y i) ≤ r/L^3 := by
  classical
  obtain ⟨I,inst,x,y,hN,hCover⟩ := exists_physicalSmallThreshold_grid (z := z) hr hr₁ hL hB o
  letI : Fintype I := inst
  let J := {i : I // dist (x i) (y i)/r ≤ (B+2)*(1+|Real.log z|) ∧ dist (x i) o ≤ 3*r}
  refine ⟨J,inferInstance,x ∘ Subtype.val,y ∘ Subtype.val,?_,fun i ↦ i.property.1,fun i ↦ i.property.2,?_⟩
  · exact (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective :
      (Fintype.card J:ℝ) ≤ (Fintype.card I:ℝ)).trans hN
  intro a ha b hb
  obtain ⟨i,hx,hy⟩ := hCover a ha b hb
  have hDist : dist (x i) (y i) ≤ dist a (x i)+dist a b+dist b (y i) := by
    rw [dist_comm a (x i),add_assoc]
    exact (dist_triangle (x i) a (y i)).trans (add_le_add_left (dist_triangle a b (y i)) _)
  have hc : dist (x i) (y i)/r ≤ (B+2)*(1+|Real.log z|) := by
    have h₀ : (r/L^3)/r ≤ 1 := (div_le_one hr).2 (div_le_self hr.le (one_le_pow₀ hL))
    have h₁ := div_le_div_of_nonneg_right hDist hr.le
    rw [add_div,add_div] at h₁
    have hx' := (div_le_div_of_nonneg_right hx hr.le).trans h₀
    have hy' := (div_le_div_of_nonneg_right hy hr.le).trans h₀
    nlinarith only [h₁,hb,hx',hy',abs_nonneg (Real.log z)]
  have hAnchor : dist (x i) o ≤ 3*r := calc
    _ ≤ dist (x i) a+dist a o := dist_triangle _ _ _
    _ ≤ r+2*r := add_le_add
      ((by simpa only [dist_comm] using hx : dist (x i) a ≤ r/L^3).trans
        (div_le_self hr.le (one_le_pow₀ hL))) (Metric.mem_closedBall.mp ha)
    _ = _ := by ring
  exact ⟨⟨i,hc,hAnchor⟩,hx,hy⟩

theorem exists_physicalSmallThreshold_grid_nearPairs {r L z B : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 1 ≤ L) (hB : 0 ≤ B) (o : UnitTorus) :
    ∃ (I : Type) (inst : Fintype I) (x y : I → UnitTorus),
      ((@Fintype.card I inst) : ℝ) ≤ (11*(2+B*(1+|Real.log z|))*L^3)^8 ∧
      (∀ i, dist (x i) (y i)/r ≤ (B+2)*(1+|Real.log z|)) ∧
      ∀ a ∈ Metric.closedBall o (2*r), ∀ b : UnitTorus, dist a b/r ≤ B*(1+|Real.log z|) →
        ∃ i, dist a (x i) ≤ r/L^3 ∧ dist b (y i) ≤ r/L^3 := by
  obtain ⟨I,inst,x,y,hCard,hNear,_,hCover⟩ :=
    exists_physicalSmallThreshold_grid_nearPairs_anchored (z := z) hr hr₁ hL hB o
  exact ⟨I,inst,x,y,hCard,hNear,hCover⟩

theorem eventually_physicalSmallThreshold_grid_card_le {B strength : ℝ} (hB : 0 ≤ B) (hstrength : 0 < strength) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {k₀ : ℕ} {z : ℝ},
      1 ≤ k₀ → roughThreshold strength L k₀ ≤ z → z ≤ 1 →
      (11*(2+B*(1+|Real.log z|))*L^3)^8 ≤ C*L^32 := by
  let A := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
  let C := (11*(2+B*A)*2)^8
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  intro k₀ z hk₀ hz hz₁
  have hq : (1:ℝ)*L^(-(20:ℝ)) ≤ 1 := by rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hLog : 1+|Real.log z| ≤ A*(1+Real.log L) := by
    simpa only [A,Real.log_one,abs_zero,add_zero] using
      nonlinear_schedule_logBudget_le hL (show (0:ℝ) < 1 from zero_lt_one) hstrength hq
        (show (1:ℝ) ≤ 1 from le_rfl) hk₀ hz hz₁
  have hLogL : 1+Real.log L ≤ 2*L := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)
    linarith only [h,hL]
  have hM : 2+B*(1+|Real.log z|) ≤ (2+B*A)*(2*L) := by
    have h := mul_le_mul_of_nonneg_left (hLog.trans (mul_le_mul_of_nonneg_left hLogL hA)) hB
    nlinarith only [h,hL]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 11)) (by positivity)) 8).trans_eq ?_
  calc
    _ = (11*(2+B*A)*2*L^4)^8 := by congr 1; ring
    _ = _ := by rw [mul_pow,← pow_mul]

end FixedMass
