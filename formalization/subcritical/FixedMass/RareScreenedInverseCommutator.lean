import FixedMass.RareMarkedTorusCellSchur

/-! The screened inverse commutes with slowly varying multipliers
up to the physical r³ cell error. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

private theorem affine_mul_exp_neg_le {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    (2+x)*Real.exp (-γ*x) ≤ (2+2/γ)*Real.exp (-(γ/2)*x) := by
  have h := Real.add_one_le_exp ((γ/2)*x)
  have h₁ : 1 ≤ Real.exp ((γ/2)*x) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (half_pos hγ).le hx)
  have h₂ : x ≤ (2/γ)*Real.exp ((γ/2)*x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    linarith only [h]
  have hA := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)) h₂
  rw [mul_one,← add_mul] at hA
  have hB := mul_le_mul_of_nonneg_right hA (Real.exp_pos (-γ*x)).le
  rw [mul_assoc,← Real.exp_add,show (γ/2)*x+ -γ*x = -(γ/2)*x by ring] at hB
  exact hB

theorem exists_physicalScreenedInverse_commutator_bound {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ} (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) →
      ∀ (χ : C(UnitTorus, ℂ)) (K : ℝ≥0), LipschitzWith K χ →
      let R := screenedInverse m (r^2) hm (pow_pos hr 2) (U.operator sample)
      let M := torusMultiplication χ
      ‖M*R-R*M‖ ≤ C*(K : ℝ)*r^3 := by
  obtain ⟨A,γ,hA,hγ,hCube⟩ := exists_physicalScreenedInverse_cube_bounds hm hδ
  obtain ⟨B,hB,hGrid⟩ := exists_unitScreeningGrid_exponential_sum_bound (half_pos hγ) (by norm_num : (0 : ℝ) < 2)
  let C := A*(2+2/γ)*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Ω _ r hr hr₁ hSmall U sample hGap χ K hχ R M
  let N := ⌈r⁻¹⌉₊
  have hNlo : r⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < (N : ℝ) := (inv_pos.mpr hr).trans_le hNlo
  have hN : 0 < N := by exact_mod_cast hNpos
  have hNr : (N : ℝ)*r ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hr.le)).le hr.le
    rw [add_mul,inv_mul_cancel₀ hr.ne'] at h
    linarith only [h,hr₁]
  let I := Fin 4 → Fin N
  let centre := unitScreeningGridCentre N
  let Q (i : I) := Metric.closedBall (centre i) r
  have hQ (i : I) : MeasurableSet (Q i) := Metric.isClosed_closedBall.measurableSet
  have hCover (y : UnitTorus) : ∃ i, y ∈ Q i := by
    obtain ⟨i,hi⟩ := unitScreeningGrid_cover hN y
    refine ⟨i,Metric.closedBall_subset_closedBall ?_ hi⟩
    apply (div_le_iff₀ hNpos).mpr
    have h := mul_le_mul_of_nonneg_right hNlo hr.le
    simpa only [inv_mul_cancel₀ hr.ne',mul_comm (N : ℝ) r] using h
  obtain ⟨E,hE,hSub,hAll,hDisj⟩ := exists_measurable_disjoint_partition Q hQ hCover
  have hUnion : ⋃ i,E i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (hAll x)
  let q (i j : I) := A*r^2*Real.exp (-γ*(dist (centre i) (centre j)/r))
  have hBlock (i j : I) : ‖rareTorusCellProjection (E i) (hE i)*R*rareTorusCellProjection (E j) (hE j)‖ ≤ q i j := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [q]; positivity) fun f => ?_
    let g := rareTorusCellProjection (E j) (hE j) f
    have hg : ‖g‖ ≤ ‖f‖ := by
      have h := ((rareTorusCellProjection_sum_sq E hE hUnion hDisj f).2)
      have hB : ‖g‖ ^ (2 : ℕ) ≤ ∑ i, ‖rareTorusCellProjection (E i) (hE i) f‖ ^ (2 : ℕ) :=
        Finset.single_le_sum (f := fun i => ‖rareTorusCellProjection (E i) (hE i) f‖ ^ (2 : ℕ))
          (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_of_sq_le_sq (hB.trans_eq h) (norm_nonneg _)
    have hSupp : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ Q j → g y = 0 := by
      filter_upwards [rareTorusCellProjection_coe (E j) (hE j) f] with y hy hy'
      exact hy.trans (indicator_of_not_mem (fun hy₀ => hy' (hSub j hy₀)) _)
    have h := (hCube hr hr₁ hSmall U sample hGap (centre i) (centre j) g hSupp).1
    change ‖rareTorusCellProjection (E i) (hE i) (R g)‖ ≤ _
    rw [rareTorusCellProjection_eq_restrict]
    exact (norm_restrictedTorusL2_mono (hE i) (hQ i) (hSub i) (R g)).trans
      (h.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
  have hRow (i : I) : (∑ j,(2+dist (centre i) (centre j)/r)*q i j) ≤ C*r^2 := by
    have hBound (j : I) : (2+dist (centre i) (centre j)/r)*q i j ≤
        A*r^2*(2+2/γ)*Real.exp (-(γ/2)*(dist (centre j) (centre i)/r)) := by
      have h := mul_le_mul_of_nonneg_left
        (affine_mul_exp_neg_le hγ (div_nonneg (dist_nonneg : 0 ≤ dist (centre i) (centre j)) hr.le))
        (mul_nonneg hA (sq_nonneg r))
      dsimp [q]
      rw [dist_comm (centre j) (centre i)]
      nlinarith only [h]
    refine (Finset.sum_le_sum fun j _ => hBound j).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hGrid hN hr hNr (centre i)) (by positivity)).trans_eq (by dsimp [C]; ring)
  have hCol (j : I) : (∑ i,(2+dist (centre i) (centre j)/r)*q i j) ≤ C*r^2 := by
    have hEq (i : I) : (2+dist (centre i) (centre j)/r)*q i j = (2+dist (centre j) (centre i)/r)*q j i := by
      simp only [q,dist_comm (centre i) (centre j)]
    simpa only [hEq] using hRow j
  exact (rareTorus_commutator_le_of_cells E hE hUnion hDisj centre hr hSub χ K hχ R q
    (mul_nonneg hC (sq_nonneg r)) hBlock hRow hCol).trans_eq (by ring)

end FixedMass
