import FixedMass.ScreeningConstantSource
import FixedMass.ScreeningGridSummation
import FixedMass.ScreeningWeightCube
import Mathlib.Order.Disjointed

/-! Split a constant source into a measurable disjoint partition
subordinate to the physical screening cubes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitTorusL2_coe_sum_ae {I : Type*} (s : Finset I) (f : I → UnitTorusL2) :
    ⇑(∑ i ∈ s, f i) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx hsum
    rw [hx, Pi.add_apply, hsum, Finset.sum_insert hi]

theorem exists_measurable_disjoint_partition {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q : I → Set X) (hQ : ∀ i, MeasurableSet (Q i)) (hCover : ∀ x, ∃ i, x ∈ Q i) :
    ∃ D : I → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, D i ⊆ Q i) ∧
      (∀ x, ∃ i, x ∈ D i) ∧ Pairwise (Disjoint on D) := by
  classical
  let e := Fintype.equivFin I
  let R (j : Fin (Fintype.card I)) := Q (e.symm j)
  let D (i : I) := disjointed R (e i)
  have hD (j : Fin (Fintype.card I)) : MeasurableSet (disjointed R j) :=
    disjointedRec (fun _ _ h ↦ h.diff (hQ _)) (hQ _)
  refine ⟨D, fun i ↦ hD (e i), ?_, ?_, ?_⟩
  · intro i
    simpa only [D, R, e.symm_apply_apply] using disjointed_subset R (e i)
  · intro x
    obtain ⟨i,hi⟩ := hCover x
    have hx : x ∈ ⋃ j, R j := mem_iUnion.mpr ⟨e i, by simpa only [R, e.symm_apply_apply] using hi⟩
    rw [← iUnion_disjointed] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact ⟨e.symm j, by simpa only [D, e.apply_symm_apply] using hj⟩
  · intro i j hij
    exact disjoint_disjointed R (e.injective.ne hij)

theorem sum_restrictedTorusL2_of_disjoint_cover {I : Type*} [Fintype I]
    (D : I → Set UnitTorus) (hD : ∀ i, MeasurableSet (D i)) (hCover : ∀ x, ∃ i, x ∈ D i)
    (hDisj : Pairwise (Disjoint on D)) (f : UnitTorusL2) :
    ∑ i, restrictedTorusL2 (D i) (hD i) f = f := by
  classical
  let F (i : I) := restrictedTorusL2 (D i) (hD i) f
  have hF (i : I) : ⇑(F i) =ᵐ[(volume : Measure UnitTorus)] (D i).indicator f := MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [unitTorusL2_coe_sum_ae Finset.univ F, eventually_all.2 hF] with x hx hFx
  change (∑ i, F i) x = f x
  rw [hx]
  obtain ⟨i,hi⟩ := hCover x
  rw [Finset.sum_eq_single i]
  · rw [hFx i, indicator_of_mem hi]
  · intro j _ hj
    have hxj : x ∉ D j := fun hjx ↦ Set.disjoint_left.mp (hDisj hj) hjx hi
    rw [hFx j, indicator_of_not_mem hxj]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem norm_restrictedTorusL2_mono {E F : Set UnitTorus} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEF : E ⊆ F) (u : UnitTorusL2) :
    ‖restrictedTorusL2 E hE u‖ ≤ ‖restrictedTorusL2 F hF u‖ := by
  have h₁ : ⇑(restrictedTorusL2 E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u := MemLp.coeFn_toLp _
  have h₂ : ⇑(restrictedTorusL2 F hF u) =ᵐ[(volume : Measure UnitTorus)] F.indicator u := MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h₁,h₂] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ E
  · rw [indicator_of_mem h, indicator_of_mem (hEF h)]
  · rw [indicator_of_not_mem h, norm_zero]
    exact norm_nonneg _

theorem restrictedTorusL2_sum {I : Type*} [Fintype I] (E : Set UnitTorus) (hE : MeasurableSet E)
    (f : I → UnitTorusL2) : restrictedTorusL2 E hE (∑ i, f i) = ∑ i, restrictedTorusL2 E hE (f i) := by
  classical
  let F (i : I) := restrictedTorusL2 E hE (f i)
  have h₁ : ⇑(restrictedTorusL2 E hE (∑ i, f i)) =ᵐ[(volume : Measure UnitTorus)] E.indicator (∑ i, f i : UnitTorusL2) :=
    MemLp.coeFn_toLp _
  have h₂ (i : I) : ⇑(F i) =ᵐ[(volume : Measure UnitTorus)] E.indicator (f i) := MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [h₁, eventually_all.2 h₂, unitTorusL2_coe_sum_ae Finset.univ f,
    unitTorusL2_coe_sum_ae Finset.univ F] with x hx hFx hF hsum
  change restrictedTorusL2 E hE (∑ i, f i) x = (∑ i, F i) x
  rw [hx,hsum]
  by_cases h : x ∈ E
  · rw [indicator_of_mem h,hF]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hFx i, indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    exact (Finset.sum_eq_zero fun i _ ↦ by rw [hFx i, indicator_of_not_mem h]).symm

set_option maxHeartbeats 850000 in
theorem exists_norm_screenedInverse_constant_response_le {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r : ℝ} (hr : 0 < r), r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (sample : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator sample) → ∀ x : UnitTorus,
      let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
      let F := Metric.closedBall x r
      let hF : MeasurableSet F := Metric.isClosed_closedBall.measurableSet
      ‖restrictedTorusL2 F hF (R (regularizedFree m (r ^ 2) hm (pow_pos hr 2) unitTorusConstantDomain))‖ ≤ C * r ^ 2 := by
  obtain ⟨A,γ,hA,hγ,hCube⟩ := exists_physicalScreenedInverse_cube_bounds hm hδ
  obtain ⟨B,hB,hGrid⟩ := exists_unitScreeningGrid_exponential_sum_bound hγ (by norm_num : (0 : ℝ) < 2)
  refine ⟨A * B * (4 * (m + 1)), by positivity, ?_⟩
  intro Ω _ r hr hr₁ hSmall U sample hGap x
  intro R F hF
  let N := ⌈r⁻¹⌉₊
  have hNlo : r⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < (N : ℝ) := (inv_pos.mpr hr).trans_le hNlo
  have hN : 0 < N := by exact_mod_cast hNpos
  have hNr : (N : ℝ) * r ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hr.le)).le hr.le
    rw [add_mul, inv_mul_cancel₀ hr.ne'] at h
    linarith only [h, hr₁]
  let I := Fin 4 → Fin N
  let centre := unitScreeningGridCentre N
  let Q (i : I) := Metric.closedBall (centre i) r
  have hQ (i : I) : MeasurableSet (Q i) := Metric.isClosed_closedBall.measurableSet
  have hCover (y : UnitTorus) : ∃ i, y ∈ Q i := by
    obtain ⟨i,hi⟩ := unitScreeningGrid_cover hN y
    refine ⟨i, Metric.closedBall_subset_closedBall ?_ hi⟩
    apply (div_le_iff₀ hNpos).mpr
    have hh := mul_le_mul_of_nonneg_right hNlo hr.le
    simpa only [inv_mul_cancel₀ hr.ne', mul_comm (N : ℝ) r] using hh
  obtain ⟨D,hD,hSub,hAll,hDisj⟩ := exists_measurable_disjoint_partition Q hQ hCover
  let v := regularizedFree m (r ^ 2) hm (pow_pos hr 2) unitTorusConstantDomain
  let g (i : I) := restrictedTorusL2 (D i) (hD i) v
  have hg (i : I) : ‖g i‖ ≤ 4 * (m + 1) := by
    have h := norm_restricted_regularizedFree_constant hm (pow_pos hr 2) (hQ i)
    have hVol := ENNReal.toReal_mono ENNReal.ofReal_ne_top (unitTorus_volume_closedBall_le (centre i) hr.le)
    rw [ENNReal.toReal_ofReal (by positivity), show (2 * r) ^ 4 = (4 * r ^ 2) ^ 2 by ring] at hVol
    have hSq := Real.sqrt_le_sqrt hVol
    rw [Real.sqrt_sq (by positivity)] at hSq
    refine (norm_restrictedTorusL2_mono (hD i) (hQ i) (hSub i) v).trans
      (h.trans ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans ?_))
    have hR : (m + (r ^ 2)⁻¹) * (4 * r ^ 2) = 4 * (m * r ^ 2 + 1) := by
      field_simp [hr.ne']
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr₁ 2) hm.le).trans_eq (by simp)
  have hSupp (i : I) : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ Q i → g i y = 0 := by
    have h : ⇑(g i) =ᵐ[(volume : Measure UnitTorus)] (D i).indicator v := MemLp.coeFn_toLp _
    filter_upwards [h] with y hy hn
    rw [hy, indicator_of_not_mem (fun hn' ↦ hn (hSub i hn'))]
  have hEach (i : I) := (hCube hr hr₁ hSmall U sample hGap x (centre i) (g i) (hSupp i)).1
  have hSplit : restrictedTorusL2 F hF (R v) = ∑ i, restrictedTorusL2 F hF (R (g i)) := by
    have hv : (∑ i, g i) = v := sum_restrictedTorusL2_of_disjoint_cover D hD hAll hDisj v
    rw [← hv, map_sum, restrictedTorusL2_sum]
  change ‖restrictedTorusL2 F hF (R v)‖ ≤ _
  rw [hSplit]
  have hRow := hGrid hN hr hNr x
  calc
    _ ≤ ∑ i, ‖restrictedTorusL2 F hF (R (g i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, A * r ^ 2 * Real.exp (-γ * (dist x (centre i) / r)) * (4 * (m + 1)) := by
      refine Finset.sum_le_sum fun i _ ↦ (hEach i).trans (mul_le_mul_of_nonneg_left (hg i) (by positivity))
    _ = (A * r ^ 2 * (4 * (m + 1))) * ∑ i, Real.exp (-γ * (dist (centre i) x / r)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [dist_comm x (centre i)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRow (by positivity)).trans_eq (by ring)

end FixedMass
