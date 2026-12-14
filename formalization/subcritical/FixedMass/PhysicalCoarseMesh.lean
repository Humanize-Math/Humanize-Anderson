import FixedMass.PhysicalCoreStripCells

/-! Equal half-open periodic cells for the coarse-scale first spatial
coordinate in v9, §5.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def unitCoarseGridInterval (N : ℕ) (u : Fin N) : Set ℝ :=
  Ico ((u.val : ℝ)/(N : ℝ)) (((u.val : ℝ)+1)/(N : ℝ))

def unitCoarseGridSource (N : ℕ) (u : Fin 4 → Fin N) : Set UnitTorus :=
  torusRepresentative4 1 ⁻¹' (univ.pi fun j ↦ unitCoarseGridInterval N (u j))

def unitCoarseGridCentre (N : ℕ) (u : Fin 4 → Fin N) : UnitTorus :=
  torusProjection4 1 (fun j ↦ (((u j).val : ℝ)+1/2)/(N : ℝ))

theorem measurableSet_unitCoarseGridSource (N : ℕ) (u : Fin 4 → Fin N) :
    MeasurableSet (unitCoarseGridSource N u) :=
  (MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico).preimage (torusRepresentative4_measurable 1)

theorem mem_unitCoarseGridSource_iff {N : ℕ} (u : Fin 4 → Fin N) (x : UnitTorus) :
    x ∈ unitCoarseGridSource N u ↔ ∀ j, torusRepresentative4 1 x j ∈ unitCoarseGridInterval N (u j) := by
  simp only [unitCoarseGridSource,mem_preimage,mem_univ_pi]

theorem torusRepresentative_coordinate_mem (x : UnitTorus) (j : Fin 4) :
    torusRepresentative4 1 x j ∈ Ico (0 : ℝ) 1 := by
  simpa only [zero_add] using (AddCircle.measurableEquivIco (1 : ℝ) 0 (x j)).property

theorem unitCoarseGrid_partition {N : ℕ} (hN : 0 < N) :
    Pairwise (Disjoint on (unitCoarseGridSource N)) ∧ ∀ x : UnitTorus, ∃ u, x ∈ unitCoarseGridSource N u := by
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hFloor (x : UnitTorus) (j : Fin 4) (u : Fin N) :
      torusRepresentative4 1 x j ∈ unitCoarseGridInterval N u ↔
        ⌊(N : ℝ)*torusRepresentative4 1 x j⌋₊ = u.val := by
    rw [unitCoarseGridInterval,mem_Ico,Nat.floor_eq_iff (mul_nonneg hN₀.le (torusRepresentative_coordinate_mem x j).1),
      div_le_iff₀ hN₀,lt_div_iff₀ hN₀]
    rw [mul_comm (torusRepresentative4 1 x j)]
  refine ⟨?_,?_⟩
  · intro u v huv
    refine disjoint_left.2 fun x hx hx' ↦ huv ?_
    funext j
    exact Fin.ext (((hFloor x j (u j)).1 ((mem_unitCoarseGridSource_iff _ _).1 hx j)).symm.trans
      ((hFloor x j (v j)).1 ((mem_unitCoarseGridSource_iff _ _).1 hx' j)))
  · intro x
    let u (j : Fin 4) : Fin N := ⟨⌊(N : ℝ)*torusRepresentative4 1 x j⌋₊,
      (Nat.floor_lt (mul_nonneg hN₀.le (torusRepresentative_coordinate_mem x j).1)).2
        (by simpa only [mul_one] using mul_lt_mul_of_pos_left (torusRepresentative_coordinate_mem x j).2 hN₀)⟩
    exact ⟨u,(mem_unitCoarseGridSource_iff u x).2 fun j ↦ (hFloor x j (u j)).2 rfl⟩

theorem unitCoarseGridSource_subset_ball {N : ℕ} (hN : 0 < N) (u : Fin 4 → Fin N) :
    unitCoarseGridSource N u ⊆ Metric.closedBall (unitCoarseGridCentre N u) ((1/(N : ℝ))/2) := by
  intro x hx
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  apply Metric.mem_closedBall.2
  apply (dist_pi_le_iff (by positivity)).2
  intro j
  let v := torusRepresentative4 1 x j
  let c := (((u j).val : ℝ)+1/2)/(N : ℝ)
  have hv : ((v : ℝ) : AddCircle (1 : ℝ)) = x j := congrFun (torusProjection4_representative 1 x) j
  have hX := (mem_unitCoarseGridSource_iff u x).1 hx j
  have hLow : ((u j).val : ℝ)/(N : ℝ) ≤ v := hX.1
  have hHigh : v ≤ (((u j).val : ℝ)+1)/(N : ℝ) := hX.2.le
  change dist (x j) ((c : ℝ) : AddCircle (1 : ℝ)) ≤ _
  rw [← hv, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans (by
    rw [Real.norm_eq_abs,abs_le]
    have hLo : -((1/(N : ℝ))/2) = ((u j).val : ℝ)/(N : ℝ) - c := by dsimp only [c]; ring
    have hHi : (1/(N : ℝ))/2 = (((u j).val : ℝ)+1)/(N : ℝ) - c := by dsimp only [c]; ring
    exact ⟨hLo.trans_le (sub_le_sub_right hLow c),(sub_le_sub_right hHigh c).trans_eq hHi.symm⟩)

private theorem torusRepresentative_projection_cell (v : Coordinates 4)
    (hv : v ∈ periodCell (n := 4) 1) : torusRepresentative4 1 (torusProjection4 1 v) = v := by
  funext j
  have hMem : v j ∈ Ico (0 : ℝ) (0+1) := by
    rw [periodCell_eq_pi (show 0 < (1 : ℝ) by norm_num)] at hv
    simpa only [zero_add] using (mem_univ_pi.1 hv j)
  simpa only [torusRepresentative4,torusProjection4] using
    congrArg Subtype.val ((AddCircle.measurableEquivIco (1 : ℝ) 0).apply_symm_apply ⟨v j,hMem⟩)

theorem volume_unitCoarseGridSource {N : ℕ} (hN : 0 < N) (u : Fin 4 → Fin N) :
    (volume : Measure UnitTorus) (unitCoarseGridSource N u) = ENNReal.ofReal ((1/(N : ℝ))^4) := by
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hMap := (torusProjection4_measurePreserving 1)
  rw [← hMap.map_eq,Measure.map_apply hMap.measurable (measurableSet_unitCoarseGridSource N u),
    periodMeasure4,Measure.restrict_apply (hMap.measurable (measurableSet_unitCoarseGridSource N u))]
  have hEq : torusProjection4 1 ⁻¹' unitCoarseGridSource N u ∩ periodCell 1 =
      univ.pi (fun j ↦ unitCoarseGridInterval N (u j)) := by
    ext v
    simp only [mem_inter_iff,mem_preimage,mem_univ_pi,mem_unitCoarseGridSource_iff]
    constructor
    · rintro ⟨hv,hc⟩
      simpa only [torusRepresentative_projection_cell v hc] using hv
    · intro hv
      have hc : v ∈ periodCell (n := 4) 1 := by
        rw [periodCell_eq_pi (show 0 < (1 : ℝ) by norm_num),mem_univ_pi]
        intro j
        have h := hv j
        have hLast : ((u j).val : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (u j).isLt)
        exact ⟨(by positivity : 0 ≤ ((u j).val : ℝ)/(N : ℝ)).trans h.1,
          h.2.trans_le ((div_le_iff₀ hN₀).2 (by simpa only [one_mul] using hLast))⟩
      exact ⟨by simpa only [torusRepresentative_projection_cell v hc] using hv,hc⟩
  rw [hEq,volume_pi_pi]
  have hVol (j : Fin 4) : (volume : Measure ℝ) (unitCoarseGridInterval N (u j)) = ENNReal.ofReal (1/(N : ℝ)) := by
    rw [unitCoarseGridInterval,Real.volume_Ico]
    congr 1
    ring
  simp_rw [hVol,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (by positivity : 0 ≤ 1/(N : ℝ))]

end FixedMass
