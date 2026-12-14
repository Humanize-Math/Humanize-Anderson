import FixedMass.PhysicalCoarseBoxGeometry

/-! Weighted boundary-strip volume on the equal periodic mesh. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem integral_unitCoarseBoxStrip_weight_le {n m s : ℕ} (hn : 0 < n) (hm : 0 < m) (hs : 2*s ≤ m)
    (w : UnitTorus → ℝ) (hw : Integrable w) (W : (Fin 4 → Fin n) → (Fin 4 → Fin m) → ℝ)
    (base : (Fin 4 → Fin n) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ b, 0 ≤ base b) (hLow : ∀ b i, base b ≤ W b i) (hHigh : ∀ b i, W b i ≤ K*base b)
    (hW : ∀ b i x, x ∈ unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (b,i)) → w x ≤ W b i) :
    (∫ x in ⋃ b : Fin 4 → Fin n, ⋃ i : {i : Fin 4 → Fin m // ¬screeningBoxInterior m s i},
      unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (b,i.1)), w x) ≤
      (8*K*(s : ℝ)/(m : ℝ)) * ((1/((n*m : ℕ) : ℝ))^4 * ∑ b, ∑ i, W b i) := by
  let T := {i : Fin 4 → Fin m // ¬screeningBoxInterior m s i}
  let E (p : (Fin 4 → Fin n) × T) := unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (p.1,p.2.1))
  have hN : 0 < n*m := Nat.mul_pos hn hm
  have hMeas (p : (Fin 4 → Fin n) × T) : MeasurableSet (E p) := measurableSet_unitCoarseGridSource _ _
  have hDis : Pairwise (Disjoint on E) := by
    intro p q hpq
    apply (unitCoarseGrid_partition hN).1
    intro he
    apply hpq
    have h := (unitCoarseBoxCellEquiv n m).injective he
    exact Prod.ext (congrArg (fun u : (Fin 4 → Fin n) × (Fin 4 → Fin m) ↦ u.1) h)
      (Subtype.ext (congrArg (fun u : (Fin 4 → Fin n) × (Fin 4 → Fin m) ↦ u.2) h))
  have hI : (∫ x in ⋃ p, E p, w x) = ∑ p, ∫ x in E p, w x := by
    simpa only [tsum_fintype] using integral_iUnion hMeas hDis hw.integrableOn
  have hU : (⋃ b : Fin 4 → Fin n, ⋃ i : T, unitCoarseGridSource (n*m) (unitCoarseBoxCellEquiv n m (b,i.1))) =
      ⋃ p, E p := by
    ext x
    simp only [mem_iUnion,E,Prod.exists]
  rw [hU,hI,Fintype.sum_prod_type]
  let a := (1/((n*m : ℕ) : ℝ))^4
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hVolume (p : (Fin 4 → Fin n) × T) : (volume : Measure UnitTorus).real (E p) = a := by
    rw [Measure.real_def,volume_unitCoarseGridSource hN,ENNReal.toReal_ofReal ha]
  have hIndividual (b : Fin 4 → Fin n) (i : T) : (∫ x in E (b,i), w x) ≤ a*W b i := by
    have h := integral_mono_ae hw.integrableOn (integrable_const (W b i))
      ((ae_restrict_mem (hMeas (b,i))).mono fun x hx ↦ hW b i.1 x hx)
    simpa only [setIntegral_const,smul_eq_mul,hVolume] using h
  calc
    _ ≤ ∑ b, ∑ i : T, a * W b i := Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun i _ ↦ hIndividual b i
    _ = a * (∑ b, ∑ i : T, W b i) := by simp_rw [← Finset.mul_sum]
    _ ≤ a * (∑ b, (8*K*(s : ℝ)/(m : ℝ)) * ∑ i, W b i) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ ↦ sum_screeningBoxStrip_le_weighted_fraction hm hs (W b) (hbase b) hK (hLow b) (hHigh b)) ha
    _ = _ := by rw [← Finset.mul_sum]; ring

end FixedMass
