import FixedMass.PhysicalTerminalCovarianceSeries
import FixedMass.PhysicalTerminalCovarianceNativeWeights
import FixedMass.PhysicalTerminalGreenContinuous

/-! The two canonical terminal diagonal densities are the squared Green
images of the sources and the original linear noise test. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators ComplexConjugate ContDiff FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCovarianceNativeDensity_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalFourierComponentDiagonalFn_noise (j : ℕ) (x : UnitTorus) :
    physicalFourierComponentDiagonalFn (canonicalTerminalNoiseComponent j) x =
      unitTorusMicroscopicModeTest 0 (canonicalTerminalNoiseMode j).1 (canonicalTerminalNoiseMode j).2 x := by
  have h0 : torusOperatorModeFn 1 0 x = 1 := by simp [torusOperatorModeFn]
  simp [physicalFourierComponentDiagonalFn,canonicalTerminalNoiseComponent,unitTorusMicroscopicModeTest,h0]

set_option maxHeartbeats 2400000 in
theorem physicalFourierDiagonalDensitySeries_native {m : ℝ} (hm : 0 < m)
    {J : Type*} [Fintype J] (F : J → C(UnitTorus, ℂ))
    (hF : ∀ j, ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F j (torusProjection4 1 x)))
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (x : UnitTorus) :
    let c (j : J) := unitNativeGreenFourierCoefficient m hm (F j)
    let b (i : Grid 4 × Grid 4) := ∑ j, conj (c j i.1)*c j i.2
    let w := physicalTerminalNativeModeWeight b t
    let D := physicalFourierDiagonalDensitySeries (physicalTerminalNativeModeTest (n := n)) w
    (D 0 x = ∑ j, ‖unitNativeGreenContinuous m hm (F j) x‖^2) ∧
      D 1 x = canonicalTerminalNoiseDirectionTest t x := by
  classical
  intro c b w D
  let T := physicalTerminalNativeModeTest (n := n)
  let d (a : Fin 2) := physicalFourierDiagonalDensityTerm T w a
  let S (s : Finset (Grid 4)) : Finset (PhysicalTerminalNativeMode n) :=
    ((s.product s).product (Finset.univ : Finset Bool)).disjSum (Finset.univ : Finset (Fin n))
  let u (s : Finset (Grid 4)) (j : J) := ∑ i ∈ s, c j i * torusOperatorModeFn 1 i x
  let G (j : J) := unitNativeGreenContinuous m hm (F j) x
  have hweighted := physicalTerminalNativeModeWeight_summable b t (summable_native_green_weighted_coefficients hm F hF)
  have hw : Summable (fun j ↦ |w j|) := Summable.of_nonneg_of_le (fun j ↦ abs_nonneg (w j))
    (fun j ↦ le_mul_of_one_le_right (abs_nonneg _) (one_le_physicalFourierComponentWeight _)) hweighted
  have hS : Tendsto S atTop atTop := by
    refine tendsto_atTop.2 fun u ↦ ?_
    let left (j : PhysicalTerminalNativeMode n) : Grid 4 := Sum.elim (fun p ↦ p.1.1) (fun _ ↦ 0) j
    let right (j : PhysicalTerminalNativeMode n) : Grid 4 := Sum.elim (fun p ↦ p.1.2) (fun _ ↦ 0) j
    filter_upwards [eventually_ge_atTop (u.image left ∪ u.image right)] with s hs
    intro p hp
    rcases p with p | p
    · have h₁ := hs (Finset.mem_union_left _ (Finset.mem_image_of_mem left hp))
      have h₂ := hs (Finset.mem_union_right _ (Finset.mem_image_of_mem right hp))
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h₁,h₂⟩,Finset.mem_univ _⟩)
    · exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  have hD (a : Fin 2) : Tendsto (fun s : Finset (Grid 4) ↦ ∑ j ∈ S s, d a j x) atTop (𝓝 (D a x)) := by
    have h := (ContinuousMap.evalCLM ℝ x).continuous.continuousAt.tendsto.comp
      ((hasSum_physicalFourierDiagonalDensitySeries T w hw a).comp hS)
    refine h.congr fun s ↦ ?_
    change (∑ j ∈ S s, d a j) x = ∑ j ∈ S s, d a j x
    rw [ContinuousMap.sum_apply]
  have hU (j : J) : Tendsto (fun s : Finset (Grid 4) ↦ u s j) atTop (𝓝 (G j)) := by
    have h := (ContinuousMap.evalCLM ℂ x).continuous.continuousAt.tendsto.comp
      (hasSum_unitNativeGreenContinuous hm (F j) (hF j))
    refine h.congr fun s ↦ ?_
    change (∑ k ∈ s, c j k • unitTorusContinuousFourierMode k) x = u s j
    rw [ContinuousMap.sum_apply]
    rfl
  constructor
  · have hU' := tendsto_finset_sum (Finset.univ : Finset J) fun j _ ↦ ((hU j).norm).pow 2
    have hEq (s : Finset (Grid 4)) : (∑ j ∈ S s, d 0 j x) = ∑ j, ‖u s j‖^2 := by
      let Z (p : Grid 4 × Grid 4) := conj (torusOperatorModeFn 1 p.1 x)*torusOperatorModeFn 1 p.2 x
      change (∑ j ∈ ((s.product s).product Finset.univ).disjSum Finset.univ, d 0 j x) = _
      rw [Finset.sum_disj_sum]
      have hNoise (j : Fin n) : d 0 (Sum.inr j) x = 0 := by
        have hOne : (1 : Fin 2) ≠ 0 := by decide
        simp only [d,physicalFourierDiagonalDensityTerm,T,physicalTerminalNativeModeTest,Sum.elim_inr,
          canonicalTerminalNoiseComponent,hOne,if_false,ContinuousMap.zero_apply]
      simp only [hNoise,Finset.sum_const_zero,add_zero]
      calc
        _ = ∑ p ∈ s.product s, ∑ k : Bool, d 0 (Sum.inl (p,k)) x := Finset.sum_product _ _ _
        _ = ∑ p ∈ s.product s, (b p*Z p).re := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Fintype.sum_bool]
          change -(b p).im * modeComponentValue true (Z p) + (b p).re * modeComponentValue false (Z p) =
            (b p*Z p).re
          simp only [modeComponentValue,if_true,Bool.false_eq_true,if_false,Complex.mul_re]
          ring
        _ = _ := by
          unfold b
          simp only [Finset.sum_mul,Complex.re_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.re_sum]
          have hUV : (∑ p ∈ s.product s, (conj (c j p.1)*c j p.2)*Z p) = conj (u s j)*u s j := by
            unfold u
            rw [map_sum,Finset.sum_mul]
            calc
              _ = ∑ k ∈ s, ∑ l ∈ s, (conj (c j k)*c j l)*Z (k,l) := Finset.sum_product _ _ _
              _ = _ := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ ↦ by
                  simp only [Z,Prod.fst,Prod.snd,map_mul]
                  ring
          rw [hUV,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
    exact tendsto_nhds_unique (hD 0) (hU'.congr fun s ↦ (hEq s).symm)
  · have hEq (s : Finset (Grid 4)) : (∑ j ∈ S s, d 1 j x) = canonicalTerminalNoiseDirectionTest t x := by
      change (∑ j ∈ ((s.product s).product Finset.univ).disjSum Finset.univ, d 1 j x) = _
      rw [Finset.sum_disj_sum]
      have hV (p : (Grid 4 × Grid 4) × Bool) : d 1 (Sum.inl p) x = 0 := by
        have hZero : (0 : Fin 2) ≠ 1 := by decide
        simp only [d,physicalFourierDiagonalDensityTerm,T,physicalTerminalNativeModeTest,Sum.elim_inl,
          hZero,if_false,ContinuousMap.zero_apply]
      simp only [hV,Finset.sum_const_zero,zero_add,canonicalTerminalNoiseDirectionTest,
        ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (t j * canonicalTerminalNoiseWeight j) * physicalFourierComponentDiagonalFn
        (canonicalTerminalNoiseComponent j) x = _
      rw [physicalFourierComponentDiagonalFn_noise]
    exact tendsto_nhds_unique (hD 1) (tendsto_const_nhds.congr fun s ↦ (hEq s).symm)

end
end FixedMass
