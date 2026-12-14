import FixedMass.RareCenteredPhysicalPairing
import FixedMass.RareCorrectionOrder
import FixedMass.PhysicalKernelCellPairing

/-! A positive-time difference quotient plus the free correction is an
exact approximant to the normalized regularized heat probe. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareCenteredUnitCutoffProbe (L : ℝ) [Fact (0 < L)] {m τ s : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hs : 0 < s) (x : Coordinates 4) : EuclideanRealL2 :=
  let hr := inv_pos.mpr (Fact.out : 0 < L)
  let ht := mul_pos (pow_pos hr 2) hs
  rareCenteredUnitRealification L (((L⁻¹^4 : ℝ):ℂ) •
    rarePhysicalCutoffHeatProbe hm hτ ht (torusProjection4 1 (L⁻¹ • x)))

private theorem centeredRealification_real_smul (L : ℝ) [Fact (0 < L)] (c : ℝ) (f : UnitTorusL2) :
    rareCenteredUnitRealification L ((c:ℂ) • f) = c • rareCenteredUnitRealification L f := by
  change rareCenteredUnitRealification L (c • f) = _
  rw [map_smul]

private theorem physicalHeatVector_time_congr {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : t = u)
    (x : UnitTorus) : physicalHeatVector ht x = physicalHeatVector hu x := by subst u; rfl

set_option maxHeartbeats 2600000 in
theorem norm_rareCenteredUnitCutoffProbe_sub_approximant (L : ℝ) [Fact (0 < L)] {m τ s d : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (hs : 0 < s) (hd : 0 < d) (x : Coordinates 4) :
    let r := L⁻¹
    let H := rareCenteredUnitHeatVector L hs x
    let H' := rareCenteredUnitHeatVector L (add_pos hs hd) x
    let A := rareCenteredRealize (rareTorusCorrection L (m/L^2) (L^2*τ)
      (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L))) (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ))
    let Ap := (m*r^2) • H+d⁻¹ • (H-H')+A H
    ‖rareCenteredUnitCutoffProbe L hm hτ hs x-Ap‖ ≤
      (16*d/s^2)*(r^2*‖physicalHeatVector (half_pos
        (mul_pos (pow_pos (inv_pos.mpr (Fact.out : 0 < L)) 2) hs)) (torusProjection4 1 (r • x))‖) := by
  intro r H H' A Ap
  have hL : 0 < L := Fact.out
  have hr : 0 < r := inv_pos.mpr hL
  let t := r^2*s
  let a := r^2*d
  let ht : 0 < t := mul_pos (pow_pos hr 2) hs
  let ha : 0 < a := mul_pos (pow_pos hr 2) hd
  let x₀ := torusProjection4 1 (r • x)
  let G := physicalHeatVector ht x₀
  let G' := physicalHeatVector (add_pos ha ht) x₀
  let T := rareTorusRescaling L
  let R := Complex.reCLM.compLpL 2 (volume : Measure (PAMTorus L))
  let C := rareTorusCorrection L (m/L^2) (L^2*τ) (div_pos hm (sq_pos_of_pos hL))
    (mul_pos (sq_pos_of_pos hL) hτ)
  have haEq : a+t = r^2*(s+d) := by dsimp only [a,t]; ring
  have hH' : H' = rareCenteredUnitRealification L (((r^2:ℝ):ℂ) • G') := by
    change rareCenteredUnitRealification L (((r^2:ℝ):ℂ) • physicalHeatVector _ x₀) = _
    rw [physicalHeatVector_time_congr _ (add_pos ha ht) haEq.symm]
  have hReal : unitTorusL2Conjugation (((r^2:ℝ):ℂ) • G) = (((r^2:ℝ):ℂ) • G) := by
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,physicalHeatVector_conjugation_eq]
  have hComm : A H = rareCenteredUnitRealification L (((r^4:ℝ):ℂ) • freeCorrection m τ hm hτ G) := by
    change rareCenteredRealize C (rareCenteredUnitRealification L (((r^2:ℝ):ℂ) • G)) = _
    rw [rareCenteredUnitRealification_apply_realize L C _ hReal]
    change centeredTorusL2Embedding L (R (C (T (((r^2:ℝ):ℂ) • G)))) =
      centeredTorusL2Embedding L (R (T (((r^4:ℝ):ℂ) • freeCorrection m τ hm hτ G)))
    congr 2
    rw [map_smul,map_smul,show C (T G) = ((((L^2)⁻¹:ℝ):ℂ) • T (freeCorrection m τ hm hτ G)) from
      rareTorusCorrection_rescale L hm hτ G,smul_smul,← Complex.ofReal_mul]
    congr 2
    dsimp only [r]
    field_simp [hL.ne'] <;> ring
  have hMass : (((r^4:ℝ):ℂ) • ((m:ℂ) • G) : UnitTorusL2) =
      (((m*r^2:ℝ):ℂ) • (((r^2:ℝ):ℂ) • G)) := by
    simp only [smul_smul,← Complex.ofReal_mul]
    congr 2
    ring
  have hDiff : (((r^4:ℝ):ℂ) • physicalHeatDifference ht ha x₀ : UnitTorusL2) =
      ((d⁻¹:ℝ):ℂ) • ((((r^2:ℝ):ℂ) • G)-(((r^2:ℝ):ℂ) • G')) := by
    rw [← smul_sub]
    change ((r^4:ℝ):ℂ) • ((a⁻¹:ℂ) • (G-G')) = _
    simp only [smul_smul,← Complex.ofReal_mul]
    congr 2
    dsimp only [a]
    field_simp [hr.ne',hd.ne'] <;> ring
  have hAp : rareCenteredUnitRealification L (((r^4:ℝ):ℂ) • regularizedHeatDifference m τ hm hτ ht ha x₀) = Ap := by
    change rareCenteredUnitRealification L (((r^4:ℝ):ℂ) •
      (((m:ℂ) • G+physicalHeatDifference ht ha x₀)+freeCorrection m τ hm hτ G)) = _
    rw [smul_add,smul_add,map_add,map_add,hMass,hDiff,centeredRealification_real_smul L (m*r^2),
      centeredRealification_real_smul L d⁻¹,map_sub,← hH',← hComm] <;> rfl
  change ‖rareCenteredUnitRealification L (((r^4:ℝ):ℂ) • rarePhysicalCutoffHeatProbe hm hτ ht x₀)-Ap‖ ≤ _
  rw [← hAp,← map_sub,← smul_sub]
  refine (rareCenteredUnitRealification_norm_le L _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hr.le 4)]
  have he := norm_regularizedFree_physicalHeatDomain_sub_difference hm hτ ht ha x₀
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg hr.le 4)).trans_eq
  dsimp only [a,t]
  have hR : r^4*(16*(r^2*d)/(r^2*s)^2) = (16*d/s^2)*r^2 := by
    field_simp [hr.ne',hs.ne'] <;> ring
  rw [← mul_assoc,hR,mul_assoc]

end FixedMass
