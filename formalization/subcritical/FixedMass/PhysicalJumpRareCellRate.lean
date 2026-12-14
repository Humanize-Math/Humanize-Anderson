import FixedMass.PhysicalJumpCellDecomposition
import FixedMass.NonlinearRareSupportMoments

/-! The activation estimate on the actual prefix gives the
exponentially rare support of each full-path source cell. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalJumpCellSupportEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (z : UnitTorus) : Set (Ω × (Fin (n+1) → UnitTorusCandidate)) :=
  {p | ∃ x ∈ Metric.closedBall z ((q (Fin.last n)).radius/2),
    x ∈ tsupport (physicalScreeningLastJump m hm U q p)}

theorem physicalJump_restrictValue_eq_zero_away_cellSupportEvent
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    (z : UnitTorus) (S : Set UnitTorus) (hS : MeasurableSet S)
    (hSub : S ⊆ Metric.closedBall z ((q (Fin.last n)).radius/2))
    (p : Ω × (Fin (n+1) → UnitTorusCandidate))
    (hp : p ∉ physicalJumpCellSupportEvent m hm U q z) :
    ((physicalScreeningLastJumpSection m hm U q).restrictValue S hS).operator p = 0 := by
  apply ScreeningPotentialSection.restrictValue_operator_eq_zero_of_eq_zero_on
  intro x hx
  rw [physicalScreeningLastJumpSection_value]
  by_contra hn
  apply hp
  exact ⟨x,hSub hx,(subset_tsupport (physicalScreeningLastJump m hm U q p))
    (show x ∈ Function.support (physicalScreeningLastJump m hm U q p) from hn)⟩

set_option maxHeartbeats 850000 in
theorem measureReal_physicalJumpCellSupportEvent_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (q : Fin (n+1) → ScreeningRadius)
    {L B d : ℝ} (hL : 1 ≤ L) (hB : 16 ≤ B) (hd : 0 < d) (z : UnitTorus)
    (hWidth : (q (Fin.last n)).width = B*(q (Fin.last n)).radius)
    (hSmall : (q (Fin.last n)).width ≤ 8) (hδ : 0 < (q (Fin.last n)).delta)
    (hRare : let Q := q (Fin.last n)
      ∀ x ∈ Metric.closedBall z (Q.radius+Q.centreReach),
        physicalScreeningProductLaw P L (q ∘ Fin.castSucc)
          {ω | screeningEnergy m hm Q (physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc))
            ω x < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(d*L)))) :
    (physicalScreeningProductLaw P L q).real (physicalJumpCellSupportEvent m hm U q z) ≤
      ((2*(1+2*B))^4*(4/d)^2+1)*Real.exp (-((min (d/2) 1)*L)) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let c := min (d/2) 1
  let W := (2*(1+2*B))^4
  have hw : 0 ≤ W := by dsimp only [W]; positivity
  have hA := measure_physicalScreeningLastJump_support_cell_le P m hm U q L B z
    (ENNReal.ofReal (Real.exp (-(d*L)))) hB hWidth hSmall hδ hRare
  change (physicalScreeningProductLaw P L q) (physicalJumpCellSupportEvent m hm U q z) ≤ _ at hA
  have hNe : ENNReal.ofReal (W*L^2)*ENNReal.ofReal (Real.exp (-(d*L))) +
      ENNReal.ofReal (Real.exp (-((B/8)^4*L^2))) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  have hE := ENNReal.toReal_mono hNe hA
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hE
  have hD : Real.exp (-(d*L/2)) ≤ (4/d)^2/(L^2) := by
    refine (exp_neg_mul_le_nat_ratio_pow (show 0 < d*L/2 by positivity) (p := 2) (by decide)).trans_eq ?_
    push_cast
    field_simp [hd.ne',hL₀.ne'] <;> ring
  have hD' : L^2*Real.exp (-(d*L)) ≤ (4/d)^2*Real.exp (-(c*L)) := by
    rw [show -(d*L) = -(d*L/2)+ -(d*L/2) by ring,Real.exp_add]
    have hExp : Real.exp (-(d*L/2)) ≤ Real.exp (-(c*L)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (show c ≤ d/2 from min_le_left _ _) hL₀.le
      linarith only [h]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hD hExp (Real.exp_nonneg _) (by positivity)) (sq_nonneg _)).trans_eq ?_
    field_simp [hL₀.ne'] <;> ring
  have hB' : Real.exp (-((B/8)^4*L^2)) ≤ Real.exp (-(c*L)) := by
    apply Real.exp_le_exp.mpr
    have hB₀ : 1 ≤ B/8 := by linarith only [hB]
    have hPow : 1 ≤ (B/8)^4 := one_le_pow₀ hB₀
    have hC₁ : c ≤ 1 := min_le_right _ _
    have hCL : c*L ≤ L := (mul_le_mul_of_nonneg_right hC₁ hL₀.le).trans_eq (one_mul L)
    have hL₂ : L ≤ L^2 := by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hL hL₀.le
    have hMult := mul_le_mul_of_nonneg_right hPow (sq_nonneg L)
    linarith only [hCL,hL₂,hMult]
  refine hE.trans ?_
  change W*L^2*Real.exp (-(d*L)) + _ ≤ (W*(4/d)^2+1)*Real.exp (-(c*L))
  rw [mul_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_left hD' hw) hB').trans_eq (by ring)

end FixedMass
