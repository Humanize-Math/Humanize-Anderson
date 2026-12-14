import FixedMass.PhysicalCoupledCountedRadii
import FixedMass.PhysicalCoupledMarkedPrefixGap
import FixedMass.PhysicalLocalizedActivationScore

/-! Every reweighted fixed-centre history through the earlier stages
has the manuscript's geometric gap at the current stage. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass

namespace FixedMass
noncomputable section

local instance physicalCoupledCountedPrefixGap_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem localizedGaussianScreeningInitial_initial_gap
    {m B strength ε c C δ : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hδ : δ ≤ 1/4) (hBsmall : B*c^2 ≤ 1/8)
    (hC : |C| * (c*ε)^2 ≤ 1/8) (ξ d : C(UnitTorus, ℂ)) (t : ℝ) :
    physicalScreeningGapAt m hm (mul_pos hc hε) (3*δ)
      ((localizedGaussianScreeningInitial hB strength ε C ξ d).operator t) := by
  have h := physicalScreeningGapAt_of_initial_clamp (strength := strength) hm hB hε hc hδ hBsmall hC
    (ξ+(t : ℂ) • d)
  change physicalScreeningGapAt m hm (mul_pos hc hε) (3*δ)
    ((clampedScreeningInitial hB strength ε C (fun u : ℝ ↦ ξ+(u : ℂ) • d) _).operator t)
  rw [clampedScreeningInitial_operator_eq]
  exact h

set_option maxHeartbeats 1300000 in
theorem exists_geometricCountedCoupled_prefix_gap_width_ge {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδSmall : δ ≤ 1/4) :
    ∃ B₀ > 0, ∀ {B strength ε c C a r Bscreen : ℝ}
      (hBwidth : B₀ ≤ Bscreen)
      (hB : 0 ≤ B) (hε : 0 < ε) (hc : 0 < c) (ha : 1 < a) (hFinal : c*ε ≤ r),
      B*c^2 ≤ 1/8 → |C| * (c*ε)^2 ≤ 1/8 →
      a^2 ≤ 1+δ/2 → r ≤ 1 → 2*Real.pi*r ≤ 1 → Bscreen*r ≤ 1 →
      let r₀ := c*ε
      let Q := geometricScreeningSteps (rFinal := r) (mul_pos hc hε) ha Bscreen δ
      ∀ {n : ℕ} (i : Fin (screeningCount r₀ a r)) (hi : i.val = n)
        (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ j, Fin (k₀ j) → UnitTorus) (loc₁ : ∀ j, Fin (k₁ j) → UnitTorus)
        (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
        (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
        (hProj : ∀ s, (proj s).radius = s.radius) (ξ d : C(UnitTorus, ℂ)),
      let q (j : Fin (n+1)) := Q ⟨j.val, j.isLt.trans_le (by
        change n+1 ≤ screeningCount r₀ a r
        omega)⟩
      let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R).map proj
      let U := localizedGaussianScreeningInitial hB strength ε C ξ d
      ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
        physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos (q (Fin.last n)).delta
          ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) := by
  have hδ₂ : 3*δ ≤ 2 := by linarith
  obtain ⟨B₀,hB₀,hGeom⟩ := exists_geometricScreeningLocationMarked_prefix_gap_between_width_ge hm hδ hδ₂
  refine ⟨B₀,hB₀,?_⟩
  intro B strength ε c C a r Bscreen hBS hB hε hc ha hFinal hSmall hCounter haδ hr₁ hr₂ hWidth r₀ Q
    n i hi k₀ k₁ loc₀ loc₁ z A R proj hProj ξ d q ss U t u hu
  subst n
  obtain ⟨hN,hRadius⟩ := physicalCountedCoupledPrefix_location_radii k₀ k₁ q loc₀ loc₁ z A R proj hProj
  have hN' : ss.length ≤ screeningCount r₀ a r := hN.trans_le i.isLt.le
  have hR (j : Fin ss.length) : (ss.get j).radius = Q (Fin.castLE hN' j) :=
    (hRadius j).trans (congrArg Q (Fin.ext rfl))
  have hInit : physicalScreeningGapAt m hm (mul_pos hc hε) (3*δ) (U.operator t) :=
    localizedGaussianScreeningInitial_initial_gap hm hB hε hc hδSmall hSmall hCounter ξ d t
  have hRScale : (q (Fin.last i.val)).radius = screeningRadius r₀ a ss.length.succ := by
    change screeningRadius r₀ a (i.val+1) = _
    rw [hN]
  have hRStep : screeningRadius r₀ a ss.length ≤ (q (Fin.last i.val)).radius := by
    rw [hRScale]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (Nat.le_succ _)) (mul_pos hc hε).le
  exact hGeom hBS (mul_pos hc hε) ha hFinal haδ hr₁ hr₂ hWidth U t hInit ss hN' u hu hR
    (q (Fin.last i.val)).radius_pos hRStep hRScale.le

set_option maxHeartbeats 1300000 in
theorem exists_geometricCountedCoupled_prefix_gap {m δ : ℝ} (hm : 0 < m)
    (hδ : 0 < δ) (hδSmall : δ ≤ 1/4) :
    ∃ Bscreen > 0, ∀ {B strength ε c C a r : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε) (hc : 0 < c) (ha : 1 < a) (hFinal : c*ε ≤ r),
      B*c^2 ≤ 1/8 → |C| * (c*ε)^2 ≤ 1/8 →
      a^2 ≤ 1+δ/2 → r ≤ 1 → 2*Real.pi*r ≤ 1 → Bscreen*r ≤ 1 →
      let r₀ := c*ε
      let Q := geometricScreeningSteps (rFinal := r) (mul_pos hc hε) ha Bscreen δ
      ∀ {n : ℕ} (i : Fin (screeningCount r₀ a r)) (hi : i.val = n)
        (k₀ k₁ : Fin (n+1) → ℕ) (loc₀ : ∀ j, Fin (k₀ j) → UnitTorus) (loc₁ : ∀ j, Fin (k₁ j) → UnitTorus)
        (z : UnitTorus) (A : Set UnitTorus) (R : ℝ)
        (proj : PhysicalCoupledLocationStage → ScreeningLocationStage)
        (hProj : ∀ s, (proj s).radius = s.radius) (ξ d : C(UnitTorus, ℂ)),
      let q (j : Fin (n+1)) := Q ⟨j.val, j.isLt.trans_le (by
        change n+1 ≤ screeningCount r₀ a r
        omega)⟩
      let ss := (physicalCountedCoupledPrefix k₀ k₁ q loc₀ loc₁ z A R).map proj
      let U := localizedGaussianScreeningInitial hB strength ε C ξ d
      ∀ t (u : ScreeningLocationMarks ss), screeningLocationAllMarksInUnitInterval ss u →
        physicalScreeningGapAt m hm (q (Fin.last n)).radius_pos (q (Fin.last n)).delta
          ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) := by
  obtain ⟨Bscreen,hBS,h⟩ := exists_geometricCountedCoupled_prefix_gap_width_ge hm hδ hδSmall
  refine ⟨Bscreen,hBS,?_⟩
  intro B strength ε c C a r hB hε hc ha hFinal
  exact h (Bscreen := Bscreen) le_rfl hB hε hc ha hFinal

end
end FixedMass
