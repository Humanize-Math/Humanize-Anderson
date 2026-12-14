import FixedMass.PhysicalNonlinearEarlyPointPullback
import FixedMass.PhysicalRoughWindowPoly
import FixedMass.PhysicalRoughPolyGeometry
import FixedMass.PhysicalRoughWindowGeometry
import FixedMass.RareRayleighScales

/-! The rough window tests at retained cuts have the same probabilities
on the prefix and on the full marked candidate product. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

theorem ae_physicalScreeningGapAt_nested_prefix_view
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ ρ L : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (U₀ : ScreeningPotentialSection Ω) {N H cut : ℕ} (q : Fin N → ScreeningRadius)
    (hHead : H ≤ N) (hCut : cut ≤ H) :
    let q₀ := q ∘ Fin.castLE hHead
    let V := physicalScreeningOnSchedulePrefix m hm U₀ q (hCut.trans hHead)
    let V' := physicalScreeningOnSchedulePrefix m hm U₀ q₀ hCut
    (∀ᵐ w ∂(physicalScreeningProductLaw P L q₀), physicalScreeningGapAt m hm hρ δ (V'.operator w)) →
    ∀ᵐ w ∂(physicalScreeningProductLaw P L q), physicalScreeningGapAt m hm hρ δ (V.operator w) := by
  intro q₀ V V' h
  have hView := measurePreserving_screeningPrefixView P L hHead q
  filter_upwards [hView.quasiMeasurePreserving.ae h] with w hw
  have he : V.operator w = V'.operator (screeningPrefixView hHead w) := by
    change (physicalScreeningOnSchedulePrefix m hm U₀ q (hCut.trans hHead)).operator w =
      (physicalScreeningOnSchedulePrefix m hm U₀ q₀ hCut).operator (screeningPrefixView hHead w)
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator]
    exact (physicalScreeningPrefixOperator_comp_prefix hHead hCut hm U₀ q w).symm
  rwa [he]

theorem measure_physicalScreeningRoughCell_square_sum_gt_prefix_view
    {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m α ρ L : ℝ} (hm : 0 < m) (hα : 0 < α) (hρ : 0 < ρ)
    (U₀ : ScreeningPotentialSection Ω) {N H cut : ℕ} (q : Fin N → ScreeningRadius)
    (hHead : H ≤ N) (hCut : cut ≤ H) (z : I → UnitTorus) (J : Finset I) (C : ℝ) :
    let q₀ := q ∘ Fin.castLE hHead
    let V := physicalScreeningOnSchedulePrefix m hm U₀ q (hCut.trans hHead)
    let V' := physicalScreeningOnSchedulePrefix m hm U₀ q₀ hCut
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L q₀
    μ {w | C < ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ V (z i) w)^2} =
      ν {w | C < ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ V' (z i) w)^2} := by
  intro q₀ V V' μ ν
  let view := screeningPrefixView (Ω := Ω) hHead
  have hOp (p : Ω × (Fin N → UnitTorusCandidate)) :
      V.operator p = V'.operator (view p) := by
    change (physicalScreeningOnSchedulePrefix m hm U₀ q (hCut.trans hHead)).operator p =
      (physicalScreeningOnSchedulePrefix m hm U₀ q₀ hCut).operator (view p)
    rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator]
    exact (physicalScreeningPrefixOperator_comp_prefix hHead hCut hm U₀ q p).symm
  have hCell (p : Ω × (Fin N → UnitTorusCandidate)) (i : I) :
      physicalScreeningRoughCell hm hα hρ V (z i) p =
        physicalScreeningRoughCell hm hα hρ V' (z i) (view p) := by
    unfold physicalScreeningRoughCell
    rw [hOp]
  let E' : Set (Ω × (Fin H → UnitTorusCandidate)) :=
    {w | C < ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ V' (z i) w)^2}
  have hE : {w | C < ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ V (z i) w)^2} = view ⁻¹' E' := by
    ext p
    have hSum := Finset.sum_congr (rfl : J=J) (fun i _ ↦ congrArg (·^2) (hCell p i))
    simp only [E',Set.mem_setOf_eq,Set.mem_preimage,hSum]
  rw [hE]
  exact (measurePreserving_screeningPrefixView P L hHead q).measure_preimage
    (measurableSet_physicalScreeningRoughCell_square_sum_gt hm hα hρ V' z J C).nullMeasurableSet

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem physicalRare_rough_windows_lift_from_actual_prefix
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m α cost Cwin : ℝ} (hm : 0 < m) (hα : 0 < α) (d : RareRayleighScales)
    {N H : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius) (hHead : ∀ n, H n ≤ N n)
    (cut : ℕ → ℕ → ℕ) (hCut : ∀ j n, cut j n ≤ H n)
    (ell : ℕ → ℝ) (U₀ : ℕ → ScreeningPotentialSection Ω) (grid : ℕ → ℕ → ℕ) :
    let q₀ (n : ℕ) := q n ∘ Fin.castLE (hHead n)
    let μ (n : ℕ) := physicalScreeningProductLaw P (ell n) (q n)
    let ν (n : ℕ) := physicalScreeningProductLaw P (ell n) (q₀ n)
    let U (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) ((hCut j n).trans (hHead n))
    let U' (j n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q₀ n) (hCut j n)
    let r (n : ℕ) := (d.L n)⁻¹
    let ρ (j n : ℕ) := Real.sqrt (d.τ j n)
    let hρ (j n : ℕ) := Real.sqrt_pos.2 (d.hτ₀ j n)
    let BadWin (j K n : ℕ) : Set (Ω × (Fin (N n) → UnitTorusCandidate)) :=
      {w | Cwin*(physicalRoughPolyLog (d.η j) K)^4 <
        ∑ i ∈ physicalRoughWindowCells (grid j n) 0 (r n) (ρ j n) K,
          (physicalScreeningRoughCell hm hα (hρ j n) (U j n) (unitCoarseGridCentre (grid j n) i) w)^2}
    let BadPre (j K n : ℕ) : Set (Ω × (Fin (H n) → UnitTorusCandidate)) :=
      {w | Cwin*(physicalRoughPolyLog (d.η j) K)^4 <
        ∑ i ∈ physicalRoughWindowCells (grid j n) 0 (r n) (ρ j n) K,
          (physicalScreeningRoughCell hm hα (hρ j n) (U' j n) (unitCoarseGridCentre (grid j n) i) w)^2}
    (∀ j K, ∃ b > cost, ∀ᶠ n in atTop, ν n (BadPre j K n) ≤ ENNReal.ofReal (Real.exp (-b*ell n))) →
    ∀ j K, ∃ b > cost, ∀ᶠ n in atTop, μ n (BadWin j K n) ≤ ENNReal.ofReal (Real.exp (-b*ell n)) := by
  intro q₀ μ ν U U' r ρ hρ BadWin BadPre hBad j K
  obtain ⟨b,hb,hbEv⟩ := hBad j K
  refine ⟨b,hb,?_⟩
  filter_upwards [hbEv] with n hn
  have hEq : μ n (BadWin j K n) = ν n (BadPre j K n) :=
    measure_physicalScreeningRoughCell_square_sum_gt_prefix_view hm hα (hρ j n) (U₀ n) (q n)
      (hHead n) (hCut j n) (unitCoarseGridCentre (grid j n))
      (physicalRoughWindowCells (grid j n) 0 (r n) (ρ j n) K) (Cwin*(physicalRoughPolyLog (d.η j) K)^4)
  exact hEq.le.trans hn

end FixedMass

