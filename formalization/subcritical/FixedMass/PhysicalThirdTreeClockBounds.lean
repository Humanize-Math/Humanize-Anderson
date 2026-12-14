import FixedMass.PhysicalThirdTreeBounds
import FixedMass.PhysicalThirdTreeTransport
import FixedMass.PhysicalCumulantClock

/-! Weighted decay of the free third tree and its raw derivative when
observed at a later heat radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_physicalThirdTree_clockBounds {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r₀ : ℝ} (hr₀ : 0 < r₀) {s T : ℝ}, s < T →
      let R := Real.exp T*r₀
      let t := α*cutoffTime r₀ T
      let τ := cutoffTime r₀ s
      ordinaryCumulantNorm 3 R (physicalThirdTreeAtHeat t τ) +
        ordinaryCumulantNorm 3 R (physicalThirdTreeDerivativeAtHeat t τ) ≤ C*Real.exp (-2*(T-s)) := by
  obtain ⟨A,hA,hLocal⟩ := exists_physicalThirdTree_bounds hα
  obtain ⟨B,hB,hTransport⟩ := scaledCumulantNorm_heatTransport (L := 1) (n := 5) hα
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro r₀ hr₀ s T hsT R t τ
  let r := Real.exp s*r₀
  let tr := α*r^2
  let d := α*(R^2-r^2)
  have hr : 0 < r := mul_pos (Real.exp_pos _) hr₀
  have hrR : r < R := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hsT) hr₀
  have htr : 0 < tr := mul_pos hα (sq_pos_of_pos hr)
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have hτ : τ = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have ht : d+tr = t := by
    dsimp only [d,tr,t]
    rw [cutoffTime_eq_clockRadius_sq]
    change α*(R^2-r^2)+α*r^2 = α*R^2
    ring
  let F := physicalThirdTreeAtHeat tr (r^2)
  let G := physicalThirdTreeDerivativeAtHeat tr (r^2)
  have hc (μ : Fin 3 → Bool → Measure (Fin 5 → UnitTorus)) [∀ q f, IsFiniteMeasure (μ q f)] :
      Continuous (fun z ↦ ∑ q : Fin 3,
        (compactRelativeMeasureSmoothing4 1 tr (μ q false) (fun _ ↦ 1) z +
          compactRelativeMeasureSmoothing4 1 tr (μ q true) (fun _ ↦ 1) z)) := by
    apply continuous_finset_sum
    intro q hq
    exact (compactRelativeMeasureSmoothing4_continuous_constant htr _).add
      (compactRelativeMeasureSmoothing4_continuous_constant htr _)
  have hF : Continuous F := by
    letI (q : Fin 3) (f : Bool) : IsFiniteMeasure (taggedFreeThirdRaw4 (L := 1) (r^2) q f) :=
      taggedFreeThirdRaw4_isFiniteMeasure (r^2) q f
    exact hc (fun q f ↦ taggedFreeThirdRaw4 (r^2) q f)
  have hG : Continuous G := by
    letI (q : Fin 3) (f : Bool) : IsFiniteMeasure (taggedFreeThirdRawDerivative4 (L := 1) (r^2) q f) :=
      taggedFreeThirdRawDerivative4_isFiniteMeasure (sq_pos_of_pos hr) q f
    exact hc (fun q f ↦ taggedFreeThirdRawDerivative4 (r^2) q f)
  have hDecay : (R/r)^(4-2*(3:ℤ)) = Real.exp (-2*(T-s)) := by
    rw [clockRadius_div hr₀ s T]
    norm_num only [show (4-2*(3:ℤ)) = -2 by decide,zpow_neg,zpow_ofNat]
    rw [← Real.exp_nat_mul,← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hOne {J : (Fin 5 → UnitTorus) → ℂ} (hJ : Continuous J) :
      ordinaryCumulantNorm 3 R (compactRelativeSmoothing4 1 d J) ≤
        B*Real.exp (-2*(T-s))*ordinaryCumulantNorm 3 r J := by
    obtain ⟨S,hS⟩ := (isCompact_range hJ.norm).bddAbove
    have h := hTransport hr hrR (4-2*(3:ℤ)) J hJ.measurable (fun z ↦ hS (mem_range_self z))
    rw [hDecay] at h
    exact h
  have hFg : compactRelativeSmoothing4 1 d F = physicalThirdTreeAtHeat t τ := by
    rw [hτ,← ht]
    exact physicalThirdTreeAtHeat_transport htr hd
  have hGg : compactRelativeSmoothing4 1 d G = physicalThirdTreeDerivativeAtHeat t τ := by
    rw [hτ,← ht]
    exact physicalThirdTreeDerivativeAtHeat_transport htr hd (sq_pos_of_pos hr)
  rw [← hFg,← hGg]
  refine (add_le_add (hOne hF) (hOne hG)).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (hLocal hr) (mul_nonneg hB (Real.exp_pos _).le)).trans_eq (by ring)

end FixedMass
