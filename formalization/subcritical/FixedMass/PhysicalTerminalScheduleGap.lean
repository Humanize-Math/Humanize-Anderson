import FixedMass.PhysicalTerminalScheduleGeometry
import FixedMass.PhysicalValidPrefixGap
import FixedMass.InitialGap

/-! One fixed width gives all actual stage entry gaps and the final
gap at the original physical terminal radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalTerminalScheduleGapUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalScreeningGapAt_congr_radius {m δ r s : ℝ} (hm : 0 < m)
    {hr : 0 < r} {hs : 0 < s} (h : r = s) (U : UnitTorusOperator) :
    physicalScreeningGapAt m hm hr δ U ↔ physicalScreeningGapAt m hm hs δ U := by
  subst s
  rfl

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalTerminalSchedule_gap_width_ge {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (strength : ℝ),
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε, ∀ C : ℝ, |C| * (c*ε)^2 ≤ 1/8 →
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let Q := physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩
      let t (j : ℕ) := (j : ℝ)*Real.log a
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) h₀
      let init := clampedScreeningInitial hBclamp strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
      (∀ j ≤ n, ∀ p, physicalScreeningGapAt m hm (hr (t j)) (3*δ)
        ((physicalScreeningValidOnProduct hm init (Q j)).operator p)) ∧
      (∀ p, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
        ((physicalScreeningValidOnProduct hm init q).operator p)) := by
  have hδGap : 3*δ ≤ 2 := by linarith
  obtain ⟨B₀,hB₀,hGap⟩ := exists_physicalScreeningValidPrefix_entry_gap_width_ge hm hδ hδGap
  let B₁ := max B₀ 16
  have hB₁ : 16 ≤ B₁ := le_max_right _ _
  refine ⟨B₁,hB₁,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp hc ha hα hBclamp hStep hSize strength
  have hB : B₀ ≤ B := (le_max_left _ _).trans hBwidth
  have hB' : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₁.trans hBwidth)
  filter_upwards [eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB' hStep] with ε hGeo
  intro hε C hTerm r₀ rFinal h₀ n q Q t hr init
  let r (s : ℝ) := Real.exp s*r₀
  obtain ⟨hrF,hrS,_,hF,hπ,hWidth,_,_,_,hn,_,_,_,_,_,hRatio,_⟩ := hGeo hε
  have hInit (ω : Ω) : physicalScreeningGapAt m hm h₀ (3*δ) (init.operator ω) := by
    rw [show init.operator ω = initialEffectivePotential Bclamp strength ε C (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hBclamp strength ε C (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hBclamp hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hRad (j : ℕ) : r (t j) = screeningRadius r₀ a j := by
    dsimp only [r,t,screeningRadius]
    rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans ha),mul_comm]
  have hEntry (j : ℕ) (hj : j ≤ n) (p : Ω × (Fin j → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm (hr (t j)) (3*δ) ((physicalScreeningValidOnProduct hm init (Q j)).operator p) := by
    have hh := hGap (B := B) hB h₀ ha hrF hStep hF hπ hWidth init hInit j hj p
    change physicalScreeningGapAt m hm (hr (t j)) (3*δ)
      ((physicalScreeningValidOnProduct hm init (physicalScreeningPrefixes q _ j)).operator p)
    rw [physicalScreeningPrefixes_of_le q _ hj]
    exact (physicalScreeningGapAt_congr_radius hm (hRad j) _).mpr hh
  refine ⟨hEntry,?_⟩
  intro p
  have hEq : Q n = q := by
    dsimp only [Q]
    rw [physicalScreeningPrefixes_of_le q _ le_rfl]
    funext j
    exact congrArg q (Fin.ext rfl)
  have hE := hEntry n le_rfl p
  rw [hEq] at hE
  have hrL : r (t n) ≤ rFinal :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn) h₀.le).trans_eq hrS
  have hrU : rFinal^2 ≤ (1+δ/2)*(r (t n))^2 := by
    have hh := hRatio n le_rfl
    change (r (if n=n then terminalPhysicalClock c ε else t (n+1)))^2 ≤ (1+δ/2)*(r (t n))^2 at hh
    change r (terminalPhysicalClock c ε) = rFinal at hrS
    have hEnd : (if n=n then terminalPhysicalClock c ε else t (n+1)) = terminalPhysicalClock c ε :=
      if_pos rfl
    exact (congrArg (·^2) ((congrArg r hEnd).trans hrS)).ge.trans hh
  exact physicalScreeningGapAt_between hm (hr (t n)) (terminalPhysicalRadius_pos ε) hδ hrL hrU _ hE

end FixedMass
