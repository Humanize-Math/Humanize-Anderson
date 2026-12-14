import FixedMass.PhysicalTerminalShootingContinuity
import FixedMass.PhysicalMeanPieceContinuity

/-! The two radii used in ordinary weak continuation have comparable
size and the actual unmodified prefix gap. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalShootingIntervalGeometryUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalTerminalShooting_interval_geometry {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (strength : ℝ),
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let L := logCutoff ε
      let n := screeningCount r₀ a rFinal
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let t (i : ℕ) (u : ℝ) := s i+(s (i+1)-s i)*u
      let r (i : ℕ) (u : ℝ) := r₀*Real.exp (t i u)
      let hr (i : ℕ) (u : ℝ) : 0 < r i u := mul_pos h₀ (Real.exp_pos _)
      (∀ i ≤ n, ∀ u ∈ Icc (0:ℝ) 1, r i u ≤ 2*r i 0 ∧ r i u ≤ 1 ∧
        2*Real.pi*r i u ≤ 1 ∧ 4*(α*(r i u)^2) ≤ 1) ∧
      ∀ C : ℝ, |C| * r₀^2 ≤ 1/8 → ∀ i (hi : i ≤ n), ∀ u ∈ Icc (0:ℝ) 1,
        let q₀ := q ∘ Fin.castLE hi
        let μ := physicalScreeningProductLaw P L q₀
        let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hBclamp strength ε C
          (φ.sample W ε) (φ.measurable_sample W ε)) q₀
        ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (hr i 0) δ (U.operator p) ∧
          physicalScreeningGapAt m hm (hr i u) δ (U.operator p) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp hc ha hα hBclamp hStep hSize strength
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 16).trans (hB₀.trans hBwidth)
  filter_upwards [hGap hBwidth φ W hc ha hα hBclamp hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB hStep,
    eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB hStep] with ε hGap' hGeo hClock
  intro hε r₀ rFinal h₀ L n q s t r hr
  obtain ⟨_,_,_,hFinal,hπ,_,hTime,_,_,_,_,_,_,_,_,_,_⟩ := hGeo hε
  obtain ⟨hs,hZero,hEnd,hPrefix,hR,_,_,hRatio⟩ := hClock hε
  let R (w : ℝ) := Real.exp w*r₀
  have hR₀ (w : ℝ) : 0 < R w := mul_pos (Real.exp_pos _) h₀
  have hM : Monotone R := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h₀.le
  have ht (i : ℕ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : t i u ∈ Icc (s i) (s (i+1)) := by
    have hSpeed := sub_nonneg.mpr (hs (Nat.le_succ i))
    have h₀ := mul_nonneg hSpeed hu.1
    have h₁ := mul_le_of_le_one_right hSpeed hu.2
    exact ⟨by dsimp only [t]; linarith only [h₀],by dsimp only [t]; linarith only [h₁]⟩
  have hrR (i : ℕ) (u : ℝ) : r i u = R (t i u) := mul_comm _ _
  have hStart (i : ℕ) : r i 0 = R (s i) := by rw [hrR]; simp only [t,mul_zero,add_zero]
  have hBetween (i : ℕ) (hi : i ≤ n) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      r i 0 ≤ r i u ∧ r i u ≤ rFinal ∧ (r i u)^2 ≤ (1+δ/2)*(r i 0)^2 := by
    have hTU := ht i u hu
    rw [hStart,hrR]
    exact ⟨hM hTU.1,((hM (hTU.2.trans (hs (Nat.succ_le_succ hi)))).trans_eq hR),
      (pow_le_pow_left₀ (hR₀ _).le (hM hTU.2) 2).trans (hRatio i hi)⟩
  constructor
  · intro i hi u hu
    obtain ⟨hLo,hHi,hSq⟩ := hBetween i hi u hu
    have hComp : r i u ≤ 2*r i 0 := by
      apply (sq_le_sq₀ (hr i u).le (by positivity)).mp
      have h := mul_le_mul_of_nonneg_right (by linarith only [hδsmall] : 1+δ/2 ≤ 4) (sq_nonneg (r i 0))
      exact (hSq.trans h).trans_eq (by ring)
    exact ⟨hComp,hHi.trans hFinal,(mul_le_mul_of_nonneg_left hHi (by positivity)).trans hπ,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i u).le hHi 2) hα.le)
        (by norm_num)).trans hTime⟩
  · intro C hC i hi u hu q₀ μ U
    let init := clampedScreeningInitial hBclamp strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let Q := physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩
    have hQ : Q i = q₀ := physicalScreeningPrefixes_of_le q _ hi
    have hR₁ : r i 0 = R ((i:ℝ)*Real.log a) := (hStart i).trans (congrArg R (hPrefix i hi))
    have hE (p : Ω × (Fin i → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (hr i 0) (3*δ) ((physicalScreeningValidOnProduct hm init q₀).operator p) := by
      have h := (hGap' hε C hC).1 i hi p
      change physicalScreeningGapAt m hm (hR₀ ((i:ℝ)*Real.log a)) (3*δ)
        ((physicalScreeningValidOnProduct hm init (Q i)).operator p) at h
      rw [hQ] at h
      exact (physicalScreeningGapAt_congr_radius hm hR₁ _).mpr h
    obtain ⟨hLo,_,hSq⟩ := hBetween i hi u hu
    have hG (w : ℝ) (hLo' : r i 0 ≤ r i w) (hSq' : (r i w)^2 ≤ (1+δ/2)*(r i 0)^2)
        (p : Ω × (Fin i → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm (hr i w) δ ((physicalScreeningValidOnProduct hm init q₀).operator p) :=
      physicalScreeningGapAt_between hm (hr i 0) (hr i w) hδ hLo' hSq' _ (hE p)
    have hG₀ := physicalScreeningGapAt_raw_ae_of_valid (P := P) L m hm q₀ init (hr i 0)
      (hG 0 le_rfl (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hδ])))
    have hG₁ := physicalScreeningGapAt_raw_ae_of_valid (P := P) L m hm q₀ init (hr i u) (hG u hLo hSq)
    exact hG₀.and hG₁

end FixedMass
