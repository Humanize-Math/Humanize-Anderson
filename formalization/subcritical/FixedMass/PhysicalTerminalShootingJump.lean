import FixedMass.PhysicalTerminalShootingContinuity
import FixedMass.PhysicalCountertermJumpBudget

/-! The sum of the actual inserted mean variations fits the
counterterm shooting budget on the common physical schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalShootingJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_eventually_physicalTerminalShooting_jump_width_ge {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ K : ℝ, 16 ≤ B₀ ∧ 0 ≤ K ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α Bclamp rate strength A : ℝ} (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate)
      (hStrength : 0 < strength) (hA : 0 < A),
      ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r₀ := c*ε
      let rFinal := terminalPhysicalRadius ε
      let h₀ := mul_pos hc hε
      let n := screeningCount r₀ a rFinal
      let L := logCutoff ε
      let q := geometricScreeningSteps (rFinal := rFinal) h₀ ha B δ
      let s := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
      let D := K*(((2*(1+2*B))^4*L^2)*Real.exp (-(rate*L))+Real.exp (-((B/8)^4*L^2)))
      0 ≤ D ∧ ((2*n+1 : ℕ):ℝ)*D < (A*(coupling strength ε)^2)/2 ∧
      ∀ C : ℝ, |C| * r₀^2 ≤ 1/8 → ∀ j (hj : j < n),
        let q₀ := q ∘ Fin.castLE hj.le
        let b := q ⟨j,hj⟩
        let U := clampedScreeningInitial hBclamp strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
        let V := physicalScreeningOnProduct m hm U q₀
        let μ := physicalScreeningProductLaw P L q₀
        let F := physicalCountertermMeanPiece P L m hm r₀ hBclamp strength ε (φ.sample W ε)
          (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2) (2*j+1) C
        μ {p | screeningEnergy m hm b V p 0 < 5*b.delta} ≤ ENNReal.ofReal (Real.exp (-(rate*L))) →
        ∀ v ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, |F w-F v| ≤ D*|w-v| := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  obtain ⟨K,hK,hVariation⟩ := exists_physicalCountertermMeanPiece_odd_diff_le hm hδ
  refine ⟨B₀,K,hB₀,hK,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α Bclamp rate strength A hc ha hα hBclamp hStep hSize hRate hStrength hA
  have hB : 16 ≤ B := hB₀.trans hBwidth
  have hB' : 0 < B := (by norm_num : (0:ℝ) < 16).trans_le hB
  let N (L : ℝ) : ℕ := ⌊L/Real.log a⌋₊
  have hN : ∀ᶠ L in atTop, (N L : ℝ) ≤ (Real.log a)⁻¹*L := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact (Nat.floor_le (div_nonneg hL (Real.log_pos ha).le)).trans_eq (by rw [div_eq_inv_mul])
  have hBudget := eventually_physicalCountertermJump_budget (n := N) hStrength hB' hRate hK (half_pos hA) hN
  filter_upwards [hGap hBwidth φ W hc ha hα hBclamp hStep hSize strength,
    eventually_physicalTerminalSchedule_geometry φ hc ha hα hδ hB'.le hStep,
    tendsto_logCutoff_atTop.eventually hBudget] with ε hGap' hGeo hBudget'
  intro hε r₀ rFinal h₀ n L q s D
  obtain ⟨hrF,hrS,_,hF,_,_,_,ht,hZero,hn,_,_,hCount,_,hLast,hRatio,hLocal⟩ := hGeo hε
  obtain ⟨hD,hBudget'⟩ := hBudget'
  have hCount' : n ≤ N L := Nat.le_floor hCount
  refine ⟨hD,?_,?_⟩
  · have hNat : (2*n+1 : ℕ) ≤ 2*N L+1 := by omega
    have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNat) hD).trans_lt hBudget'
    exact h.trans_eq (by change A/2*(coupling strength ε)^2 = _; ring)
  · intro C hC j hj q₀ b U V μ F hRare v hv w hw
    let Q := physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let r (s : ℝ) := Real.exp s*r₀
    have hQ : Q j = q₀ := physicalScreeningPrefixes_of_le q _ hj.le
    have hBq : Q (j+1) (Fin.last j) = b := by
      dsimp only [Q]
      rw [physicalScreeningPrefixes_of_le q _ hj]
      exact congrArg q (Fin.ext rfl)
    have hWhen : b.radius = r (t (j+1)) := hBq.symm ▸ hLast j hj
    have hMon : Monotone r := fun _ _ hab ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h₀.le
    have hrEntry : r (t j) ≤ b.radius := hWhen ▸ hMon (ht.monotone (Nat.le_succ j))
    have hRatio' : b.radius^2 ≤ (1+δ/2)*(r (t j))^2 := by
      have h := hRatio j hj.le
      change (r (if j=n then terminalPhysicalClock c ε else t (j+1)))^2 ≤ _ at h
      rw [if_neg hj.ne] at h
      rwa [hWhen]
    have hPre (p : Ω × (Fin j → UnitTorusCandidate)) :
        physicalScreeningGapAt m hm b.radius_pos δ ((physicalScreeningValidOnProduct hm U q₀).operator p) := by
      have h := (hGap' hε C hC).1 j hj.le p
      rw [show physicalScreeningPrefixes q ⟨r₀,h₀,B*r₀,δ⟩ j = q₀ from hQ] at h
      exact physicalScreeningGapAt_between hm (mul_pos (Real.exp_pos (t j)) h₀) b.radius_pos hδ hrEntry hRatio' _ h
    let b' := Q (j+1) (Fin.last j)
    have hG := hLocal j hj
    change 2*Real.pi*b'.radius ≤ 1 ∧ 4*(α*b'.radius^2) ≤ 1 ∧
      b'.width = B*b'.radius ∧ b'.width ≤ 8 ∧ 0 < b'.delta ∧ _ at hG
    rw [show b' = b from hBq] at hG
    obtain ⟨hπ,_,hWidth,hW,hδ',_⟩ := hG
    have hb₁ : b.radius ≤ 1 := hWhen ▸ ((hMon ((ht.monotone hj).trans hn)).trans_eq hrS).trans hF
    have hWide : b.radius ≤ b.width/16 := by
      rw [hWidth,le_div_iff₀ (by norm_num)]
      simpa only [mul_comm b.radius 16] using mul_le_mul_of_nonneg_right hB b.radius_pos.le
    exact hVariation φ W hBclamp hε strength C L r₀ hj q s B rate hB'.le hδ' hWidth hWide hW hb₁ hπ hRare
      (physicalScreeningGapAt_raw_ae_of_valid (P := P) L m hm q₀ U b.radius_pos hPre) v hv w hw

end FixedMass
