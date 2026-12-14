import FixedMass.PhysicalRareRawProbeStart
import FixedMass.PhysicalTerminalRareClockRange
import FixedMass.PhysicalRareGeometricStart
import FixedMass.PhysicalSmallThresholdGeometricWindows

/-! Uniform raw lower-end data for the geometric rare telescope.
The microscopic grid and gap are the ones at the physical cutoff. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 3500 in
theorem exists_physicalRareReached_raw_start_error
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c strength K J B : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hstrength : 0 < strength) (hK : 0 ≤ K) (hJ : 0 < J) (hB : 0 < B) (hSize : B*c^2 ≤ 1/8)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧
    ∀ {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
      (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
      (ε stop T C₀ : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
      (hCutoff : Tendsto ε atTop cutoffFilter) (hε₁ : ∀ᶠ n in atTop, ε n < 1),
      let L (n : ℕ) := logCutoff (ε n)
      let r₀ (n : ℕ) := c*ε n
      let R (n : ℕ) := r₀ n*Real.exp (T n)
      let hR (n : ℕ) := mul_pos (mul_pos hc (hε n)) (Real.exp_pos (T n))
      let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
      let b (n : ℕ) := (r₀ n*Real.exp (start n))/R n
      let U (n : ℕ) := clampedScreeningInitial hB.le strength (ε n) (C₀ n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
      (∀ᶠ n in atTop, start n = 0 ∧ head n = 0) →
      (∀ᶠ n in atTop, 0 ≤ stop n ∧ stop n ≤ T n ∧ R n ≤ 1 ∧ 2*Real.pi*R n ≤ 1 ∧ 4*(α*(R n)^2) ≤ 1) →
      (∀ᶠ n in atTop, (r₀ n)^2*|C₀ n| ≤ K*(coupling strength (ε n))^2) →
      Tendsto (fun n ↦ 1/R n) atTop atTop →
      ∀ {f k : C(Coordinates 4, ℝ)}
        (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ)),
      let a := rareWeightedProbeNorm f*rareWeightedProbeNorm k
      let F (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        rarePhysicalOuterTestDefault (1/R n) f hfc
      let G (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        rarePhysicalOuterTestDefault (1/R n) k hkc
      let s (n : ℕ) := α*cutoffTime (r₀ n) (stop n)
      let hTime (n : ℕ) := mul_pos hα (cutoffTime_pos (mul_pos hc (hε n)) (stop n))
      let S (n : ℕ) := s n/(R n)^2
      let hS (n : ℕ) := div_pos (hTime n) (sq_pos_of_pos (hR n))
      let f₀ (n : ℕ) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        unitCoarseDilatedHeatProfile (r := R n) (hS n) f f.continuous.measurable
          (f.continuous.integrable_of_hasCompactSupport hfc)
      let k₀ (n : ℕ) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        unitCoarseDilatedHeatProfile (r := R n) (hS n) k k.continuous.measurable
          (k.continuous.integrable_of_hasCompactSupport hkc)
      let Z (n : ℕ) (p : Ω × (Fin (N n) → UnitTorusCandidate)) :=
        microscopicGaussianPairing φ W (ε n) (coupling strength (ε n)) ((R n)⁻¹^2 • (f₀ n*k₀ n)) p.1
      let Y (n : ℕ) p := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a⁻¹) (F n) (G n)
        (fun _ ↦ s n) (fun _ ↦ s n) (fun _ ↦ (hTime n).le) (fun _ ↦ (hTime n).le)
        (ordinaryEffectivePath hm (r₀ n) (physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)).operator
          (start n) p)
      0 < a →
      ∀ᶠ n in atTop, (μ n).real {p | C*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) <
        |centeredKernelStatistic (μ n) (Y n) p-a⁻¹*Z n p|} ≤ M*Real.exp (-(J*(L n))) := by
  obtain ⟨C,M,hC,hM,hRaw⟩ := eventually_physicalRareRaw_start_error_of_probe
    hm hδ hδsmall hα hc (c₀ := 1) zero_lt_one hstrength hK hJ hB φ W hk₀
  refine ⟨C,M,hC,hM,?_⟩
  intro N q head hHead ε stop T C₀ hε hCutoff hε₁ L r₀ R hR start b U μ hStart hObs hTerm hPeriod
    f k hfc hkc a F G s hTime S hS f₀ k₀ Z Y ha
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hε₀ : Tendsto ε atTop (𝓝 0) := hCutoff.mono_right nhdsWithin_le_nhds
  have hClear : ∀ᶠ n in atTop, ε n*(2*(φ.radius+3)) < 1 := by
    have h := hε₀.mul_const (2*(φ.radius+3))
    rw [zero_mul] at h
    exact h.eventually_lt_const zero_lt_one
  have hSmall : ∀ᶠ n in atTop, K*(coupling strength (ε n))^2 ≤ 1/8 := by
    have h := (((coupling_tendsto_real_cutoff_zero strength).comp hCutoff).pow 2).const_mul K
    have h' : Tendsto (fun n ↦ K*(coupling strength (ε n))^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Function.comp_apply] using h
    exact h'.eventually_le_const (by norm_num)
  have hChart := (eventually_compactSupport_subset_rareCenteredOpenCell hPeriod hfc).and
    (eventually_compactSupport_subset_rareCenteredOpenCell hPeriod hkc)
  filter_upwards [hL.eventually hRaw,hL.eventually_ge_atTop (1:ℝ),hε₁,hStart,hObs,hTerm,hClear,hSmall,hChart] with
    n hRaw hL₁ hε₁ hStart hObs hTerm hClear hSmall hChart
  let hr := mul_pos hc (hε n)
  letI : Fact (0 < 1/r₀ n) := ⟨one_div_pos.mpr hr⟩
  letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
  have hT₀ := hObs.1.trans hObs.2.1
  have hrR : r₀ n ≤ R n := le_mul_of_one_le_right hr.le (Real.one_le_exp_iff.2 hT₀)
  have hr₁ := hrR.trans hObs.2.2.1
  obtain ⟨hg₀,hg₁,hg₂⟩ := physicalRoughRareGrid_ceil hr
  have hπ := (mul_le_mul_of_nonneg_left hrR (by positivity : 0 ≤ 2*Real.pi)).trans hObs.2.2.2.1
  have hθ : 4*(α*(r₀ n)^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR 2) hα.le)
      (by norm_num)).trans hObs.2.2.2.2
  have hB' : b n = r₀ n/R n := by simp only [b,hStart.1,Real.exp_zero,mul_one]
  have hLo : 1*(L n)^(-(20:ℝ)) ≤ r₀ n/R n := by
    rw [one_mul,← hB']
    dsimp only [b,start,R]
    rw [physicalRare_relative_initialClock (zero_lt_one.trans_le hL₁) hr]
    exact le_max_right _ _
  have hτ : cutoffTime (r₀ n) (stop n) ≤ (R n)^2 := by
    rw [cutoffTime_eq_logRadius_sq]
    exact pow_le_pow_left₀ (mul_nonneg hr.le (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hObs.2.1) hr.le) 2
  have hSmall' : |C₀ n| * (r₀ n)^2 ≤ 1/8 := by rw [mul_comm]; exact hTerm.trans hSmall
  have hGap : ∀ᵐ w ∂P, physicalScreeningGapAt m hm hr δ ((U n).operator w) := by
    apply ae_of_all
    intro w u
    have h := physicalScreeningGapAt_of_initial_clamp (strength := strength) hm hB.le (hε n) hc hδsmall hSize hSmall'
      (φ.sample W (ε n) w) u
    rw [show (U n).operator w = initialEffectivePotential B strength (ε n) (C₀ n) (φ.sample W (ε n) w) from
      clampedScreeningInitial_operator_eq hB.le strength (ε n) (C₀ n) (φ.sample W (ε n))
        (φ.measurable_sample W (ε n)) w]
    have hLe : δ/(r₀ n)^2 ≤ (3*δ)/(r₀ n)^2 :=
      div_le_div_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans h
  have hZ := hRaw hg₀ (hε n) (hR n) hε₁ rfl hClear hSize hSmall' hTerm hrR hr₁ hπ hθ
    (hg₂ hr₁) hg₁ hLo hObs.1 hτ (q n) hfc hkc hChart.1 hChart.2 hGap ha
  have hView := physicalScreeningOnSchedulePrefix_congr_index m hm (U n) (q n)
    (hHead n) (Nat.zero_le (N n)) hStart.2
  simpa only [hB',Y,Z,F,G,rarePhysicalOuterTestDefault_eq _ _ hChart.1,rarePhysicalOuterTestDefault_eq _ _ hChart.2,
    hStart.1,hView] using hZ

end FixedMass

