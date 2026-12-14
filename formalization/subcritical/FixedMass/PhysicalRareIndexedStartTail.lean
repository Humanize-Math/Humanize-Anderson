import FixedMass.PhysicalRareReachedRawStart
import FixedMass.PhysicalRareReachedScreenedStart

/-! The countable linear profile is the actual lower-end statistic of
each weighted test, in either branch of the geometric starting clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitCoarseDilatedHeatProfile_congr_time
    {r s t : ℝ} [Fact (0 < 1/r)] (hs : 0 < s) (ht : 0 < t) (h : s=t)
    (f : C(Coordinates 4, ℝ)) (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) :
    unitCoarseDilatedHeatProfile (r := r) hs f f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport hf) =
    unitCoarseDilatedHeatProfile (r := r) ht f f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport hf) := by
  subst t
  rfl

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 3500 in
theorem exists_physicalRareIndexed_start_error
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c strength K J B : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c)
    (hstrength : 0 < strength) (hK : 0 ≤ K) (hJ : 0 < J) (hB : 0 < B) (hSize : B*c^2 ≤ 1/8)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 < M ∧
    ∀ {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
      (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
      (ε T C₀ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₁ : ∀ n, ε n < 1)
      (hCutoff : Tendsto ε atTop cutoffFilter)
      (d : RareRayleighScales) (p : RareWeightedProbeFamily)
      (stop : ℕ → ℕ → ℝ) (mode : Bool),
      let L (n : ℕ) := logCutoff (ε n)
      let r₀ (n : ℕ) := c*ε n
      let R (n : ℕ) := r₀ n*Real.exp (T n)
      let hR (n : ℕ) := mul_pos (mul_pos hc (hε n)) (Real.exp_pos (T n))
      let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
      let b (n : ℕ) := (r₀ n*Real.exp (start n))/R n
      let ρ (n : ℕ) := (L n)^(-(20:ℝ))*R n
      let hρ (n : ℕ) := mul_pos (Real.rpow_pos_of_pos (logCutoff_pos (hε n) (hε₁ n)) _) (hR n)
      let U (n : ℕ) := clampedScreeningInitial hB.le strength (ε n) (C₀ n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      let μ (n : ℕ) := physicalScreeningProductLaw P (L n) (q n)
      let Us (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U n) (q n) (hHead n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (Us n).operator
      let Fs (i n : ℕ) := d.coarseLeft p hα R hR i n
      let Ks (i n : ℕ) := d.coarseRight p hα R hR i n
      let Z (n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) (i : ℕ) := if mode then
        (R n)⁻¹^2*centeredKernelStatistic (μ n)
          (physicalRareScreenedTensorPair 0 0 le_rfl le_rfl (Fs i n) (Ks i n) ∘ V n) w else
        microscopicGaussianPairing φ W (ε n) (coupling strength (ε n)) ((R n)⁻¹^2 • (Fs i n*Ks i n)) w.1
      (∀ n, d.L n = (R n)⁻¹) →
      (∀ j n, d.τ j n = cutoffTime (r₀ n) (stop j n)) →
      (∀ j, ∀ᶠ n in atTop, 0 ≤ stop j n ∧ stop j n ≤ T n ∧ R n ≤ 1 ∧ 2*Real.pi*R n ≤ 1 ∧ 4*(α*(R n)^2) ≤ 1) →
      (∀ᶠ n in atTop, (r₀ n)^2*|C₀ n| ≤ K*(coupling strength (ε n))^2) →
      (if mode then ∀ᶠ n in atTop, 0 ≤ T n-20*Real.log (L n)
       else ∀ᶠ n in atTop, start n = 0 ∧ head n = 0) →
      ∀ i : ℕ,
      let a := rareWeightedProbeNorm (p.left i)*rareWeightedProbeNorm (p.right i)
      let F (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        rarePhysicalOuterTestDefault (1/R n) (p.left i) (p.compact_left i)
      let G (n : ℕ) (_ : Unit) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
        rarePhysicalOuterTestDefault (1/R n) (p.right i) (p.compact_right i)
      let s (n : ℕ) := α*cutoffTime (r₀ n) (stop (rareWeightedProbeIndex i).1 n)
      let hs (n : ℕ) := mul_pos hα (cutoffTime_pos (mul_pos hc (hε n)) _)
      let Y (n : ℕ) w := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ a⁻¹) (F n) (G n)
        (fun _ ↦ s n) (fun _ ↦ s n) (fun _ ↦ (hs n).le) (fun _ ↦ (hs n).le)
        (ordinaryEffectivePath hm (r₀ n) (Us n).operator (start n) w)
      0 < a →
      ∀ᶠ n in atTop, (μ n).real {w | C*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) <
        |centeredKernelStatistic (μ n) (Y n) w-a⁻¹*Z n w i|} ≤ M*Real.exp (-(J*(L n))) := by
  obtain ⟨C,M,hC,hM,hRaw⟩ := exists_physicalRareReached_raw_start_error hm hδ hδsmall hα hc
    hstrength hK hJ hB hSize φ W hk₀
  refine ⟨C,M,hC,hM,?_⟩
  intro N q head hHead ε T C₀ hε hε₁ hCutoff d p stop mode L r₀ R hR start b ρ hρ U μ Us V Fs Ks Z
    hRad hτ hPast hTerm hMode i a F G s hs Y ha
  have hPeriod : Tendsto (fun n ↦ 1/R n) atTop atTop :=
    d.hL.congr (fun n ↦ (hRad n).trans (one_div _).symm)
  have hTime (n : ℕ) : d.linearTime α i n = s n/(R n)^2 := by
    have h := rarePhysicalObservation_clock_heat_eq d (α := α) (hR n) n i (hRad n) (hτ _ _)
    exact (eq_div_iff (sq_pos_of_pos (hR n)).ne').2 ((mul_comm _ _).trans h)
  let f₀ (n : ℕ) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
    unitCoarseDilatedHeatProfile (r := R n) (div_pos (hs n) (sq_pos_of_pos (hR n)))
      (p.left i) (p.left i).continuous.measurable
      ((p.left i).continuous.integrable_of_hasCompactSupport (p.compact_left i))
  let k₀ (n : ℕ) := letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
    unitCoarseDilatedHeatProfile (r := R n) (div_pos (hs n) (sq_pos_of_pos (hR n)))
      (p.right i) (p.right i).continuous.measurable
      ((p.right i).continuous.integrable_of_hasCompactSupport (p.compact_right i))
  have hF (n : ℕ) : Fs i n = f₀ n := by
    letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
    exact unitCoarseDilatedHeatProfile_congr_time (d.linearTime_pos hα i n)
      (div_pos (hs n) (sq_pos_of_pos (hR n))) (hTime n) (p.left i) (p.compact_left i)
  have hK (n : ℕ) : Ks i n = k₀ n := by
    letI : Fact (0 < 1/R n) := ⟨one_div_pos.mpr (hR n)⟩
    exact unitCoarseDilatedHeatProfile_congr_time (d.linearTime_pos hα i n)
      (div_pos (hs n) (sq_pos_of_pos (hR n))) (hTime n) (p.right i) (p.compact_right i)
  cases mode
  · have h := hRaw q head hHead ε (stop (rareWeightedProbeIndex i).1) T C₀ hε hCutoff (.of_forall hε₁)
      (by simpa only [Bool.false_eq_true,if_false] using hMode) (hPast _) hTerm hPeriod
      (p.compact_left i) (p.compact_right i) ha
    simpa only [Z,hF,hK,Bool.false_eq_true,if_false] using h
  · have h := eventually_physicalRareReached_screened_start_error (strength := strength) hm hα φ W q head hHead L r₀ ε
      (stop (rareWeightedProbeIndex i).1) T (fun _ ↦ B) C₀ (fun n ↦ logCutoff_pos (hε n) (hε₁ n))
      (fun n ↦ mul_pos hc (hε n)) (fun _ ↦ hB.le) (p.compact_left i) (p.compact_right i)
      hPeriod (by simpa only [if_true] using hMode)
    filter_upwards [h] with n hn
    have hEq : ∀ w, centeredKernelStatistic (μ n) (Y n) w = a⁻¹*Z n w i := by
      intro w
      simpa only [Z,hF,hK,if_true] using hn w
    have hn0 : 0 < L n := logCutoff_pos (hε n) (hε₁ n)
    have hC₀ : 0 ≤ C*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) := by
      have hb₀ : 0 ≤ b n := div_nonneg (mul_nonneg (mul_pos hc (hε n)).le (Real.exp_nonneg _)) (hR n).le
      positivity
    have hEmpty : {w | C*((1+|Real.log (b n)|)^4*(1/Real.sqrt (L n)+(b n)^2)+(b n)^3) <
        |centeredKernelStatistic (μ n) (Y n) w-a⁻¹*Z n w i|} = ∅ := by
      ext w
      simp only [mem_setOf_eq,hEq,sub_self,abs_zero,mem_empty_iff_false]
      exact ⟨fun h ↦ not_lt_of_ge hC₀ h,False.elim⟩
    rw [hEmpty,measureReal_empty]
    positivity

end FixedMass


