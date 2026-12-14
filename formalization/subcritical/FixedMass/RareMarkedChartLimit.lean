import FixedMass.RareMarkedChartCommutator
import FixedMass.RareRayleighScales

/-! The iterated cutoff commutator limit on the actual growing tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def chartSmoothTest (d : RareRayleighScales) (n : ℕ) {f : Coordinates 4 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f) : @PhysicalTorusL2 (d.L n) (d.hL₀ n) := by
  classical
  letI : Fact (0 < d.L n) := d.hL₀ n
  exact if hs : tsupport f ⊆ rareCenteredOpenCell (d.L n) then
    torusInitialDataL2 (rareCenteredSmoothPeriodization (d.L n) hf hFc hs)
    else 0

def chartSmoothCutoff (d : RareRayleighScales) (n : ℕ) {χ : Coordinates 4 → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) : C(PAMTorus (d.L n),ℂ) := by
  classical
  letI : Fact (0 < d.L n) := d.hL₀ n
  exact if hs : tsupport χ ⊆ rareCenteredOpenCell (d.L n) then
    rareCenteredSmoothPeriodization (d.L n) hχ hχc hs
    else 0

theorem eventually_support_chartSmooth {E : Type*} [Zero E] (d : RareRayleighScales) {f : Coordinates 4 → E}
    (hFc : HasCompactSupport f) :
    ∀ᶠ n in atTop, tsupport f ⊆ rareCenteredOpenCell (d.L n) := by
  obtain ⟨D,hD⟩ := hFc.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ((tendsto_atTop.1 d.hL) (2*D+1)).mono fun n hn x hx i _ => ?_
  have hx₀ : ‖x‖ ≤ D := hD x hx
  have hi : |x i| ≤ D :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx₀
  exact ⟨by linarith only [hn,neg_abs_le (x i),hi],by linarith only [hn,le_abs_self (x i),hi]⟩

theorem iterated_tendsto_scaled_radius (d : RareRayleighScales) :
    Tendsto (fun p : ℕ × ℕ => d.L p.2*Real.sqrt (d.τ p.1 p.2)) rareIteratedLimit (𝓝 0) := by
  have hη : Tendsto (fun j => (d.η j)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using d.hη.pow 2
  have h := tendsto_rareIterated_of_two_limits d.hs hη
  have h' := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr' (.of_forall fun p => ?_)
  change Real.sqrt ((d.L p.2)^2*d.τ p.1 p.2) = _
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (d.hL₀ p.2).out.le]

def chartMarkedAtTime {Ω : Type*} [MeasurableSpace Ω] (L : ℝ) [Fact (0 < L)]
    {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (U : ScreeningPotentialSection Ω) (sample : Ω)
    (t : {t : ℝ // 0 < t}) : PhysicalTorusOperator L :=
  let K := cutoffGreen m t.1 hm t.2
  rareTransportOperator L ((1+K*effectivePotential K (U.operator sample))*terminalSmoothing α t.1 hα.le t.2)

theorem tendsto_physical_marked_chart_commutator (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (sample j n)))
    {χ f : Coordinates 4 → ℂ} (hχs : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hReal : ∀ x, conj (χ x) = χ x)
    (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f) :
    let M (n : ℕ) := @torusMultiplication (d.L n) (d.hL₀ n) (d.chartSmoothCutoff n hχs hχc)
    let k (n : ℕ) := d.chartSmoothTest n hf hFc
    let W (j n : ℕ) := @chartMarkedAtTime Ω _ (d.L n) (d.hL₀ n) m α hm hα (U j n) (sample j n)
      ⟨d.τ j n,d.hτ₀ j n⟩
    Tendsto (fun p : ℕ × ℕ => ‖M p.2 (W p.1 p.2 (k p.2))-W p.1 p.2 (M p.2 (k p.2))‖)
      rareIteratedLimit (𝓝 0) := by
  intro M k W
  obtain ⟨C,hC,hComm⟩ := exists_physical_marked_chart_commutator_bound hm hδ hα χ f hχs hχc hReal hf hFc
  let a (p : ℕ × ℕ) := d.L p.2*Real.sqrt (d.τ p.1 p.2)
  have hA : Tendsto (fun p => C*(a p^2+a p)) rareIteratedLimit (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add,mul_zero] using
      ((d.iterated_tendsto_scaled_radius.pow 2).add d.iterated_tendsto_scaled_radius).const_mul C
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hA
  have hSupp : ∀ᶠ n in atTop, 1 ≤ d.L n ∧ tsupport χ ⊆ rareCenteredOpenCell (d.L n) ∧
      tsupport f ⊆ rareCenteredOpenCell (d.L n) :=
    ((tendsto_atTop.1 d.hL) 1).and ((d.eventually_support_chartSmooth hχc).and (d.eventually_support_chartSmooth hFc))
  apply Filter.eventually_curry_iff.2
  refine .of_forall fun j => ?_
  have hR : Tendsto (fun n => Real.sqrt (d.τ j n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp (d.raw_time_lim j)
  have hScale : ∀ᶠ n in atTop, Real.sqrt (d.τ j n) ≤ 1 ∧ 2*Real.pi*Real.sqrt (d.τ j n) ≤ 1 :=
    ((hR.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => hn.le).and
      (((hR.const_mul (2*Real.pi)).eventually (gt_mem_nhds (by simp : (2*Real.pi)*0 < 1))).mono fun n hn => hn.le)
  filter_upwards [hSupp,hScale] with n hn hn'
  letI : Fact (0 < d.L n) := d.hL₀ n
  let r := Real.sqrt (d.τ j n)
  have hr : 0 < r := Real.sqrt_pos.mpr (d.hτ₀ j n)
  have hτ : r^2 = d.τ j n := Real.sq_sqrt (d.hτ₀ j n).le
  let Wₜ := chartMarkedAtTime (d.L n) hm hα (U j n) (sample j n)
  have hTime : (⟨r^2,pow_pos hr 2⟩ : {t : ℝ // 0 < t}) = ⟨d.τ j n,d.hτ₀ j n⟩ :=
    Subtype.ext hτ
  have hW : Wₜ ⟨r^2,pow_pos hr 2⟩ = W j n := by
    change Wₜ ⟨r^2,pow_pos hr 2⟩ = Wₜ ⟨d.τ j n,d.hτ₀ j n⟩
    exact congrArg Wₜ hTime
  let M' := torusMultiplication (rareCenteredSmoothPeriodization (d.L n) hχs hχc hn.2.1)
  let k' := torusInitialDataL2 (rareCenteredSmoothPeriodization (d.L n) hf hFc hn.2.2)
  have hM : M n = M' := by
    change torusMultiplication (d.chartSmoothCutoff n hχs hχc) = _
    rw [chartSmoothCutoff,dif_pos hn.2.1]
  have hk : k n = k' := by
    change d.chartSmoothTest n hf hFc = _
    rw [chartSmoothTest,dif_pos hn.2.2]
  change ‖M n (W j n (k n))-W j n (M n (k n))‖ ≤ C*((d.L n*r)^2+d.L n*r)
  rw [hM,hk,← hW]
  exact hComm (Ω := Ω) (L := d.L n) (r := r) hn.1 hn.2.1 hn.2.2 hr hn'.1 hn'.2 (U j n) (sample j n) (hGap j n)

end RareRayleighScales
end FixedMass
