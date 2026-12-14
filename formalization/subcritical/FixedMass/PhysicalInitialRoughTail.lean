import FixedMass.PhysicalInitialWeightedKernel
import FixedMass.MicroscopicLocalTail
import FixedMass.PhysicalTerminalRough

/-! Initial-scale rough tails for the actual clamped Gaussian field. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology
noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem abs_clampedPotential_re_le {B ε : ℝ} (hB : 0 ≤ B)
    (strength : ℝ) (ξ : C(UnitTorus, ℂ)) (x : UnitTorus) :
    |(clampedPotential B strength ε ξ x).re| ≤ |coupling strength ε * (ξ x).re| := by
  let t := coupling strength ε * (ξ x).re
  let a := B / ε ^ 2
  have ha : 0 ≤ a := div_nonneg hB (sq_nonneg _)
  change |max (-B / ε ^ 2) (min a t)| ≤ |t|
  rw [neg_div, abs_le]
  constructor
  · refine (le_min ?_ (neg_abs_le t)).trans (le_max_right _ _)
    exact (neg_nonpos.mpr (abs_nonneg t)).trans ha
  · exact max_le ((neg_nonpos.mpr ha).trans (abs_nonneg t)) ((min_le_right _ _).trans (le_abs_self t))

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialRoughKernelSupremum_tail (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hα : 0 < α) (hc : 0 < c) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 ≤ strength → ε * (2 * (φ.radius + 3)) < 1 →
      B * c ^ 2 ≤ 1 / 8 → |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 →
      c * ε ≤ 1 → 2 * Real.pi * (c * ε) ≤ 1 → 2 * (α * (c * ε) ^ 2) ≤ 1 →
      ∀ (x : UnitTorus) (u : ℝ), 1 ≤ u →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      P {ω | D * (coupling strength ε * u + r ^ 2 * |counterterm|) <
        physicalRoughKernelSupremum ht r (effectivePotential K (U.operator ω)) x} ≤
          ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  obtain ⟨A,γ,hA,hγ,hRough⟩ := exists_physicalRoughKernelSupremum_le_of_local_multiplier hm
    (show 0 < 3 * δ by positivity) hα
  obtain ⟨C,hC,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail hγ hc.le
  obtain ⟨Lip,hLip,hL⟩ := φ.exists_lipschitz_bound
  let M := 66 * physicalNoiseScale φ.radius φ.bound Lip
  have hφB := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (physicalNoiseScale_pos φ.radius_nonneg hφB hLip).le
  let D := 1 + A * (1 + c ^ 2 * M)
  refine ⟨D,C + 1,by dsimp only [D]; positivity,by positivity,?_⟩
  intro Ω _ P W B ε strength counterterm hB hε hStrength hClear hSize hTerm hr₁ hr₂ hr₃ x u hu r U K ht
  let ξ (z : UnitTorus) (ω : Ω) := (φ.sample W ε ω z).re
  have hξCont (ω : Ω) : Continuous (fun z ↦ ξ z ω) := Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε φ.radius_nonneg
      φ.smooth.continuous.measurable φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W hε z] with ω hω
    simpa only [ξ,Complex.ofReal_re] using congrArg Complex.re hω
  have hr : 0 < r := mul_pos hc hε
  let g := coupling strength ε
  have hg : 0 ≤ g := div_nonneg hStrength (Real.sqrt_nonneg _)
  let a := g * (M / ε ^ 2 * u) + |counterterm|
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact add_nonneg (mul_nonneg hg (mul_nonneg (div_nonneg hM (sq_nonneg _)) (zero_le_one.trans hu))) (abs_nonneg _)
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3 * δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hBound : r ^ 2 * U.bound ≤ 1 := by
    change (c * ε) ^ 2 * (B / ε ^ 2 + |counterterm|) ≤ 1
    rw [mul_add,show (c*ε)^2 * (B/ε^2) = B*c^2 by field_simp [hε.ne']; ring,mul_comm _ |counterterm|]
    linarith only [hSize,hTerm]
  have hA' : A * r ^ 2 * a ≤ D * (g * u + r ^ 2 * |counterterm|) := by
    have hId : A * r ^ 2 * a = (A * (c^2 * M)) * (g*u) + A * (r^2 * |counterterm|) := by
      dsimp only [r,a]
      field_simp [hε.ne']
      ring
    rw [hId,mul_add]
    have h₁ : A * (c^2 * M) ≤ D := by
      dsimp only [D]
      nlinarith only [hA]
    have h₂ : A ≤ D := by
      dsimp only [D]
      linarith only [mul_nonneg hA (mul_nonneg (sq_nonneg c) hM)]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hg (zero_le_one.trans hu)))
      (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg r) (abs_nonneg _)))
  let E := {ω | ∃ z, (M / ε ^ 2 * u) * Real.exp (γ * (dist z x / r)) < |ξ z ω|}
  refine (measure_mono (t := E) ?_).trans ?_
  · intro ω hω
    change D * (g * u + r ^ 2 * |counterterm|) <
      physicalRoughKernelSupremum ht r (effectivePotential K (U.operator ω)) x at hω
    by_contra hb
    have hLocal (z : UnitTorus) : |U.value (ω,z)| ≤ a * Real.exp (γ * (dist z x / r)) := by
      have hξz : |ξ z ω| ≤ (M / ε ^ 2 * u) * Real.exp (γ * (dist z x / r)) :=
        le_of_not_gt (fun hz ↦ hb ⟨z,hz⟩)
      have hOne : 1 ≤ Real.exp (γ * (dist z x / r)) := Real.one_le_exp (by positivity)
      change |(clampedPotential B strength ε (φ.sample W ε ω) z).re - counterterm| ≤ _
      refine (abs_sub _ _).trans ((add_le_add_right (abs_clampedPotential_re_le hB strength _ z) _).trans ?_)
      change |g * ξ z ω| + |counterterm| ≤ _
      rw [abs_mul,abs_of_nonneg hg]
      calc
        _ ≤ g * ((M / ε ^ 2 * u) * Real.exp (γ * (dist z x / r))) +
            |counterterm| * Real.exp (γ * (dist z x / r)) := add_le_add
          (mul_le_mul_of_nonneg_left hξz hg) (le_mul_of_one_le_right (abs_nonneg _) hOne)
        _ = _ := by dsimp only [a]; ring
    exact (not_lt_of_ge ((hRough hr hr₁ hr₂ hr₃ U ω (hGap ω) hBound x ha hLocal).trans hA')) hω
  · have h := hTail hε φ.radius_nonneg hφB hLip hClear hr le_rfl x W φ.smooth.continuous.measurable
      φ.support φ.bounded hL ξ hξCont hξTest u hu
    have hM' : (66 * (physicalNoiseScale φ.radius φ.bound Lip / ε ^ 2)) = M / ε ^ 2 := by
      dsimp only [M]
      ring
    rw [hM'] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))

private theorem eventually_initialGaussianThreshold {D C strength : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hstrength : 0 < strength) {k : ℕ} (hk : 1 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ ∀ {S : ℝ}, 0 ≤ S → ∀ᶠ L : ℝ in atTop, ∀ z ≥ roughThreshold strength L k,
      let g := strength / Real.sqrt L
      ∃ u : ℝ, 1 ≤ u ∧ D * (g * u + S * g ^ 2) ≤ z ∧
        C * Real.exp (-(u ^ 2)) ≤ Real.exp (-(b * L * z ^ 2)) := by
  let b := (8 * D ^ 2 * strength ^ 2)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨b,hb,?_⟩
  intro S hS
  let J := max 1 (max (2 * D) (max (2 * D * S) (Real.log C / (b * strength ^ 2))))
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (strength ^ 2),
    Real.tendsto_log_atTop.eventually_ge_atTop J] with L hL hstrengthL hLog
  intro z hz g
  let F := 1 + Real.log L
  let u := z / (2 * D * g)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL₀
  have hg : 0 < g := div_pos hstrength hLsqrt
  have hg₁ : g ≤ 1 := (div_le_one hLsqrt).2 (by simpa only [Real.sqrt_sq hstrength.le] using Real.sqrt_le_sqrt hstrengthL)
  have hF : J ≤ F := hLog.trans (le_add_of_nonneg_left zero_le_one)
  have hF₁ : 1 ≤ F := (le_max_left _ _).trans hF
  have hF₂ : 2 * D ≤ F := ((le_max_left _ _).trans (le_max_right _ _)).trans hF
  have hF₃ : 2 * D * S ≤ F := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hF
  have hF₄ : Real.log C / (b * strength ^ 2) ≤ F := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hF
  have hz₀ : roughThreshold strength L k = g * F ^ k := by
    rw [roughThreshold,show (-1 / 2 : ℝ) = -(1 / 2) by ring,Real.rpow_neg hL₀.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  have hFg : g * F ≤ z := (mul_le_mul_of_nonneg_left (by
    simpa only [pow_one] using pow_le_pow_right₀ hF₁ hk) hg.le).trans (hz₀ ▸ hz)
  have hz₁ : 2 * D * g ≤ z := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hF₂ hg.le).trans hFg
  have hz₂ : 2 * D * S * g ^ 2 ≤ z := by
    calc
      _ ≤ 2 * D * S * g := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right hg₁ hg.le]) (by positivity)
      _ ≤ g * F := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hF₃ hg.le
      _ ≤ z := hFg
  have hU : 1 ≤ u := (one_le_div (by positivity : 0 < 2 * D * g)).mpr hz₁
  have hUg : g * u = z / (2 * D) := by dsimp only [u]; field_simp [hD.ne',hg.ne']; ring
  have hFpow : F ≤ F ^ (2 * k) := by
    simpa only [pow_one] using pow_le_pow_right₀ hF₁ (show 1 ≤ 2*k by omega)
  have hzNonneg : 0 ≤ roughThreshold strength L k := by rw [hz₀]; positivity
  have hBudget : Real.log C ≤ b * L * z ^ 2 := by
    have h := (div_le_iff₀ (by positivity : 0 < b * strength^2)).mp hF₄
    calc
      _ ≤ F * (b*strength^2) := h
      _ ≤ b * (strength^2 * F^(2*k)) := (mul_le_mul_of_nonneg_right hFpow (by positivity : 0 ≤ b*strength^2)).trans_eq (by ring)
      _ = b * L * roughThreshold strength L k ^ 2 := by rw [mul_assoc b L,finalRoughThreshold_normalization hL₀]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzNonneg hz _) (by positivity)
  have hUsq : u ^ 2 = 2 * (b * L * z ^ 2) := by
    dsimp only [u,b,g]
    field_simp [hD.ne',hstrength.ne',hLsqrt.ne']
    rw [mul_pow z, Real.sq_sqrt hL₀.le]
    ring
  refine ⟨u,hU,?_,?_⟩
  · rw [hUg,mul_add,show D * (z / (2 * D)) = z / 2 by field_simp [hD.ne']; ring]
    linarith only [hz₂]
  · rw [← Real.exp_log hC,← Real.exp_add,hUsq]
    exact Real.exp_le_exp.mpr (by linarith only [hBudget])

set_option maxHeartbeats 1500000 in
theorem UnitTorusMollifier.eventually_initialRoughKernel_tail_uniform_counterterm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    (hα : 0 < α) (hc : 0 < c) (hB : 0 ≤ B) (hSize : B * c ^ 2 ≤ 1 / 8)
    (hstrength : 0 < strength) {k : ℕ} (hk : 1 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ ∀ {S : ℝ}, 0 ≤ S → ∀ᶠ ε in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * (c * ε) ^ 2 ≤ S * coupling strength ε ^ 2 →
      ∀ (x : UnitTorus)
      (z : ℝ), roughThreshold strength (logCutoff ε) k ≤ z →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      P (physicalRoughKernelGood ht r z (fun ω ↦ effectivePotential K (U.operator ω)) x)ᶜ <
        ENNReal.ofReal (Real.exp (-(b * logCutoff ε * z ^ 2))) := by
  obtain ⟨D,C,hD,hC,hBase⟩ := φ.exists_initialRoughKernelSupremum_tail hm hδ hδsmall hα hc
  obtain ⟨b,hb,hThreshold⟩ := eventually_initialGaussianThreshold hD hC hstrength hk
  refine ⟨b / 2,half_pos hb,?_⟩
  intro S hS
  have hε₀ : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε : ℝ ↦ c * ε) cutoffFilter (𝓝 0) := by simpa only [mul_zero] using hε₀.const_mul c
  have h₁ := hR.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have h₂ : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * (c * ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul (2 * Real.pi)
  have h₃ : Tendsto (fun ε : ℝ ↦ 2 * (α * (c * ε) ^ 2)) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (((hR.pow 2).const_mul α).const_mul 2)
  have h₄ : Tendsto (fun ε : ℝ ↦ ε * (2 * (φ.radius + 3))) cutoffFilter (𝓝 0) := by
    simpa only [zero_mul] using hε₀.mul_const (2 * (φ.radius + 3))
  have h₅ : ∀ᶠ ε in cutoffFilter, S * coupling strength ε ^ 2 ≤ 1 / 8 := by
    have h := ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul S
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
      h.eventually_le_const (show S * (0 : ℝ) ^ 2 < 1 / 8 by norm_num)
  filter_upwards [tendsto_logCutoff_atTop.eventually (hThreshold hS),h₁,
    h₂.eventually_lt_const zero_lt_one,h₃.eventually_lt_const zero_lt_one,
    h₄.eventually_lt_const zero_lt_one,h₅,tendsto_logCutoff_atTop.eventually_ge_atTop 1]
    with ε hT hR₁ hR₂ hR₃ hClear hSmall hLog
  intro hε counterterm hTermε x z hz r U K ht
  obtain ⟨u,hu,hLevel,hExp⟩ := hT z hz
  have hTerm' : |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 := hTermε.trans hSmall
  have hLevel' : D * (coupling strength ε * u + r ^ 2 * |counterterm|) ≤ z :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (by simpa only [r,mul_comm (|counterterm|)] using hTermε) _) hD.le).trans hLevel
  have hComparison : P (physicalRoughKernelGood ht r z (fun ω ↦ effectivePotential K (U.operator ω)) x)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(b * logCutoff ε * z ^ 2))) := by
    refine (measure_mono ?_).trans ((hBase W hB hε hstrength.le hClear hSize hTerm' hR₁.le hR₂.le hR₃.le x u hu).trans
      (ENNReal.ofReal_le_ofReal hExp))
    intro ω hω
    have hStrict : z < physicalRoughKernelSupremum ht r (effectivePotential K (U.operator ω)) x :=
      lt_of_not_ge (fun h ↦ hω ((physicalRoughKernelSupremum_le_iff ht (mul_pos hc hε) _ x).mp h))
    exact hLevel'.trans_lt hStrict
  have hLog₀ : 0 < logCutoff ε := zero_lt_one.trans_le hLog
  have hz₀ : 0 < z := (mul_pos (mul_pos hstrength (Real.rpow_pos_of_pos hLog₀ _))
    (pow_pos (by linarith only [Real.log_nonneg hLog]) k)).trans_le hz
  refine hComparison.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr ?_))
  have hStrict := mul_lt_mul_of_pos_right (show b / 2 < b by linarith) (mul_pos hLog₀ (sq_pos_of_pos hz₀))
  nlinarith only [hStrict]

set_option maxHeartbeats 1500000 in
theorem UnitTorusMollifier.eventually_initialRoughKernel_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    (hα : 0 < α) (hc : 0 < c) (hB : 0 ≤ B) (hSize : B * c ^ 2 ≤ 1 / 8)
    (hstrength : 0 < strength) (hS : 0 ≤ S) {k : ℕ} (hk : 1 ≤ k) (counterterm : ℝ → ℝ)
    (hTerm : ∀ᶠ ε in cutoffFilter, |counterterm ε| * (c * ε) ^ 2 ≤ S * coupling strength ε ^ 2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ ε in cutoffFilter, ∀ (hε : 0 < ε) (x : UnitTorus)
      (z : ℝ), roughThreshold strength (logCutoff ε) k ≤ z →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      P (physicalRoughKernelGood ht r z (fun ω ↦ effectivePotential K (U.operator ω)) x)ᶜ <
        ENNReal.ofReal (Real.exp (-(b * logCutoff ε * z ^ 2))) := by
  obtain ⟨b,hb,hUniform⟩ := φ.eventually_initialRoughKernel_tail_uniform_counterterm W hm hδ hδsmall hα hc
    hB hSize hstrength hk
  refine ⟨b,hb,?_⟩
  filter_upwards [hUniform hS,hTerm] with ε h hε
  intro hε₀ x z hz
  exact h hε₀ (counterterm ε) hε x z hz

end FixedMass
