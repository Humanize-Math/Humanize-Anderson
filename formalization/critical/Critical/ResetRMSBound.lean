import Critical.ResetSpatial
import Critical.ResetSmoothed
import Critical.ResetRates
import Critical.SpatialPath

/-! Payment of a cropped insertion on a response via the microscopic
mean square bound. The radius at which this bound holds may depend on
the sample, and may refer to a different mesh. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

open Method.MeanPath

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {k : ℕ} {u : Z → UnitTorusL2} {C β M τ t n : ℝ}

def GoodRMS (μ : Measure Z) (u : Z → UnitTorusL2) (t β M : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ μ.real E ≤ miss M ∧ ∀ z ∉ E,
    ∀ x, (∫ y in Metric.ball x (Real.sqrt t), ‖u z y‖^2 ∂ν) ≤
      (25*Real.sqrt t)^4*Real.exp (β*M/200)

omit [IsProbabilityMeasure μ] in
theorem enlarge_estimate (h : Shield.Spatial.Estimate μ u τ β M)
    (ht : 0 < t) (hτ : τ ≤ 9*t) (hu : 24*Real.sqrt t ≤ 1/2) :
    GoodRMS μ u t β M := by
  obtain ⟨E,he,hp,hh⟩ := h
  refine ⟨E,he,hp,fun z hz => ?_⟩
  obtain ⟨s,hs,hb,hl⟩ := hh z hz
  have he : Real.sqrt τ ≤ 3*Real.sqrt t := Real.sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow,Real.sq_sqrt ht.le]
    linarith only [hτ]⟩
  have hs' : s ≤ 24*Real.sqrt t := by linarith only [he,hb]
  exact enlarge _ hs (hs'.trans hu) hs' (Real.sqrt_pos.mpr ht) (Real.exp_pos _).le hl

theorem paid_rms (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {t n : ℝ} (ht : 0 < t) (hn : 0 < n),
    t/n^2 ≤ 1 → n ≤ M → β*M/2 ≤ depth t →
    ∀ (u : Z → UnitTorusL2) (C : ℝ), (∀ z, ‖u z‖ ≤ C) → GoodRMS μ u t β M →
    ∀ {k : ℕ} (b : CellsData Z k), (∫ z, weight (b.m z) ∂μ) ≤ price t →
    let Φ := Sync.heat ht hn
    ∃ F : Z → ℝ, Integrable F μ ∧ (∀ z,
      (⟪Φ (u z),Screen.multiplication (b.m z) (Φ (u z))⟫_ℂ).re ≤ F z) ∧
      (∫ z, F z ∂μ) ≤ 2*threshold t*price t + 2*(power β M/threshold t^7) + C^2*miss M := by
  obtain ⟨D,hD,hh⟩ := heat_rms
  filter_upwards [rms_charge hβ D] with M hM
  intro t n ht hn hu hl hd u C hc hr k b hb Φ
  obtain ⟨E,he,hp,hs⟩ := hr
  have ha : 0 < threshold t := Real.exp_pos _
  let F : Z → ℝ := fun z => threshold t*weight (b.m z)
  let G : Z → ℝ := E.indicator (fun _ => C^2)
  have hf : Integrable F μ := (weight_integrable b).const_mul _
  have hg : Integrable G μ := (integrable_const _).indicator he
  refine ⟨fun z => F z + G z,hf.add hg,?_,?_⟩
  · intro z
    by_cases hz : z ∈ E
    · have hF : 0 ≤ F z := mul_nonneg ha.le (weight_range (b.range z)).1
      refine le_trans ?_ (le_add_of_nonneg_left hF)
      unfold G
      rw [indicator_of_mem hz]
      refine ((Screen.multiplication_mask (b.m z) (b.range z)).upper _).trans
        (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      have hh := Screen.CutHeat.of_radius (div_pos ht (sq_pos_of_pos hn))
        (show 0 < Real.sqrt t/20 by positivity) (χ_measurable t) (χ_range t) (χ_inner ht)
      exact (Φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hh.contract).trans
        (hc z))
    change _ ≤ F z + G z
    unfold G F weight
    rw [indicator_of_not_mem hz,add_zero,Screen.multiplication_inner,Complex.ofReal_re,
      ← integral_const_mul]
    refine integral_mono_of_nonneg
      (.of_forall fun x => mul_nonneg (b.range z x).1 (sq_nonneg _))
      (((b.m z).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _) ?_
    filter_upwards [hh ht hn hu (u z) (hs z hz)] with x hx
    rw [mul_comm (threshold t)]
    apply mul_le_mul_of_nonneg_left _ (b.range z x).1
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hl 4) hD) le_rfl)) 2).trans (hM hd)
  rw [integral_add hf hg]
  unfold F G
  rw [integral_const_mul,integral_indicator he,setIntegral_const,smul_eq_mul,mul_comm _ (C^2)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hb ha.le).trans ?_
  have hpp : 0 < price t := Real.exp_pos _
  have hk : 0 < power β M := Real.exp_pos _
  exact (mul_le_mul_of_nonneg_right (by linarith only [ha] : threshold t ≤ 2*threshold t)
    hpp.le).trans (le_add_of_nonneg_right (by positivity))

end Critical.Shield.Reset
