import Critical.ShortProbeTenth

/-! A single exceptional set with arbitrarily high polynomial price
controls both the middle estimate and the exterior norm. The tenth
moment is unconditional. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source
variable {N c C g : ℝ}

include hw in
theorem size_mono {u : UnitTorusL2} {d : ℝ} (hd : d ≤ c) :
    WeightedSize w d u ≤ WeightedSize w c u := by
  refine Real.sqrt_le_sqrt (integral_mono_ae
    ((priced_mem hw d u).integrable_norm_pow (p := 2) (by decide))
    ((priced_mem hw c u).integrable_norm_pow (p := 2) (by decide)) ?_)
  filter_upwards with x
  have ht := envelope_pos hw d x
  have hs := envelope_pos hw c x
  have hl : envelope w c x ≤ envelope w d x := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (by positivity))))
    (weight_pos hw x).le
  unfold priced
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (inv_anti₀ hs hl) (norm_nonneg _)) _

end Probe

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {r : Record.Band φ W N D ξ a}
  (y : ShortAt r w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "ν₀" => (normalProduct P : Measure (Ω × ℝ))
open Shield.Alarm.OffBall.Source

structure ProbeTests (K c : ℝ) (p : ℕ) where
  tenth : y.Tenth hw h₁ z K
  E : Set (Ω × ℝ)
  meas : MeasurableSet E
  rare : (ν₀).real E ≤ (N⁻¹)^p
  field : ∀ ω ∉ E, Pointwise hw z ((d₀).V ω) (middleBall N w) N K
  input : ∀ ω ∉ E, y.TestSize hw h₁ z ω K c

namespace Probe
variable {A b f α z₁ : ℝ}

theorem bundle (ha : 0 ≤ A) (hb : 0 < b) (hf : 0 < f) (hα : 0 < α) (hz : 0 < z₁) :
    ∃ K₀ c₀ : ℝ, 0 < c₀ ∧ ∀ p : ℕ, ∀ᶠ N in atTop, ∀ {w} (hw : 0 < w) (h₁ : w ≤ 1),
      2*w ≤ 1 → 4*Real.pi*w ≤ 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {φ : UnitTorusMollifier}
        {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {D ξ a : ℝ} {r : Record.Band φ W N D ξ a} (y : ShortAt r w) (z : Record.Box)
        (V : Ω × ℝ → UnitTorusOperator), (∀ u, Measurable (fun ω => V ω u)) →
        (∀ ω, (y.random hw h₁ z).V ω = ((w^2:ℝ):ℂ) • V ω) →
        (∀ ω, KernelCost (smoothing_pos hw) w A b (V ω)) →
        RoughWindow (normalProduct P : Measure (Ω × ℝ)) V (smoothing_pos hw) w N
          (roughThreshold f N 4) z₁ α 1 →
        ∀ {K c : ℝ}, K₀ ≤ K → c ≤ c₀ → Nonempty (y.ProbeTests hw h₁ z K c p) := by
  obtain ⟨C,c,hC,hc,h⟩ := response ha hb
  let K₀ := max (ShortTest.multiplier^5*(1+2*(C*factor c)^10)) (max (32*C*loss c) (C*factor c))
  refine ⟨K₀,c/2,half_pos hc,?_⟩
  intro p
  filter_upwards [h,low_event hf hα hz (max p 5)] with N h h'
  intro w hw h₁ hu hm Ω _ P φ W D ξ a r y z V hv he hk hh K c' hK h₀
  obtain ⟨E,hE,hp,hq⟩ := h' hw h₁ hv hh
  have hn := r.param.hn
  have hi {l : ℕ} (hl : l ≤ max p 5) : (normalProduct P : Measure (Ω × ℝ)).real E ≤ (N⁻¹)^l :=
    hp.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hn) hl)
  have hr (ω) := h hw h₁ hu hm z _ (hk ω)
  have hl : ∀ ω ∉ E, Input hw h₁ z ((y.random hw h₁ z).V ω) (C*cost N) c := by
    intro ω hω
    rw [he]
    exact ((hr ω).2 (hq ω hω)).1
  obtain ⟨hKt,hK'⟩ := max_le_iff.mp hK
  obtain ⟨hKm,hKi⟩ := max_le_iff.mp hK'
  have hg (ω) : Input hw h₁ z ((y.random hw h₁ z).V ω) C c := by
    rw [he]
    exact (hr ω).1
  refine ⟨⟨tenth hw z y h₁ hc hC hg hE (hi (le_max_right _ _)) hl hKt,
    E,hE,hi (le_max_left _ _),?_,?_⟩⟩
  · intro ω hω u hu' v hv'
    rw [he]
    refine (pointwise hw z hn hc hC ((hr ω).2 (hq ω hω)).2 u hu' v hv').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKm (by positivity))
      (div_nonneg (decay_pos hw 16 u v).le (by positivity))
  intro ω hω
  have hs := test_size hw z y h₁ hc (by unfold cost; positivity) (hl ω hω)
  have hc' : cost N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  exact (size_mono hw h₀).trans (hs.trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hc') (factor_nonneg _)).trans hKi))

end Probe
end Critical.ShortTest.ShortAt
