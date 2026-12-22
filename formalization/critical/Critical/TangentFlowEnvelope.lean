import Critical.TangentFlowWave


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

/-! Domination for the connector is local in time and independent of
the Fourier entries. It applies to a whole family of marked samples
with a single integrable majorant. -/
variable {A : Ω → ℝ} {C : ℝ} {U : ℝ → Random Ω} {F : ℝ → I → Random Ω}

theorem dominated (a : RealAxis.HeatSymbol) (t : ℝ) :
    ∃ p : I → ℝ, Summable p ∧ (∀ l, 0 ≤ p l) ∧
        ∀ᶠ s in 𝓝 t, ∀ l, ‖coeff a s l‖ ≤ p l := by
  let c := 2*radiusTime (t+1) / (2*radiusTime (t-1))
  have hl := pos (t-1)
  have hr := pos (t+1)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨_,(multiplier_sum a (t-1)).mul_left c,
    fun l => mul_nonneg hc (multiplier_pos a _ l).le,?_⟩
  filter_upwards [Icc_mem_nhds (show t-1<t by linarith) (show t<t+1 by linarith)]
    with s hs l
  change ‖coeff a s l‖ ≤ c*multiplier a (t-1) l
  rw [coeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (multiplier_pos a s l),
    multiplier,multiplier,← mul_assoc,show c*(2*radiusTime (t-1)) = 2*radiusTime (t+1)
      from div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (time_order hs.2) zero_le_two) (Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right (time_order hs.1) (a.pos l).le]))
      (Real.exp_pos _).le (by positivity)

theorem measured_speed (hh : ∀ l, Measurable (F t l))
    (h : ∀ z, Trace a t (fun s => U s z) (fun l => F t l z)) :
    Measurable (speed U t) := by
  refine measurable_of_tendsto_metrizable' (f:=fun s : Finset I => fun z =>
    ∑ l ∈ s, coeff a t l * F t l z) atTop (fun s => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact Finset.measurable_sum _ fun l _ => measurable_const.mul (hh l)
  exact fun z => (h z).series

theorem Curve.of_traces (hA : ∀ z, 0 ≤ A z) (hc : 0 ≤ C)
    (h : ∀ᶠ s in 𝓝 t, Measurable (U s) ∧ (∀ l, Measurable (F s l)) ∧
      (∀ z, Trace a s (fun v => U v z) (fun l => F s l z)) ∧
      (∀ z, ‖U s z‖ ≤ C*A z) ∧ (∀ l z, ‖F s l z‖ ≤ C*A z)) :
    Curve a t A U (F t) := by
  obtain ⟨p,hp,hpp,hb⟩ := dominated a t
  have hh : ∀ᶠ s in 𝓝 t, ∀ l z, ‖coeff a s l * F s l z‖ ≤ p l*C*A z := by
    filter_upwards [hb,h] with s h₁ h₂ l z
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (h₁ l) (h₂.2.2.2.2 l z) (norm_nonneg _) (hpp l)
  let K := (∑' l, p l)*C
  have hk : 0 ≤ K := mul_nonneg (tsum_nonneg hpp) hc
  have hs : ∀ᶠ s in 𝓝 t, ∀ z, ‖speed U s z‖ ≤ K*A z := by
    filter_upwards [h,hh] with s h₁ h₂ z
    exact (h₁.2.2.1 z).series.norm_le_of_bounded ((hp.hasSum.mul_right C).mul_right _)
      (fun l => h₂ l z)
  obtain ⟨hm,hf,he,hu,hl⟩ := h.self_of_nhds
  refine ⟨⟨hA,hm,C,hc,hu⟩,⟨hA,measured_speed hf he,K,hk,hs.self_of_nhds⟩,?_,
    fun l => ⟨hA,hf l,C,hc,hl l⟩,fun z => (he z).series,
      _,hp.mul_right C,fun l => mul_nonneg (hpp l) hc,hh.self_of_nhds⟩
  refine ⟨max C K,le_max_of_le_left hc,?_⟩
  filter_upwards [h,hs] with s hm hz
  exact ⟨hm.1,fun z => ⟨(hm.2.2.1 z).diff,
    (hm.2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hA z)),
    (hz z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA z))⟩⟩


end Critical.Tangent.Cubic
