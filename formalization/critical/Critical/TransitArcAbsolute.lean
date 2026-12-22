import Critical.TransitArcCentering
import Critical.ClockDiagonalJet
import Critical.MeterMomentGap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open TwoLoop.Return.Difference Shield.Method.Vary.Gauge Shield.Alarm.Mass.Force
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N H C D E : ℝ} {V W : Grid 4 → Ω → ℝ}

structure AbsoluteCost (N C D E : ℝ) : Prop where
  positive : 0 < N
  mean : D ≤ E/4
  second : ∃ H > 0, N*(2*H^3*(D+D)+C) ≤ H^2*E

theorem LowChange.of_absolute (hc : AbsoluteCost N C D E)
    (hv : FourthBound μ (V 0) C) (hw : FourthBound μ (W 0) C)
    (hi : ∀ k, lowProbe k → Integrable (V k) μ ∧ Integrable (W k) μ)
    (hh : ∀ k, lowProbe k → (∫ z, |V k z-W k z| ∂μ) ≤ D) :
    LowChange μ N V W E := by
  obtain ⟨H,hp,he⟩ := hc.second
  have h₀ := hh 0 (.inl rfl)
  have he' : 0 ≤ E := by
    have := (integral_nonneg (fun z => abs_nonneg _)).trans (h₀.trans hc.mean)
    linarith
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hv.compare hw hp.le h₀) hc.positive.le).trans he
  intro i j
  have hm (k) (hk : lowProbe k) : |(mean μ V - mean μ W) k - 0| ≤ E/4 := by
    obtain ⟨h₁,h₂⟩ := hi k hk
    rw [sub_zero,Pi.sub_apply,mean,mean,← integral_sub h₁ h₂,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans ((hh k hk).trans hc.mean)
  exact cosine_centered he' (hm _ (.inl rfl)) (hm _ (.inr ⟨i,j,.inl rfl⟩))
    (hm _ (.inr ⟨i,j,.inr rfl⟩))

end Critical.LinearFlow.Meter
