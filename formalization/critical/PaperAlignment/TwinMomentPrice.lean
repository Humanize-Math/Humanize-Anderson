import PaperAlignment.TwinMomentSpread

/-! Integrated bounds of order R^(2n-4) for all high scalar cumulants.
Here R is the length scale, equal to the square root of the heat time. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
open Alarm.Mass.Force
variable {n : ℕ} {V : Ξ → Edge → ℂ}
local notation "μ₀" => (Q : Measure Ξ)
local notation "νₑ" => Contact.endpointVolume


theorem twin_price {T : Ξ → Tape j} (h : ScaledKernel K w A C c)
    (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (ht : Measurable T)
    (hs : SpatialSplit μ₀ T (A*w))
    (he : V = centeredRead Q T (unscaled w K) ∘ T)
    (hf : Waves.Kernel.Field Q V) {X : Ξ → ℝ}
    (hr : Waves.Kernel.Represents νₑ V X (fun _ => 1))
    (hn : 3 ≤ n) (hu : n ≤ 6) {J : ℝ} (hj : SpatialCost (c/Slots.span (Fin n)/144/16) J) :
    |realTestedCumulant μ₀ X n| ≤
      Slots.prefactor (Fin n) A c * (2*C)^n * (1+J)^11 * w^(2*n-4) := by
  have hp := Slots.prefactor_nonneg (Fin n) A c
  have hV : ∀ u p, ‖V u p‖ ≤ 2*(w^4*(C/w^6))/w^4 := by
    intro u p
    have hl := (h.undo hw).localKernel.centered Q T hw (by positivity) ht
    rw [he]
    exact (hl.bound T hw hc (by positivity) ht p).size u
  have hL := twin_spread h hw hc hC ha ht hs he n
  nth_rw 1 [← Real.exp_log hw] at hL
  have hI := hL.integrate_six (div_pos hc (Slots.span_pos _)) (by positivity) hu (by omega) hj
  rw [Real.exp_log hw,show 2*n = (2*n-4)+4 by omega,pow_add,
    mul_div_mul_right _ _ (pow_ne_zero _ hw.ne')] at hI
  rw [← Real.norm_eq_abs,← Complex.norm_real,twin_integral n hf hV hr]
  exact (norm_integral_le_integral_norm _).trans ((div_le_iff₀ (by positivity)).mp hI)

theorem twin_price_scale (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (hb : 0 < β) :
    ∀ᶠ k in atTop, ∀ {w : ℝ}, 0 < w → w^2 = time (2*β*scale k) →
    ∀ {j : ℕ} {K : Tape j → Edge → ℂ} {T : Ξ → Tape j} {V : Ξ → Edge → ℂ},
    ScaledKernel K w A C c → Measurable T → SpatialSplit μ₀ T (A*w) →
    V = centeredRead Q T (unscaled w K) ∘ T → Waves.Kernel.Field Q V →
    ∀ {X : Ξ → ℝ}, Waves.Kernel.Represents νₑ V X (fun _ => 1) →
    ∀ n : ℕ, 3 ≤ n → n ≤ 6 → |realTestedCumulant μ₀ X n| ≤ 1/scale k^3 := by
  suffices hh : ∀ᶠ k in atTop, ∀ n ∈ Finset.Icc 3 6, ∀ {w : ℝ}, 0 < w →
      w^2 = time (2*β*scale k) →
      ∀ {j : ℕ} {K : Tape j → Edge → ℂ} {T : Ξ → Tape j} {V : Ξ → Edge → ℂ},
      ScaledKernel K w A C c → Measurable T → SpatialSplit μ₀ T (A*w) →
      V = centeredRead Q T (unscaled w K) ∘ T → Waves.Kernel.Field Q V →
      ∀ {X : Ξ → ℝ}, Waves.Kernel.Represents νₑ V X (fun _ => 1) →
      |realTestedCumulant μ₀ X n| ≤ 1/scale k^3 by
    filter_upwards [hh] with k hk w hw hw' j K T V hh ht hs he hf X hr n hn hu
    exact hk n (Finset.mem_Icc.mpr ⟨hn,hu⟩) hw hw' hh ht hs he hf hr
  apply (eventually_all_finset _).mpr
  intro n hn
  obtain ⟨hn,hu⟩ := Finset.mem_Icc.mp hn
  have hc' : 0 < c/Slots.span (Fin n) := div_pos hc (Slots.span_pos _)
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < c/Slots.span (Fin n)/144/16)
  let H := Slots.prefactor (Fin n) A c * (2*C)^n * (1+J)^11
  have hp := Slots.prefactor_nonneg (Fin n) A c
  have hJ := hj.bound
  have hH : 0 ≤ H := by unfold H; positivity
  filter_upwards [wave_time_cost hb H 3, wave_time_cost hb 1 0] with k hk hl
  intro w hw hw' j K T V h ht hs he hf X hr
  rw [← hw'] at hk hl
  simp only [one_mul,pow_zero,mul_one] at hl
  have hh : w ≤ 1 := by nlinarith
  exact (twin_price h hw hc hC ha ht hs he hf hr hn hu hj).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le hh (by omega)) hH).trans
      ((le_div_iff₀ (pow_pos (by unfold scale; positivity) 3)).mpr hk))

end Critical.Shield.Reset.Comparison
end
