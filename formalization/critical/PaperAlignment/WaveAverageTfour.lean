import PaperAlignment.WaveAverageTsplit

/-! Four-slot estimate using only deterministic locality. A factor R⁴
survives integration after the six powers in each unscaled entry are
paid for. This suffices for the empirical variance at exponential R. -/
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

theorem ScaledKernel.localKernel (h : ScaledKernel K w A C c) :
    LocalKernel K w A (w^4*C) c := by
  refine ⟨h.meas,?_,?_⟩
  · intro z x y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.size z x y) (by positivity)
  intro R hr z t x hx y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.localize hr hx y) (by positivity)

theorem weight7_le {b : ℝ} (hb : 0 < b) (hw : 0 < w) (x : UnitTorus) (p : Edge) (r : Two) :
    weight7 (radialProfile b w) x p r ^ 254 ≤ weight7 (radialProfile b w) x p r := by
  let d := radialProfile b w
  have hh (t : UnitTorus) : d t ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hd (t : UnitTorus) : 0 ≤ d t := (Real.exp_pos _).le
  have he (z : Edge) : edgeWeight d z ≤ 1 :=
    (mul_le_of_le_one_left (hd _) (hh _)).trans (hh _)
  have hn (z : Edge) : 0 ≤ edgeWeight d z := mul_nonneg (hd _) (hd _)
  have h₀ : 0 ≤ weight7 d x p r :=
    mul_nonneg (mul_nonneg (hd _) (hn _)) (mul_nonneg (hn _) (hn _))
  have h₁ : weight7 d x p r ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg (hd x) (hn p))
      ((mul_le_of_le_one_left (hn _) (he _)).trans (he _))).trans
      ((mul_le_of_le_one_left (hn p) (hh x)).trans (he p))
  exact pow_le_of_le_one h₀ h₁ (by norm_num)

def fourRate (c : ℝ) := c/Slots.span (Fin 4)/(7*254)

theorem fourRate_pos (hc : 0 < c) : 0 < fourRate c :=
  div_pos (div_pos hc (Slots.span_pos _)) (by norm_num)

theorem price_from_locality {T : Ξ → Tape j} (h : ScaledKernel K w A (C/w^6) c)
    (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (ht : Measurable T)
    (hs : SpatialSplit (Q : Measure Ξ) T (A*w)) (hB : 0 ≤ B)
    (hb : (∫ x, radialProfile (fourRate c) w x) ≤ B*w^4) :
    connectedPrice Q (centeredRead Q T K ∘ T) ≤
      Slots.prefactor (Fin 4) A c * (2*C)^4 * B^7 * w^4 := by
  have hl := h.localKernel.clusters Q T hw hc (by positivity) ha ht hs
  have hp := Slots.prefactor_nonneg (Fin 4) A c
  have hh := fourRate_pos hc
  refine (radial_cost (b:=fourRate c) hw
    (show 0 ≤ Slots.prefactor (Fin 4) A c * (2*(w^4*(C/w^6)))^4 by positivity)
    hb (fun x p r => (hl x p r).trans
      (mul_le_mul_of_nonneg_left (weight7_le hh hw x p r) (by positivity)))).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Reset.Comparison
end
