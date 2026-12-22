import Critical.ClockCharacterGenerator

/-! Trade any fixed positive power for spatial summability at the initial scale. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}


variable {n : ℕ} {a K J b H : ℝ} {Y F : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x


variable {δ N q : ℝ}

theorem interpolate (h : Spread a w K Y) (hq : 0 < q) (hb : Height x b Y)
    (θ : ℝ) (hθ : 0 < θ) :
    Spread (a/(θ+1)) w (q⁻¹*b+q^θ*K) Y := by
  intro z i j
  let y := a/(θ+1) * (dist (z i) (z j)/w)
  have he : Real.exp y ≤ q⁻¹ + q^θ * Real.exp ((θ+1)*y) := by
    by_cases h : Real.exp y ≤ q⁻¹
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hh : 1 ≤ q * Real.exp y := by
      rw [← div_le_iff₀' hq,one_div]
      exact (not_le.mp h).le
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have ht : Real.exp ((θ+1)*y) = (Real.exp y)^θ*Real.exp y := by
      rw [← Real.exp_mul,← Real.exp_add]
      congr 1
      ring
    rw [ht,← mul_assoc,← Real.mul_rpow hq.le (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hh hθ.le)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  rw [show (θ+1)*y = a*(dist (z i) (z j)/w) by unfold y; field_simp; ring] at he
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg (Y z))).trans ?_
  rw [mul_add,add_div,mul_comm _ q⁻¹,mul_div_assoc,mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hb z) (by positivity)) ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := h z i j
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at ha
  exact ha

theorem interpolate_price (hδ : 0 < δ) (hK : 0 ≤ K) (hH : 0 ≤ H) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N x : ℝ} {Y : Ends (Fin n) → ℂ}, 1 ≤ N →
      Spread a (Real.exp x) K Y → Height x (H/N^2) Y →
      Bounds Y x (C*N^δ/N^2) := by
  obtain ⟨J,hj⟩ := spatial_cost (by positivity : 0 < a/(2/δ+1)/2/64/16)
  have hJ := hj.bound
  have hc : 0 ≤ fee (a/(2/δ+1)) J := fee_nonneg hJ
  refine ⟨fee (a/(2/δ+1)) J*(H+K),by positivity,?_⟩
  intro N x Y hN hs ht
  have hp := zero_lt_one.trans_le hN
  have hh := interpolate hs (by positivity : 0 < N^(-δ)) ht (2/δ) (by positivity)
  refine ⟨a/(2/δ+1),_,J,by positivity,by positivity,hJ,hh,hj,?_⟩
  rw [← Real.rpow_mul hp.le,show -δ*(2/δ) = -(2:ℝ) by field_simp; ring,
    Real.rpow_neg hp.le,inv_inv,Real.rpow_neg hp.le,Real.rpow_two]
  have he := mul_le_mul_of_nonneg_right
    (Real.one_le_rpow hN hδ.le) (mul_nonneg hc hK)
  rw [one_mul] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (N^2)⁻¹ by positivity)]

end Critical.TwoLoop.Physical.Character
