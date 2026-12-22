import PaperAlignment.PrefixLogSpatial

/-! Integrating a spatially localized tensor costs at most 43 powers of
one plus the logarithm for cumulants of orders one through four. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.LogBound
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance logWeighFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance logWeighProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 980000



variable {n l α : ℕ} {κ K H q x B : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

variable {N D : ℝ}

theorem fee_stretch (hk : 0 < κ) (hd : 1 ≤ D) :
    polyFee (κ/D) ≤ polyFee κ*D^8 := by
  unfold polyFee
  rw [← mul_pow]
  have hD := zero_lt_one.trans_le hd
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [add_mul,one_mul]
  have he : (κ/D/2048)⁻¹ = (κ/2048)⁻¹*D := by field_simp; ring
  rw [he]
  exact add_le_add hd le_rfl

theorem weighted (hk : 0 < κ) (hK : 0 ≤ K) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {N B x : ℝ} {n : ℕ} {C : Ends (Fin n) → ℂ},
      1 ≤ N → 0 ≤ B → 0 < n → n ≤ 4 →
      Spread κ (Real.exp x) K C →
      (∀ z, ‖C z‖ ≤ B/(Real.exp x)^(6*n)) →
      ∀ e : Fin n × Bool ≃ Fin ((2*n-1)+1),
        ordinaryCumulantNorm n (Real.exp x) (C ∘ Segment.site e) ≤
          T*scale N^43*(B+(N⁻¹)^4) := by
  obtain ⟨J,hJ⟩ := spatial_cost (show 0 < κ/16 by positivity)
  have hj := hJ.bound
  have hf : 0 ≤ polyFee κ := by unfold polyFee; positivity
  refine ⟨polyFee κ*2^43*(Real.exp 4+K)*(1+J)^7,by positivity,?_⟩
  intro N B x n C hn hb h₀ h₁ hs hh e
  have hd := scale_one hn
  let D := 2*scale N
  have hD : 1 ≤ D := by unfold D; linarith
  have hD' := zero_lt_one.trans_le hD
  have hw : SpatialCost (κ/D/16) (J*D^5) := by
    rw [show κ/D/16 = κ/16/D by ring]
    exact stretch hJ hD
  have h₃ : (1+J*D^5)^7 ≤ (1+J)^7*(D^5)^7 := by
    rw [← mul_pow,add_mul,one_mul]
    exact pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ hD) le_rfl) _
  have h₂ : B*Real.exp 4 + K*(N⁻¹)^4 ≤ (Real.exp 4+K)*(B+(N⁻¹)^4) := by
    nlinarith [mul_nonneg hK hb, mul_nonneg (Real.exp_pos 4).le (show 0 ≤ (N⁻¹)^4 by positivity)]
  have he := spread_relative (localized hs hn hK hb hh) (by positivity) (by positivity) h₁ h₀ e hw
  refine he.trans ((mul_le_mul (mul_le_mul (fee_stretch hk hD) h₂ (by positivity)
    (by positivity)) h₃ (by positivity) (by positivity)).trans_eq ?_)
  unfold D
  ring

end Critical.Shield.Alarm.Mass.Force.Mean.LogBound
