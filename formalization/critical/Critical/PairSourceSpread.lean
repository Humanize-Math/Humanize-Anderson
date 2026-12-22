import Critical.MeanDuhamel
import Critical.AlarmScaleExponent

/-! Eighth-power relative norms from the endpoint estimates.
No stationarity of mixed insertions is needed for this comparison. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceSpreadProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 580000



variable {n l : ℕ} {κ K J x : ℝ} {C : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x

def polyFee (κ : ℝ) := (1+(κ/2048)⁻¹)^8

theorem poly_fee {s : ℝ} (hk : 0 < κ) (hs : 0 ≤ s) :
    (1+s)^8 ≤ polyFee κ * Real.exp (4*(κ/1024)*s) := by
  let c := κ/2048
  have hc : 0 < c := by unfold c; positivity
  have hcx : c*s ≤ Real.exp (c*s) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have he : 1 ≤ Real.exp (c*s) := Real.one_le_exp_iff.mpr (mul_nonneg hc.le hs)
  have hu : s ≤ c⁻¹*Real.exp (c*s) := by
    have h := mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1+s) (add_le_add he hu) 8).trans_eq ?_
  rw [show Real.exp (c*s)+c⁻¹*Real.exp (c*s) = (1+c⁻¹)*Real.exp (c*s) by ring,
    mul_pow,← Real.exp_nat_mul]
  unfold c polyFee
  push_cast
  ring_nf

theorem spread_fee (hk : 0 < κ) (e : Fin n × Bool ≃ Fin (l+1)) (z : Fin l → UnitTorus) :
    uvScaledExteriorWeight w 8 z * ‖C (Segment.site e z)‖ ≤
      polyFee κ * weighed (κ/1024) w C (Segment.site e z) := by
  let y := Segment.site e z
  have h₁ : uvVertexDiameter (Fin.cons (α := fun _ => UnitTorus) 0 z) ≤ extent y := by
    apply Finset.sup'_le
    rintro ⟨i,j⟩ _
    simpa only [y,Segment.site,comp_apply,Equiv.apply_symm_apply] using
      extent_dist y (e.symm i) (e.symm j)
  have hs := div_le_div_of_nonneg_right h₁ (Real.exp_pos x).le
  have hh := uvVertexDiameter_nonneg (Fin.cons (α := fun _ => UnitTorus) 0 z)
  have h₂ := pow_le_pow_left₀ (by positivity) (add_le_add_left hs 1) 8
  have h₃ := poly_fee hk (div_nonneg (extent_nonneg y) (Real.exp_pos x).le)
  exact (mul_le_mul_of_nonneg_right (h₂.trans h₃) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

theorem spread_relative (h : Spread κ w K C) (hk : 0 < κ) (hK : 0 ≤ K) (hn : n ≤ 4)
    (hp : 0 < n) (e : Fin n × Bool ≃ Fin ((2*n-1)+1)) (hj : SpatialCost (κ/16) J) :
    ordinaryCumulantNorm n w (C ∘ Segment.site e) ≤ polyFee κ * K * (1+J)^7 := by
  let l := 2*n-1
  have hl : l ≤ 7 := by unfold l; omega
  have hf : 0 ≤ polyFee κ := by unfold polyFee; positivity
  have hw : 0 < w := Real.exp_pos x
  have hJ := hj.bound
  have hg : Continuous (fun z : Fin l → UnitTorus => ∏ i, radial (κ/16) w (z i)) :=
    continuous_finset_prod _ fun i _ => (radial_cont _ _).comp (continuous_apply i)
  have hb := hg.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have h₀ : (∫ z, uvScaledExteriorWeight w 8 z * ‖C (Segment.site e z)‖) ≤
      polyFee κ * (K/w^(6*n)*(J*w^4)^l) := by
    refine (integral_mono_of_nonneg (.of_forall fun z =>
      mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hw 8 z)) (norm_nonneg _))
      ((hb.const_mul (K/w^(6*n))).const_mul (polyFee κ)) (.of_forall fun z => ?_)).trans ?_
    · exact (spread_fee hk e z).trans (mul_le_mul_of_nonneg_left
        (h.relative hw hk hK hn hl e z) hf)
    · rw [integral_const_mul,integral_const_mul,integral_fintype_prod_eq_pow,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg (fun _ => (radial_pos _ _ _).le)) (hj.integral _ hw) l)
        (by positivity)) hf
  have hi : J^l ≤ (1+J)^7 :=
    (pow_le_pow_left₀ hJ (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hJ) hl)
  refine (mul_le_mul_of_nonneg_left h₀ (zpow_nonneg hw.le (4-2*(n:ℤ)))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi (mul_nonneg hf hK))
  rw [zpow_sub₀ hw.ne',show (2*(n:ℤ)) = ((2*n:ℕ):ℤ) by norm_cast,
    zpow_natCast,show w^(4:ℤ) = w^(4:ℕ) from zpow_natCast w 4,mul_pow,← pow_mul]
  have he : 4*l+4 = 6*n+2*n := by unfold l; omega
  calc
    _ = polyFee κ*K*J^l*(w^(4*l)*w^4)/(w^(6*n)*w^(2*n)) := by ring
    _ = _ := by
      rw [← pow_add,← pow_add,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hw.ne')]

end Critical.Shield.Alarm.Mass.Force.Mean
