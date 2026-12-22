import Critical.SpatialRestartOrbitAdaptiveFactor

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open Shield.Alarm.Mass
open scoped FixedMass
set_option maxHeartbeats 600000

variable {ξ ε κ δ β B N M A : ℝ}


open Trajectory.FirstContact.Outer.Modulation

theorem adaptive_leg {C : ℝ} (hk : 0 < κ) (_hx : 0 < ξ)
    (hε : 0 < ε) (hs : 512*ε ≤ ξ) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, LegWindow (κ/N^ε) ξ N ∧
      (4+40*C)*|shellFactor (κ/N^ε)| *(2+4*packing (κ/N^ε)) ≤ legLimit ξ N := by
  filter_upwards [(tendsto_rpow_atTop hε).eventually (adaptive_constants hk hC),
    eventually_ge_atTop (1:ℝ)] with N hu hn
  have hp := zero_lt_one.trans_le hn
  have he : (N^ε)^32 ≤ legLimit ξ N := by
    unfold legLimit
    rw [←Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [hs])
  refine ⟨?_,hu.2.2.trans he⟩
  have hk' : 0 < κ/N^ε := by positivity
  have h := Real.one_le_rpow hn (by positivity : 0 ≤ ξ/16)
  change 1 ≤ legLimit ξ N at h
  have h₀ := packing_nonneg (κ/N^ε)
  have h₁ := hu.1.trans he
  let c := |thermalFactor (κ/N^ε)| * (1+packing (κ/N^ε))
  have h₂ : c ≤ legLimit ξ N := hu.2.1.trans he
  let X := legLimit ξ N
  have hp := zero_lt_one.trans_le h
  have hh : X ≤ X^8 := le_self_pow₀ h (by decide)
  have hi : N^ξ = X^8*X^8 := by
    unfold X legLimit
    rw [← pow_add,← Real.rpow_mul_natCast (zero_le_one.trans hn)]
    congr 1
    norm_num
  refine ⟨h,fun hc hd hu hw => leg_cost hk' h hc hd hu hw ?_,?_⟩
  · rw [hi]
    exact mul_le_mul_of_nonneg_right (h₁.trans hh) (by positivity)
  intro A σ ha hs hu
  have he' : 1+packing (κ/N^ε)*A ≤ (1+packing (κ/N^ε))*X := by
    linarith only [mul_le_mul_of_nonneg_left hu h₀,h,show X = legLimit ξ N from rfl]
  rw [hi,mul_right_comm (thermalFactor (κ/N^ε))]
  refine mul_le_mul_of_nonneg_right ?_ hs
  refine le_trans ?_ (mul_le_mul (h₂.trans hh) hh hp.le (by positivity))
  exact (mul_le_mul (le_abs_self _) he' (by positivity) (abs_nonneg _)).trans_eq
    (by unfold c; ring)


theorem adaptive_flat (hk : 0 < κ) (hx : 0 < ξ)
    (hε : 0 < ε) (hv : 512*ε ≤ ξ) :
    ∀ᶠ N in atTop, FlatWindow (κ/N^ε) ξ N := by
  obtain ⟨C,hc,hs⟩ := flat_smooth
  filter_upwards [adaptive_leg hk hx hε hv hc,eventually_gt_atTop (0:ℝ)]
    with N hh hn
  obtain ⟨h,h₂⟩ := hh
  let c := (4+40*C)*|shellFactor (κ/N^ε)| *(2+4*packing (κ/N^ε))
  change c ≤ legLimit ξ N at h₂
  have h₀ := packing_nonneg (κ/N^ε)
  let X := legLimit ξ N
  have hh : X ≤ X^8 := le_self_pow₀ h.lower (by decide)
  have hp := zero_lt_one.trans_le h.lower
  have hi : N^ξ = X^8*X^8 := by
    unfold X legLimit
    rw [← pow_add,← Real.rpow_mul_natCast hn.le]
    congr 1
    norm_num
  refine ⟨h,C,hc,hs,?_⟩
  intro K σ ha hσ hu
  have he' : rowEnergy (κ/N^ε) K+rowEnergy (κ/N^ε) K ≤ (2+4*packing (κ/N^ε))*X := by
    unfold rowEnergy
    linarith only [mul_le_mul_of_nonneg_left hu h₀,h.lower,show X = legLimit ξ N from rfl]
  rw [hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (h₂.trans hh) hh hp.le
    (by positivity)) hσ)
  have hn' : 0 ≤ rowEnergy (κ/N^ε) K := by unfold rowEnergy; positivity
  have hb : (4+40*C)*shellFactor (κ/N^ε)*(rowEnergy (κ/N^ε) K+rowEnergy (κ/N^ε) K) ≤
      (4+40*C)*|shellFactor (κ/N^ε)| *((2+4*packing (κ/N^ε))*X) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      he' (by positivity) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb hσ).trans_eq ?_)
  · exact le_of_eq (by ring)
  unfold c
  ring

end Critical.LinearFlow.Meter
