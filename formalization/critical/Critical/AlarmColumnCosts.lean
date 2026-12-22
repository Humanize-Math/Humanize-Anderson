import Critical.AlarmColumnDecay

/-! Scale-correct physical bounds on two- and three-point marginals.
The radial estimates may be for one law or a difference of two laws.
No stationarity assumption is used in this reduction. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance colCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance colCostsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 920000


variable {κ C A x : ℝ} (d : SpatialCost κ C) {u : UnitTorusL2}

local notation "w" => Real.exp x

theorem LocalizedCost.mono {B : ℝ} (h : LocalizedCost x A u) (he : A ≤ B) :
    LocalizedCost x B u :=
  ⟨h.size.trans he,h.moment.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)⟩

include d

theorem SpatialCost.pair {F : UnitTorus → UnitTorus → ℂ}
    (he : ⇑u =ᵐ[(volume : Measure UnitTorus)] fun p => ∫ q, F q (q-p))
    (ha : 0 ≤ A) (hf : ∀ p q, ‖F p q‖ ≤ (A / w^4) * radial κ w (p-q)) :
    LocalizedCost x (C*A) u := by
  have hw := Real.exp_pos x
  have hh : ∀ᵐ p ∂(volume : Measure UnitTorus), ‖u p‖ ≤ (A/w^4)*radial κ w p := by
    filter_upwards [he] with p hp
    rw [hp]
    refine (norm_integral_le_of_norm_le (integrable_const ((A/w^4)*radial κ w p))
      (.of_forall fun q => ?_)).trans_eq (by simp)
    simpa only [sub_sub_cancel] using hf q (q-p)
  exact (d.located (by positivity) hh).mono (by apply le_of_eq; field_simp; ring)

theorem SpatialCost.triple {F : UnitTorus → UnitTorus → UnitTorus → ℂ}
    (he : ⇑u =ᵐ[(volume : Measure UnitTorus)] fun p => ∫ q, ∫ r, F q (q-p) r)
    (ha : 0 ≤ A)
    (hf : ∀ p q r, ‖F p q r‖ ≤ (A/w^6) * radial κ w (p-q) * radial κ w (r-p)) :
    volumeCost u ≤ radiusTime x * (C^2*A) := by
  have hw := Real.exp_pos x
  have hc := d.bound
  let B := (A/w^6)*(C*w^4)
  have hb : 0 ≤ B := by unfold B; positivity
  have hh : ∀ᵐ p ∂(volume : Measure UnitTorus), ‖u p‖ ≤ B*radial κ w p := by
    filter_upwards [he] with p hp
    rw [hp]
    refine (norm_integral_le_of_norm_le (integrable_const (B*radial κ w p))
      (.of_forall fun q => ?_)).trans_eq (by simp)
    have hi : Integrable (fun r => radial κ w (r-q)) :=
      ((radial_cont κ w).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (norm_integral_le_of_norm_le (hi.const_mul ((A/w^6)*radial κ w p))
      (.of_forall fun r => ?_)).trans ?_
    · simpa only [sub_sub_cancel] using hf q (q-p) r
    rw [integral_const_mul,integral_sub_right_eq_self]
    refine (mul_le_mul_of_nonneg_left (d.integral _ hw)
      (mul_nonneg (by positivity) (radial_pos _ _ _).le)).trans_eq ?_
    unfold B
    ring
  exact (d.l1 hw hb hh).trans_eq (by unfold B radiusTime; field_simp; ring)

end Critical.Shield.Alarm.Mass
