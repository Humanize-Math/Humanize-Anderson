import Critical.JointOffArcs

/-! A deterministic estimate used only in the transfer through time.
The spatial integrals reduce the cost to the inverse square of the
relative radius, uniformly in the absolute cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {R T w A b M D : ℝ}

theorem tested_cost (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w R T A : ℝ}, 0 < w → 0 < R → 0 ≤ T → 0 ≤ A →
      ∀ ψ F : Test, (∀ x y, ‖ψ (x,y)‖ ≤ T/R^2*coarsePolynomialWeight R x) →
        (∀ x y, |F (x,y)| ≤ A*w⁻¹^6*edge b w x y) →
        |∫ z, ψ z * F z ∂haar| ≤ C*T*A/(w/R)^2 := by
  obtain ⟨M,hM,hm⟩ := edges hb
  obtain ⟨D,hD,hd⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨M*D,by positivity,?_⟩
  intro w R T A hw hr ht ha ψ F hψ hF
  letI : Fact (0 < (1:ℝ)/R) := ⟨one_div_pos.mpr hr⟩
  let W : UnitTorus → ℝ := coarsePolynomialWeight R
  let c := T/R^2*(A*w⁻¹^6)
  have hc : 0 ≤ c := by unfold c; positivity
  let G (z : space) := c*W z.1*edge b w z.1 z.2
  have hwc : Continuous W := continuous_coarsePolynomialWeight R
  have hgc : Continuous G := by unfold G edge; fun_prop
  have hi : Integrable G haar := hgc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he (z : space) : |ψ z * F z| ≤ G z := by
    have hh := hψ z.1 z.2
    rw [Real.norm_eq_abs] at hh
    rw [abs_mul]
    refine (mul_le_mul hh (hF z.1 z.2) (abs_nonneg _) ((abs_nonneg _).trans hh)).trans_eq ?_
    unfold G c W
    ring
  have hi' : Integrable (fun z => ψ z * F z) haar :=
    (ψ.continuous.mul F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine abs_integral_le_integral_abs.trans ((integral_mono hi'.abs hi he).trans ?_)
  rw [integral_prod G hi]
  have haux (x : UnitTorus) : (∫ y : UnitTorus, G (x,y)) ≤ (c*(M*w^4))*W x := by
    dsimp only [G]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hm hw x)
      (mul_nonneg hc (coarsePolynomialWeight_nonneg _))).trans_eq (by ring)
  have hwi : Integrable W := hwc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi.integral_prod_left (hwi.const_mul _) haux).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hd hr) (by positivity : 0 ≤ c*(M*w^4))).trans_eq ?_
  unfold c
  field_simp
  ring

theorem triple_cost {γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w R T : ℝ}, 0 < w → 0 < R → 0 ≤ T →
      ∀ ψ F M : Test, (∀ x y, ‖ψ (x,y)‖ ≤ T/R^2*coarsePolynomialWeight R x) →
        (∀ x y, |F (x,y)| ≤ A*w⁻¹^6*edge b w x y) → Link M w D γ →
        |∫ z, ψ z * triple M F z ∂haar| ≤ C*T/(w/R)^2 := by
  let c := min b γ
  have hc : 0 < c := lt_min hb hγ
  obtain ⟨E,hE,he⟩ := edges (half_pos hc)
  obtain ⟨U,hU,hu⟩ := tested_cost (half_pos hc)
  refine ⟨U*(A^2*D*E^2),by positivity,?_⟩
  intro w R T hw hr ht ψ F M hψ hf hm
  have hf' (x y : UnitTorus) : |F (x,y)| ≤ A*w⁻¹^6*edge c w x y :=
    (hf x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (div_nonneg dist_nonneg hw.le))) (by positivity))
  have hh := triple_decay hc hw hd ha he (hm.slower hw hd (min_le_right _ _)) hf'
  exact (hu hw hr ht (by positivity : 0 ≤ A^2*D*E^2) _ _ hψ hh).trans_eq (by ring)

end Critical.Shield.Alarm.OffBall.Source
