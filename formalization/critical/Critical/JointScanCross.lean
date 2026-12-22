import Critical.JointOffFlowMoments
import Critical.AlarmFluxCell

/-! The two cross terms in a marked heat flow. Each term needs only
one of the ordinary field's local envelopes. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {b c a t w z₀ z₁ A D H L B C S : ℝ} {M : Test} {x y : UnitTorus}

def mixed (F M G : Test) (xy : space) :=
  ∫ u, F (xy.1,u.1)*M u*G (u.2,xy.2) ∂haar

theorem cross_formula (F M G : Test) (xy : space) :
    (triple M (F+G) - triple M F - triple M G) xy = mixed F M G xy + mixed G M F xy := by
  have hi (A B : Test) : Integrable (fun u : space => A (xy.1,u.1)*M u*B (u.2,xy.2)) haar := by
    have hc : Continuous (fun u : space => A (xy.1,u.1)*M u*B (u.2,xy.2)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ u, integrand (F+G) M xy u ∂haar) -
    (∫ u, integrand F M xy u ∂haar) - (∫ u, integrand G M xy u ∂haar) = _
  unfold mixed
  rw [← integral_sub (integrand_int _ _ _) (integrand_int _ _ _),
    ← integral_sub (show Integrable (fun u => integrand (F+G) M xy u - integrand F M xy u) haar from
      (integrand_int _ _ _).sub (integrand_int _ _ _)) (integrand_int _ _ _),
    ← integral_add (hi F G) (hi G F)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [integrand,ContinuousMap.add_apply]
  ring

theorem cross_measurable {Z : Type} [MeasurableSpace Z] {F G : Z → Test}
    (hf : Measurable (joint F)) (hg : Measurable (joint G)) (M : Test) :
    Measurable (joint (fun u => triple M (F u + G u) - triple M (F u) - triple M (G u))) := by
  have h : Measurable (joint (fun u => F u + G u)) := hf.add hg
  exact ((triple_measurable h M).sub (triple_measurable hf M)).sub (triple_measurable hg M)

theorem mixed_envelope (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ}, 0 < w → ∀ {M : Test}, Link M w D c →
    ∀ x y, ∀ {F G : Test} {A S : ℝ}, 0 ≤ A → 0 ≤ S →
      (∀ u, |F (x,u)| ≤ A/w^6*physicalNonlinearWeight w (dist x u)) →
      (∀ u, |G (u,y)| ≤ S/w^6*physicalNonlinearWeight w (dist u y)) →
      |w^6*(1+dist x y/w)^16*mixed F M G (x,y)| ≤ B*(A*S) := by
  obtain ⟨C,hC,hConv⟩ := exists_integral_physicalNonlinearWeight_convolution_le
  have h₀ := loss_nonneg c
  refine ⟨D*loss c*C^2,by positivity,?_⟩
  intro w hw M hm x y F G A S ha hs hF hG
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  let W (p : space) := physicalNonlinearWeight w (dist p.1 p.2)
  have hwc : Continuous W := continuous_physicalNonlinearWeight_dist hw
  have hm' (p : space) : |M p| ≤ D*loss c*w⁻¹^2*W p :=
    (hm p.1 p.2).trans ((mul_le_mul_of_nonneg_left (edge_polynomial hc hw p.1 p.2)
      (by positivity)).trans_eq (by unfold W; ring))
  have hp : 0 < (1+dist x y/w)^16 := by positivity
  have h := abs_integral_triple_kernel_le volume F M G W F.continuous M.continuous G.continuous hwc
    (fun p => physicalNonlinearWeight_nonneg _ _) (div_nonneg ha (by positivity))
    (by positivity : 0 ≤ D*loss c*w⁻¹^2) (div_nonneg hs (by positivity))
    (by positivity : 0 ≤ C*w^4) x y hF hm' hG (hConv hw)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg hw.le 6) hp.le)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w^6*(1+dist x y/w)^16)).trans_eq ?_
  unfold W physicalNonlinearWeight
  dsimp only
  field_simp [hw.ne',hp.ne']
  ring

theorem cross_envelope (hc : 0 < c) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w t : ℝ}, 0 < w → ∀ (ht : 0 < t) {M : Test}, Link M w D c →
    ∀ (V : UnitTorusOperator) (G : Test), (∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ) →
    (∀ x y, |raw ht V (x,y)| ≤ H*w⁻¹^6*edge b w x y) →
    (∀ x y, |G (x,y)| ≤ H*w⁻¹^6*edge b w x y) → ∀ x y,
    let R := row ht w (H*loss b) V
    let F := raw ht V
    |w^6*(1+dist x y/w)^16*(triple M (F+G) - triple M F - triple M G) (x,y)| ≤
      B*(R x + R y) := by
  obtain ⟨C,hC,h⟩ := mixed_envelope hc hd
  have h₁ := mul_nonneg hh (loss_nonneg b)
  refine ⟨C*(H*loss b),mul_nonneg hC h₁,?_⟩
  intro w t hw ht M hm V G hs he hg x y R F
  have hr (u) : 0 ≤ R u := row_nonneg ht hw h₁ V u
  have hr' := row_bound ht hw hb hh V hs he
  have hg' (u v) : |G (u,v)| ≤ H*loss b/w^6*physicalNonlinearWeight w (dist u v) :=
    (hg u v).trans ((mul_le_mul_of_nonneg_left (edge_polynomial hb hw u v)
      (by positivity)).trans_eq (by rw [inv_pow]; ring))
  rw [cross_formula,mul_add]
  exact ((abs_add_le _ _).trans (add_le_add
    (h hw hm x y (hr x) h₁ (fun u => (hr' x u).1) (fun u => hg' u y))
    (h hw hm x y h₁ (hr y) (hg' x) (fun u => (hr' u y).2)))).trans_eq (by ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
