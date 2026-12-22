import Critical.AlarmFluxMixProduct

/-! Uniform propagation of weighted point moments across the heat
connector, with no spatial supremum of the marked field. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {A B D c w H : ℝ} {M : Test} {F G : Z → Test}

def Fourth (ν : Measure Z) (F : Z → Test) (w A : ℝ) :=
  ∀ x y, (∫ z, |envelopeAt F id w x y z|^4 ∂ν) ≤ A^4

def weightAt (w A : ℝ) (u : space) := A/w^6 * physicalNonlinearWeight w (dist u.1 u.2)

theorem weight_pos (hw : 0 < w) (ha : 0 < A) (p : space) : 0 < weightAt w A p := by
  unfold weightAt physicalNonlinearWeight
  positivity

theorem weight_cont (hw : 0 < w) (A : ℝ) : Continuous (weightAt w A) :=
  continuous_const.mul (continuous_physicalNonlinearWeight_dist hw)

omit [IsProbabilityMeasure μ] in
theorem Fourth.at_point (h : Fourth μ F w A) (hw : 0 < w) (x y : UnitTorus) :
    (∫ z, |F z (x,y)|^4 ∂μ) ≤ weightAt w A (x,y)^4 := by
  have hh := h x y
  let k := w^6*(1+dist x y/w)^16
  have hk : 0 < k := by unfold k; positivity
  have he (z) : |envelopeAt F id w x y z|^4 = k^4*|F z (x,y)|^4 := by
    change |k * F z (x,y)|^4 = _
    rw [abs_mul,abs_of_pos hk,mul_pow]
  simp_rw [he] at hh
  rw [integral_const_mul] at hh
  simp only [weightAt,physicalNonlinearWeight,← div_eq_mul_inv,div_div,div_pow]
  exact (le_div_iff₀' (pow_pos hk 4)).mpr hh

theorem mixed_square (hw : 0 < w) (ha : 0 < A) (hb : 0 < B)
    (hF : Measurable (joint F)) (hG : Measurable (joint G))
    (hf : ∀ z p, |F z p| ≤ H) (hg : ∀ z p, |G z p| ≤ H)
    (h₁ : Fourth μ F w A) (h₂ : Fourth μ G w B)
    (M : Test) (g : space → ℝ) (hc : Continuous g) (hp : ∀ u, 0 < g u)
    (hm : ∀ u, |M u| ≤ g u) (x y : UnitTorus) :
    (∫ z, |mixed (F z) M (G z) (x,y)|^2 ∂μ) ≤
      (∫ u : space, weightAt w A (x,u.1)*g u*weightAt w B (u.2,y) ∂haar)^2 := by
  let T (z : Z) (u : space) := F z (x,u.1)*M u*G z (u.2,y)
  have ht : Measurable (Function.uncurry T) :=
    ((hF.comp ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk
      measurable_fst)).mul (M.continuous.measurable.comp measurable_snd)).mul
      (hG.comp (((measurable_snd.comp measurable_snd).prodMk measurable_const).prodMk measurable_fst))
  have hh : 0 ≤ H := by
    obtain ⟨z,_⟩ := (Filter.Eventually.of_forall (f := ae μ) (fun _ => trivial)).exists
    exact (abs_nonneg _).trans (hf z (x,y))
  have hi : Continuous (fun u : space => weightAt w A (x,u.1)*g u*weightAt w B (u.2,y)) :=
    (((weight_cont hw _).comp (continuous_const.prodMk continuous_fst)).mul hc).mul
      ((weight_cont hw _).comp (continuous_snd.prodMk continuous_const))
  have hu (z u) : |T z u| ≤ H*‖M‖*H := by
    rw [show T z u = F z (x,u.1)*M u*G z (u.2,y) from rfl,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hf _ _) (by simpa using M.norm_coe_le_norm u)
      (abs_nonneg _) hh) (hg _ _) (abs_nonneg _) (by positivity)
  have hz (z) : |mixed (F z) M (G z) (x,y)| ≤ H*‖M‖*H := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (H*‖M‖*H)) (.of_forall ?_)).trans_eq
      (by rw [integral_const,measureReal_univ_eq_one,one_smul])
    intro u
    rw [Real.norm_eq_abs]
    exact hu z u
  refine avg_square (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => mul_pos (mul_pos (weight_pos hw ha _) (hp u)) (weight_pos hw hb _)) ht hu
    ht.stronglyMeasurable.integral_prod_right'.measurable hz (fun _ => rfl) ?_
  intro u
  have hs := four_product (fun z => hf z (x,u.1)) (fun z => hg z (u.2,y))
    (hF.comp (measurable_const.prodMk measurable_id)) (hG.comp (measurable_const.prodMk measurable_id))
    (weight_pos hw ha (x,u.1)) (weight_pos hw hb (u.2,y))
    (h₁.at_point hw x u.1) (h₂.at_point hw u.2 y)
  have he (z) : |T z u|^2 = |M u|^2 * |F z (x,u.1)*G z (u.2,y)|^2 := by
    unfold T
    rw [mul_comm _ (M u),mul_assoc,abs_mul,mul_pow]
  simp_rw [he]
  rw [integral_const_mul,mul_comm (weightAt _ _ _) (g u),mul_assoc,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hm u) 2) hs
    (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

end Critical.Shield.Alarm.OffBall.Source.Mark
