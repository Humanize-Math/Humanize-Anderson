import PaperAlignment.StayTail
import Critical.StayInterior

/-! Exterior heat comparison at finite regularity. Only the frequency
factor in the estimate of the heat defect changes. All operator identities,
the contact model and the scalar observation use the original definitions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Readout RealAxis Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

section
open RealAxis.HeatSymbol
variable (a : HeatSymbol) (s : ℝ)
private theorem half_factor_three (k : Grid 4) :
    ‖1 - (freeHeatSymbol (time s/2) (a.ω k) : ℂ)‖ ≤ time s * (1 + frequency k)^3 := by
  have ht := time_pos s
  have hp := sub_nonneg.mpr (freeHeatSymbol_le_one (half_pos ht).le (a.pos k).le)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hp]
  have hk : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ time s/2 * a.ω k := by
      unfold freeHeatSymbol
      linarith only [Real.add_one_le_exp (-(time s/2)*a.ω k)]
    _ ≤ time s * (1 + frequency k) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [a.upper k]) ht.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (le_add_of_nonneg_right hk) (by decide : 3 ≠ 0)) ht.le

theorem half_error_three {f : UnitTorusL2} (hf : StayProbe f) :
    ‖f - a.halfHeat s f‖ ≤ time s * weight_three f := by
  let e := torusOperatorFourierBasis 1
  apply (e.hasSum_repr (f-a.halfHeat s f)).norm_le_of_bounded (hf.2.hasSum.mul_left (time s))
  intro k
  rw [norm_smul,e.orthonormal.norm_eq_one,mul_one]
  unfold e
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,halfHeat,torusFourierMultiplier_repr,
    ← one_sub_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (half_factor_three a s k) (norm_nonneg _)

theorem entry_error_three {f : UnitTorusL2} (hf : StayProbe f) (X : UnitTorusOperator) :
    ‖⟪f,X f⟫_ℂ - ⟪f,(a.halfHeat s * X * a.halfHeat s) f⟫_ℂ‖ ≤
      2*‖f‖*weight_three f*time s*‖X‖ := by
  let u := a.halfHeat s f
  have he : ‖f-u‖ ≤ time s * weight_three f := half_error_three a s hf
  have hc : ‖u‖ ≤ ‖f‖ := half_contract a s f
  have h₁ : ‖⟪f-u,X f⟫_ℂ‖ ≤ time s * weight_three f * (‖X‖ * ‖f‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul he (X.le_opNorm _) (norm_nonneg _)
      ((norm_nonneg _).trans he))
  have h₂ : ‖⟪u,X (f-u)⟫_ℂ‖ ≤ ‖f‖ * (‖X‖ * (time s * weight_three f)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hc
      ((X.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _))
  have hdiff : ⟪f,X f⟫_ℂ - ⟪f,(a.halfHeat s * X * a.halfHeat s) f⟫_ℂ =
      ⟪f-u,X f⟫_ℂ + ⟪u,X (f-u)⟫_ℂ := by
    change ⟪f,X f⟫_ℂ - ⟪f,a.halfHeat s (X u)⟫_ℂ = _
    rw [← half_symm a s,inner_sub_left,map_sub,inner_sub_right]
    unfold u
    abel
  rw [hdiff]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end

open private pair_diff from Critical.StayAux
def liftLoss_three (f : UnitTorusL2) (C S η σ : ℝ) :=
  ‖f‖^2 * (2*(1+C)*S + 2*σ*(C/η)^2) + 2*‖f‖*weight_three f*S*(C/η)
theorem weight_nonneg_three {f : UnitTorusL2} (hf : StayProbe f) : 0 ≤ weight_three f :=
  (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (coeff_sum_three hf ∅)

theorem dual_entry_three {z : Sample} {s : ℝ} (h : HeatData z s)
    (hp : z.P = h.d.halfHeat s) {η C σ : ℝ} {Y X A : Op}
    (hη : 0 < η) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hx : IsDomainInverse (heatDamp z.B z.P (Complex.I*(η:ℂ))) X)
    (hy : IsDomainInverse (damp z.H (Complex.I*(η:ℂ))) Y)
    (ha : IsDomainInverse (dual z.B z.P η σ) A)
    (hX : ‖X‖ ≤ C/η) (hY : ‖Y‖ ≤ η⁻¹) (hs : σ*(C/η) ≤ 1/2)
    {f : UnitTorusL2} (hf : StayProbe f) :
    ‖⟪f,A f⟫_ℂ - ⟪f,Y f⟫_ℂ‖ ≤ liftLoss_three f C (HeatSymbol.time s) η σ := by
  have he := h.extra_bound hη hσ hC hx hy ha hX hY hs
  have ht := entry_error_three h.d s hf X
  rw [← hp] at ht
  have hw := weight_nonneg_three hf
  have hn := HeatSymbol.time_pos s
  have hl := ht.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  let T := z.P * X * z.P
  have hb : ‖⟪f,T f⟫_ℂ - ⟪f,Y f⟫_ℂ‖ ≤ ‖f‖^2*‖Y-T‖ := by
    rw [norm_sub_rev]
    exact pair_diff _ _ _
  have hm := norm_sub_le_norm_sub_add_norm_sub ⟪f,A f⟫_ℂ ⟪f,X f⟫_ℂ ⟪f,Y f⟫_ℂ
  have hx' := norm_sub_le_norm_sub_add_norm_sub ⟪f,X f⟫_ℂ ⟪f,T f⟫_ℂ ⟪f,Y f⟫_ℂ
  unfold liftLoss_three
  unfold T at hb hx'
  linarith only [hm,hx',pair_diff A X f,hb,hl,mul_le_mul_of_nonneg_left he (sq_nonneg ‖f‖)]


variable {Ω : Type*} [MeasurableSpace Ω]
namespace Contact
variable {δ : ℝ} (y : Contact Ω δ)
variable {η σ : ℝ} (hη : 0 < η) (hσ : 0 ≤ σ) (hs : y.S*η ≤ 1)
    (ht : σ*(contactBound δ/η) ≤ 1/2)

include hη hσ hs ht in
theorem transfer_three (Q : ProbabilityMeasure Ω) {f : UnitTorusL2} (hf : StayProbe f) :
    |M Q (y.entry η σ f) - M Q (contactEntry y.d η f)| ≤
      liftLoss_three f (contactBound δ) y.S η σ := by
  have ha := y.A_spec hη hσ hs ht
  have hm := dual_measurable y.b y.P η σ ha
  have hc : Continuous (fun v : UnitTorusL2 => ⟪f,v⟫_ℂ) := continuous_const.inner continuous_id
  refine score_integral (hc.measurable.comp
    (hm.apply_continuousLinearMap f)).aemeasurable (contactMeasurable y.d η f).aemeasurable
    ?pos (.of_forall (contact_nonneg y.d hη f)) ?_
  case pos =>
    exact .of_forall fun x => by
      rw [entry,dual_im (ha x) (y.realB x) (half_symm y.a y.s) f]
      positivity
  · exact .of_forall fun x => by
      obtain ⟨X,hx,hX⟩ := y.heat hη hs x
      exact dual_entry_three (y.data x) rfl hη hσ (contactBound_pos y.pos).le hx
        (y.d.atDamping_spec _ hη x) (ha x) hX (y.d.atDamping_norm _ hη x) ht hf


end Contact

def auxCost_three (f : UnitTorusL2) (C : ℝ) :=
  ‖f‖^2 * (2*(1+C) + 2*C^2) + 2*‖f‖*weight_three f*C

private theorem weight_nn_three (f : UnitTorusL2) : 0 ≤ weight_three f :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (add_nonneg zero_le_one (show 0 ≤ frequency k from Finset.sum_nonneg fun _ _ => sq_nonneg _)) _) (norm_nonneg _)

theorem auxCost_nonneg_three (f : UnitTorusL2) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ auxCost_three f C := by
  have hw := weight_nn_three f
  unfold auxCost_three
  positivity

theorem liftLoss_le_three (f : UnitTorusL2) {C g S : ℝ} (hC : 0 ≤ C)
    (hg : 0 < g) (hu : g ≤ 1) (hs : S ≤ g^4) :
    liftLoss_three f C S (g^(5/4:ℝ)) (g^5) ≤ auxCost_three f C * g^(1/4:ℝ) := by
  have hw := weight_nn_three f
  have h₁ : S ≤ g^(1/4:ℝ) := by
    refine hs.trans ?_
    rw [← Real.rpow_natCast g 4]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  have h₂ : g^5*(C/g^(5/4:ℝ))^2 ≤ C^2*g^(1/4:ℝ) := by
    calc
      _ = C^2 * (g^5 / (g^(5/4:ℝ))^2) := by rw [div_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [← Real.rpow_natCast g 5,← Real.rpow_mul_natCast hg.le,← Real.rpow_sub hg]
        exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  have h₃ : S*(C/g^(5/4:ℝ)) ≤ C*g^(1/4:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ C/g^(5/4:ℝ))).trans ?_
    rw [← mul_div_assoc,mul_comm (g^4),mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← Real.rpow_natCast g 4,← Real.rpow_sub hg]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  rw [liftLoss_three,mul_assoc (2:ℝ) (g^5),mul_assoc (2*‖f‖*weight_three f) S]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(1+C)))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg ‖f‖))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*‖f‖*weight_three f))).trans_eq ?_
  unfold auxCost_three
  ring

theorem stay_loss_three (f : UnitTorusL2) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ S : ℝ, 0 < S → S ≤ g^4 →
      g^5*(C/g^(5/4:ℝ)) ≤ 1/2 ∧
      liftLoss_three f C S (g^(5/4:ℝ)) (g^5) ≤ auxCost_three f C*g^(1/4:ℝ) ∧ S*g^(5/4:ℝ) ≤ 1 := by
  have hc : Continuous (fun g : ℝ => C*g^(15/4:ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hz : C*(0:ℝ)^(15/4:ℝ) < 1/2 := by
    rw [Real.zero_rpow (by norm_num : (15/4:ℝ) ≠ 0)]
    norm_num
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] 0, C*g^(15/4:ℝ) < 1/2 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hz)
  have hu : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hsmall,hu] with g hg h₀ h₁
  change 0 < g at hg
  intro S hS hs
  refine ⟨?_,liftLoss_le_three f hC hg h₁.le hs,?_⟩
  · rw [← mul_div_assoc,mul_comm (g^5),mul_div_assoc,← Real.rpow_natCast g 5,
      ← Real.rpow_sub hg,show (↑(5:ℕ):ℝ) - 5/4 = 15/4 by norm_num]
    exact h₀.le
  · exact (mul_le_of_le_one_right hS.le
      (Real.rpow_le_one hg.le h₁.le (by norm_num))).trans
      (hs.trans (pow_le_one₀ hg.le h₁.le))

end Critical.Trajectory.FirstContact
