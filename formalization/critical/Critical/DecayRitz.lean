import Critical.DecayCost
import Critical.LocalUpperBound
import Critical.MaskOptimizerWeak

/-! A rational cutoff for Dirichlet comparisons. Writing u=(1+W²)h and
v=(1-W²)h makes the cost difference a single weighted mixed form. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes Readout Shield
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {ψ : C(UnitTorus,ℝ)} {S : Set UnitTorus} {a : RealAxis.HeatSymbol}
  {A : Hamiltonian} {t δ ε : ℝ} {p : UnitTorusL2}

private theorem rational
    (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x)))
    (hS : ∀ x ∉ S, ψ x = 0) (u : UnitTorusDomain) :
    ∃ h g l : UnitTorusDomain,
      (g:UnitTorusL2) = weight ψ (h:UnitTorusL2) ∧
      (l:UnitTorusL2) = weight ψ (g:UnitTorusL2) ∧
      u = h+l ∧ Screen.Supported (h-l) S := by
  let c : C(UnitTorus,ℂ) := ⟨fun x => (((1+Real.exp (ψ x)^2)⁻¹:ℝ):ℂ),
    Complex.continuous_ofReal.comp
      ((continuous_const.add ((Real.continuous_exp.comp ψ.continuous).pow 2)).inv₀
        (fun x => by positivity))⟩
  have hc : ContDiff ℝ ∞ (fun x => c (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.add ((Real.contDiff_exp.comp hs).pow 2)).inv
        (fun x => by positivity))
  have hw : Smooth ψ := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hs)
  let e := unitDomainCutoff (unitTorusExponentialWeight ψ) hw
  let h := unitDomainCutoff c hc u
  let g := e h
  let l := e g
  have he (f : UnitTorusDomain) : ∀ᵐ x ∂(volume : Measure UnitTorus),
      (e f:UnitTorusL2) x = (Real.exp (ψ x):ℂ)*(f:UnitTorusL2) x :=
    torusMultiplication_coe (unitTorusExponentialWeight ψ) _
  have hv : ∀ᵐ x ∂(volume : Measure UnitTorus),
      (l:UnitTorusL2) x = (Real.exp (ψ x):ℂ)^2*(h:UnitTorusL2) x := by
    filter_upwards [he g,he h] with x h₁ h₂
    exact h₁.trans (by rw [pow_two,mul_assoc,← h₂])
  refine ⟨h,g,l,rfl,rfl,?_,?_⟩
  · have hh : ∀ᵐ x ∂(volume : Measure UnitTorus), (h:UnitTorusL2) x =
        (((1+Real.exp (ψ x)^2)⁻¹:ℝ):ℂ)*(u:UnitTorusL2) x := torusMultiplication_coe c _
    apply Subtype.ext
    rw [Submodule.coe_add]
    apply Lp.ext
    filter_upwards [hh,hv,Lp.coeFn_add (h:UnitTorusL2) (l:UnitTorusL2)] with x hx hy hz
    rw [hz,Pi.add_apply,hy,← one_add_mul,hx,← mul_assoc,Complex.ofReal_inv,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
    have hn : (1:ℂ)+(Real.exp (ψ x):ℂ)^2 ≠ 0 := by
      exact_mod_cast (show (1:ℝ)+Real.exp (ψ x)^2 ≠ 0 by positivity)
    rw [mul_inv_cancel₀ hn,one_mul]
  · unfold Screen.Supported
    rw [Submodule.coe_sub]
    filter_upwards [hv,Lp.coeFn_sub (h:UnitTorusL2) (l:UnitTorusL2)] with x hx hy
    intro hn
    rw [hy,Pi.sub_apply,hx,hS x hn,Real.exp_zero,Complex.ofReal_one,one_pow,one_mul,sub_self]

private theorem mixed (hs : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ =
      ⟪(u:UnitTorusL2),A v⟫_ℂ) (h l : UnitTorusDomain) :
    Local.trial a A t p (h+l) - Local.trial a A t p (h-l) =
      4*((⟪p,(l:UnitTorusL2)⟫_ℂ).re -
        (⟪Local.op a A t h,(l:UnitTorusL2)⟫_ℂ).re) := by
  have hr : (⟪Local.op a A t l,(h:UnitTorusL2)⟫_ℂ).re =
      (⟪Local.op a A t h,(l:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re,← Local.op_symm a t hs]
  simp only [Local.trial_eq,map_add,map_sub,Submodule.coe_add,Submodule.coe_sub,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re,hr]
  ring

private theorem price {x y : ℝ} (hd : 0 < δ) (ht : 0 < t) (hx : 2*x^2/δ ≤ ε) :
    4*(x*y - (δ/2/t)*y^2) ≤ ε*t := by
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hx) (sq_nonneg t)
  apply le_of_mul_le_mul_right _ (mul_pos hd ht)
  rw [show 4*(x*y - (δ/2/t)*y^2)*(δ*t) = 4*x*y*δ*t - 2*δ^2*y^2 by
    field_simp; ring]
  nlinarith only [he,sq_nonneg (x*t-δ*y)]

theorem ritz (T : Set UnitTorus) (hd : 0 < δ) (ht : 0 < t)
    (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x)))
    (hS : ∀ x ∉ S, ψ x = 0)
    (hA : ∀ u v : UnitTorusDomain, ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ)
    (hg : Screen.Lower a (Screen.form A) t δ)
    (he : Error (Local.op a A t) ψ (δ/2/t))
    (hp : 2*‖weight ψ p‖^2/δ ≤ ε) : Local.Ritz a A t ε S T p := by
  intro u _ _
  obtain ⟨h,g,l,hg',hl,hu,hv⟩ := rational hs hS u
  refine ⟨h-l,hv,?_⟩
  rw [hu,← sub_le_iff_le_add',mixed hA,hl,weight_sym,weight_sym]
  have h₀ : δ/t*‖(g:UnitTorusL2)‖^2 ≤
      (⟪Local.op a A t g,(g:UnitTorusL2)⟫_ℂ).re := by
    rw [Local.op_apply,inner_add_left,Complex.add_re]
    exact hg g
  have h₁ := (Complex.re_le_norm ⟪weight ψ p,(g:UnitTorusL2)⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  have h₂ : δ/2/t*‖(g:UnitTorusL2)‖^2 ≤
      (⟪weight ψ (Local.op a A t h),(g:UnitTorusL2)⟫_ℂ).re := by
    have hh := he h g hg'
    rw [show δ/2/t = (δ/t)/2 by ring] at hh ⊢
    linarith only [h₀,hh]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂) (by norm_num : (0:ℝ) ≤ 4)).trans
    (price hd ht hp)

end Critical.Decay

