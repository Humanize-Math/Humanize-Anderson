import Critical.MaskOptimizer
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Pairing and Euler equation for the limit of Dirichlet tests.
The operator is applied only to the supported test vector. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ}
  {S : Set UnitTorus} {p v : UnitTorusL2}

private theorem stationary {x y : ℝ} (h : ∀ c : ℝ, c*x ≤ c*c*y) : x = 0 := by
  have hm : IsLocalMax (fun c : ℝ => c*x - c*c*y) 0 :=
    .of_forall fun c => by simpa only [zero_mul,sub_zero] using sub_nonpos.mpr (h c)
  have hd := hasDerivAt_id' (0:ℝ)
  simpa using hm.hasDerivAt_eq_zero ((hd.mul_const x).sub ((hd.mul hd).mul_const y))

theorem trial_smul (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ)
    (p : UnitTorusL2) (u : UnitTorusDomain) (c : ℂ) :
    trial a A t p (c • u) = 2*(c * ⟪p,(u:UnitTorusL2)⟫_ℂ).re -
      Complex.normSq c * (2*(⟪p,(u:UnitTorusL2)⟫_ℂ).re-trial a A t p u) := by
  rw [trial_eq,trial_eq,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,
    inner_smul_right,inner_smul_right,← mul_assoc,← Complex.normSq_eq_conj_mul_self,
    Complex.re_ofReal_mul]
  ring

theorem op_symm (a : RealAxis.HeatSymbol) (t : ℝ)
    (hs : ∀ u w : UnitTorusDomain, ⟪A u,(w:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A w⟫_ℂ)
    (u w : UnitTorusDomain) :
    ⟪op a A t u,(w:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),op a A t w⟫_ℂ := by
  have he : (Screen.corr a t).toLinearMap.IsSymmetric :=
    (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
      (fun z => Complex.conj_eq_iff_im.mpr (Screen.corr_real a t z))
  rw [op_apply,op_apply,inner_add_left,inner_add_right,hs]
  exact congrArg (_ + ·) (he (u:UnitTorusL2) (w:UnitTorusL2))

private theorem variation (a : RealAxis.HeatSymbol) (t : ℝ) (p : UnitTorusL2)
    (hs : ∀ u w : UnitTorusDomain, ⟪A u,(w:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A w⟫_ℂ)
    (u w : UnitTorusDomain) (c : ℝ) :
    trial a A t p (u+(c:ℂ) • w) = trial a A t p u +
      c*(2*((⟪p,(w:UnitTorusL2)⟫_ℂ).re - (⟪op a A t w,(u:UnitTorusL2)⟫_ℂ).re)) -
      c*c*(⟪op a A t w,(w:UnitTorusL2)⟫_ℂ).re := by
  have he : (⟪op a A t u,(w:UnitTorusL2)⟫_ℂ).re = (⟪op a A t w,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [op_symm a t hs,← inner_conj_symm,Complex.conj_re]
  simp only [trial_eq,Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.add_re,Complex.re_ofReal_mul,he]
  ring

namespace Optimizer
variable (h : Optimizer a A t S p v)
include h

theorem test_le {u : UnitTorusDomain} (hu : Screen.Supported u S) :
    trial a A t p u ≤ value a A t S p := le_csSup h.bounded ⟨u,hu,rfl⟩

private theorem scale_le (c : ℂ) :
    2*(c*⟪p,v⟫_ℂ).re - Complex.normSq c * (2*(⟪p,v⟫_ℂ).re-value a A t S p) ≤
      value a A t S p := by
  obtain ⟨u,hu,hv⟩ := h.approx
  have hi := (tendsto_const_nhds (x := p)).inner (𝕜 := ℂ) hv
  have hc := (Complex.continuous_re.tendsto _).comp (hi.const_mul c)
  have hr := (Complex.continuous_re.tendsto _).comp hi
  refine le_of_tendsto ((hc.const_mul 2).sub (((hr.const_mul 2).sub hu.2).const_mul
    (Complex.normSq c))) (.of_forall fun n => ?_)
  have hh := h.test_le (supported_smul (hu.1 n) c)
  rw [trial_smul] at hh
  exact hh

theorem pairing : (⟪p,v⟫_ℂ).re = value a A t S p := by
  have hz : 2*(value a A t S p-(⟪p,v⟫_ℂ).re) = 0 := by
    apply stationary (y := 2*(⟪p,v⟫_ℂ).re-value a A t S p)
    intro c
    have hh := h.scale_le ⟨1+c,0⟩
    simp only [Complex.mul_re,Complex.normSq_apply] at hh
    linarith only [hh]
  linarith only [hz]

theorem pairing_complex : ⟪p,v⟫_ℂ = ↑(value a A t S p) := by
  apply Complex.ext
  · exact h.pairing
  · have hz : -2*(⟪p,v⟫_ℂ).im = 0 := by
      apply stationary (y := 2*(⟪p,v⟫_ℂ).re-value a A t S p)
      intro c
      have hh := h.scale_le ⟨1,c⟩
      simp only [Complex.mul_re,Complex.normSq_apply] at hh
      linarith only [hh]
    rw [Complex.ofReal_im]
    linarith only [hz]

theorem read : reading a A t S p = (⟪p,v⟫_ℂ).re / t := by rw [reading,h.pairing]

theorem lower (hg : Screen.Lower a (Screen.form A) t δ) :
    δ/t * ‖v‖^2 ≤ value a A t S p := by
  obtain ⟨u,hu,hv⟩ := h.approx
  have hi := (tendsto_const_nhds (x := p)).inner (𝕜 := ℂ) hv
  have hr := (Complex.continuous_re.tendsto _).comp hi
  have hb : δ/t * ‖v‖^2 ≤ 2*(⟪p,v⟫_ℂ).re - value a A t S p := by
    refine le_of_tendsto_of_tendsto ((hv.norm.pow 2).const_mul (δ/t))
      ((hr.const_mul 2).sub hu.2) (.of_forall fun n => ?_)
    change δ/t * ‖(u n:UnitTorusL2)‖^2 ≤
      2*(⟪p,(u n:UnitTorusL2)⟫_ℂ).re - trial a A t p (u n)
    rw [trial,sub_sub_cancel]
    exact hg _
  rw [h.pairing] at hb
  linarith only [hb]

theorem norm_le (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    ‖v‖ ≤ (t/δ)*‖p‖ := by
  rcases (norm_nonneg v).eq_or_lt with hz | hv
  · rw [← hz]; positivity
  have hh := (h.lower hg).trans (h.pairing.ge.trans ((Complex.re_le_norm _).trans
    (norm_inner_le_norm p v)))
  rw [sq,← mul_assoc] at hh
  have hi := le_of_mul_le_mul_right hh hv
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  rw [div_mul_eq_mul_div,div_le_iff₀ ht] at hi
  linarith only [hi]

private theorem weak_re
    (hs : ∀ u w : UnitTorusDomain, ⟪A u,(w:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A w⟫_ℂ)
    {w : UnitTorusDomain} (hw : Screen.Supported w S) :
    (⟪op a A t w,v⟫_ℂ).re = (⟪(w:UnitTorusL2),p⟫_ℂ).re := by
  obtain ⟨u,hu,hv⟩ := h.approx
  have hi := (tendsto_const_nhds (x := op a A t w)).inner (𝕜 := ℂ) hv
  have hr := (Complex.continuous_re.tendsto _).comp hi
  let b := (⟪p,(w:UnitTorusL2)⟫_ℂ).re
  let e := (⟪op a A t w,(w:UnitTorusL2)⟫_ℂ).re
  have hz : 2*(b-(⟪op a A t w,v⟫_ℂ).re) = 0 := by
    apply stationary (y := e)
    intro c
    have hh : value a A t S p + c*(2*(b-(⟪op a A t w,v⟫_ℂ).re)) - c*c*e ≤
        value a A t S p := by
      refine le_of_tendsto ((hu.2.add ((((tendsto_const_nhds (x := b)).sub hr).const_mul 2
        ).const_mul c)).sub_const (c*c*e)) (.of_forall fun n => ?_)
      have ht := h.test_le (supported_add (hu.1 n) (supported_smul hw (c:ℂ)))
      rw [variation a t p hs] at ht
      exact ht
    linarith only [hh]
  rw [← inner_conj_symm (w:UnitTorusL2) p,Complex.conj_re]
  unfold b at hz
  linarith only [hz]

theorem weak
    (hs : ∀ u w : UnitTorusDomain, ⟪A u,(w:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A w⟫_ℂ)
    {u : UnitTorusDomain} (hu : Screen.Supported u S) :
    ⟪A u + Screen.corr a t (u:UnitTorusL2),v⟫_ℂ = ⟪(u:UnitTorusL2),p⟫_ℂ := by
  change ⟪op a A t u,v⟫_ℂ = _
  apply Complex.ext
  · exact h.weak_re hs hu
  · have hh := h.weak_re hs (supported_smul hu Complex.I)
    simpa only [map_smul,Submodule.coe_smul_of_tower,inner_smul_left,Complex.conj_I,
      neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using hh

end Optimizer
end Critical.Shield.Local

