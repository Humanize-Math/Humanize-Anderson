import Critical.MaskOptimizerWeak

/-! The Dirichlet inverse extended to the full spatial L² space.
Linearity follows from a joint parallelogram identity in source and
trial. This avoids any assumption of strong regularity of minimizers. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ)
  (p q : UnitTorusL2) (u v : UnitTorusDomain)

private theorem trial_pair :
    trial a A t (p+q) (u+v) + trial a A t (p-q) (u-v) =
      2*trial a A t p u + 2*trial a A t q v := by
  simp only [trial_eq,Submodule.coe_add,Submodule.coe_sub,map_add,map_sub,
    inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
  ring

private theorem trial_half :
    trial a A t (p+q) u + trial a A t (p-q) v =
      2*trial a A t p (((1/2:ℝ):ℂ) • (u+v)) + 2*trial a A t q (((1/2:ℝ):ℂ) • (u-v)) := by
  rw [trial_scale,trial_scale]
  simp only [trial_eq,Submodule.coe_add,Submodule.coe_sub,map_add,map_sub,
    inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
  ring

private theorem trial_both (c : ℂ) :
    trial a A t (c • p) (c • u) = Complex.normSq c * trial a A t p u := by
  simp only [trial_eq,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,Complex.mul_conj,Complex.re_ofReal_mul]
  ring

variable {a A t p q u v} {S : Set UnitTorus} {δ : ℝ}

private theorem half_bound (S : Set UnitTorus) (p q : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    value a A t S (p+q) + value a A t S (p-q) ≤
      2*value a A t S p + 2*value a A t S q := by
  apply add_le_of_le_sub_right
  apply csSup_le ⟨0,zero a A t S (p+q)⟩
  rintro _ ⟨u,hu,rfl⟩
  apply le_sub_iff_add_le.mpr
  apply add_le_of_le_sub_left
  apply csSup_le ⟨0,zero a A t S (p-q)⟩
  rintro _ ⟨v,hv,rfl⟩
  apply le_sub_iff_add_le'.mpr
  rw [trial_half]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (test S p ht hd hg (supported_smul (supported_add hu hv) _)) (by norm_num))
    (mul_le_mul_of_nonneg_left
      (test S q ht hd hg (supported_smul (supported_sub hu hv) _)) (by norm_num))

private theorem scalar_bound (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) (c : ℂ) :
    value a A t S (c • p) ≤ Complex.normSq c * value a A t S p := by
  apply csSup_le ⟨0,zero a A t S (c • p)⟩
  rintro _ ⟨u,hu,rfl⟩
  by_cases hc : c = 0
  · subst c
    simpa using cost (0:UnitTorusL2) ht hd hg u
  have hh := mul_le_mul_of_nonneg_left (test S p ht hd hg (supported_smul hu c⁻¹))
    (Complex.normSq_nonneg c)
  rwa [← trial_both,smul_inv_smul₀ hc] at hh

namespace Optimizer
variable {x y : UnitTorusL2}

theorem add (h : Optimizer a A t S p x) (h' : Optimizer a A t S q y)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    Optimizer a A t S (p+q) (x+y) := by
  obtain ⟨u,hu,hx⟩ := h.approx
  obtain ⟨v,hv,hy⟩ := h'.approx
  refine ⟨Local.bounded S (p+q) ht hd hg,fun n => u n + v n,
    ⟨fun n => supported_add (hu.1 n) (hv.1 n),?_⟩,hx.add hy⟩
  let c := value a A t S (p+q) - (2*value a A t S p + 2*value a A t S q)
  have hl := (((hu.2.const_mul 2).add (hv.2.const_mul 2)).const_add c)
  rw [show c+(2*value a A t S p+2*value a A t S q) = value a A t S (p+q) by
    unfold c; ring] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_)
    (fun n => test S (p+q) ht hd hg (supported_add (hu.1 n) (hv.1 n)))
  dsimp only [c]
  linarith only [trial_pair a A t p q (u n) (v n),half_bound S p q ht hd hg,
    test S (p-q) ht hd hg (supported_sub (hu.1 n) (hv.1 n))]

theorem smul (h : Optimizer a A t S p x)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) (c : ℂ) :
    Optimizer a A t S (c • p) (c • x) := by
  obtain ⟨u,hu,hx⟩ := h.approx
  refine ⟨Local.bounded S (c • p) ht hd hg,fun n => c • u n,
    ⟨fun n => supported_smul (hu.1 n) c,?_⟩,hx.const_smul c⟩
  have he : value a A t S (c • p) = Complex.normSq c * value a A t S p := by
    refine le_antisymm (scalar_bound S p ht hd hg c)
      (le_of_tendsto (hu.2.const_mul (Complex.normSq c)) (.of_forall fun n => ?_))
    rw [← trial_both]
    exact test S _ ht hd hg (supported_smul (hu.1 n) c)
  simp only [trial_both,he]
  exact hu.2.const_mul _

end Optimizer

variable (S) (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)

private def respond (p : UnitTorusL2) := (optimizer S p ht hd hg).exists.choose

private theorem respond_spec (p : UnitTorusL2) :
    Optimizer a A t S p (respond S ht hd hg p) := (optimizer S p ht hd hg).exists.choose_spec

def dirichlet : UnitTorusOperator := by
  let f : UnitTorusL2 →ₗ[ℂ] UnitTorusL2 := {
    toFun := respond S ht hd hg
    map_add' := fun p q => (optimizer S (p+q) ht hd hg).unique (respond_spec _ _ _ _ _)
      ((respond_spec S ht hd hg p).add (respond_spec S ht hd hg q) ht hd hg)
    map_smul' := fun c p => (optimizer S (c • p) ht hd hg).unique (respond_spec _ _ _ _ _)
      ((respond_spec S ht hd hg p).smul ht hd hg c) }
  exact f.mkContinuous (t/δ) (fun p => (respond_spec S ht hd hg p).norm_le ht hd hg)

theorem dirichlet_spec (p : UnitTorusL2) :
    Optimizer a A t S p (dirichlet S ht hd hg p) := respond_spec S ht hd hg p

theorem dirichlet_norm : ‖dirichlet S ht hd hg‖ ≤ t/δ :=
  (dirichlet S ht hd hg).opNorm_le_bound (div_nonneg ht.le hd.le)
    (fun p => (dirichlet_spec S ht hd hg p).norm_le ht hd hg)

theorem dirichlet_positive : (dirichlet S ht hd hg).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro p
  let D := dirichlet S ht hd hg
  change ((⟪D p,p⟫_ℂ).re:ℂ) = ⟪D p,p⟫_ℂ ∧ 0 ≤ (⟪D p,p⟫_ℂ).re
  have he : ⟪p,D p⟫_ℂ = ↑(value a A t S p) := (dirichlet_spec S ht hd hg p).pairing_complex
  rw [← inner_conj_symm,he,Complex.conj_ofReal,Complex.ofReal_re]
  exact ⟨rfl,le_csSup (bounded S p ht hd hg) (zero a A t S p)⟩

theorem value_eq (p : UnitTorusL2) :
    value a A t S p = (⟪p,dirichlet S ht hd hg p⟫_ℂ).re :=
  (dirichlet_spec S ht hd hg p).pairing.symm

theorem reading_eq (p : UnitTorusL2) :
    reading a A t S p = (⟪p,dirichlet S ht hd hg p⟫_ℂ).re / t :=
  (dirichlet_spec S ht hd hg p).read

theorem dirichlet_apply
    (hs : ∀ u w : UnitTorusDomain, ⟪A u,(w:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A w⟫_ℂ)
    {u : UnitTorusDomain} (hu : Screen.Supported u S) :
    dirichlet S ht hd hg (A u + Screen.corr a t (u:UnitTorusL2)) = (u:UnitTorusL2) := by
  have hs' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (dirichlet_positive S ht hd hg).isSelfAdjoint
  refine ext_inner_right ℂ fun p => ?_
  rw [hs'.apply_clm]
  exact (dirichlet_spec S ht hd hg p).weak hs hu

end Critical.Shield.Local

