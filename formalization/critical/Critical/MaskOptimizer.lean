import Critical.MaskVariational
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.IsLUB

/-! A positive gap turns variational approximation into strong convergence
in L². The maximizing sequence consists of domain tests, whereas its limit
is only required to belong to L². -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ)
  (S : Set UnitTorus) (p : UnitTorusL2)

def op : Hamiltonian := A + (Screen.corr a t).toLinearMap.comp UnitTorusDomain.subtype

theorem op_apply (u : UnitTorusDomain) :
    op a A t u = A u + Screen.corr a t (u:UnitTorusL2) := rfl

theorem trial_eq (u : UnitTorusDomain) : trial a A t p u =
    2*(⟪p,(u:UnitTorusL2)⟫_ℂ).re - (⟪op a A t u,(u:UnitTorusL2)⟫_ℂ).re := by
  rw [trial,Screen.level,Screen.form,op_apply,inner_add_left,Complex.add_re]

theorem trial_scale (u : UnitTorusDomain) (c : ℝ) :
    trial a A t p ((c:ℂ) • u) = c^2*trial a A t p u +
      2*c*(1-c)*(⟪p,(u:UnitTorusL2)⟫_ℂ).re := by
  simp only [trial_eq,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

def Maximizing (u : ℕ → UnitTorusDomain) : Prop :=
  (∀ n, Screen.Supported (u n) S) ∧
  Tendsto (fun n => trial a A t p (u n)) atTop (𝓝 (value a A t S p))

structure Optimizer (v : UnitTorusL2) : Prop where
  bounded : BddAbove (values a A t S p)
  approx : ∃ u, Maximizing a A t S p u ∧
    Tendsto (fun n => (u n : UnitTorusL2)) atTop (𝓝 v)

variable {a A t S p} {δ : ℝ}

theorem supported_add {u v : UnitTorusDomain} (hu : Screen.Supported u S)
    (hv : Screen.Supported v S) : Screen.Supported (u+v) S := by
  unfold Screen.Supported
  rw [Submodule.coe_add]
  filter_upwards [hu,hv,Lp.coeFn_add (u:UnitTorusL2) (v:UnitTorusL2)] with x hx hy he
  intro hi
  rw [he,Pi.add_apply,hx hi,hy hi,add_zero]

theorem supported_smul {u : UnitTorusDomain} (hu : Screen.Supported u S) (c : ℂ) :
    Screen.Supported (c • u) S := by
  unfold Screen.Supported
  rw [Submodule.coe_smul_of_tower]
  filter_upwards [hu,Lp.coeFn_smul c (u:UnitTorusL2)] with x hx he
  intro hi
  rw [he,Pi.smul_apply,hx hi,smul_zero]

theorem supported_sub {u v : UnitTorusDomain} (hu : Screen.Supported u S)
    (hv : Screen.Supported v S) : Screen.Supported (u-v) S := by
  simpa only [neg_one_smul,sub_eq_add_neg] using supported_add hu (supported_smul hv (-1))

theorem trial_distance (p : UnitTorusL2) (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ)
    {u v : UnitTorusDomain} (hu : Screen.Supported u S) (hv : Screen.Supported v S) :
    δ/t * dist (u:UnitTorusL2) (v:UnitTorusL2) ^ 2 ≤
      2*(value a A t S p-trial a A t p u) + 2*(value a A t S p-trial a A t p v) := by
  have h := test S p ht hd hg (supported_smul (supported_add hu hv) ((1/2:ℝ):ℂ))
  rw [trial_scale] at h
  have he : δ/t * dist (u:UnitTorusL2) (v:UnitTorusL2) ^ 2 ≤
      (⟪op a A t (u-v),((u-v:UnitTorusDomain):UnitTorusL2)⟫_ℂ).re := by
    rw [op_apply,inner_add_left,Complex.add_re,dist_eq_norm]
    exact hg (u-v)
  apply he.trans
  simp only [trial_eq,map_add,map_sub,Submodule.coe_add,Submodule.coe_sub,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h]

theorem maximizing (S : Set UnitTorus) (p : UnitTorusL2) (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ) : ∃ u, Maximizing a A t S p u := by
  obtain ⟨r,_,hr,hu⟩ := exists_seq_tendsto_sSup ⟨0,zero a A t S p⟩ (bounded S p ht hd hg)
  change ∀ n, ∃ u, Screen.Supported u S ∧ r n = trial a A t p u at hu
  choose u hs he using hu
  exact ⟨u,hs,hr.congr he⟩

theorem Maximizing.cauchy {u : ℕ → UnitTorusDomain} (h : Maximizing a A t S p u)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ) :
    CauchySeq (fun n => (u n : UnitTorusL2)) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have h₀ : 0 < δ/t := div_pos hd ht
  have hn := h.2.eventually (lt_mem_nhds (show value a A t S p - (δ/t)*ε^2/4 <
    value a A t S p from sub_lt_self _ (by positivity)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn
  refine ⟨N,fun m hm n hn => ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply lt_of_mul_lt_mul_left _ h₀.le
  have hu := trial_distance p ht hd hg (h.1 m) (h.1 n)
  change δ/t * dist (u m:UnitTorusL2) (u n:UnitTorusL2) ^ 2 < δ/t * ε^2
  linarith only [hu,hN m hm,hN n hn]

namespace Optimizer
variable {v : UnitTorusL2} (h : Optimizer a A t S p v)
include h

theorem supported : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ S → v x = 0 := by
  obtain ⟨u,hu,hv⟩ := h.approx
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hs : ∀ᵐ x ∂(volume : Measure UnitTorus), ∀ i, x ∉ S → (u (n i):UnitTorusL2) x = 0 :=
    ae_all_iff.mpr fun i => hu.1 (n i)
  filter_upwards [hs,hn] with x hx hlim
  intro hi
  exact tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0:ℂ))).congr fun i => (hx i hi).symm)

theorem distance (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    {w : UnitTorusDomain} (hw : Screen.Supported w S) :
    δ/t * dist (w:UnitTorusL2) v ^ 2 ≤ 2*(value a A t S p-trial a A t p w) := by
  obtain ⟨u,hu,hv⟩ := h.approx
  have hh := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := (w:UnitTorusL2))).dist hv).pow 2 |>.const_mul (δ/t))
    (((tendsto_const_nhds (x := value a A t S p)).sub hu.2).const_mul 2 |>.const_add
      (2*(value a A t S p-trial a A t p w)))
    (.of_forall fun n => trial_distance p ht hd hg hw (hu.1 n))
  simpa only [sub_self,mul_zero,add_zero] using hh

theorem limit (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    {u : ℕ → UnitTorusDomain} (hu : Maximizing a A t S p u) :
    Tendsto (fun n => (u n:UnitTorusL2)) atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : 0 < δ/t := div_pos hd ht
  filter_upwards [hu.2.eventually (lt_mem_nhds (show value a A t S p - (δ/t)*ε^2/2 <
    value a A t S p from sub_lt_self _ (by positivity)))] with n hn
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply lt_of_mul_lt_mul_left _ h₀.le
  change δ/t * dist (u n:UnitTorusL2) v ^ 2 < δ/t * ε^2
  linarith only [hn,h.distance ht hd hg (hu.1 n)]

end Optimizer

theorem optimizer (S : Set UnitTorus) (p : UnitTorusL2) (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ) : ∃! v, Optimizer a A t S p v := by
  obtain ⟨u,hu⟩ := maximizing S p ht hd hg
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (hu.cauchy ht hd hg)
  refine ⟨v,⟨bounded S p ht hd hg,u,hu,hv⟩,fun w hw => ?_⟩
  exact tendsto_nhds_unique (hw.limit ht hd hg hu) hv

end Critical.Shield.Local

