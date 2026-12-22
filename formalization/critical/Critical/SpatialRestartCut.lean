import Critical.SpatialRestartMute
import Critical.CollarLayouts
import Critical.TransitSparseIncoming

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance spatialRestartCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 120000
open Collar Shot VaryMatrix

variable {x : UnitTorus} {R r : ℝ} {D : UnitTorusOperator}
local notation "H" => UnitTorusL2
local notation "Y" => UnitTorusDomain

private theorem polar {u v : ℂ} (ha : u + v = 0)
    (hb : Complex.I * u + (-Complex.I) * v = 0) : u = 0 := by
  have he : u-v = 0 := by
    refine (mul_eq_zero.mp (show Complex.I * (u-v) = 0 from ?_)).resolve_left Complex.I_ne_zero
    rwa [mul_sub,sub_eq_add_neg,←neg_mul]
  rw [sub_eq_zero.mp he,←two_mul] at ha
  exact (sub_eq_zero.mp he).trans ((mul_eq_zero.mp ha).resolve_left (by norm_num))

theorem Muted.pair (h : Muted D x R) (u v : Y)
    (hu : Screen.Supported u (testing R x)) (hv : Screen.Supported v (testing R x)) :
    ⟪(u:H),D (v:H)⟫_ℂ = 0 := by
  have hm (c : ℂ) : Screen.Supported (u+c • v) (testing R x) := by
    filter_upwards [hu,hv,Lp.coeFn_add (u:H) (c • (v:H)),Lp.coeFn_smul c (v:H)]
      with y h₁ h₂ h₃ h₄
    intro hy
    change ((u:H)+c • (v:H)) y = 0
    rw [h₃,Pi.add_apply,h₄,Pi.smul_apply,h₁ hy,h₂ hy,smul_zero,add_zero]
  have hh (c : ℂ) : c * ⟪(u:H),D (v:H)⟫_ℂ + (conj c) * ⟪(v:H),D (u:H)⟫_ℂ = 0 := by
    have hu' := h _ hu
    have hv' := h _ hv
    have hb := h _ (hm c)
    change ⟪D ((u:H)+c • (v:H)),(u:H)+c • (v:H)⟫_ℂ = 0 at hb
    rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
      hu',hv',mul_zero,mul_zero,zero_add,add_zero] at hb
    have h' := congrArg (starRingEnd ℂ) hb
    simp only [map_zero,map_mul,map_add,inner_conj_symm,starRingEnd_self_apply] at h'
    exact (add_comm _ _).trans h'
  apply polar
  · simpa only [map_one,one_mul] using hh 1
  simpa only [Complex.conj_I] using hh Complex.I

theorem Muted.cut_pair (h : Muted D x R) (hr : 0 < r) (ht : r ≤ 1) (hr' : 14*r ≤ R)
    {k : ℝ} (p : Layout (Profile.radius x r) k) (u v : Y) :
    ⟪(p.τ.cut u:H),D (p.τ.cut v:H)⟫_ℂ = 0 := by
  have hc (w : Y) : Screen.Supported (p.τ.cut w) (testing R x) := by
    filter_upwards [p.τ.ae w] with y hy
    intro he
    have hq : 8 < Profile.radius x r y := lt_of_not_ge fun hl =>
      he ((Profile.far_bound x hr ht y hl).trans hr')
    rw [hy,p.endpt _ hq,Complex.ofReal_zero,zero_mul]
  exact h.pair _ _ (hc u) (hc v)

end Critical.Shield.Method.Vary.Gauge.Room
