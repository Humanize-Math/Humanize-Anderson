import Critical.CollarBands

/-! The displacement multiplier is one on the enlarged transition.
The estimates do not require derivatives of its square root. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {q : Radius} {k : ℝ} {E : Set UnitTorus}

structure Plateau (P : UnitTorusOperator) (q : Radius) (E : Set UnitTorus) where
  m : UnitTorus → ℂ
  acts : ∀ u : UnitTorusL2, ∀ᵐ x ∂(volume : Measure UnitTorus), P u x = m x*u x
  norm : ∀ x, ‖m x‖ ≤ 1
  top : ∀ x, q x ≤ 8 → m x = 1
  zero : ∀ x, x ∉ E → m x = 0

namespace Plateau
variable (h : Plateau P q E) (p : Shape k)
include h

theorem mass (hE : MeasurableSet E) (u : UnitTorusL2) :
    ‖P u‖^2 ≤ TraceOverlap.mass E u := by
  rw [← complexL2_integral_norm_sq,TraceOverlap.mass,← integral_indicator hE]
  have hi : Integrable (fun x => ‖u x‖^2) (volume : Measure UnitTorus) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.indicator hE) ?_
  filter_upwards [h.acts u] with x hx
  rw [hx]
  by_cases he : x ∈ E
  · rw [Set.indicator_of_mem he,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (h.norm x)) 2
  · rw [Set.indicator_of_not_mem he,h.zero x he,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem supported (hp : ∀ x, 8 < q x → p.θ x = 0) (u : UnitTorusDomain) :
    ‖(p.cut u:UnitTorusL2)‖ ≤ ‖P u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [p.ae u,h.acts u] with x he hf
  rw [he,hf]
  rcases le_or_gt (q x) 8 with hx|hx
  · rw [h.top x hx,one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (p.interval x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.interval x).2
  · rw [hp x hx,Complex.ofReal_zero,zero_mul,norm_zero]
    exact norm_nonneg _

theorem inside (hp : ∀ x, 8 < q x → p.θ x = 1) (u : UnitTorusDomain) :
    ‖(u:UnitTorusL2)-(p.cut u:UnitTorusL2)‖ ≤ ‖P u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [p.remainder u,h.acts u] with x he hf
  rw [Submodule.coe_sub] at he
  rw [he,hf]
  rcases le_or_gt (q x) 8 with hx|hx
  · rw [h.top x hx,one_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (p.interval x).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (p.interval x).1)
  · rw [hp x hx,Complex.ofReal_one,sub_self,zero_mul,norm_zero]
    exact norm_nonneg _

theorem acts_cut (u : UnitTorusDomain) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), P (p.cut u) x = (p.θ x:ℂ)*P u x := by
  filter_upwards [p.ae u,h.acts (p.cut u),h.acts u] with x he hf hg
  rw [hf,hg,he,mul_left_comm]

theorem outside (u : UnitTorusDomain) : ‖P (p.cut u)‖ ≤ ‖P u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.acts_cut p u] with x he
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (p.interval x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.interval x).2

theorem compatible (u : UnitTorusDomain) :
    ⟪P u,P (p.cut (p.cut u))⟫_ℂ = ⟪P (p.cut u),P (p.cut u)⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.acts_cut p u,h.acts_cut p (p.cut u)] with x he hf
  rw [hf,he]
  change ⟪P u x,(p.θ x:ℂ) • ((p.θ x:ℂ) • P u x)⟫_ℂ =
    ⟪(p.θ x:ℂ) • P u x,(p.θ x:ℂ) • P u x⟫_ℂ
  rw [inner_smul_right,inner_smul_left,Complex.conj_ofReal]

end Plateau
end Critical.Collar
