import Critical.ScoreDiagonal

/-! The retained square for an earlier smooth physical observation. The
two terms left to estimate are the actual marked response and the
heavily scaled effective potential. No small potential is assumed. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

structure Step (b : Window) (δ : ℝ) where
  s : ℝ
  d : Kinetic
  p : Medium b.a d s δ
  kinetic : ∀ u, ‖d.D u‖ ≤ 2 * ‖bareDomainOperator 1 u‖
  before : ∀ u, Screen.form (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype) u ≤
    Screen.form b.A u

namespace Step
variable {b : Window} {δ α : ℝ} (y : Step b δ)

def ratio := y.s/b.t

def bill (r : Ray b (4/3*δ)) :=
  b.t * (⟪Screen.corr b.a y.s r.low.u,(r.low.u:UnitTorusL2)⟫_ℂ).re

def heat (ha : 0 ≤ α) (f : EuclideanRealL2) :=
  terminalSmoothing α y.s ha y.p.step.pos (b.view.adjoint f)

def mark (ha : 0 ≤ α) (f : EuclideanRealL2) := ‖y.p.state (y.heat ha f)‖

def cost (ha : 0 ≤ α) (f : EuclideanRealL2) :=
  y.s * (⟪y.heat ha f,y.p.effective (y.heat ha f)⟫_ℂ).re

private theorem identity (v : UnitTorusDomain) :
    (⟪diagonal b.a y.d y.s v,y.p.step.R (diagonal b.a y.d y.s v)⟫_ℂ).re =
    (⟪diagonal b.a y.d y.s v,(v:UnitTorusL2)⟫_ℂ).re +
    (⟪(v:UnitTorusL2),y.p.effective (v:UnitTorusL2)⟫_ℂ).re := by
  rw [← y.p.solve,y.p.formula,inner_sub_left,Complex.sub_re,
    ←inner_conj_symm (y.p.state v) (diagonal b.a y.d y.s v),
    ←inner_conj_symm (v:UnitTorusL2) (diagonal b.a y.d y.s v),
    Complex.conj_re,Complex.conj_re]
  ring

theorem square (hd : 0 < δ) (r : Ray b (4/3*δ)) (v : UnitTorusDomain) :
    let D := (y.s:ℂ) • diagonal b.a y.d y.s v
    δ*(1-‖y.p.state v‖)^2 + 2*(⟪D,(r.low.u:UnitTorusL2)⟫_ℂ).re ≤
      y.ratio*(8*δ + y.bill r) + (⟪D,(v:UnitTorusL2)⟫_ℂ).re +
        y.s * (⟪(v:UnitTorusL2),y.p.effective (v:UnitTorusL2)⟫_ℂ).re := by
  let u := r.low.u
  let T := diagonal b.a y.d y.s v
  have hs := y.p.step.pos
  have hh := y.p.step.square T u
  rw [y.identity,←y.p.solve] at hh
  have h₀ : (1-‖y.p.state v‖)^2 ≤ ‖(u:UnitTorusL2)-y.p.state v‖^2 := by
    have hu : ‖(u:UnitTorusL2)‖ = 1 := r.low.unit
    have h := abs_norm_sub_norm_le (u:UnitTorusL2) (y.p.state v)
    rw [hu] at h
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have h₁ := mul_le_mul_of_nonneg_left hh hs.le
  rw [mul_add,mul_sub,mul_add,←mul_assoc y.s (δ/y.s),mul_div_cancel₀ _ hs.ne'] at h₁
  have h₂ : y.s * Screen.form b.A u ≤ y.ratio * (8*δ) := by
    have he : b.t * Screen.form b.A u ≤ 8*δ := by
      have hh := r.low.energy
      unfold Screen.level at hh
      unfold u
      linarith only [hh,mul_nonneg b.pos.le (Screen.corr_pos b.a b.pos r.low.u)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (div_nonneg hs.le b.pos.le))
    rw [ratio,←mul_assoc,div_mul_cancel₀ _ b.pos.ne']
  have h₃ : y.ratio*y.bill r =
      y.s*(⟪Screen.corr b.a y.s u,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [ratio,bill,←mul_assoc,div_mul_cancel₀ _ b.pos.ne']
  unfold Screen.level at h₁
  dsimp only
  rw [inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,mul_add y.ratio,h₃]
  change δ*(1-‖y.p.state v‖)^2 + 2*(y.s*(⟪T,(u:UnitTorusL2)⟫_ℂ).re) ≤ _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (y.before u) hs.le,
    mul_le_mul_of_nonneg_left h₀ hd.le]

end Step
end Critical.Shield.Alarm.Selection

