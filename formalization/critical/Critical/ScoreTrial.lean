import Critical.AlarmLoose
import Critical.AlarmPulseSelect

/-! A low Rayleigh vector may be rescaled to test any of the larger
Dirichlet readings. This estimate is uniform in the number of probes. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ}

theorem projection {S : Set UnitTorus} (ht : 0 < t) (hd : 0 < δ)
    (hg : Screen.Lower a (Screen.form A) t δ) (p : Low a A t (4/3*δ) S)
    (f : UnitTorusL2) :
    (⟪f,(p.u:UnitTorusL2)⟫_ℂ).re^2 ≤ 8*δ * Local.reading a A t S f := by
  let d := (⟪f,(p.u:UnitTorusL2)⟫_ℂ).re
  let c := t*d/(8*δ)
  have he : Screen.level a (Screen.form A) t ((c:ℂ) • p.u) =
      c^2 * Screen.level a (Screen.form A) t p.u := by
    rw [level_eq,level_eq,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,sq,mul_assoc]
  have h := Local.test S f ht hd hg (Local.supported_smul p.support (c:ℂ))
  rw [Local.trial,he,Submodule.coe_smul_of_tower,inner_smul_right,
    Complex.re_ofReal_mul] at h
  have hh : t*c*d ≤ t * Local.value a A t S f := by
    have hc : t*c*d = c^2*(8*δ) := by unfold c; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left h ht.le,
      mul_le_mul_of_nonneg_left p.energy (sq_nonneg c),hc]
  rw [mul_assoc t c d] at hh
  have hr := le_of_mul_le_mul_left hh ht
  change d^2 ≤ 8*δ * (Local.value a A t S f / t)
  calc
    _ = 8*δ * (c*d/t) := by unfold c; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr ht.le) (by positivity)

def scoreAt (b : Window) (y : UnitTorus) :=
  score (fun i => Local.reading b.a b.A b.t (testing b.radius y) (b.probes.p i y))

theorem trial {b : Window} (hd : 0 < δ) (hg : Screen.Lower b.a (Screen.form b.A) b.t δ)
    (p : Ray b (4/3*δ)) (hw : b.width ≤ b.radius) {H : ℝ} (h : scoreAt b p.y ≤ 2*H)
    (i : Fin b.probes.m) :
    (⟪b.probes.p i p.y,(p.low.u:UnitTorusL2)⟫_ℂ).re^2 ≤ 8*δ*(2*H+1) := by
  refine (projection b.pos hd hg p.low (b.probes.p i p.y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Local.monotone _ _ b.pos hd hg (Metric.closedBall_subset_closedBall hw)).trans ?_
  exact sub_le_iff_le_add.mp ((score_lower _ i).trans h)

end Critical.Shield.Alarm.Selection

