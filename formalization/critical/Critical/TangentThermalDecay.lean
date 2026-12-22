import Critical.TangentThermalPoint
import Critical.AlarmWaves
import Critical.AlarmDiagonalTail

/-! A domain-valued approximation of each plate response. The potential
can be cut off before the unbounded kinetic variation is applied. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay

theorem Medium.Localize.domain {p : Medium a d (w^2) δ} (hp : p.Localize κ)
    (hd : 0 < δ) {f : UnitTorusL2} {E : ℝ}
    (hf : ‖Decay.weight (shell x w κ R) f‖ ≤ E) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖p.step.R f - (u:UnitTorusL2)‖ ≤ w^2*(2*E/δ) := by
  have he := (norm_nonneg _).trans hf
  have h : 2*‖Decay.weight (shell x w κ R) f‖^2/δ ≤ δ*(2*E/δ)^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hf 2) (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
    rw [div_pow, ← mul_div_assoc, sq δ, mul_div_mul_left _ _ hd.ne']
    exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg E]) hd.le
  obtain ⟨u,hu,he'⟩ := p.step.near hd (by positivity) (hp x R f h)
  exact ⟨u,hu,(norm_sub_rev _ _).le.trans he'⟩

theorem marked_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/32 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ x : UnitTorus,
      let f := principal (matrixHeat G hG) (matrixKinetic G hG) w ht x
      ‖f‖ ≤ C*w⁻¹^4 ∧ ‖p.step.R f‖ ≤ C*w⁻¹^2 ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) ∧
          ‖p.step.R f - (u:UnitTorusL2)‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/32) (1/32) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let D := 2*(Real.exp (1+κ)+1)*C/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C+C/δ+D,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p hp x f
  have h₁ : 1/32*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := (hc hw hu hπ ht h₁.le h₁.ge h₂ hG)
  have hn := he.base x
  have hd' := p.R_norm hd
  refine ⟨hn.trans (mul_le_mul_of_nonneg_right (by linarith only [hD,div_pos hC hd]) (by positivity)),
    (p.step.R.le_opNorm _).trans ((mul_le_mul hd' hn (norm_nonneg _) (by positivity)).trans ?_),?_⟩
  · rw [show w^2/δ*(C*w⁻¹^4) = C/δ*w⁻¹^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC,hD]) (by positivity)
  intro R hR
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm
    ((dist_self x).trans_le (mul_nonneg hm hw.le)) hn (he.baseClose x _ hm)
  obtain ⟨u,h₃,h₄⟩ := (hl hw hu hπ hG p hp).domain hd hh
  rw [show 48*(R/48*w) = R*w by ring] at h₃
  refine ⟨u,h₃,h₄.trans ?_⟩
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  refine le_trans (b := D*w⁻¹^2*Real.exp (-(min κ γ/48*R))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (Real.exp_pos _).le)
  unfold D
  field_simp
  ring

end Critical.Shield.Alarm

