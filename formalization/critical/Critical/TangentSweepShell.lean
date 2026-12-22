import Critical.TangentThermalDiscovery
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay


theorem sweep_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {r : ℝ}, 0 < r → r ≤ w → ∀ {t : ℝ} (ht:0<t), t = r^2/16 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ {b : ℝ}, 0 < b → w^4 ≤ 2*r^2*b → ∀ x : UnitTorus,
      let f := ((b⁻¹:ℝ):ℂ) • physicalHeatVector ht x
      ‖f‖ ≤ C*w⁻¹^4 ∧ ‖p.step.R f‖ ≤ C*w⁻¹^2 ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) ∧
          ‖p.step.R f - (u:UnitTorusL2)‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/16) (1/16) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let D := 2*(Real.exp (1+κ)+1)*(2*C)/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*C+2*C/δ+D,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ r hr hrw t ht ht' G hG p hp b hb hb' x f
  have h₁ : 1/16*r^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hr.le (hrw.trans hu) (n:=2)]
  have he := hc hr (hrw.trans hu) ((mul_le_mul_of_nonneg_left hrw (by positivity)).trans hπ) ht h₁.le h₁.ge h₂ hG
  have hb₀ : ‖((b⁻¹:ℝ):ℂ)‖ ≤ 2*r^2/w^4 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ hb,mul_comm b]
    exact hb'
  have hn : ‖f‖ ≤ 2*C*w⁻¹^4 := by
    unfold f
    rw [norm_smul]
    exact (mul_le_mul hb₀ (he.heat x) (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hd' := p.R_norm hd
  refine ⟨hn.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hD,div_pos (by positivity : 0 < 2*C) hd]) (by positivity)),
    (p.step.R.le_opNorm _).trans ((mul_le_mul hd' hn (norm_nonneg _) (by positivity)).trans ?_),?_⟩
  · rw [show w^2/δ*(2*C*w⁻¹^4) = 2*C/δ*w⁻¹^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC,hD]) (by positivity)
  intro R hR
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  obtain ⟨g,hg,hgu,hga⟩ := he.short x _ hm
  have hh := Close.shell_bound (γ := γ) hw hu hκ hm
    ((dist_self x).trans_le (mul_nonneg hm hw.le)) (he.heat x) ⟨g,hg.mono (mul_le_mul_of_nonneg_left hrw hm),hgu,hga⟩
  have hx : ‖Decay.weight (shell x w κ (48*(R/48*w))) f‖ ≤
      (Real.exp (1+κ)+1)*(2*C*w⁻¹^4)*Real.exp (-(min κ γ*(R/48))) := by
    unfold f
    rw [map_smul,norm_smul]
    exact (mul_le_mul hb₀ hh (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  obtain ⟨u,h₃,h₄⟩ := (hl hw hu hπ hG p hp).domain hd hx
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
