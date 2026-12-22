import PaperAlignment.PowerSigmaBase
import Critical.AnnulusFreeGradientTwinShell
import Critical.TangentSlotNearGreen

noncomputable section
namespace Critical.Shield.Alarm
variable [HeatRatio]
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance ratioShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay

theorem ratio_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2*heatRatio →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → ∀ x : UnitTorus,
      let f := principal (matrixHeat G hG) (matrixKinetic G hG) w ht x
      ‖f‖ ≤ C*w⁻¹^4 ∧ ‖p.step.R f‖ ≤ C*w⁻¹^2 ∧ ∀ R : ℝ, 0 ≤ R →
        ∃ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) ∧
          ‖p.step.R f - (u:UnitTorusL2)‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail heatRatio heatRatio := diagonal_tail heatRatio_pos _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources heatRatio_pos
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let D := 2*(Real.exp (1+κ)+1)*C/δ
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C+C/δ+D,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p hp x f
  have h₁ : heatRatio*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by
    rw [ht']
    nlinarith only [pow_le_one₀ hw.le hu (n:=2),heatRatio_pos,heatRatio_le]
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

open private twin_shell_cost from Critical.AnnulusFreeGradientTwinShell
theorem ratio_drift_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2*heatRatio →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w → ∀ {D : ℝ}, 0 ≤ D →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        w^2*‖p.U (u:UnitTorusL2)-q.U (u:UnitTorusL2)‖ ≤ D*‖(u:UnitTorusL2)‖) →
      let f := principal (matrixHeat G hG) (matrixKinetic G hG) w ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*w⁻¹^2*(Real.exp (-(γ*R))+D) := by
  have ht : DiagonalTail heatRatio heatRatio := diagonal_tail heatRatio_pos _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources heatRatio_pos
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let M := (Real.exp (1+κ)+1)*C
  have hM : 0 < M := by unfold M; positivity
  refine ⟨10*M/δ+5*(C+2*M)/δ^2,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq x y R hR hx D hD hsame f
  have h₁ : heatRatio*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by
    rw [ht']
    nlinarith only [pow_le_one₀ hw.le hu (n:=2),heatRatio_pos,heatRatio_le]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.base y) (he.baseClose y _ hm)
  rw [show 48*(R/48*w) = R*w by ring,show min κ γ*(R/48) = min κ γ/48*R by ring,
    ← mul_assoc (Real.exp (1+κ)+1) C] at hh
  refine ((hl hw hu hπ hG p hp).twin_drift (hl hw hu hπ hG q hq) hd hh
    (he.base y) hD hsame).trans ?_
  have hb := twin_shell_cost (C:=C*w⁻¹^2) (M:=M*w⁻¹^2) hd hw
    (by positivity) (by positivity) hD (Real.exp_pos (-(min κ γ/48*R))).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  convert hb using 1 <;> unfold M <;> ring


end Critical.Shield.Alarm
namespace Critical.Shield.Alarm.Thermal
variable [HeatRatio]
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance ratioShellThermalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ratioShellThermalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}


open Mass Force
open Method.Vary.Gauge.Board (LocalLeg)

def ratioPlain (a : RealAxis.HeatSymbol) (l : ℝ) (x : UnitTorus) :=
  blade a l (show 0 < radiusTime l*heatRatio by have hs := pos l; have := heatRatio_pos; positivity) x

theorem ratio_profile {β B : ℝ} (hd : 0 < β) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {l : ℝ}, Slender l →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (Real.exp l^2) β),
      Prepared p.U (Real.exp l) B → ∀ x : UnitTorus,
      Profile (p.step.R (ratioPlain (matrixHeat G hG) l x))
        x (Real.exp l) (C/radiusTime l) γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := ratio_shell hd hB
  refine ⟨C,γ,hC,hγ,?_⟩
  intro l hs G hG p hp x
  have ht : 0 < radiusTime l*heatRatio := by have hs := pos l; have := heatRatio_pos; positivity
  have hh := h (Real.exp_pos l) hs.1 hs.2 ht rfl hG p hp x
  have he : ratioPlain (matrixHeat G hG) l x =
      principal (matrixHeat G hG) (matrixKinetic G hG) (Real.exp l) ht x := by
    rw [principal,diagonal,matrixKinetic_eq_heat]
    rfl
  rw [he,show C/radiusTime l = C*(Real.exp l)⁻¹^2 by rw [div_eq_mul_inv, inv_pow]; rfl]
  refine ⟨hh.2.1,?_⟩
  intro R hR
  obtain ⟨u,hu,hu'⟩ := hh.2.2 R hR
  exact close_of_inside (show Inside (u : UnitTorusL2) x (R*Real.exp l) from hu) hu'
end Critical.Shield.Alarm.Thermal
