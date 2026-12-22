import Critical.AnnulusFreeGradientTwinDrift
import Critical.TangentSlotNearRitz
import Critical.TangentThermalDecay
import Critical.AlarmWaves
import Critical.AlarmDiagonalTail


noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance annulusTwinShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay



private theorem twin_shell_cost {e D M : ℝ} (hd : 0 < δ) (hw : 0 < w)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D) (he : 0 ≤ e) (hu : e ≤ 1) :
    5*(w^2*(2*(M*w⁻¹^2*e)/δ + D*(C*w⁻¹^2+2*(M*w⁻¹^2*e))/δ^2)) ≤
      (10*M/δ+5*(C+2*M)/δ^2)*(e+D) := by
  calc
    _ = 10*M/δ*e + 5*(C+2*M*e)/δ^2*D := by field_simp; ring
    _ ≤ 10*M/δ*e + 5*(C+2*M)/δ^2*D := by
      have hh := mul_le_of_le_one_right (by positivity : 0 ≤ 2*M) hu
      gcongr
    _ ≤ _ := by
      rw [mul_add _ e D]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ he) (mul_le_mul_of_nonneg_right ?_ hD)
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)

theorem pulse_drift_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/16 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w → ∀ {D : ℝ}, 0 ≤ D →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        w^2*‖p.U (u:UnitTorusL2)-q.U (u:UnitTorusL2)‖ ≤ D*‖(u:UnitTorusL2)‖) →
      let f := physicalHeatVector ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*(Real.exp (-(γ*R))+D) := by
  have ht : DiagonalTail (1/16) (1/16) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  let M := (Real.exp (1+κ)+1)*C
  have hM : 0 < M := by unfold M; positivity
  refine ⟨10*M/δ+5*(C+2*M)/δ^2,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq x y R hR hx D hD hsame f
  have h₁ : 1/16*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.heat y) (he.short y _ hm)
  rw [show 48*(R/48*w) = R*w by ring,show min κ γ*(R/48) = min κ γ/48*R by ring,
    ← mul_assoc (Real.exp (1+κ)+1) C] at hh
  refine ((hl hw hu hπ hG p hp).twin_drift (hl hw hu hπ hG q hq) hd hh
    (he.heat y) hD hsame).trans ?_
  exact twin_shell_cost hd hw hC.le hM.le hD (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end Critical.Shield.Alarm
