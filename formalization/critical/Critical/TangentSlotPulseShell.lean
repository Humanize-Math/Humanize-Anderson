import Critical.TangentSlotNearRitz
import Critical.TangentThermalDecay
import Critical.AlarmWaves
import Critical.AlarmDiagonalTail


noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {t w δ R κ C γ B : ℝ} {ht : 0 < t}
  {x : UnitTorus}
open Decay


/-- Local comparison for the normalized heat test, with no factor
depending on the microscopic norm of either potential. -/
theorem pulse_twin_shell (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w:ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht:0<t), t = w^2/16 →
      ∀ {G:KineticMatrix} (hG:matrixCube G (1/8))
        (p q : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Prepared p.U w B → Prepared q.U w B → ∀ {b : ℝ}, 0 < b → w^2 ≤ 2*b → ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R →
      dist x y ≤ R/48*w →
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R*w) x) →
        p.U (u:UnitTorusL2) = q.U (u:UnitTorusL2)) →
      let f := ((b⁻¹:ℝ):ℂ) • physicalHeatVector ht y
      ‖p.step.R f - q.step.R f‖ ≤ C*w⁻¹^2*Real.exp (-(γ*R)) := by
  have ht : DiagonalTail (1/16) (1/16) := diagonal_tail (by norm_num) _
  obtain ⟨C,γ,hC,hγ,hc⟩ := ht.sources (by norm_num)
  obtain ⟨κ,hκ,hl⟩ := matrix_localize hd hB
  refine ⟨4*(Real.exp (1+κ)+1)*(2*C)/δ,min κ γ/48,by positivity,by positivity,?_⟩
  intro w hw hu hπ t ht ht' G hG p q hp hq b hb hb' x y R hR hx hsame f
  have h₁ : 1/16*w^2 = t := by rw [ht']; ring
  have h₂ : 4*t ≤ 1 := by linarith only [ht',pow_le_one₀ hw.le hu (n:=2)]
  have he := hc hw hu hπ ht h₁.le h₁.ge h₂ hG
  have hb₀ : ‖((b⁻¹:ℝ):ℂ)‖ ≤ 2/w^2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ hb,mul_comm b]
    exact hb'
  have hm := div_nonneg hR (show (0:ℝ) ≤ 48 by norm_num)
  have hh := Close.shell_bound hw hu hκ hm hx (he.heat y) (he.short y _ hm)
  have hx' : ‖Decay.weight (shell x w κ (48*(R/48*w))) f‖ ≤
      (Real.exp (1+κ)+1)*(2*C*w⁻¹^4)*Real.exp (-(min κ γ*(R/48))) := by
    unfold f
    rw [map_smul,norm_smul]
    exact (mul_le_mul hb₀ hh (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  rw [show 48*(R/48*w) = R*w by ring] at hx'
  refine ((hl hw hu hπ hG p hp).twin (hl hw hu hπ hG q hq) hd hx' hsame).trans_eq ?_
  rw [show min κ γ*(R/48) = min κ γ/48*R by ring]
  field_simp
  ring

end Critical.Shield.Alarm
