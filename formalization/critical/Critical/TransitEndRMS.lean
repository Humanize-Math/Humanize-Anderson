import Critical.TransitEndLower
import Critical.SpatialWindow
import Critical.AlarmBridgeHeat

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndRMSInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm Spatial Decay Trajectory.FirstContact

variable {δ B : ℝ}

/-- The normalized terminal response has bounded mean square on all
balls of the terminal radius.  This uses only the gap and the cumulative
cost of the exponential conjugations. -/
theorem end_rms (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
      {G : KineticMatrix} (hG : matrixCube G (1/8)),
      b.ref.D = (matrixKinetic G hG).D → Prepared (b.V ω) w B →
      ∀ p : Stage Screen.iso (b.A ω) (w^2) δ,
        RMS (((w^2:ℝ)⁻¹:ℂ) • p.R zeroMode) w C := by
  obtain ⟨κ,hκ,hw⟩ := Decay.uniform hd hB
  obtain ⟨D,hD,hu⟩ := W_window hκ
  refine ⟨(Real.exp (κ*(1+2*Real.pi))*(2/δ*D))^2,sq_nonneg _,?_⟩
  intro w hp hv hπ Ω _ b ω G hG href hprep p
  apply W_rms hp hv hκ.le
  intro z
  have hh : Spatial.W z w κ zeroMode ≤ D*w^2*1 := by
    refine hu hp hv (a := 0) (by linarith only [hκ]) zero_le_one z _ ?_
    filter_upwards [zeroMode_ae] with x hx
    simp [Spatial.window,hx]
  have hg (u : UnitTorusDomain) : δ/w^2 * ‖(u:UnitTorusL2)‖^2 ≤
      (⟪Local.op Screen.iso (b.A ω) (w^2) u,(u:UnitTorusL2)⟫_ℂ).re := by
    change _ ≤ (⟪b.A ω u + Screen.corr Screen.iso (w^2) (u:UnitTorusL2),
      (u:UnitTorusL2)⟫_ℂ).re
    rw [inner_add_left,Complex.add_re]
    exact p.lower u
  have h₀ : δ/2/w^2 < δ/w^2 := div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hp)
  have he := Decay.weighted p.eqn hg h₀ (radial_smooth z hp κ)
    (hw hp hv hπ b ω hG href hprep z) zeroMode
  rw [Spatial.W,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hh
    (inv_nonneg.mpr (sub_nonneg.mpr h₀.le)))) (by positivity : 0 ≤ (w^2)⁻¹)).trans_eq ?_
  rw [← sub_div,show δ-δ/2 = δ/2 by ring]
  field_simp
  ring

end Critical.Shield.Method
