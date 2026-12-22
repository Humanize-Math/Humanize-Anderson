import Critical.SpatialRestartGreenCompare
import Critical.TangentSlotPulseFree
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenBridgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

theorem corr_growth {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hb : b.a = matrixHeat G hG) (hr : b.S ≤ r^2) (hs : Spatial.Smooth r κ C)
    (x : UnitTorus) (f : UV) :
    ‖Decay.weight (screeningDistanceWeight x r κ) (b.a.L b.s f)‖ ≤
      C/b.S * ‖Decay.weight (screeningDistanceWeight x r κ) f‖ := by
  have he : Screen.corr (matrixHeat G hG) b.S = b.a.L b.s := by
    rw [← hb,b.corr_eq]
  have hh (u : UV) := hs.corr hG b.positive hr x u
  simp only [he,Spatial.W] at hh
  have hv := inverse_growth (ψ:=Decay.radial x r κ) (div_nonneg hs.nn b.positive.le)
    (b.a.sym_L b.s) hh f
  simp only [Decay.radial,neg_neg] at hv
  exact hv

theorem commute (a : Contact Y β) (ht : 0 < τ) (u : UV) :
    let S := torusFourierHeat (L:=1) τ ht.le
    S (a.a.L a.s u) = a.a.L a.s (S u) := by
  intro S
  unfold S
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,RealAxis.HeatSymbol.L,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]

theorem bridge_growth {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hb : b.a = matrixHeat G hG) (ha : a.a = matrixHeat G hG)
    (hr : a.S ≤ r^2) (hs : Spatial.Smooth r κ C) (hl : b.S ≤ a.S)
    {x : UnitTorus} {ht : 0 < τ} {u : UV}
    (hu : LocalLeg ht u x r κ (D/a.S^2)) :
    LocalLeg ht (Reading.bridge a b u) x r κ ((1+4*C)*D/b.S^2) := by
  obtain ⟨v,hv,rfl⟩ := hu
  have hC := hs.nn
  have h₀ := b.positive
  have h₁ := a.positive
  have hD : 0 ≤ D := by
    simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos h₁)).mp ((norm_nonneg _).trans hv)
  let g := a.a.shortGreen a.s v
  let ψ := screeningDistanceWeight x r κ
  have hg : ‖Decay.weight ψ g‖ ≤ 2*D/a.S :=
    ((short_growth hG ha hr hs x v).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq (by field_simp; ring)
  have hc : C/a.S ≤ C/b.S := div_le_div_of_nonneg_left hC h₀ hl
  have hf : 2*D/a.S ≤ 2*D/b.S := div_le_div_of_nonneg_left (by positivity) h₀ hl
  have h₃ := (corr_growth hG ha hr hs x g).trans (mul_le_mul hc (hg.trans hf)
    (norm_nonneg _) (by positivity))
  have h₄ := (corr_growth hG hb (hl.trans hr) hs x g).trans
    (mul_le_mul_of_nonneg_left (hg.trans hf) (by positivity))
  refine ⟨v-(a.a.L a.s g-b.a.L b.s g),?_,?_⟩
  · rw [map_sub,map_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (hv.trans
      (div_le_div_of_nonneg_left hD (by positivity : 0 < b.S^2)
        (pow_le_pow_left₀ h₀.le hl 2))) ((norm_sub_le _ _).trans (add_le_add h₃ h₄))).trans_eq ?_)
    field_simp
    ring
  · rw [Reading.bridge,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,map_sub,map_sub,
      commute a ht,commute b ht]
    unfold g
    rw [Reading.heat_green a ht]

theorem scale_leg {ht : 0 < τ} {x : UnitTorus} {u : UV}
    (hu : LocalLeg ht (((a.base⁻¹:ℝ):ℂ) • u) x r κ (L/b.S^2)) :
    LocalLeg ht u x r κ (L*a.base/b.S^2) := by
  obtain ⟨v,hv,hv'⟩ := hu
  refine ⟨(a.base:ℂ) • v,?_,?_⟩
  · rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg a.base_pos.le]
    exact (mul_le_mul_of_nonneg_left hv a.base_pos.le).trans_eq (by ring)
  · rw [map_smul,← hv',smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ a.base_pos.ne',
      Complex.ofReal_one,one_smul]

end Critical.Shield.Method.Vary.Gauge.Board.Green
