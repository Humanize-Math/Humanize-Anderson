import Critical.TransitArcGreenCost
import Critical.TransitArcGreenColumn
import Critical.TangentThermalEnergySource
import Critical.SpatialFourthSource
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcToppedDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcToppedVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot
open Critical.Collar
variable {Ω : Type} [MeasurableSpace Ω] (b : Contact (ℕ → Ω) β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain

open Spatial
local notation "UV₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {G : KineticMatrix}

def responseCost (β : ℝ) := max heatConst (heatConst/β)

theorem responseCost_nonneg (β : ℝ) : 0 ≤ responseCost β :=
  heat_const_nonneg.trans (le_max_left _ _)

theorem green_corr : Screen.corr b.a b.S = b.a.L b.s := by
  rw [Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius b.a (Real.exp_pos _),Real.log_exp,neg_neg]

theorem screened_eq (z : Z₀) (x : UnitTorus) (hw : b.S = w^2) :
    b.b.A z (responseDomain b z x) + Screen.corr b.a (w^2) (b.G z (markedSource b x)) =
      markedSource b x := by
  rw [←hw,green_corr b]
  exact response_equation b z x

theorem bounded_force (z : Z₀) (x : UnitTorus) (hs : 0 < w) (hw : b.S = w^2) (hu : b.S ≤ 1) :
    ‖b.b.A z (responseDomain b z x)‖ ≤ 2*responseCost β / b.S^2 := by
  have hp := b.positive
  have hβ := b.pos
  have hh := heat_particle_bound b hu x
  rw [heatParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  have hf : ‖markedSource b x‖ ≤ heatConst / b.S^2 :=
    (le_div_iff₀' (by positivity)).mpr hh
  have h₂ : ‖b.G z (markedSource b x)‖ ≤ responseCost β / b.S := by
    refine ((b.G z).le_of_opNorm_le (b.solve z).choose_spec.2 _).trans
      ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ b.S/β)).trans ?_)
    refine le_trans (b := (heatConst/β) / b.S) ?_
      (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
    exact le_of_eq (by field_simp; ring)
  have he : w^2*‖markedSource b x‖ ≤ responseCost β / b.S := by
    rw [←hw,le_div_iff₀' hp,←mul_assoc,←sq]
    exact hh.trans (le_max_left _ _)
  have ht := screened_size b.a hs (screened_eq b z x hw) h₂ he
  rw [←hw] at ht
  exact (le_div_iff₀' (sq_pos_of_pos hp)).mpr (by
    rw [sq,mul_assoc]
    convert mul_le_mul_of_nonneg_left ht hp.le using 1
    field_simp)

theorem response_top (Z : Type) [MeasurableSpace Z] {β : ℝ} (hβ : 0 < β) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Spatial.Small w →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {S : Modes.Sample Z}
      {y : Z} (b : Contact (ℕ → Ω) β) (z : Z₀) (x : UnitTorus),
      b.a = matrixHeat G hG → b.S = w^2 → b.b.A z = S.A y →
      Spatial.Top S y (((w^4:ℝ):ℂ) • b.G z (markedSource b x)) w ξ A := by
  obtain ⟨ξ,A,hξ,hA,h⟩ := screened_top (Z:=Z) (responseCost_nonneg β)
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro w hs G hG S y b z x ha hw he
  have hp := b.positive
  have hu : b.S ≤ 1 := hw.trans_le (pow_le_one₀ hs.pos.le hs.unit)
  let f := heatParticle b x
  have hf : ‖f‖ ≤ heatConst := heat_particle_bound b hu x
  have eq : S.A y ⟨b.G z f,(b.inverse z).inDomain _⟩ +
      Screen.corr (matrixHeat G hG) (w^2) (b.G z f) = f := by
    rw [←he,←ha,←hw,green_corr b]
    exact (b.inverse z).apply_inverse _
  have hn : ‖b.G z f‖ ≤ w^2*responseCost β := by
    refine ((b.G z).le_of_opNorm_le (b.solve z).choose_spec.2 _).trans
      ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ b.S/β)).trans ?_)
    rw [hw,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  have hl : ∀ᵐ r ∂(μ₀), ‖f r‖ ≤ responseCost β/w^2 := by
    rw [←hw]
    exact (heat_particle_sup b hu x).mono fun _ hv =>
      hv.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  have ht := h hs hG (S:=S) (y:=y) ((b.inverse z).inDomain f) eq
    (fun p => (W_ceiling hs hξ.le p _).trans hn) hl
  have e : w^4 = b.S^2 := by rw [hw]; ring
  rw [e,←map_smul]
  exact ht

end Critical.Shield.Method.Vary.Gauge.Board.Green
