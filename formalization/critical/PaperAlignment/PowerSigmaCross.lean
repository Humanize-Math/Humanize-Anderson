import PaperAlignment.PowerSigmaScan
import Critical.TransitArcGreenTop

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcSourceDistanceFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcSourceVolumeRatio : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot
open Critical.Collar
variable (b : Contact Y β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain

def responseDomainRatio (z : Y) (x : UnitTorus) : Dom :=
  ⟨b.G z (ratioSource b x),(b.inverse z).inDomain _⟩

theorem response_equationRatio (z : Y) (x : UnitTorus) :
    b.b.A z (responseDomainRatio b z x) + b.a.L b.s (b.G z (ratioSource b x)) =
      ratioSource b x := (b.inverse z).apply_inverse _

theorem source_freeRatio (x : UnitTorus) :
    b.a.shortGreen b.s (ratioSource b x) = physicalHeatVector (ratioCold b) x :=
  b.frozen_free.inverse_apply _

theorem marked_pairRatio (z : Y) (p : PT) :
    physicalHeatSmoothedKernel (ratioCold b) (b.field z) p =
      ⟪ratioSource b p.1,(b.G z-b.a.shortGreen b.s) (ratioSource b p.2)⟫_ℂ := by
  have he : b.G z - b.a.shortGreen b.s = b.a.shortGreen b.s * b.field z * b.a.shortGreen b.s :=
    Contact.screened_expansion b.frozen_free (b.inverse z) (b.screened_add z)
  rw [he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← b.a.sym_short,source_freeRatio,source_freeRatio]
  rfl

theorem cross_differenceRatio (z z' : Y) (p : PT) :
    let u := responseDomainRatio b z' p.1
    let v := responseDomainRatio b z p.2
    physicalHeatSmoothedKernel (ratioCold b) (b.field z-b.field z') p =
      ⟪b.b.A z' u,(v:UV)⟫_ℂ - ⟪(u:UV),b.b.A z v⟫_ℂ := by
  intro u v
  have hu : b.b.A z' u = ratioSource b p.1 - b.a.L b.s (u:UV) :=
    eq_sub_of_add_eq (response_equationRatio b z' p.1)
  have hv : b.b.A z v = ratioSource b p.2 - b.a.L b.s (v:UV) :=
    eq_sub_of_add_eq (response_equationRatio b z p.2)
  have he : physicalHeatSmoothedKernel (ratioCold b) (b.field z-b.field z') p =
      physicalHeatSmoothedKernel (ratioCold b) (b.field z) p -
      physicalHeatSmoothedKernel (ratioCold b) (b.field z') p := by
    rw [physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right]
    rfl
  rw [hu,hv,inner_sub_left,inner_sub_right,b.a.sym_L,he,marked_pairRatio,marked_pairRatio]
  simp only [u,v,responseDomainRatio,ContinuousLinearMap.sub_apply,inner_sub_right,
    b.a.sym_screen b.s b.b b.G b.inverse]
  ring

theorem cross_boundRatio {z z' : Y} (p : PT)
    (d : Critical.Collar.Geometry (b.b.A z') P t C K)
    (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hk : 0 ≤ K)
    (hg : Positive (Critical.Collar.boost (b.b.A z') t)) (he : d.Same (b.b.A z)) :
    let u := responseDomainRatio b z' p.1
    let v := responseDomainRatio b z p.2
    t*‖physicalHeatSmoothedKernel (ratioCold b) (b.field z-b.field z') p‖ ≤
      t*(‖b.b.A z' u‖*‖P v‖+‖P u‖*‖b.b.A z v‖) +
        2*K*(t*‖b.b.A z' u‖+(C+1)*‖P u‖)*(t*‖b.b.A z v‖+(C+1)*‖P v‖) := by
  intro u v
  rw [cross_differenceRatio]
  exact d.shared_comparison ht hc hp hk (b.b.symmetric z') (b.b.symmetric z) hg he u v

end Critical.Shield.Method.Vary.Gauge.Board.Green


end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcLocalizedDistanceFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcLocalizedVolumeRatio : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot
open Critical.Collar
variable (b : Contact Y β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain

def ColumnPriceRatio (P : Op) (z : Y) (F D : ℝ) : Prop :=
  ∀ x : UnitTorus, ‖b.b.A z (responseDomainRatio b z x)‖ ≤ D / b.S^2 ∧
    ‖P (b.G z (ratioSource b x))‖ ≤ D * (F⁻¹)^12 / b.S

theorem local_differenceRatio {z z' : Y} (p : PT)
    (d : Critical.Collar.Geometry (b.b.A z') P t C K)
    (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hk : 0 ≤ K)
    (hg : Positive (Critical.Collar.boost (b.b.A z') t)) (he : d.Same (b.b.A z))
    {F : ℝ} (hF : 0 < F) (hD : 0 ≤ D)
    (ht : (F⁻¹)^20*b.S ≤ t) (ht' : t ≤ (F⁻¹)^12*b.S)
    (ha : ColumnPriceRatio b P z' F D) (hb : ColumnPriceRatio b P z F D) :
    ‖physicalHeatSmoothedKernel (ratioCold b) (b.field z-b.field z') p‖ ≤
      comparisonCost C K D * (F⁻¹)^4 / b.S^3 := by
  obtain ⟨hu₁,hu₂⟩ := ha p.1
  obtain ⟨hv₁,hv₂⟩ := hb p.2
  have ht₀ := lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hF) 20) b.positive) ht
  exact normalize_comparison (inv_pos.mpr hF) b.positive hc hk hD ht ht'
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hu₁ hv₁ hu₂ hv₂
    (cross_boundRatio b p d ht₀ hc hp hk hg he)

end Critical.Shield.Method.Vary.Gauge.Board.Green


end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcToppedDistanceFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcToppedVolumeRatio : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

def responseCostRatio (β : ℝ) := max scanConst (scanConst/β)

theorem responseCost_nonnegRatio (β : ℝ) : 0 ≤ responseCostRatio β :=
  scan_const_nonneg.trans (le_max_left _ _)

theorem screened_eqRatio (z : Z₀) (x : UnitTorus) (hw : b.S = w^2) :
    b.b.A z (responseDomainRatio b z x) + Screen.corr b.a (w^2) (b.G z (ratioSource b x)) =
      ratioSource b x := by
  rw [←hw,green_corr b]
  exact response_equationRatio b z x

theorem bounded_forceRatio (z : Z₀) (x : UnitTorus) (hs : 0 < w) (hw : b.S = w^2) (hu : b.S ≤ 1) :
    ‖b.b.A z (responseDomainRatio b z x)‖ ≤ 2*responseCostRatio β / b.S^2 := by
  have hp := b.positive
  have hβ := b.pos
  have hh := scan_particle_bound b hu x
  rw [scanParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  have hf : ‖ratioSource b x‖ ≤ scanConst / b.S^2 :=
    (le_div_iff₀' (by positivity)).mpr hh
  have h₂ : ‖b.G z (ratioSource b x)‖ ≤ responseCostRatio β / b.S := by
    refine ((b.G z).le_of_opNorm_le (b.solve z).choose_spec.2 _).trans
      ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ b.S/β)).trans ?_)
    refine le_trans (b := (scanConst/β) / b.S) ?_
      (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
    exact le_of_eq (by field_simp; ring)
  have he : w^2*‖ratioSource b x‖ ≤ responseCostRatio β / b.S := by
    rw [←hw,le_div_iff₀' hp,←mul_assoc,←sq]
    exact hh.trans (le_max_left _ _)
  have ht := screened_size b.a hs (screened_eqRatio b z x hw) h₂ he
  rw [←hw] at ht
  exact (le_div_iff₀' (sq_pos_of_pos hp)).mpr (by
    rw [sq,mul_assoc]
    convert mul_le_mul_of_nonneg_left ht hp.le using 1
    field_simp)

theorem response_topRatio (Z : Type) [MeasurableSpace Z] {β : ℝ} (hβ : 0 < β) :
    ∃ ξ A : ℝ, 0 < ξ ∧ 0 ≤ A ∧ ∀ {w}, Spatial.Small w →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {S : Modes.Sample Z}
      {y : Z} (b : Contact (ℕ → Ω) β) (z : Z₀) (x : UnitTorus),
      b.a = matrixHeat G hG → b.S = w^2 → b.b.A z = S.A y →
      Spatial.Top S y (((w^4:ℝ):ℂ) • b.G z (ratioSource b x)) w ξ A := by
  obtain ⟨ξ,A,hξ,hA,h⟩ := screened_top (Z:=Z) (responseCost_nonnegRatio β)
  refine ⟨ξ,A,hξ,hA,?_⟩
  intro w hs G hG S y b z x ha hw he
  have hp := b.positive
  have hu : b.S ≤ 1 := hw.trans_le (pow_le_one₀ hs.pos.le hs.unit)
  let f := scanParticle b x
  have hf : ‖f‖ ≤ scanConst := scan_particle_bound b hu x
  have eq : S.A y ⟨b.G z f,(b.inverse z).inDomain _⟩ +
      Screen.corr (matrixHeat G hG) (w^2) (b.G z f) = f := by
    rw [←he,←ha,←hw,green_corr b]
    exact (b.inverse z).apply_inverse _
  have hn : ‖b.G z f‖ ≤ w^2*responseCostRatio β := by
    refine ((b.G z).le_of_opNorm_le (b.solve z).choose_spec.2 _).trans
      ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ b.S/β)).trans ?_)
    rw [hw,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
  have hl : ∀ᵐ r ∂(μ₀), ‖f r‖ ≤ responseCostRatio β/w^2 := by
    rw [←hw]
    exact (scan_particle_sup b hu x).mono fun _ hv =>
      hv.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  have ht := h hs hG (S:=S) (y:=y) ((b.inverse z).inDomain f) eq
    (fun p => (W_ceiling hs hξ.le p _).trans hn) hl
  have e : w^4 = b.S^2 := by rw [hw]; ring
  rw [e,←map_smul]
  exact ht

end Critical.Shield.Method.Vary.Gauge.Board.Green


end

