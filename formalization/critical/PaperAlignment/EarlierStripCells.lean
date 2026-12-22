import PaperAlignment.EarlierStripScale

/-! Truncate a deterministic envelope in a box of paired cells. The omission has an exponential gain in the truncation distance. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripCellsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4200000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Board
open scoped ContinuousMap
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}


local instance earlierStripCellsVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

def stripBox (p : PT) (R : ℝ) :=
  {z : PT | dist z.1 p.1 + dist z.2 p.2 ≤ R}

theorem stripBox_meas (p : PT) (R : ℝ) : MeasurableSet (stripBox p R) :=
  measurableSet_le (by fun_prop) measurable_const

theorem strip_cell_count (x : UnitTorus) (hb : 0 < b) (hu : b ≤ 1) (hD : 0 < D)
    (hR : R ≤ D*b) :
    let τ := (Seed.cover hb).some
    ∃ I : Finset (Fin τ.n), (I.card:ℝ) ≤ (2*(D+2)+1)^4 ∧
      ∀ y, dist y x ≤ R → τ.label y ∈ I := by
  classical
  intro τ
  let I := Finset.univ.filter (fun i : Fin τ.n => x ∈ Metric.ball (τ.center i) ((D+2)*b))
  have hh := τ.overlap hb hu (by positivity : 0 < D+2) x
  simp only [Set.indicator,Finset.sum_boole] at hh
  refine ⟨I,hh,fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [Metric.mem_ball,dist_comm]
  have hn := τ.near y
  rw [dist_comm] at hn
  exact (dist_triangle _ y _).trans_lt (by linarith only [hn,hb,hR,hy])

theorem strip_cell_pair (p : PT) (hb : 0 < b) (hu : b ≤ 1) (hD : 0 < D)
    (hR : R ≤ D*b) :
    let τ := (Seed.cover hb).some
    ∃ I J : Finset (Fin τ.n), (I.card:ℝ) ≤ (2*(D+2)+1)^4 ∧ (J.card:ℝ) ≤ (2*(D+2)+1)^4 ∧
      ∀ u ∈ stripBox p R, τ.label u.1 ∈ I ∧ τ.label u.2 ∈ J := by
  obtain ⟨I,hI,hI'⟩ := strip_cell_count p.1 hb hu hD hR
  obtain ⟨J,hJ,hJ'⟩ := strip_cell_count p.2 hb hu hD hR
  exact ⟨I,J,hI,hJ,fun _ hu => ⟨hI' _ ((le_add_of_nonneg_right dist_nonneg).trans hu),
    hJ' _ ((le_add_of_nonneg_left dist_nonneg).trans hu)⟩⟩

theorem strip_tail {V F : PT → ℂ} {B : ℝ}
    (hr : 0 < r) (hk : 0 < κ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hF : Continuous F) (hf : ∀ u, ‖F u‖ ≤ B)
    (hV : Integrable V ν₂) (hv : ∀ u, R*r ≤ dist u.1 p.1 + dist u.2 p.2 →
        ‖V u‖ ≤ Real.exp (-(κ/3*R))*stripEnvelope p r κ (D/r^8) u) :
    ‖(∫ u, V u*F u ∂ν₂) - ∫ u, (stripBox p (R*r)).indicator V u*F u ∂ν₂‖ ≤
      Real.exp (-(κ/3*R))*(D * (radialCost (show 0 < κ/4 by positivity))^2)*B := by
  let S := stripBox p (R*r)
  let W := S.indicator V
  let E := Real.exp (-(κ/3*R))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let G := stripEnvelope p r κ (D/r^8)
  have hg : Integrable G ν₂ := strip_envelope_int _ _ _ _
  have hgi : Integrable (fun u => E*G u*B) ν₂ := (hg.const_mul E).mul_const B
  have hh {Y : PT → ℂ} (h : Integrable Y ν₂) : Integrable (fun u => Y u*F u) ν₂ := by
    refine (h.norm.mul_const B).mono' (h.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  have hi := hh hV
  have hj : Integrable (fun u => W u*F u) ν₂ := hh (hV.indicator (stripBox_meas p _))
  rw [←integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (hi.sub hj).norm hgi ?_).trans ?_)
  · filter_upwards with u
    change ‖V u * F u - W u * F u‖ ≤ E*G u*B
    rw [←sub_mul,norm_mul]
    refine mul_le_mul ?_ (hf u) (norm_nonneg _) (by unfold G stripEnvelope;positivity)
    unfold W
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu,sub_self,norm_zero]
      unfold G stripEnvelope
      positivity
    rw [Set.indicator_of_not_mem hu,sub_zero]
    exact hv u (not_le.mp hu).le
  rw [integral_mul_const,integral_const_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (strip_mass hD hr hk p) hE) hB

end Gauge.Board
end Critical.Shield.Method.Vary
end
