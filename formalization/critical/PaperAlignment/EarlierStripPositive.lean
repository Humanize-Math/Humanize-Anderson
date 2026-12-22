import PaperAlignment.EarlierStripCells
import PaperAlignment.EarlierStripWarmMass

/-! Spatial truncation of the deterministic nonnegative integral maps. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripPositiveUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local instance earlierStripPositiveVol : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "PT" => UnitTorus × UnitTorus
local notation "Op" => UnitTorusOperator


open Tangent Tangent.Even Tangent.Even.Pieces
local notation "UV" => UnitTorusL2

variable {L w b δ σ : ℝ} {p : PT}

theorem strip_positive_tail {V F : PT → ℝ} {B : ℝ}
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
  have hh {Y : PT → ℝ} (h : Integrable Y ν₂) : Integrable (fun u => Y u*F u) ν₂ := by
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


theorem strip_positive_cut {A B : ℝ} {F : PT → ℂ}
    (hr : 0 < r) (hk : 0 < κ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hF : Continuous F) (hf : ∀ u, ‖F u‖ ≤ B) :
    let V := stripEnvelope p r κ (D/r^8)
    let W := (stripBox p (A^3*r)).indicator V
    (∫ u, V u*‖F u‖ ∂ν₂) ≤ (∫ u, W u*‖F u‖ ∂ν₂) +
      Real.exp (-(κ/6*A^3))*(D * (radialCost (show 0 < κ/2/4 by positivity))^2)*B := by
  intro V W
  have he (u : PT) (hu : A^3*r ≤ dist u.1 p.1 + dist u.2 p.2) :
      ‖V u‖ ≤ Real.exp (-(κ/2/3*A^3))*stripEnvelope p r (κ/2) (D/r^8) u := by
    unfold V stripEnvelope
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm _ (D/r^8),←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hu) hk.le]
  have h := strip_positive_tail (V:=V) (F:=fun u => ‖F u‖) hr (half_pos hk) hD hB
    hF.norm (fun u => by simpa using hf u) (strip_envelope_int _ _ _ _) he
  rw [show κ/2/3=κ/6 by ring,Real.norm_eq_abs] at h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem strip_positive_cells {A : ℝ} {n : ℕ} (p : PT) (hA : 1 ≤ A)
    (hb : 0 < b) (hu : b ≤ 1) (hr : r ≤ A^n*b) :
    let τ := (Seed.cover hb).some
    ∃ I J : Finset (Fin τ.n), (I.card:ℝ) ≤ (2*(A^(n+6)+2)+1)^4 ∧
      (J.card:ℝ) ≤ (2*(A^(n+6)+2)+1)^4 ∧
      ∀ u ∈ stripBox p (A^3*(A^3*r)), τ.label u.1 ∈ I ∧ τ.label u.2 ∈ J := by
  have ha := zero_lt_one.trans_le hA
  exact strip_cell_pair p hb hu (by positivity)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ A^3))
      (by positivity : 0 ≤ A^3)).trans_eq (by rw [pow_add];ring))

end Gauge.Board
end Critical.Shield.Method.Vary
end
