import PaperAlignment.CrudeMirror
import PaperAlignment.EarlierLinearZone
import PaperAlignment.EarlierCharge

/-! Exact agreement of the physical potential and the cumulative input at every mesh level below a shot. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "UV" => UnitTorusL2
local notation "obs" => s.grid.firstFace y

def earlierSpan (m : Method q.setup) (φ : UnitTorusMollifier) (M : ℝ) :=
  max (20*m.dependency) (3*nearThreshold m φ M)

theorem earlier_driver_state (hi : i ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂((ν₀).restrict ((h₀).safe j)), d.driver hi X j z =
      -(scaling w A (r₀) X) • d.state hi X z j := by
  let v := passing w A (r₀) X
  let c := scaling w A (r₀) X
  have hc : c ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  have hv : (-c) • v = forward (r₀) w.2.1.2.1 X := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  filter_upwards [(h₀).tangentJet_eq d.room hj v] with z hz
  change (h₀).tangentJet j z (forward (r₀) w.2.1.2.1 X) - c • (d.motion hi X).response j z =
    (-c) • ((h₀).jet v s.surface j z + (d.motion hi X).response j z)
  rw [←hv,map_smul,hz,smul_add,neg_smul,neg_smul,sub_eq_add_neg]

include e in
theorem earlier_level_agreement (h : Regime C N θ) (hi : i ≤ endIndex) (X : TangentV)
    (hw : w ∈ Plate β J A) (hl : (obs) < s.grid.k) (hs : rad i ≤ Real.exp y)
    (hr : earlierSpan m φ M*A*Real.exp y ≤ R) (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x), ∀ j ≤ (obs),
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt j w z.1 (u:UV) = s.potentialAt j w z.2 (u:UV)) ∧
      (z.1 ∈ (h₀).safe (obs) → z.2 ∈ (h₀).safe (obs) →
        ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        d.state hi X z.1 j (u:UV) = d.state hi X z.2 j (u:UV)) := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun (hj : j ≤ obs) => ?_
  have hj' := hj.trans_lt hl
  have ht := Real.exp_le_exp.mpr ((s.grid.logPoint_mono hj).trans e.arc.1)
  have hn := d.fit.positive
  have hv : Real.exp y ≤ Real.sqrt N*Real.exp y :=
    le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_sqrt.mpr hn.le)
  have hs' := pow_le_pow_left₀ (Real.exp_pos _).le (ht.trans hv) 2
  have hr' : Cubic.Warm.zone N (nearThreshold m φ M) θ ((Real.sqrt N*Real.exp y)^2) ≤ R :=
    (earlier_zone_linear (t:=y) h (nearThreshold_pos m φ M).le d.fit.low
      (mul_le_mul_of_nonneg_right (le_max_right (20*m.dependency) _) s.pos.le)).trans hr
  have hd : 20*m.dependency ≤ earlierSpan m φ M := le_max_left _ _
  have hL : (20*m.dependency)*A*Real.exp (s.grid.logPoint j) ≤ R :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd s.pos.le)
      (Real.exp_pos _).le).trans (le_trans (mul_le_mul_of_nonneg_left ht
        (mul_nonneg ((mul_nonneg (by norm_num : (0:ℝ) ≤ 20) m.dependency_pos.le).trans hd)
        s.pos.le)) hr)
  have hu := d.mirror h h.power hi X hw hj' (s.grid.arc_left j) hs'
    ((hs.trans hv).trans_eq (Real.sqrt_sq (by positivity)).symm) hr' hL x
  have ha := (ae_restrict_iff' ((h₀).safe_meas hj'.le)).mp (d.earlier_driver_state hi X hj'.le)
  let hm := (OffBall.rawInfo W (testing R x)).le
  filter_upwards [hu,(Twin.first ν₀ hm).quasiMeasurePreserving.ae ha,
    (Twin.second ν₀ hm).quasiMeasurePreserving.ae ha] with z hz h₁ h₂
  refine ⟨fun u h => hz.1 (u:UV) h,?_⟩
  intro ha hb u ht
  have hv := hz.2 (Shot.later_safe (h₀) hj ha) (Shot.later_safe (h₀) hj hb) (u:UV) ht
  rw [h₁ (Shot.later_safe (h₀) hj ha),h₂ (Shot.later_safe (h₀) hj hb),
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply] at hv
  exact smul_right_injective UV (neg_ne_zero.mpr (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne') hv

end Board
end Gauge
end Critical.Shield.Method.Vary