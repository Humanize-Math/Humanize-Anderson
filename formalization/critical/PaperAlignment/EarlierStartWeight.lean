import PaperAlignment.EarlierStartFar
import PaperAlignment.CrudeMeasured

/-! Polynomial moment bounds with separation for all the insertions in the microscopic window. -/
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




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {u H : ℝ} {a : PulseInitial q}



def earlierStartPrice (A P₀ E H : ℝ) (i j : ℕ) :=
  80*H*((24*ringGain^2+2)*P₀^2*Real.sqrt E) + 12*P₀*E*A^(i+j+5)*H

theorem earlier_start_far_bound (a : PulseInitial q) (hs : Alarm.Thermal.Slender y)
    (hj : (j₀) < s.grid.k) (hS : (a₀).S ≤ A^i*s.startTime) (hL : q.setup.potential*A^i ≤ L)
    (hc : a.C ≤ L) (hL' : 1 ≤ L) (h₁ : 20000000 ≤ u) (h₂ : a.C ≤ u)
    (p : PT) (hd : u*r ≤ dist p.1 p.2)
    (X : TangentV) (hH : 0 < H) (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    let P₀ := 12*L^2
    let E := Real.exp (-(a.γ*u))
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (earlierStartPrice A P₀ E H i j) := by
  intro P₀ E
  let V := forward (r₀) w.2.1.2.1 X
  let T := (h₀).jet V s.surface (j₀)
  let D := A^(i+j)*s.startTime
  let b := 80*H*((24*ringGain^2+2)*P₀^2*Real.sqrt E)
  let c := 12*P₀*E*D*H
  have ha := s.pos
  have ht := s.startTime_pos
  have hb : 0 ≤ b := by unfold b; positivity
  have hc' : 0 ≤ c := by unfold c P₀ D E; positivity
  have he := (Bound.constant (le_of_eq (Real.norm_of_nonneg hb))).add (hy.norm.scale c) hn.ne'
  rw [Real.norm_of_nonneg hc'] at he
  have hi := Nat.zero_le (endIndex)
  refine ((he.mono_measure Measure.restrict_le_self).major
    (d.rowEntry_measured hi X e.bound e.arc p) ?_).mono ?_
  · filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),
      (h₀).tangentJet_eq d.room e.bound V,
      ae_restrict_of_ae ((h₀).reach_jet d.room V hj)] with z hz hv hr'
    rw [rowEntry,d.runningRow_block]
    change ‖Reading.report (a₀).positive (d.pointRow e hi X z) p‖ ≤ ‖b+c • ‖(h₀).width z‖‖
    rw [d.point_eq,pointForce,d.U_first,Pi.zero_apply,sub_zero]
    change ‖Reading.report (a₀).positive (Shot.sandwich (a₀) z V.2.1 ((h₀).tangentJet (j₀) z V)) p‖ ≤ _
    rw [hv,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
    have hV : shortSize s V ≤ 4*H := (short_basic s V).trans
      (mul_le_mul_of_nonneg_left hX (by norm_num))
    have hV' : ‖kinetic V.2.1‖ ≤ 4*H := (le_add_of_nonneg_left (by positivity)).trans hV
    have hT : (a₀).S*‖T z‖ ≤ A^i*s.startTime*(A^j*(4*H)*‖(h₀).width z‖) :=
      mul_le_mul hS ((early_vector (h₀) e.bound hg hp z V).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hr hV (shortSize_nn s V) (by positivity))
          (norm_nonneg _))) (norm_nonneg _) (by positivity)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hP : 0 ≤ P₀ := by unfold P₀; positivity
    refine (d.earlier_start_far e a hs hj hS hL hc hL' h₁ h₂ p hd V.2.1 (T z) z hH
      (hr' hz)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith only [hV']) (by positivity)
    exact (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 3*P₀*E)).trans_eq (by
      unfold c D; rw [pow_add];ring)
  unfold earlierStartPrice b c D
  rw [pow_add _ (i+j)]
  exact le_of_eq (by field_simp;ring)

end Board
end Gauge
end Critical.Shield.Method.Vary