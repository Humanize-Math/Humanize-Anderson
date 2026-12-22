import PaperAlignment.EarlierStartGeometry
import Critical.TangentSlotReturn

/-! True separation, including the kinetic (order-two) derivative of the physical resolvent. -/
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_start_far (a : PulseInitial q) (hs : Alarm.Thermal.Slender y)
    (hj : (j₀) < s.grid.k) (hS : (a₀).S ≤ A^i*s.startTime) (hL : q.setup.potential*A^i ≤ L)
    (hc : a.C ≤ L) (hL' : 1 ≤ L) (h₁ : 20000000 ≤ u) (h₂ : a.C ≤ u)
    (p : PT) (hd : u*r ≤ dist p.1 p.2)
    (v : State) (T : Op) (z : ℕ → Ω) (hH : 0 < H) (ht : Reach s (j₀) T) :
    let P₀ := 12*L^2
    let E := Real.exp (-(a.γ*u))
    ‖Reading.report (a₀).positive (Shot.sandwich (a₀) z v T) p‖ ≤
      16*(H+‖kinetic v‖)*((24*ringGain^2+2)*P₀^2*Real.sqrt E) +
        3*P₀*E*((a₀).S*‖T‖) := by
  intro P₀ E
  let R := u*r
  have hr := Real.exp_pos y
  have ha := (a₀).positive
  have hu : 0 < u := by linarith only [h₁]
  have hR : 0 < R := by unfold R; positivity
  have h₃ : R ≤ 1 := hd.trans (torus_pair_dist p)
  have he : 0 ≤ E := (Real.exp_pos _).le
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg a.pos.le hu.le))
  have hr₀ : 0 < initialRadius R := by unfold initialRadius; positivity
  have hr₁ : 9*(256*initialRadius R) ≤ 1 := by unfold initialRadius;linarith only [h₃]
  have hw : r ≤ initialRadius R := by
    unfold initialRadius R
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le]
  have hs₀ : (a₀).S ≤ (initialRadius R)^2 := by
    rw [d.point_time]
    exact pow_le_pow_left₀ hr.le hw 2
  have hp : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hL']
  have hh := d.earlier_start_leg e a hs hS hL hc hL' hu h₂
  rw [report_normal,Shot.entry,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg ha.le _),norm_neg]
  refine (mul_le_mul_of_nonneg_left (early_far v T hH hr₀ hr₁ hs₀ hp he he' (hh z p.1)
    (hh z p.2) ?_ ?_) (pow_nonneg ha.le 3)).trans_eq ?_
  · unfold initialRadius
    change R ≤ dist _ _ at hd
    linarith only [hR,hd]
  · intro f g hf hg
    rw [←inner_conj_symm]
    have hm : ⟪T (g:H₀),(f:H₀)⟫_ℂ = 0 := by
      apply ht hg hf
      rw [dist_comm]
      have h := earlier_start_reach e hj
      change R ≤ dist _ _ at hd
      unfold initialRadius at *
      linarith only [h,hw,hR,hd]
    rw [hm,map_zero]
  field_simp
  <;> ring

end Board
end Gauge
end Critical.Shield.Method.Vary