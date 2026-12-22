import PaperAlignment.EarlierNear
import Critical.AnnulusFreeHigher
import Critical.MeterSensorRadius

/-! A 256th-moment estimate uniform over intervals of motion labels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces Room
local notation "rad" => Tangent.Radii.radius N A θ



open Alarm.OffBall



variable {i l : ℕ}

variable {K₀ : ℝ}

theorem earlier_motion_256 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ H →
      ∀ {i k : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ →
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Capped ν₀ 256 (d.annularEntry e i k X u)
        (2*(Real.exp ((historyExponent m+56)*A)*H)) := by
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β))] with N h hr hl
  intro A θ M s w d ha hw X H hv i k hi hk t e u
  have hp := s.pos
  have hf := hv.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hv)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 13*A)))
  have hh := h d ha hw X hf
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₀' : d.AllRadii X 256 (Real.exp ((historyExponent m+52+4)*A)*H) := d.all_radii hh (by decide) (hr.trans hu) (hl.trans hu)
  have he := d.annularEntry_eq e hi hk X u
  have hm := ((h₀' hk e.bound e.arc).2 u).sub
    ((h₀' (hi.trans hk) e.bound e.arc).2 u) (by decide)
  rw [←two_mul,show historyExponent m+52+4 = historyExponent m+56 by ring] at hm
  exact hm.major (he.mono fun _ h => (congrArg norm h).le)

theorem earlier_motion_cut {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Set α} {Z : α → ℂ}
    (hA : 1 ≤ A) (hH : 0 ≤ H) (hK : 6*(K₀+2) ≤ historyExponent m)
    (hE : μ.real E ≤ 4*Real.exp (-256*(2*(frozenExponent q m.H K*A))))
    (hZ : Capped μ 256 Z (4*(Real.exp ((historyExponent m+56)*A)*H))) :
    Capped (μ.restrict E) 128 Z (Real.exp (-K₀*A)*H) := by
  have ha := zero_lt_one.trans_le hA
  have ht : μ.real E ≤ Real.exp (-256*((2*frozenExponent q m.H K-1)*A)) := by
    refine hE.trans ((mul_le_mul_of_nonneg_right
      (show 4 ≤ Real.exp (256*A) by linarith only [hA,Real.add_one_le_exp (256*A)])
      (Real.exp_pos _).le).trans_eq ?_)
    rw [←Real.exp_add]
    ring_nf
  refine (hZ.short E ht).mono ?_
  have hk : historyExponent m+56 - (2*frozenExponent q m.H K-1) + 4 ≤ -K₀ := by
    linarith only [frozenExponent_history m K,hK,historyExponent_nonneg m]
  have hh : 4 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
  calc
    _ ≤ Real.exp (4*A) * (Real.exp ((historyExponent m+56)*A)*H) *
        Real.exp (-((2*frozenExponent q m.H K-1)*A)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←mul_assoc,mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by linarith only [mul_le_mul_of_nonneg_right hk ha.le])) hH

end Board
end Gauge
end Critical.Shield.Method.Vary