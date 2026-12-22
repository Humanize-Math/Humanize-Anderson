import PaperAlignment.PowerLensCrudePhysical

/-! A fixed price for the exact order used in T:crude, before choosing clipping
    depths or a list of tests. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensCrudeExact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

theorem crude_exact_rows (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      Regime C N θ → w ∈ Plate β J A →
      0 < w.2.1.2.1 → w.2.1.2.1^2 * N ≤ 64 →
      ∀ {a b : ℝ}, |a| ≤ A → |b| ≤ A → ∀ x : TangentV,
        let X := Tangent.Match.trial a b w.2.1.2.1 x
        let H := trialInput w.2.1.2.1 ⌊A⌋₊ x
        d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H) ∧
        d.AllCellOrders X 128 (Real.exp ((historyExponent m+62)*A)*H) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (annularGain_large 128)
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*shortRate σ β)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*crudeRowRate β)), eventually_ge_atTop T,
    eventually_ge_atTop (4:ℝ)] with N hm hr hl hn' ht hN
  intro A θ M C J s w d g hw hg hq a₁ b₁ ha' hb' x X H
  have ha₀ : A/2 ≤ -w.1 := by linarith only [hw.1,d.fit.low,hN]
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    exact (g.weak hg hq).trans (Real.rpow_le_one_of_one_le_of_nonpos g.ready.large (by norm_num))
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hX := d.trial_budget_floor hw g hg hq ha' hb' hn (Nat.floor_le s.pos.le) x
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right hX.nn (pow_pos s.pos 6)
  have hm' := hm d ha₀ hv X hX.global
  have hu := Real.exp_le_exp.mpr d.fit.low
  have h₁ : 2*(128:ℝ) ≤ ((256:ℕ):ℝ) := by norm_num
  have hedge : Real.exp ((historyExponent m+52+4)*A)*(A^6*H) ≤
      Real.exp ((historyExponent m+62)*A)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hH
    have hu : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.pos.le hu 6)
      (Real.exp_pos _).le) ?_
    rw [←Real.exp_nat_mul,←Real.exp_add]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_,?_⟩
  · have hh : d.AllRadii X 256 (Real.exp ((historyExponent m+52+4)*A)*(A^6*H)) := d.all_radii hm' (by decide) (hr.trans hu) (hn'.trans hu)
    intro k hk j hj t h
    exact ⟨((d.any_radius hh hedge hk hj h).1).up_to h₁,fun z =>
      ((d.short_row_all hσ (uσ.trans (by norm_num)) hm' (by decide) (hr.trans hu)
        (hl.trans hu) hk hj h z).mono hedge).up_to h₁⟩
  intro i hi r y j
  have hcell : d.MotionCells X (2*128) (Real.exp ((historyExponent m+62)*A)*H) := by
    intro l he r b t
    by_cases hz : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · exact ((d.motion_cells_idle (by decide : 0 < 128) X hz) he b t).mono
        (mul_nonneg (Real.exp_pos _).le hH)
    have hs := (hX.scale hz).trans (le_mul_of_one_le_left hX.nn
      (Real.one_le_exp_iff.mpr (by have := s.pos; positivity : 0 ≤ 13*A)))
    have hh : d.MotionCells X (2*128) (Real.exp (37*A)*(A^6*H)) := d.motion_cells (by decide : 0 < 128) X (hT A (ht.trans d.fit.low))
      (by linarith only [s.large]) hs
    refine (hh he b t).mono (le_trans ?_ hedge)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [historyExponent_nonneg m]) s.pos.le)) hX.nn
  exact (hcell hi y j).up_to h₁

end Board
end Gauge
end Critical.Shield.Method.Vary
end
