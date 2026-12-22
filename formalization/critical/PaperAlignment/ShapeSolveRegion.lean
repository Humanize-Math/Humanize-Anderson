import PaperAlignment.ShapeSolveFirst
import PaperAlignment.ShapeSweepPrepared
import PaperAlignment.ShapeSweepSensor
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared

/-! A common shooting scale and both endpoint observations of a screened state. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance solveRegionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1
open Tangent Tangent.Radii Gauge.Shot ShapeGauges
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ α H : ℝ} {w : Place}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Gauge MeanPath Alarm
variable {J R M : ℝ} {h : w.1 ∈ Icc (0:ℝ) 1}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screened.plate (hs : screened F J R w h) (hj : 0 < J) :
    input L w ∈ Plate β J L := by
  have hx := hs.2.1
  have hp : Body.Safe β (2*J) L w.2 := by
    refine ⟨hx.toInside,hx.bound.trans_le ?_,hx.clock,hx.small⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hj]) (sq_nonneg _)) (sq_nonneg _)
  have he := plate_at_base hp
  rwa [show 2*J/2 = J by ring] at he

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screened.coupling (hs : screened F J R w h) (hr : Regime C L τ) :
    0 < w.2.2.1 ∧ w.2.2.1 ≤ 1 ∧ w.2.2.1^2 * L ≤ 64 := by
  have hx := hs.2.1
  have hL := zero_lt_one.trans_le hr.ready.large
  have hg : 0 < w.2.2.1 :=
    pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1) (Real.sqrt_nonneg _)
  have hu : w.2.2.1 * Real.sqrt L ≤ 8 := hx.strength.2.trans (by linarith only [Real.pi_le_four])
  have hq : w.2.2.1^2 * L ≤ 64 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hg.le (Real.sqrt_nonneg _)) hu 2
    rw [mul_pow,Real.sq_sqrt hL.le] at hh
    exact hh.trans (by norm_num)
  exact ⟨hg,(hr.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hr.ready.large (by norm_num)),hq⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screened.through (hs : screened F J R w h) (hu : β ≤ 1/100000000) :
    Through ((F.pinned ⟨w.1,h⟩).rolling (- -L) w.2) P (-L/100) (2*R) := by
  obtain ⟨v,hv⟩ := hs.2.2
  have he : -L/100 < -β*L :=
    by linarith only [(F.pinned ⟨w.1,h⟩).pos,mul_le_mul_of_nonneg_right hu (F.pinned ⟨w.1,h⟩).pos.le]
  rw [neg_neg]
  apply ((F.pinned ⟨w.1,h⟩).through (F.pinned ⟨w.1,h⟩) w.2 le_rfl rfl he).mpr
  intro i hi t ht _
  have hx := hv.bound i hi t ht
  linarith only [hx,abs_nonneg (heightAt ((F.pinned ⟨w.1,h⟩).sample w.2) P i t)]

theorem board_terminal_safe (board : Board (F.pinned ⟨w.1,h⟩) (input L w) L τ M)
    (hf : (F.pinned ⟨w.1,h⟩).FreeLevel w.2) :
    (ν₀).real (board.room.self_of_nhds.safe (F.grid.firstFace (-Critical.Budget.a*L)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*L) := by
  have hh := board.free_safe hf (le_refl (Tangent.Radii.count L L τ))
  have he : Real.log (Tangent.Radii.radius L L τ (Tangent.Radii.count L L τ)) =
      -Critical.Budget.a*L := by
    rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
    unfold Critical.Budget.a
    ring
  rw [he] at hh
  exact hh

end Sweep
end Critical.Shape
end
