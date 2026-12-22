import Critical.SpatialRestartOrbitTerminalMeasured
import Critical.AnnulusFreeJointReal
import Critical.AnnulusFreeSiteReal











noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option maxRecDepth 3500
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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turnTest_real :
    ∀ᵐ z ∂((ν₀).restrict (h.safe ((level) (i+1)))), ∀ V : D₁, PreservesReal (b.turnTest i z V) := by
  let r := s.flat_shot b.grid i
  let a := b.front i
  have hi : ((level) i) ≤ s.grid.k := r.bound
  refine ae_mono (Measure.restrict_mono (h.heat_safe
    (b.terminal_levels (Nat.le_succ i))) le_rfl) ?_
  filter_upwards [ae_restrict_of_ae (h.joint_real (π₁) hi),
    ae_restrict_mem (h.safe_meas hi)] with z hz hs
  intro V f
  have hjoint := hz (h.safe_good hs)
  have hG : PreservesReal (a.G z) := h.real_inverse r.bound r.arc z
  change unitTorusL2Conjugation ((((a.base^2)⁻¹:ℝ):ℂ) • (a.G z (h.jointRate (π₁) ((level) i) z V (a.G z f)))) =
    (((a.base^2)⁻¹:ℝ):ℂ) • (a.G z (h.jointRate (π₁) ((level) i) z V (a.G z (unitTorusL2Conjugation f))))
  rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,hG,hjoint V,hG]

omit [Nonempty Ω] [StandardBorelSpace Ω] in
theorem turn_grid_value (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (p : Atom)
    (T : Op) (hT : PreservesReal T) :
    ‖Reading.report (b.front i).positive T p‖ ≤
      64*‖(1/(b.grid.cells ⟨i,hi⟩:ℝ))^6*((b.turnView hi hl hu).kernel T p).re‖ := by
  let n := b.grid.cells ⟨i,hi⟩
  let v := b.turnView hi hl hu
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hx : 0 < b.grid.scale i := Real.exp_pos _
  have hx' : b.grid.scale i ≤ 2*(1/(n:ℝ)) := by
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀' hn).mpr (b.turn_spacing hi).2
  have hs : (b.front i).S^3 ≤ 64*(1/(n:ℝ))^6 := by
    rw [show (b.front i).S = (b.grid.scale i)^2 from
      h.true_arc_time (s.flat_shot b.grid i).bound (s.flat_shot b.grid i).arc,←pow_mul]
    simpa only [mul_pow,show ((2:ℝ)^(2*3)) = 64 by norm_num] using
      pow_le_pow_left₀ hx.le hx' (2*3)
  have hf : ((v.kernel T p).re:ℂ) = v.kernel T p :=
    physicalHeatSmoothedKernel_real_of_conjugation _ T hT p.1 p.2
  have hs' := (b.front i).positive
  change ‖(((b.front i).S^3:ℝ):ℂ) * v.kernel T p‖ ≤ 64*‖(1/(n:ℝ))^6*(v.kernel T p).re‖
  rw [norm_mul,← hf,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hs' _),
    Complex.norm_real,Complex.ofReal_re,norm_mul,Real.norm_eq_abs ((1/(n:ℝ))^6),
    abs_of_pos (by positivity : 0 < (1/(n:ℝ))^6),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

def TurnRates (i : ℕ) (X : Column) (H : ℝ) : Prop :=
  ∀ (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ p : Atom, ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩),
        dist p.1 (tile t j) < (1/(b.grid.cells ⟨i,hi⟩:ℝ))/2 →
        Bound ν₀ 128 (fun z => (1/(b.grid.cells ⟨i,hi⟩:ℝ))^6*
          (v.kernel (b.turnTest i z (b.turnStep i X t z)) p).re) H

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem mesh_price {n : ℕ} [NeZero n] {Z : Type} [MeasurableSpace Z]
    {μ : Measure Z} {E : Set Z} {y : UnitTorus}
    {f : UnitTorus → Z → ℂ} {g : UnitTorus → Z → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hf : ∀ t, ∀ᵐ z ∂μ.restrict E, ‖f t z‖ ≤ 64*‖g t z‖)
    (hs : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ j : FreeSum.Cell n,
      dist y (tile t j) < (1/(n:ℝ))/2 → Bound μ 128 (g t) H) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), eLpNorm (f t) 128 (μ.restrict E) ≤
      ENNReal.ofReal (64*H) := by
  filter_upwards [cells_at (n:=n) y,hs] with t ht ht'
  obtain ⟨j,hj⟩ := ht
  have hn := (ht' j hj).mono_measure (Measure.restrict_le_self (s:=E))
  have hb : Capped (μ.restrict E) 128 (f t) (64*H) := by
    have hn' := hn.norm.scale 64
    rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<64)] at hn'
    exact ⟨_,hn',hf t⟩
  have ht'' : Measurable (f t) :=
    hm.comp (measurable_const (a:=t) |>.prodMk measurable_id)
  simpa only [Nat.cast_ofNat] using (hb.bound ht''.aestronglyMeasurable).upper

theorem turn_from_rates (hi : i < endIndex)
    (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) (hA : 65 ≤ A^(1/100:ℝ))
    (hH : 0 ≤ H) (hD : b.terminalRows.D i X ≤ H)
    (hs : b.TurnRates i X H) (p : Atom) :
    Capped (((ν₀).restrict (h.safe ((level) (i+1))))) 128 (b.turnReport i X p) (A^(1/100:ℝ)*H) := by
  letI := b.turn_pos hi
  have hm := b.turnShift_meas i X p
  refine Capped.mono (b.turn_average i X p hH (show 0 ≤ 64*H by positivity) hD hm ?_)
    (by linarith only [mul_le_mul_of_nonneg_right hA hH])
  refine mesh_price (n:=b.grid.cells ⟨i,hi⟩) (y:=p.1)
    (g:=fun t z => (1/(b.grid.cells ⟨i,hi⟩:ℝ))^6*
      ((b.turnView hi hl hu).kernel (b.turnTest i z (b.turnStep i X t z)) p).re)
    hm ?_ (hs hi hl hu p)
  intro t
  filter_upwards [b.turnTest_real (i:=i)] with z hz
  rw [b.turnShift_report]
  exact b.turn_grid_value hi hl hu p _ (hz (b.turnStep i X t z))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
