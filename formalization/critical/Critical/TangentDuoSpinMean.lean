import Critical.TangentDuoSpinIdentity
import Critical.AnnulusFreeDirections
import Critical.SpatialRestartOrbitTerminalRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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


local notation "L₁" => annulus A θ
local instance duoSpinMeanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinMeanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] Room.dual
local notation "load₀" => b.terminalRows

open LinearFlow LinearFlow.Meter TwoLoop.Physical
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_negative (i : ℕ) (z : ℕ → Ω) (T : UnitTorusOperator) :
    -(s.flat_shot b.grid i).modeFunctional h 0 z T =
      obs 0 (turnArm (b.front i) z T) := by
  let p := s.flat_shot b.grid i
  let a := b.front i
  let k := refSum (radiusTime (b.grid.atTime i)) (kinetic w.2.1) (0:Grid 4)
  have he : k^2 = (a.base^2)⁻¹ := by
    have hu := (p.price_eq_factor h 0).trans (p.factorAt_zero h)
    change k^2 * a.base^2 = 1 at hu
    exact eq_inv_of_mul_eq_one_left hu
  rw [Shot.mode_superpose]
  change -(k^2 * (⟪e₀,(-(a.G z*T*a.G z)) e₀⟫_ℂ).re) =
    (⟪e₀,(((a.base^2)⁻¹:ℝ):ℂ) • (a.G z*(T*a.G z)) e₀⟫_ℂ).re
  rw [he,mul_assoc,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re,mul_neg,
    neg_neg,inner_smul_right,Complex.re_ofReal_mul]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_uniform_action (i : ℕ) (z : ℕ → Ω) :
    b.spinFunctional i z (Shot.constantDirection (last)) =
      (s.flat_shot b.grid i).tested h (h.uniformRate ((level) i) ((level) i)) z := by
  let p := s.flat_shot b.grid i
  let U := h.uniformRate ((level) i) ((level) i)
  have hx : h.jointRate (π₁) ((level) i) z (Shot.constantDirection (last)) = U z :=
    h.same_uniform (last) _ p.bound z
  rw [spinFunctional,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,hx,
    b.spin_negative i]
  change (⟪e₀,p.noiseRow h U z e₀⟫_ℂ).re = _
  rw [← inner_conj_symm,Complex.conj_re]
  exact p.noise_entry h U z

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_uniform_integral (i : ℕ) (hd : 1/(4*A) ≤ |b.spinDen i|) :
    Integrable (fun z => b.spinFunctional i z (Shot.constantDirection (last))) ν₀ ∧
    b.spinDen i = ∫ z, b.spinFunctional i z (Shot.constantDirection (last)) ∂ν₀ := by
  simp_rw [b.spin_uniform_action i]
  let p := s.flat_shot b.grid i
  have hu : (b.front i).S ≤ 1 := (p.scan_time h).le.trans p.shot_unit
  have he : p.denominator h = p.calibration h := by
    change 1/(4*A) ≤ |p.denominator h| at hd
    unfold Shot.denominator at hd ⊢
    split_ifs at hd ⊢
    · rfl
    · rw [abs_of_pos (Real.exp_pos _),Real.exp_neg,one_div] at hd
      have ha := s.pos
      have hh := (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mp hd
      linarith only [Real.add_one_le_exp (4*A),hh]
  exact ⟨p.uniform_integrable h hu,he.trans (p.calibration_eq h)⟩

def spinVelocity (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  obs 0 ((s.flat_shot b.grid i).forwardMap h (r₀) z X)

def spinForward (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  (h.safe ((level) i)).indicator (b.spinVelocity i X) z -
    ∫ u in h.safe ((level) i), b.spinVelocity i X u ∂ν₀

theorem spinForward_integral (i : ℕ) (X : Column) :
    Integrable (fun z => b.spinForward i X z * b.spinPotential i z) ν₀ ∧
    -(load₀).b i X = 2*∫ z, b.spinForward i X z * b.spinPotential i z ∂ν₀ := by
  let a := b.front i
  let p := s.flat_shot b.grid i
  let E := h.safe ((level) i)
  let V := Tangent.Match.constantMode a
  let S := b.spinVelocity i X
  have he : MeasurableSet E := h.safe_meas p.bound
  have hS : IntegrableOn S E (ν₀) :=
    (obs 0).integrable_comp (p.finite_forward h b.room (r₀) X)
  have hW : IntegrableOn (fun z => V z * S z) E (ν₀) :=
    Tangent.Match.mixed (T:=p.forwardMap h (r₀)) (μ:=(ν₀).restrict E)
      a (div_nonneg q.setup.bound s.startTime_pos.le)
      (fun z => h.bounded p.bound (restore W z)) (p.finite_forward h b.room (r₀)) X
  obtain ⟨hm,K,hK⟩ := Tangent.Match.constant_bound a
    (div_nonneg q.setup.bound s.startTime_pos.le)
    (fun z => h.bounded p.bound (restore W z))
  have hV : Integrable V ν₀ :=
    (integrable_const K).mono' hm.aestronglyMeasurable (.of_forall hK)
  let M := ∫ z in E, S z ∂ν₀
  have hx : (fun z => b.spinForward i X z * b.spinPotential i z) =
      fun z => -(E.indicator (fun t => V t * S t) z - M * V z) := by
    funext z
    have hz : b.spinPotential i z = -V z := congrArg Neg.neg (p.mode_eq 0 h z)
    rw [hz]
    change (E.indicator S z-M)* -V z = _
    by_cases h : z ∈ E <;> simp [h]
    ring
  rw [hx]
  have hi := (integrable_indicator_iff he).mpr hW
  refine ⟨(hi.sub (hV.const_mul _)).neg,?_⟩
  rw [terminalRows,Shot.varianceRow_eq]
  change -(2*∫ z in E, (V z - ∫ u, V u ∂ν₀) * S z ∂ν₀) = _
  simp only [sub_mul]
  rw [integral_neg,integral_sub hi (hV.const_mul M),integral_indicator he,
    integral_sub hW (hS.const_mul _),integral_const_mul,integral_const_mul]
  unfold M
  ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
