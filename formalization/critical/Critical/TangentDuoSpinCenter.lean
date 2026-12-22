import Critical.TangentDuoSpinMean
import Critical.AnnulusFreeExpectation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinCenterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinCenterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinCenterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

attribute [local instance] Room.dual
local notation "load₀" => b.terminalRows

open LinearFlow LinearFlow.Meter TwoLoop.Physical
def spinU (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  Shot.factor A (r₀) w.2.1.2.1 X • (b.terminalMotion i X).response ((level) i) z

def spinCurrent (i : ℕ) (X : Column) (z : ℕ → Ω) :=
  b.spinForward i X z - (s.flat_shot b.grid i).modeFunctional h 0 z (b.spinU i X z)

def SpinBudget :=
  ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*‖h.combined (π₁) l‖ ≤
    (β/2)^2 * Shot.speed m A

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_floor (hn : Real.exp 100 ≤ A) (i : ℕ) : -A ≤ b.grid.atTime i := by
  have hh := b.grid.fit.price_bottom hn (Nat.zero_le _)
  change -A ≤ Radii.firstTime A θ at hh
  rw [← b.grid.first] at hh
  exact hh.trans (b.grid.ordered (Nat.zero_le _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem spin_cancellation {μ : Measure (ℕ → Ω)} {V Q : (ℕ → Ω) → ℝ}
    (h₁ : Integrable Q μ ∧ ∫ z, Q z ∂μ = 0)
    (h₂ : Integrable (fun z => (V z - ∫ u, V u ∂μ) * Q z) μ ∧
      (∫ z, (V z - ∫ u, V u ∂μ) * Q z ∂μ) = 0) (c : ℝ) :
    Integrable (fun z => c * Q z * -V z) μ ∧ (∫ z, c * Q z * -V z ∂μ) = 0 := by
  let m₀ := ∫ u, V u ∂μ
  have e : (fun z => c * Q z * -V z) =
      fun z => -c * ((V z - m₀)*Q z + m₀*Q z) := by funext z;ring
  rw [e]
  refine ⟨(h₂.1.add (h₁.1.const_mul m₀)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add h₂.1 (h₁.1.const_mul m₀),
    integral_const_mul,h₁.2,h₂.2]
  ring

theorem spinCurrent_integral (hi : i ≤ endIndex) (X : Column)
    (hb : SpinBudget (h:=h)) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ A) :
    Integrable (fun z => b.spinCurrent i X z * b.spinPotential i z) ν₀ ∧
    -(load₀).b i X = 2*∫ z, b.spinCurrent i X z * b.spinPotential i z ∂ν₀ := by
  let p := s.flat_shot b.grid i
  let a := b.terminalMotion i X
  have he : (level) i ≤ last := by
    have hc := b.terminal_levels (show i ≤ endIndex from hi)
    change (level) i ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hc
    rwa [b.grid.last] at hc
  obtain ⟨e⟩ := a.swirls (b.grid.fit.positive.le)
  have hr : p.Transport h (a.response ((level) i)) :=
    ((e.earlier he).transports p hb).1
  obtain ⟨bb,hk,hc⟩ := hr.thermal hT (b.spin_floor hn i)
  have h₁ := (hk 0 (Or.inl rfl)).cancel
  have h₂ := hc.cancel
  simp only [Shot.centeredProbe,ContinuousLinearMap.smul_apply,smul_eq_mul] at h₂
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have h₃ := spin_cancellation (V:=p.observedMode 0 w) h₁ h₂ c
  obtain ⟨h₄,h₅⟩ := b.spinForward_integral i X
  have hU (z : ℕ → Ω) :
      b.spinU i X z = c • a.response ((level) i) z := rfl
  have h₆ : (fun z => b.spinCurrent i X z * b.spinPotential i z) =
      fun z => b.spinForward i X z * b.spinPotential i z -
        c * p.modeFunctional h 0 z (a.response ((level) i) z) *
          -(p.observedMode 0 w z) := by
    funext z
    rw [spinCurrent,hU,map_smul,smul_eq_mul,sub_mul]
    rfl
  rw [h₆]
  refine ⟨h₄.sub h₃.1,?_⟩
  rw [integral_sub h₄ h₃.1,h₃.2,sub_zero,h₅]

theorem spinCurrent_zero (hi : i ≤ endIndex) (X : Column)
    (hb : SpinBudget (h:=h)) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ A) :
    Integrable (b.spinCurrent i X) ν₀ ∧
      (∫ z, b.spinCurrent i X z ∂ν₀) = 0 := by
  let p := s.flat_shot b.grid i
  let a := b.terminalMotion i X
  have he : (level) i ≤ last := by
    have hc := b.terminal_levels (show i ≤ endIndex from hi)
    change (level) i ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hc
    rwa [b.grid.last] at hc
  obtain ⟨e⟩ := a.swirls (b.grid.fit.positive.le)
  have hr : p.Transport h (a.response ((level) i)) :=
    ((e.earlier he).transports p hb).1
  obtain ⟨bb,hk,_⟩ := hr.thermal hT (b.spin_floor hn i)
  have h₁ := (hk 0 (Or.inl rfl)).cancel

  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hU (z : ℕ → Ω) :
      b.spinU i X z = c • a.response ((level) i) z := rfl
  let V := fun z => p.modeFunctional h 0 z (a.response ((level) i) z)
  have heq : b.spinCurrent i X = fun z => b.spinForward i X z - c * V z := by
    funext z
    rw [spinCurrent,hU,map_smul,smul_eq_mul]
  let E := h.safe ((level) i)
  let Y := b.spinVelocity i X
  have hm : MeasurableSet E := h.safe_meas p.bound
  have hy : IntegrableOn Y E (ν₀) :=
    (obs 0).integrable_comp (p.finite_forward h b.room (r₀) X)
  have hi := (integrable_indicator_iff hm).mpr hy
  have hx : Integrable (b.spinForward i X) ν₀ := hi.sub (integrable_const _)
  have hz : (∫ z, b.spinForward i X z ∂ν₀) = 0 := by
    change (∫ z, E.indicator Y z - (∫ t in E, Y t ∂ν₀) ∂ν₀) = 0
    rw [integral_sub hi (integrable_const _),integral_indicator hm,integral_const,
      Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self]
  have hv : Integrable V ν₀ ∧ (∫ z, V z ∂ν₀) = 0 := h₁
  rw [heq]
  refine ⟨hx.sub (hv.1.const_mul _),?_⟩
  rw [integral_sub hx (hv.1.const_mul c),integral_const_mul,hv.2,hz,mul_zero,sub_zero]

def spinBackground (i : ℕ) (z : ℕ → Ω) : Op := -(b.front i).field z

def spinDirection (i : ℕ) (X : Column) (z : ℕ → Ω) : Op :=
  let p := s.flat_shot b.grid i
  let Z := fun t => p.forwardMap h (r₀) t X
  let E := h.safe ((level) i)
  E.indicator Z z - (∫ t in E, Z t ∂ν₀) +
    turnArm (b.front i) z (b.spinU i X z)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spinBackground_entry (i : ℕ) (z : ℕ → Ω) :
    b.spinPotential i z = View.constantEntry (b.spinBackground i z) := by
  let p := s.flat_shot b.grid i
  change -p.observedMode 0 w z = obs 0 (-(b.front i).field z)
  rw [map_neg,p.mode_eq 0 h]
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turnTest_entry (i : ℕ) (z : ℕ → Ω) (T : D₁) :
    b.spinFunctional i z T = View.constantEntry (b.turnTest i z T) := by
  exact b.spin_negative i z (h.jointRate (π₁) ((level) i) z T)

theorem spinDirection_entry (i : ℕ) (X : Column) (z : ℕ → Ω) :
    b.spinCurrent i X z = View.constantEntry (b.spinDirection i X z) := by
  let p := s.flat_shot b.grid i
  let Z := fun t => p.forwardMap h (r₀) t X
  let E := h.safe ((level) i)
  let Y := b.spinU i X z
  have hi : IntegrableOn Z E (ν₀) := p.finite_forward h b.room (r₀) X
  have he : obs 0 (E.indicator Z z) = E.indicator (b.spinVelocity i X) z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,indicator_of_mem hz]; rfl
    · rw [indicator_of_not_mem hz,indicator_of_not_mem hz,map_zero]
  change b.spinForward i X z - p.modeFunctional h 0 z Y =
    obs 0 (E.indicator Z z - (∫ t in E, Z t ∂ν₀) + turnArm (b.front i) z Y)
  rw [sub_eq_add_neg, b.spin_negative i z Y, map_add,map_sub,he,
    ← (obs 0).integral_comp_comm hi]
  rfl

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
