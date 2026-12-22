import Critical.TangentDuoResponse
import Critical.TangentDuoJet
import Critical.TangentDuoPrices
import Critical.TangentDuoField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalCloseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
variable {X : Column} {v : Input} {σ H : ℝ} {x : State}
local notation "η₁" => (1/100000000 : ℝ)
local notation "exponent" => (2*historyExponent m+60)

def TerminalRead (h : s.Room w) (hl : l ≤ s.grid.k) (ht : y ∈ s.grid.arc l)
    (v : Input) (U : (ℕ → Ω) → UnitTorusOperator) (a N c F H : ℝ) : Prop :=
  ∀ p : Ends, TerminalPrices W (h.safe l) (h.terminalLive hl ht v U a p)
    p N (η₁) c F (radiusTime y) H

/-- After taking the unweighted budget, the only estimates needed from an
individual macro cell are on the two safe copies of its reading. -/
def TerminalCheck (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} {θ D₀ : ℝ}
    (b : FlatBoard h θ D₀) {N c F H : ℝ}, 1 ≤ N → N ≤ A → 0 ≤ H → ‖x.2.1‖ ≤ 1 →
    ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
    let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
    |a| ≤ H → ∀ {k l : ℕ} (hl : l ≤ s.grid.k) {y : ℝ} (ht : y ∈ s.grid.arc l), y ≤ -β*A →
    (ν₀).real (h.safe l)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A) →
    let U := (b.terminalMotion k X).response l
    TerminalRead h hl ht v U a N c F H →
    DirectionWindows W (h.adjustedForm U a hl ht v) N (η₁) c F (radiusTime y) H (Cubic.Warm.reach N)

theorem terminal_checks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H) :
    ∀ᶠ A in atTop, TerminalCheck W φ m B A := by
  obtain ⟨γ,_,hx⟩ := Room.open_port q
  have he := Board.terminal_jet W φ m B hp hh
  filter_upwards [Room.RawMotion.travel_all W φ m B,Room.coord_small (W:=W) (B:=B) φ m,
    Board.switch_ready W φ m B,hx,he,annularGain_large 64,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    (tendsto_id.const_mul_atTop q.beta).eventually (eventually_ge_atTop (2*Real.pi)),
    eventually_ge_atTop (4*φ.radius)] with A ht hc hr hport hjet hg hβ hπ hφ
  intro s x h θ D₀ b N c F H hn hA hH h₁ X v hv a ha k l hl y hy hlate hsafe U hr₀ p
  have hroom := b.room
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hw : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (hlate.trans (by linarith only [mul_pos q.beta s.pos])),?_⟩
    rw [← le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    change 2*Real.pi ≤ β*A at hπ
    linarith only [Real.add_one_le_exp (-y),hlate,hπ]
  obtain ⟨t,hu,_⟩ := ht h heps (b.terminalMotion k X) hl hy
  have hm := h.form_calibrated U a hroom hl hy v (Cubic.Warm.sample p)
  have hy₀ := (hm.correct hu).1.finite.aestronglyMeasurable
  let L := Real.exp ((2*historyExponent m+60)*A)*H
  have hb : ‖v‖ ≤ L :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m]) s.pos.le)) hH)
  have hM := hjet h hroom (by change A/2 ≤ -(-A);linarith only [s.pos]) h₁ v hv l hl
  have hU : Capped (ν₀) 128 (fun z => a • U z) L :=
    b.terminal_scaled k X hl (hc h heps _ _ hl) hg ha
  have hX := h.terminal_field hl hy (hr s) hβ (hport h hl hy (hr s) hw) p hb hM hU
  have hcost : 32*(historyExponent m+512) ≤ crudePrice m + 2 :=
    (crudePrice_history m).trans (le_add_of_nonneg_right (by norm_num))
  have hs := hsafe.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hcost) s.pos.le))
  exact (hr₀ p).window (h.safe_meas hl) hs
    (h.terminal_live_eq hl hy v U a p) (by simpa only [L, mul_assoc (3:ℝ)] using hX.bound hy₀) hn hA (Alarm.Mass.pos _)
      (pow_le_one₀ (Real.exp_pos y).le hw.1) (historyExponent_nonneg m) hH

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
