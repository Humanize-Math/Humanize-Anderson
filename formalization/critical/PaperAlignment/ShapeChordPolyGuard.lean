import PaperAlignment.ShapeChordPolyOutside

import Critical.OriginTouchMaskCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance chordPolyGuardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance chordPolyGuardTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
open Shot Outer RollingNoise.Six Outer.Residual.Touch
local notation "ν₁" => Seed.product P

theorem shape_guard (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {ρ : UnitTorusMollifier} {s : Gauge W ρ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let v := h.contact r.bound r.arc
    (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) → v.S = σ^2 →
    1 ≤ h.data.i.length ∧ 16416 ≤ Real.exp h.data.i.length ∧
    h.data.i.ε * (2*(φ.radius+3)) < 1 ∧
    ∀ {a : ℝ}, |a| ≤ 1 →
      let X := shapeFull φ ψ (Seed.copy W 0) h.data.i v h.data.g a
      Measurable X → RMS (ν₁) ((h.safe j)ᶜ.indicator X) (Real.exp (-A)) := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (Touch.envelope φ (Seed.copy W 0) ψ)
  filter_upwards [eventually_ge_atTop A₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B)),
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*(ψ.radius+3)),
    eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (fixedPrice q B)] with N hn hx hx' hj hf hφ hψ hN hB
  intro A θ ρ s w h p hp r σ j v hE ht
  obtain ⟨-, -,hg⟩ := h.plate_strength hp p
  obtain ⟨hl, -, -,hh, -⟩ := h.plate_physical hp p hx hx' hj hf ht
  have hL : h.data.i.length = -w.1 := h.data.size.length
  have h₁ : 1 ≤ h.data.i.length := ((p.positive.le.trans p.low).trans hp.1).trans_eq hL.symm
  have h₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [hN.trans p.low,hp.1,hL,Real.add_one_le_exp h.data.i.length]
  have h₃ := Charge.point_clear φ ((hφ.trans p.low).trans hp.1) h.data
  have h₄ := Charge.point_clear ψ ((hψ.trans p.low).trans hp.1) h.data
  refine ⟨h₁,h₂,h₃,?_⟩
  intro a ha X hm
  have he : v.S/h.data.i.ε^2 ≤ A := by
    refine hh.le.trans ?_
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
    exact (pow_le_pow_right₀ hh.unit (by decide : 3 ≤ 100)).trans
      ((hundred (zero_lt_one.trans p.positive)).le.trans p.low)
  have hg' := hg.trans (by norm_num : (8:ℝ) ≤ 16)
  have hU := h₀ A (hn.trans p.low) (i:=h.data.i)
  obtain ⟨Λ,hb₁,hY,hZ⟩ := hU h₁ h₂ h₃ h₄ v.positive h.data.g_positive hg' he
  obtain ⟨-,hL'⟩ := Plate.limits hp s.pos.le
  have hε : Real.exp (-(2*A)) ≤ h.data.i.ε := by
    rw [Room.data,record_scale]
    exact Real.exp_le_exp.mpr (by linarith only [hL',p.positive,p.low])
  have hS : Real.exp (-(4*A)) ≤ v.S := by
    refine le_trans ?_ ((pow_le_pow_left₀ (Real.exp_pos _).le hε 2).trans hl)
    rw [sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine Touch.shape_outside φ (Seed.copy W 0) h.data.i v ψ hb₁ hb₁ hY hZ hS
    (fun z => ?_) ha hm (h.safe_meas r.bound).compl (by simpa only [neg_mul] using hE)
  exact (h.unit_state p r.bound r.arc ht z).trans
    ((mul_le_mul_of_nonneg_right (hB.trans p.low) s.pos.le).trans_eq (sq A).symm)
end Gauge
end Critical.Shield.Method.Vary
