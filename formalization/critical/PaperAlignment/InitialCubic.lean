import Critical.TangentThirdUniform

/-! No positive power of N is needed to absorb the fixed logarithmic
cost of the jet split in the cubic initial data. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iniThirdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance iniThirdTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

theorem third_constant (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hu : β ≤ 1/100000000) (hc : 0 ≤ C) :
    ∀ᶠ Λ : ℝ in atTop, ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let g := w.2.1.2.1
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ a b : ℝ, |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 →
      |b| ≤ (2+C)*(g^2)^2 →
    (r.channels h σ).Initial (ν₀) (σ^2) a b g
      (Λ*g^3*(g*N^(-1/50:ℝ))) (Λ*g^3) := by
  obtain ⟨d⟩ := jet_split φ
  filter_upwards [eventually_ge_atTop (21+96*logCost d),eventually_ge_atTop (20:ℝ)]
    with Λ hα hα'
  filter_upwards [third_physical W φ m hprof B J hu d,
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2*C+2)),
    grows.eventually (eventually_ge_atTop (|d.a|+|d.b|+2)),
    short_exp (by norm_num : (0:ℝ) < 1/2)] with N h₀ hx hx' hC hd he
  intro A θ s w hw p hp h r σ j g ha hE a b h₁ h₂
  have hG : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := hG ▸ h.data.g_positive
  have hq : g^2*N ≤ 64 := by
    rw [← hG]
    exact (mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans
      ((le_div_iff₀ s.pos).mp (h.plate_strength hp p).2.1)
  have he' := ((he p.low).sq.widen (by decide : (-200:ℤ)+ -200 ≤ -240)).le
  rw [sq,← Real.exp_add,show -(1/2:ℝ)*A + -(1/2)*A = -A by ring] at he'
  have hs := Tangent.Origin.small p (Plate.limits hp s.pos.le).1
    (Plate.limits hp s.pos.le).2 (by linarith only [hx]) hx' hg hq
  have hr := (h₀ hw p hp ha hE).initial hw (by linarith only [hx]) he' hd hs
    (inverse_strength hp p hg) hc hC h₁ h₂ hα hα'
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have hy : (h.contact r.bound r.arc).S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hσ]
  rw [← Tangent.Origin.square (zero_lt_one.trans p.positive),← hy]
  exact hr
end Shot
end Gauge
end Critical.Shield.Method.Vary
