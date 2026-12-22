import Critical.TangentStartMatterRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchMatterReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchMatterReadyTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem flight_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000)
    (d₀ : JetSplit φ) :
    ∃ C R : ℝ, 1 ≤ C ∧ C ≤ R ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → r.Flight h d₀ C R σ (root N) ∧
      Small (root N) h.data.g (stretch N A θ (-w.1)) := by
  obtain ⟨C,hC,hc⟩ := zone_uniform W φ m B hu
  obtain ⟨R,hR,hr⟩ := source_limit (Seed.copy W 0) d₀ C
  obtain ⟨U,hU⟩ := eventually_atTop.mp (allowance_poly q.beta R 1)
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [hc,eventually_ge_atTop U,eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(φ.radius+3+3)),grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (16:ℝ)),grows.eventually (eventually_ge_atTop
    (Real.exp 1)),small_radii φ] with N h₁ hn hN hφ hJ h₅ h₆ h₇
  intro A θ s w h p hp r σ j ha
  have hz := h₁ h p ha
  obtain ⟨hg,hg',hg''⟩ := h.plate_strength hp p
  have hL : h.data.i.length = -w.1 := h.data.size.length
  have hL₁ : 1 ≤ h.data.i.length := ((p.positive.le.trans p.low).trans hp.1).trans_eq hL.symm
  have hL₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [hN.trans p.low,hp.1,hL,Real.add_one_le_exp h.data.i.length]
  have hL₃ := Charge.point_clear d₀.up (by rw [d₀.radius];exact (hφ.trans p.low).trans hp.1) h.data
  rw [d₀.radius,add_assoc φ.radius 3 3,show (3:ℝ)+3=6 by norm_num] at hL₃
  obtain ⟨hL₀,hL'⟩ := Plate.limits hp s.pos.le
  let v := h.contact r.bound r.arc
  let t := root N
  let ℓ := stretch N A θ (-w.1)
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [Room.data,record_scale,Real.exp_lt_exp]
    linarith only [hL']
  have hσ : (h.data.i.ε*ℓ)^2 = v.S := by
    rw [ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hs₀ : Small t h.data.g ℓ :=
    Tangent.Origin.small p hL₀ hL' h₅ h₆ h.data.g_positive
      ((mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans ((le_div_iff₀ s.pos).mp hg'))
  refine ⟨?_,hs₀⟩
  have he : v.S ≤ 1 := ht.le.trans (pow_le_one₀ hs.le (h₇ p).1)
  obtain ⟨h₈,h₉⟩ := stretch_ratios h.data.i.positive hs₀ (p.stretch_range hL₀ hL').1 hσ
  obtain ⟨hg₁,hg₂,hg₃⟩ := stretch_rates hs₀ s.pos hg
  obtain ⟨hh,hj⟩ := hr (E := h.safe j) hL₁ hL₂ hL₃ hs₀.positive
    (hg''.trans (by norm_num)) he h₈ hz.regular (zero_lt_one.trans_le hs₀.unit) h₉
  have hf := hC.trans hR
  have h₀ : 1/A ≤ h.data.g := hg₃.trans
    (div_le_self h.data.g_positive.le (one_le_pow₀ hs₀.unit))
  refine ⟨hz,⟨hz.regular.relax hR,he,hs₀.positive,one_le_pow₀ hs₀.unit,hg₁,hh,
    fun x => ((hz.before x).1.less h₀),fun x => ((hz.before x).2.less h₀),
    r.initial_bound h (r.stretch_center h hs₀ hf h₈ hJ hp)⟩,hj,ht,hi,
    stretch_weight p (zero_le_one.trans hf) ?_,hg₂,hs₀.unit,hg₃,p.positive.le.trans p.low⟩
  simpa only [pow_one] using hU A (hn.trans p.low)
end Shot
end Gauge
end Critical.Shield.Method.Vary
