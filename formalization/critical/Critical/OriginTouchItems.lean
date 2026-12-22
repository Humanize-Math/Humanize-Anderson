import Critical.OriginTouchBilling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchItemsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchItemsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem price_book (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) (d : JetSplit φ) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ), w ∈ Plate β J A →
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let v := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) → v.S = σ^2 →
    let α := h.data.g*(stretch N A θ (-w.1))^2
    Items φ (Seed.copy W 0) h.data.i v d h.data.g h.data.c C (root N) α := by
  have hh (ψ) := Room.touch_costs W φ ψ m hprof B (2*|J|) q.beta
    (by positivity) (bill_pos φ d hc)
  have he := (hh φ).and ((hh d.up).and (hh d.down))
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop A₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B))] with N hn hx hx' hj hf
  intro A θ s w h p hp r σ j v ha ht α
  have hL : -w.1 ≤ 2*A := by linarith only [(Plate.limits hp s.pos.le).2,p.positive,p.low]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hg,hg',-⟩ := h.plate_strength hp p
  obtain ⟨hl,hh',-⟩ := h.plate_physical hp p hx hx' hj hf ht
  have hm : |h.data.c-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have hα : amplitudeSq h.data.i (h.contact hi.le r.arc).S h.data.g = α^2 := by
    change amplitudeSq h.data.i v.S h.data.g = _
    rw [amplitudeSq,ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold α stretch σ
    field_simp
    ring
  have hα' : 0 ≤ α := mul_nonneg h.data.g_positive.le (sq_nonneg _)
  obtain ⟨h₁,h₂,h₃⟩ := h₀ A (hn.trans p.low)
  intro ψ hψ
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hψ
  rcases hψ with rfl | rfl | rfl
  · simpa only [hα,Real.sqrt_sq hα'] using
      h₁ h hp.1 hL hg hg' hi r.arc ha hm hl hh' p.positive.le p.high
  · simpa only [hα,Real.sqrt_sq hα'] using
      h₂ h hp.1 hL hg hg' hi r.arc ha hm hl hh' p.positive.le p.high
  · simpa only [hα,Real.sqrt_sq hα'] using
      h₃ h hp.1 hL hg hg' hi r.arc ha hm hl hh' p.positive.le p.high
end Gauge
end Critical.Shield.Method.Vary
