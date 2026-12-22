import Critical.OriginTouchMixture

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchMaskCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchMaskCostTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem mask_budget (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) (d : JetSplit φ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ {a b : ℝ}, |a| ≤ 1 → |b/(2*h.data.g^2)| ≤ 1 →
    Receipt (ν₁) (σ^2) (9*root N^(-200:ℤ)) (fun z => -(r.mixture h σ a b z:ℂ)) := by
  filter_upwards [jetBill_tight W φ d.up m B J q.beta,jetBill_tight W φ d.down m B J q.beta,
    bill_exp W φ m B q.beta,velocity_columns W φ m hprof B J hu,
    grows.eventually (eventually_ge_atTop B),
    grows.eventually (eventually_ge_atTop d.a),grows.eventually (eventually_ge_atTop d.b),
    grows.eventually (eventually_ge_atTop (2:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    short_more (half_pos q.beta),small_radii φ] with
    N h₁ h₂ h₃ h₄ hB hd hd' hx he hm hh
  intro A θ s w hw p hp h r σ j ha hE a b ha' hb'
  have hj : j < s.grid.k := Shot.initial_index p hu s
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : (h.contact r.bound r.arc).S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have ht' : s.grid.t j ≤ σ^2 := (s.grid.onArc hj.le r.arc).before.trans_eq ht
  obtain ⟨hl,hm',-⟩ := hh p
  obtain ⟨-,hL⟩ := Plate.limits hp s.pos.le
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [Room.data,record_scale,Real.exp_lt_exp]
    linarith only [hL]
  obtain ⟨u,v,z⟩ := r.velocity_trio h d hw hj hi hs hl hm' ht
    (h₁ h hp p _ hj ht' hl ha) (h₂ h hp p _ hj ht' hl ha) (h₃ h p _ hj ht' ha)
  obtain ⟨h₅,h₆,h₇,-⟩ := h₄ hw p hp ha hE
  have he' : Scale (root N) 3 (σ^2/h.data.i.ε^2) := by
    refine ⟨hx,by positivity,?_⟩
    refine (h.shot_ratio hp p).trans ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_)
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by rfl,zpow_natCast]
    ring
  have ht₀ := zero_lt_one.trans_le (show 1 ≤ root N by linarith only [hx])
  have hw' : Scale (root N) (-300) (root N^(-300:ℤ)) := ⟨hx,by positivity,le_rfl⟩
  have hD := ((hw'.times _ d.positive.le hd).add (hw'.times _ d.positive'.le hd')
    (l:=-250) (by decide) (by decide)).add (hm p.low) (l:=-240) (by decide) (by decide)
  have hT := (he'.times B (s.start 0).hb.le hB).mul (hm p.low)
  exact r.mixture_price h ha' hb' (by positivity)
    ((hD.add hT (l:=-200) (by decide) (by decide)).le.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) h₅ h₆ h₇ u v z
end Gauge
end Critical.Shield.Method.Vary
