import Critical.TangentFourthPlate
import Critical.TangentWindFinal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthActualInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthActualTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

theorem fourth_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) (hc : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let g := w.2.1.2.1
    let F := firstFourth (r.pairedSymbol h hw σ) σ
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    InitialCost F ∧ ∀ a b : ℝ, |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 →
      |b| ≤ (2+C)*(g^2)^2 →
      F (1,a,b,0) ≤ N^(1/2000:ℝ)*g*(g*N^(-1/50:ℝ))/2 ∧
      F (0,1,0,0) ≤ 3/100 ∧ F (0,0,g,0) ≤ 3/100 ∧
      ∀ u, F (0,0,0,u) ≤ 3/100*‖u‖ := by
  obtain ⟨K,-,hK⟩ := three_uniform W φ m B J hu
  obtain ⟨d⟩ := jet_split φ
  obtain ⟨C₀,R,-,-,hr⟩ := flight_ready W φ m B J hu d
  filter_upwards [Room.fourth_ready W φ m B J q.beta,hr,flat_all W φ m B J hu,hK,
    grows.eventually (eventually_ge_atTop (131073:ℝ)),
    grows.eventually (eventually_ge_atTop (Fourth.Wind.windPrice)),
    grows.eventually (eventually_ge_atTop (2*C+2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)).eventually
      (eventually_ge_atTop (2*(K+6))),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B))] with
    N h₀ h₁ h₂ h₃ ht hk hC hα he hJ hμ
  intro A θ s w hw p hp h r σ j g F ha hE
  let a := h.contact r.bound r.arc
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have hj : j < s.grid.k := initial_index p hu s
  obtain ⟨hh,hg⟩ := h₁ h p hp ha
  have hv : a.S = σ^2 := hh.time
  have hr' : r.liftRows h σ (root N) := by
    obtain ⟨v⟩ := h₀ h hp p hj r.arc ha hv Set.univ
    have h' := v.lift
    rw [show Real.sqrt a.S = σ by rw [hv,Real.sqrt_sq hσ.le]] at h'
    exact h'
  have hex := (h.plate_physical hp p (by linarith only [ht]) he hJ hμ hv).2.2.1
  have hm := hh.matrix_final hw (h₂ h p hp) hr' hj hex ht hk
  have hy := h₃ hw p hp ha hE
  have hG : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  rw [hG] at hg
  refine ⟨hy.cost (fun u => ⟨_,hm u⟩),?_⟩
  intro u v ha' hb'
  refine ⟨(firstFourth_le hσ (hy.matching u v)).trans ?_,
    (firstFourth_le hσ hy.mass).trans ?_,
    (firstFourth_le hσ hy.noise).trans (by norm_num),fun l => firstFourth_le hσ (hm l)⟩
  · rw [← Tangent.Origin.square (zero_lt_one.trans p.positive)]
    exact absorb_jet_error hc hC hα hg (inverse_strength hp p hg.positive) ha' hb'
  · exact (power_le_twentieth (by linarith only [ht])).trans (by norm_num)
end Shot
end Gauge
end Critical.Shield.Method.Vary
