import PaperAlignment.ShapeAlarmFourthRaw
import PaperAlignment.ShapeAlarmFourthNoise
import PaperAlignment.ShapeFourthReady
import Critical.TangentFourthPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmFourthRows : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance instShapeAlarmFourthRowsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ η ξ : UnitTorusMollifier}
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

open TwoLoop.Return.FinitePart

set_option maxHeartbeats 920000 in
theorem shape_fourth_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η ξ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
    let φ := segment η ξ t₀ ht₀
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let g := w.2.1.2.1
    let X := r.pairedSymbol h hw σ
    h.Activation j (Real.exp (-β*A)) → r.Signal h σ (root N) φ →
    Estimate (X (0,1,0,0)) (σ^2 * root N^(-30:ℤ)) ∧
    Estimate (X (0,0,g,0)) (σ^2 * (1/50)) ∧
      ∀ u, Estimate (X (0,0,0,u)) (σ^2 * (root N^(-20:ℤ)*‖u‖)) := by
  obtain ⟨b,hb,hs⟩ := Fourth.segment_leading_noise η ξ
  obtain ⟨C,R,-,-,hr⟩ := shape_flight_ready W η ξ m B J hu
  filter_upwards [Room.segment_fourth_ready W η ξ m B J q.beta, hr,shape_flat_all W m B J hu,
    segment_modes η ξ,hs,
    grows.eventually (eventually_ge_atTop (131073:ℝ)),grows.eventually (eventually_ge_atTop b),
    grows.eventually (eventually_ge_atTop Fourth.Wind.windPrice),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B))] with
    N h₀ h₄ h₅ h₇ h₈ ht hb' hk he hJ hμ
  intro t₀ ht₀ φ A θ s w hw p hp h r σ j g X ha hf'
  let a := h.contact r.bound r.arc
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have hj : j < s.grid.k := initial_index p hu s
  obtain ⟨hh,-⟩ := h₄ ht₀ h p hp ha
  have hv : a.S = σ^2 := hh.time
  have hy : Real.sqrt a.S = σ := by rw [hv,Real.sqrt_sq hσ.le]
  have hr' : r.liftRows h σ (root N) := by
    obtain ⟨v⟩ := h₀ ht₀ h hp p hj r.arc ha hv Set.univ
    have h' := v.lift
    rw [hy] at h'
    exact h'
  obtain ⟨hl,hu'₀⟩ := Plate.limits hp s.pos.le
  have hn := zero_lt_one.trans p.positive
  have hQ : matrixCube h.data.G (2/Real.sqrt N) := by
    rw [show h.data.G = G w.2.1 from (values h.pos w.2.1 h.inside).2.2]
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt (p.low.trans hl))).trans
      (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have hM (u v : ℝ) : ModesAt φ h.data.i.ε a.S h.data.G u v := by
    rw [Room.data,record_scale]
    exact h₇ ht₀ (p.low.trans hl) a.positive hQ
  have hG : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := hG ▸ h.data.g_positive
  obtain ⟨hε,-,hex,-,hog,-⟩ := h.plate_physical hp p (by linarith only [ht]) he hJ hμ hv
  rw [hG] at hog
  have hn' : 40960 ≤ root N := by linarith only [ht]
  have hσ' : Estimate (shifted φ h.data.i.ε a.S h.data.G) (b*σ^2) := by
    have hh' : h.data.i.ε = Real.exp (-(-w.1)) := by rw [Room.data,record_scale,neg_neg]
    rw [hh'] at hε ⊢
    rw [← hv]
    exact h₈ ht₀ (p.low.trans hl) a.positive hε h.cube hQ
  have hd := h₅ h p hp
  refine ⟨(hh.mass_symbol hw hd hr').weaken (mul_le_mul_of_nonneg_left
    (shape_mass_cheap hn') (sq_nonneg _)),?_,hh.matrix_decay hw hd hr' hj hex ht hk⟩
  exact (hh.noise_symbol hw hd hf' (hM 1 0) hg hσ').weaken
    (mul_le_mul_of_nonneg_left (noise_cheap hn' hg hog (inverse_strength hp p hg) hb hb') (sq_nonneg _))

end Shot
end Gauge
end Critical.Shield.Method.Vary
end
