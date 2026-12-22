import PaperAlignment.InitialWind

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iniDecayPInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance iniDecayPTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem Flight.three_decay (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t) (hr : p.liftRows h σ t)
    (hu : p.Signal h σ t d₀.up) (hd : p.Signal h σ t d₀.down)
    (hf : p.Signal h σ t φ) (hm : ModesAt φ h.data.i.ε (c₀).S h.data.G 1 0)
    (hs : Estimate (shifted φ h.data.i.ε (c₀).S h.data.G) (b*σ^2))
    (hl : Estimate (mode φ h.data.i.ε (c₀).S h.data.G (w.2.1.2.1) 0) (σ^2*a))
    (ht : 40960 ≤ t) (hj : 20480*(|d₀.a|+|d₀.b|+1) ≤ t) (hb : 0 ≤ b) (hb' : b ≤ t)
    (hg : 0 < w.2.1.2.1) (ho : Scale t (-49) (w.2.1.2.1)) (hi : 1 ≤ 2*(w.2.1.2.1)*t^50) :
    FirstThree (p.pairedSymbol h hw σ) σ (w.2.1.2.1) a t ∧
      Estimate (p.pairedSymbol h hw σ (0,0,w.2.1.2.1,0)) (σ^2*t^(-20:ℤ)) := by
  refine ⟨r.three hw f hr hu hd hf hm hs hl ht hj hb hb' hg ho hi,?_⟩
  exact (r.noise_symbol hw f hf hm hg hs).weaken
      (mul_le_mul_of_nonneg_left (noise_decay ht hg ho hi hb hb') (sq_nonneg _))


set_option maxHeartbeats 920000 in
theorem three_with_decay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let g := w.2.1.2.1
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    FirstThree (r.pairedSymbol h hw σ) σ g (K*g^2*N^(-1/50:ℝ)) (root N) ∧
      Estimate (r.pairedSymbol h hw σ (0,0,g,0)) (σ^2*(root N)^(-20:ℤ)) := by
  obtain ⟨K,hK,hl⟩ := Fourth.leading φ (le_refl (0:ℝ))
  obtain ⟨b,hb,hs⟩ := Fourth.leading_noise φ
  obtain ⟨d⟩ := jet_split φ
  obtain ⟨C,R,-,-,hr⟩ := flight_ready W φ m B J hu d
  refine ⟨K,hK,?_⟩
  filter_upwards [Room.fourth_ready W φ m B J q.beta,Room.fourth_signal W φ d.up m B J q.beta,
    Room.fourth_signal W φ d.down m B J q.beta,Room.fourth_signal W φ φ m B J q.beta,
    hr,flat_all W φ m B J hu,hl,eventual_modes φ,
    grows.eventually (eventually_ge_atTop (40960:ℝ)),grows.eventually (eventually_ge_atTop b),
    grows.eventually (eventually_ge_atTop (20480*(|d.a|+|d.b|+1))),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B))] with
    N h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ ht hb' hd he hJ hμ
  intro A θ s w hw p hp h r σ j g ha hE
  let a := h.contact r.bound r.arc
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have hj : j < s.grid.k := initial_index p hu s
  obtain ⟨hh,-⟩ := h₄ h p hp ha
  have hv : a.S = σ^2 := hh.time
  have hy : Real.sqrt a.S = σ := by rw [hv,Real.sqrt_sq hσ.le]
  have hr' : r.liftRows h σ (root N) := by
    obtain ⟨v⟩ := h₀ h hp p hj r.arc ha hv Set.univ
    have h' := v.lift
    rw [hy] at h'
    exact h'
  have hu' : r.Signal h σ (root N) d.up := by
    have h' := h₁ h hp p hj r.arc ha hE hv
    rw [hy,hv] at h'
    exact h'
  have hd' : r.Signal h σ (root N) d.down := by
    have h' := h₂ h hp p hj r.arc ha hE hv
    rw [hy,hv] at h'
    exact h'
  have hf' : r.Signal h σ (root N) φ := by
    have h' := h₃ h hp p hj r.arc ha hE hv
    rw [hy,hv] at h'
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
    exact h₇ (p.low.trans hl) a.positive hQ
  have hG : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hg : 0 < g := hG ▸ h.data.g_positive
  have hq : g^2*N ≤ 64 := by
    rw [← hG]
    exact (mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans
      ((le_div_iff₀ s.pos).mp (h.plate_strength hp p).2.1)
  obtain ⟨hε,-,-,-,hog,-⟩ := h.plate_physical hp p (by linarith only [ht]) he hJ hμ hv
  rw [hG] at hog
  refine hh.three_decay hw (h₅ h p hp) hr' hu' hd' hf' (hM 1 0) ?_ ?_ ht hd hb hb'
    hg hog (inverse_strength hp p hg)
  · have hi : h.data.i.ε ≤ 1 := by
      rw [Room.data,record_scale,Real.exp_le_one_iff]
      linarith only [hl,p.low,hn]
    have h' := hs h.data.i.positive hi a.positive hε h.cube (hM 0 1)
    rw [hv] at h'
    rw [show (h.contact r.bound r.arc).S = σ^2 from hv]
    exact h'
  · have h' := h₆ p hl hu'₀ hg hq hQ (w:=0) (by rw [abs_zero]; positivity)
    have hz : Real.exp (-(-w.1))*stretch N A θ (-w.1) = σ := by
      rw [stretch,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    dsimp only at h'
    rw [hz] at h'
    rw [show (h.contact r.bound r.arc).S = σ^2 from hv,Room.data,record_scale]
    exact h'
end Shot
end Gauge
end Critical.Shield.Method.Vary
