import Critical.TangentThirdGuarded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicRawFourInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicRawFourTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Outer.Residual.ThirdLocal

def thirdMassCost (t A : ℝ) :=
  t^(-161:ℤ)+t^(-240:ℤ)+Real.exp (-A)

def thirdLogCost (t A g : ℝ) (d : JetSplit φ) :=
  |d.a| * t^(-204:ℤ)+|d.b| * t^(-204:ℤ)+96*logCost d*(g^4/t^2)+t^(-240:ℤ)+Real.exp (-A)

def thirdNoiseCost (t A g : ℝ) :=
  t^(-204:ℤ)+24*g^4+t^(-240:ℤ)+Real.exp (-A)

structure CubicTerms (p : s.Shot y) (h : s.Room w) (σ t : ℝ) (d : JetSplit φ) : Prop where
  length : Price (h.contact p.bound p.arc).S (thirdLogCost t A w.2.1.2.1 d)
    ((p.channels h σ).readings (ν₀) (1,0,0,0))
  mass : Price (h.contact p.bound p.arc).S (thirdMassCost t A)
    ((p.channels h σ).readings (ν₀) (0,1,0,0))
  noise : Price (h.contact p.bound p.arc).S (thirdNoiseCost t A w.2.1.2.1)
    ((p.channels h σ).readings (ν₀) (0,0,2*w.2.1.2.1^2,0))
  kinetic : ∀ u : MatrixData, ‖u‖ ≤ 1 → Price (h.contact p.bound p.arc).S (thirdMassCost t A)
    ((p.channels h σ).readings (ν₀) (0,0,0,u))

theorem third_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hu : β ≤ 1/100000000) (d : JetSplit φ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    r.CubicTerms h σ (root N) d := by
  filter_upwards [guard_ready W φ m B J hu,
    rough_directions W φ m B J,
    fixed_columns W φ m hprof B J hu,
    third_forms W φ m hprof B J (zero_le_one) hu,
    third_forms W φ m hprof B J (by norm_num : (0:ℝ) ≤ 256) hu,
    third_initial W φ m hprof B J hu d,
    third_uniform W φ φ m hprof B J hu,
    third_uniform W φ d.up m hprof B J hu,
    third_uniform W φ d.down m hprof B J hu] with N hG hY hE hS hM hP hF hU hD
  intro A θ s w hw p hp h r σ j ha hs
  let a := h.contact r.bound r.arc
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have he : a.S=σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hσ]
  have hg := hG h hp p
  have hv : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  obtain ⟨hl,hn⟩ := hY h hp p
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hE hw p hp ha hs
  obtain ⟨pn,pl⟩ := hP h hp p ha hs
  have ht : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [show h.data.i.ε = _ from record_scale h.pos w.2.1,Real.exp_lt_exp]
    linarith only [(Plate.limits hp s.pos.le).2]
  have hx : ∀ i j, InFourth (ν₁)
      (note (switchedLength a (Seed.copy W 0) h.data.i d h.data.g) i j) := by
    intro i j
    rw [switchedLength,note_mix]
    exact (((hU h hp p ha hs).linear i j).smul d.a).sub
      (((hD h hp p ha hs).linear i j).smul d.b)
  have h₁ := Direct.rough (p:=r) hg hs hl rfl rfl (r.direct_length h d ht) hx pl
  have h₃ := Direct.rough (p:=r) hg hs hn rfl rfl
    (fun i j => Filter.EventuallyEq.of_eq (by rw [r.direct_noise]))
    (hF h hp p ha hs).linear pn
  have hscalar := scalar_form (a:=a) h.cube rfl hσ
  have h₂ := Direct.form (p:=r) hg hs (by norm_num : (1:ℝ) ≤ 256) hscalar
    (r.direct_mass h he) (hS h hp p ha hs _ hscalar)
  constructor
  · rw [show thirdLogCost (root N) A w.2.1.2.1 d = thirdLogCost (root N) A h.data.g d by rw [hv]]
    exact h₁.price hw hg e₁ (length_forward _ _)
  · exact h₂.price hw hg e₂ (scalar_forward _ _)
  · rw [show thirdNoiseCost (root N) A w.2.1.2.1 = thirdNoiseCost (root N) A h.data.g by rw [hv]]
    exact h₃.price hw hg e₃ (noise_forward _ (hv ▸ h.data.g_positive))
  intro u hu
  have hf := kinetic_form (a:=a) h.cube rfl hσ he (0,0,u) hu
  have h₄ := Direct.form (p:=r) hg hs le_rfl hf (r.direct_matrix h u)
    (hM h hp p ha hs _ hf)
  exact h₄.price hw hg (e₄ u hu) (matrix_forward _ _ u)
end Shot
end Gauge
end Critical.Shield.Method.Vary
