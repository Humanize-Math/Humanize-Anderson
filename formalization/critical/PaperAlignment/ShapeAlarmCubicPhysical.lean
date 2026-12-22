import PaperAlignment.ShapeAlarmCubicBasic
import PaperAlignment.ShapeAlarmCubicMeasures
import PaperAlignment.ShapeAlarmCubicGuard
import PaperAlignment.ShapeAlarmCubicDebit
import Critical.TangentThirdFour

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicPhysical : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

open Cubic (System)
open scoped ComplexConjugate
open Outer Outer.Start Outer.Modulation Outer.Residual Outer.Residual.ThirdLocal
open Tangent.Cubic (triple_swap triple_tail FiniteSlot Price)
open TwoLoop.Physical
open Gauge.Shot (adjust shortAt sandwich remove_green channel_apply)
local notation "ν₁" => Seed.product P
variable {σ t C : ℝ}


open Shield.RollingNoise.Six Outer.Residual.Touch
open Tangent.Origin Tangent.Radii Gauge.Room Gauge.Shot

def angularCost (φ ψ : UnitTorusMollifier) (t A g : ℝ) :=
  t^(-204:ℤ)+t^(-204:ℤ)+96*shapeCost φ ψ*(g^4/t^2)+t^(-240:ℤ)+Real.exp (-A)

structure ShapeTerms (p : (F.pinned r₀).Shot y) (h : (F.pinned r₀).Room w) (σ t : ℝ) : Prop where
  angle : Price (h.contact p.bound p.arc).S (angularCost φ ψ t A w.2.1.2.1)
    ((ShapeGauges.channels p h σ).readings (ν₀) (1,0,0,0))
  mass : Price (h.contact p.bound p.arc).S (thirdMassCost t A)
    ((ShapeGauges.channels p h σ).readings (ν₀) (0,1,0,0))
  noise : Price (h.contact p.bound p.arc).S (thirdNoiseCost t A w.2.1.2.1)
    ((ShapeGauges.channels p h σ).readings (ν₀) (0,0,2*w.2.1.2.1^2,0))
  kinetic : ∀ u : MatrixData, ‖u‖ ≤ 1 → Price (h.contact p.bound p.arc).S (thirdMassCost t A)
    ((ShapeGauges.channels p h σ).readings (ν₀) (0,0,0,u))

theorem shape_third_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let s := F.pinned r₀
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ShapeTerms r h σ (root N) := by
  filter_upwards [common_guard_ready W m B J hu,
    segment_rough W φ ψ m B J, angular_column W φ ψ m hprof B J hu,
    segment_body_columns W φ ψ m hprof B J hu,
    segment_third_forms W φ ψ m hprof B J zero_le_one hu,
    segment_third_forms W φ ψ m hprof B J (by norm_num : (0:ℝ) ≤ 256) hu,
    segment_third_initial W φ ψ m hprof B J hu,
    segment_third_uniform W φ ψ m hprof B J hu] with N hG hY hZ hE hS hM hP hF
  intro A θ F r₀ w hw p hp s h r σ j ha hs
  let a := h.contact r.bound r.arc
  have hσ : 0 < σ := p.pos (Nat.zero_le _)
  have he : a.S=σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hσ]
  have hg := hG h hp p
  have hv : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  obtain ⟨hn,hl⟩ := hY r₀.property h hp p
  obtain ⟨e₂,e₃,e₄⟩ := hE r₀.property hw p hp ha hs
  have e₁ := hZ hw p hp ha hs
  obtain ⟨pn,pl⟩ := hP r₀.property h hp p ha hs
  have hx : ∀ i j, InFourth (ν₁) (angularBare r h i j) := by
    intro i j
    have hu := (hF r₀.property (.inr (.inl rfl)) h hp p ha hs).linear i j
    have hd := (hF r₀.property (.inl rfl) h hp p ha hs).linear i j
    have eq : angularBare r h i j =
        note (switched a ψ (Seed.copy W 0) h.data.i h.data.g) i j -
        note (switched a φ (Seed.copy W 0) h.data.i h.data.g) i j := by
      funext z
      simp only [angularBare,angularSwitch,note,Pi.sub_apply,ContinuousLinearMap.sub_apply,
        inner_sub_right,a]
    rw [eq]
    exact hu.sub hd
  have h₁ := angular_debit r h hw σ hg e₁ hx (angular_clip r h hg hs hl) pl
  have h₃ := Direct.rough (p:=r) hg hs hn rfl rfl
    (fun i j => Filter.EventuallyEq.of_eq (by rw [r.direct_noise]))
    (hF r₀.property (.inr (.inr rfl)) h hp p ha hs).linear pn
  have hscalar := scalar_form (a:=a) h.cube rfl hσ
  have h₂ := Direct.form (p:=r) hg hs (by norm_num : (1:ℝ) ≤ 256) hscalar
    (r.direct_mass h he) (hS r₀.property h hp p ha hs _ hscalar)
  constructor
  · rw [show angularCost φ ψ (root N) A w.2.1.2.1 = angularCost φ ψ (root N) A h.data.g by rw [hv]]
    exact h₁
  · rw [flat_readings r h hw σ _ rfl]
    exact h₂.price hw hg e₂ (scalar_forward _ _)
  · rw [flat_readings r h hw σ _ rfl,
      show thirdNoiseCost (root N) A w.2.1.2.1 = thirdNoiseCost (root N) A h.data.g by rw [hv]]
    exact h₃.price hw hg e₃ (noise_forward _ (hv ▸ h.data.g_positive))
  intro u hu
  rw [flat_readings r h hw σ _ rfl]
  have hf := Shot.kinetic_form (a:=a) h.cube rfl hσ he (0,0,u) hu
  have h₄ := Direct.form (p:=r) hg hs le_rfl hf (r.direct_matrix h u)
    (hM r₀.property h hp p ha hs _ hf)
  exact h₄.price hw hg (e₄ u hu) (matrix_forward _ _ u)

end ShapeGauges
end Critical.Shield.Method.Vary
end
