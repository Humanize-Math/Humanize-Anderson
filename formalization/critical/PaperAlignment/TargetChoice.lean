import PaperAlignment.TargetExact



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetChoiceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (secantPath p z c k i) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {K₀ C₀ : ℝ}

variable {ρ₀ : ℝ}


open scoped Interval
variable {n : ℕ} {E : ℝ}


variable {F : ℝ → State → ℝ} {a d : ℝ}

/-- The target a in this statement is the physical mean, without variance normalization.
The cap on the full mesh has the same constant R that occurs in the target range. -/
def PrescribeMass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ θ ∈ Ico (0:ℝ) 1, ∀ᶠ R in atTop, ∃ E > (0:ℝ),
    ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L,
    ∃ f : ℝ → State → ℝ,
      (∀ x, CouplingMatrix β L x → ∀ a, TargetRange R θ x a →
         v.MassChoice R x a (f a x) ∧ ∀ d, v.MassChoice R x a d → d = f a x) ∧
      (∀ p z, CouplingMatrix β L p → CouplingMatrix β L z →
        ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
        ∀ a d, TargetRange R θ p a → TargetRange R θ z d →
        |f d z-f a p| ≤ (E/massWeight L)*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ)) +
           8*(2*Real.pi)^2*(|d-a| + R*|p.2.1^2-z.2.1^2|)*((Real.exp (-(β*L)))^2)⁻¹) ∧
      ∀ x, CouplingMatrix β L x → ∀ d e, v.Capped R (d,x.2) → v.Capped R (e,x.2) →
        |d-e| ≤ 16*(2*Real.pi)^2*R*x.2.1^2*((Real.exp (-(β*L)))^2)⁻¹

theorem JointMassMaps.prescribe (h : JointMassMaps W φ m B)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) : PrescribeMass W φ m B := by
  obtain ⟨S,hS,hbud⟩ := radial_budget W φ m d hh hb hδ hu
  intro θ hθ
  have ht := sub_pos.mpr hθ.2
  filter_upwards [h,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (S/10/(1-θ))] with R hR hr h₀
  obtain ⟨J,⟨E,hE,hf⟩,⟨A,ha,hA⟩,hj⟩ := (hR.and ((hbud R).and
    (eventually_gt_atTop (massPrice φ B R)))).exists
  have hb' : β ≤ 1 := by linarith only [hu]
  refine ⟨E,hE,?_⟩
  filter_upwards [hf,hA,eventually_ge_atTop (65536:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with L hf hA hl he v
  obtain ⟨F,hF⟩ := hf v
  refine ⟨actualMass F,?_,?_,?_⟩
  · intro x hx a ha'
    exact hF.exact_choice hθ.2 hr hx hb' hl he hj ha ((div_lt_iff₀' ht).mp h₀) (hA v) ha'
  · intro p z hp hz n hn a d ha hd
    exact hF.physical hp hz hn (ha.interior hθ.2 hr hp) (hd.interior hθ.2 hr hz)
  intro x hx d e hd he'
  exact hF.cap_displacement hr hx hb' hl he hj ha (hA v) hd he'

#print axioms JointMassMaps.prescribe
end Gauge
end Critical.Shield.Method.Vary
