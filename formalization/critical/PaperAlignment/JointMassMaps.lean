import PaperAlignment.MassMaps
import PaperAlignment.TargetSensitivity



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massLipschitzFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def JointMassMap (v : Gauge W φ m B L) (J R E : ℝ) (f : ℝ → State → ℝ) : Prop :=
  (∀ u : ℝ, |u| < R → ∀ x, CouplingMatrix β L x → v.PrescribedPoint J R u x (f u x)) ∧
  ∀ p z : State, CouplingMatrix β L p → CouplingMatrix β L z →
    ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
    ∀ u y : ℝ, |u| < R → |y| < R →
    |f y z - f u p| ≤ (E/massWeight L)*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ)) +
                      |y-u|/(Gauge.massRate β L)

def JointMassMaps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ E > (0:ℝ),
    ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, ∃ f : ℝ → State → ℝ, v.JointMassMap J R E f

theorem MassMaps.joint (h : MassMaps W φ m B) (hr : ScaledMassResponse W φ m B) :
    JointMassMaps W φ m B := by
  filter_upwards [h,hr] with R hR hr
  filter_upwards [hR,hr] with J ⟨E,hE,h₀⟩ hr
  refine ⟨E,hE,?_⟩
  filter_upwards [h₀,hr] with L hL hr v
  choose! f hf using hL v
  refine ⟨f,fun u hu => (hf u hu).1,?_⟩
  intro p z hp hz n hn u y hu hy
  have hh := (hf y hy).2 p z hp hz n hn
  have h₁ := (hf y hy).1 p hp
  have h₂ := (hf u hu).1 p hp
  have hs := hr v p _ _ _ _ hy hu h₁.1 h₁.2.1 h₂.1.toInside h₂.2.1
  refine (abs_sub_le (f y z) (f y p) (f u p)).trans (add_le_add ?_ ?_)
  · rw [div_mul_eq_mul_div,le_div_iff₀' (massWeight_pos v.pos)]
    exact hh
  · exact (le_div_iff₀' (massRate_pos v.pos)).mpr hs

#print axioms MassMaps.joint
end Gauge
end Critical.Shield.Method.Vary
