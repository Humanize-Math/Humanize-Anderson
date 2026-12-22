import PaperAlignment.FixedInput
import PaperAlignment.FixedGap

/-! The unheated input for the same reference on every tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}


open Lens Lens.Annular

def refInput (hx₀ : Allows β w x₀) (z : ℕ → Ω) (k : Grid 4) :=
  fixedInput (c₀) (G x₀) (cube x₀ hx₀.1) (reaction (c₀).b t₀ (kinetic x₀) z) k

theorem refInput_heat (z : ℕ → Ω) (k : Grid 4) :
    Pin.heat (c₀) (p.refInput h hx₀ z k) =
    (1-(screen t₀ (kinetic x₀)-screen t₀ (kinetic w.2.1))*
      (reaction (c₀).b t₀ (kinetic x₀) z)) (torusOperatorMode 1 k) := by
  have he : screen t₀ (kinetic x₀) = (matrixHeat (G x₀) (cube x₀ hx₀.1)).L (c₀).s := by
    rw [screen_as_corr hx₀.1,← (c₀).corr_eq,p.scan_time h]
  rw [refInput,fixed_input_heat,p.mode_screen h,he]

local notation "ν" => (volume : Measure UnitTorus)

theorem ref_input_uniform (Ω : Type) [MeasurableSpace Ω] (β : ℝ) (hb : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
      {B A : ℝ} {w : Input} {s : Gauge W φ m B A} {y : ℝ} (p : s.Shot y) (h : s.Room w),
      y ≤ -3 → ∀ {x₀ : State} (hx₀ : Allows β w x₀) z, ∀ k : Grid 4, lowProbe k → ∀ᵐ u ∂ν, ‖p.refInput h hx₀ z k u‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := fixed_input_estimate (ℕ → Ω) hb
    (by unfold Method.heatCost; positivity : 0 ≤ Method.heatCost)
  refine ⟨C,hC,?_⟩
  intro P W φ q m B A w s y p h hy x₀ hx₀ z
  let t := Real.exp y
  have ht := Real.exp_pos y
  have ht₁ := Real.exp_le_one_iff.mpr (hy.trans (by norm_num))
  have hp : 2*Real.pi*t ≤ 1 := by
    suffices h : 2*Real.pi ≤ Real.exp (-y) by
      rwa [Real.exp_neg,← one_div,le_div_iff₀ ht] at h
    have h₁ : 2 ≤ Real.exp (-y/3) := by linarith only [hy,Real.add_one_le_exp (-y/3)]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₁ 3
    rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(-y/3) = -y by norm_num;ring] at h₂
    linarith only [Real.pi_le_four,h₂]
  have hs : (h.contact p.bound p.arc).S = t^2 := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
  exact hc ht ht₁ hp h.cube _ z rfl hs (cube x₀ hx₀.1)
    (reaction (h.contact p.bound p.arc).b (radiusTime y) (kinetic x₀) z)
    (p.matrix_inverse h hx₀ z) (p.screen_gap h hx₀ z)
    (h.prior_prepared p.bound p.arc ht hs z)


end Shot
end Gauge
end Critical.Shield.Method.Vary
