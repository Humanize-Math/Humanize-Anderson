import PaperAlignment.CommonSiteUniform
import PaperAlignment.DampedPoint

/-! The reference is common along a trajectory. Only its kinetic coordinates enter. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance referencePowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal


open TwoLoop.Physical
variable {x₀ : State}


def PowerWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N ε : ℝ) : Prop :=
  ∀ {n : ℕ} {L A : ℝ} (s : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
    ∀ x₀ : State, (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)) →
      ‖kinetic x₀‖ ≤ 1/16 ∧ (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ β/1024) ∧
      matrixCube (s.frozenMatrix N w x₀) (1/64) ∧ 1/(8*N) ≤ s.frozenVar N w x₀

theorem power_window {rates : Contact.Rates} {ε : ℝ}
    (hβ : β ≤ 1/100000000) (he : 0 < ε)
    (hu : ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop,
      ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        ∀ x₀ : State, (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)) →
        1/(8*N) ≤ g.frozenVar N w x₀ ∧ matrixCube (g.frozenMatrix N w x₀) (1/64))
    (hg : ∀ r : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) :
    ∀ᶠ N in atTop, PowerWindow W φ m B J R N ε := by
  obtain ⟨X,hX⟩ := hu
  let r := Gauge.physicalRule W φ m B J R (le_max_left 1280 X) zero_lt_one zero_lt_one
  filter_upwards [hX (r:=r) (le_max_right _ _),hg r,
    Gauge.site_window (show 0 < β/4 from by have := q.beta; positivity) he 1 1,
    eventually_ge_atTop (65536:ℝ)] with N hp hg' hw hn
  intro n L A s w ha hm hl ht hs x₀ hx
  obtain ⟨hv,hG⟩ := hp hg' s ha hm hl ht hs x₀ hx
  have hc : ∀ i j, |G w.2.1 i j - G x₀ i j| ≤ β/1024 :=
    fun i j => (hx i j).trans ((hw ha hm).2.1.trans (by linarith only))
  refine ⟨?_,hc,hG,hv⟩
  obtain ⟨_,_,hh⟩ := hs.gauge
  have hk := Gauge.site_kinetic hn hh.valid hs.bottom
  apply Trajectory.Body.norm_kinetic (by norm_num)
  intro i j
  have h₀ : |G x₀ i j - G w.2.1 i j| ≤ β/1024 := by rw [abs_sub_comm]; exact hc i j
  exact (abs_sub_le _ (G w.2.1 i j) _).trans ((add_le_add h₀ (cube _ hk i j)).trans
    (by linarith only [hβ]))

end Critical.Shield.Method.Vary
