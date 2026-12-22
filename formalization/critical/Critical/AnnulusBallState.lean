import Critical.AnnulusBallChoices

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallStateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

theorem paused_cost (hk : k ≤ endIndex) (i : ℕ) {p : ℕ} (hn : p ≠ 0)
    (hh : d.Higher X p H c) :
    ∃ Z : (ℕ → Ω) → ℝ, Measurable Z ∧ (∀ z, 0 ≤ Z z) ∧
      Even.Bound ν₀ p Z (((s.grid.k:ℝ)+1)*((E₀)+(E₀))) ∧
      ∀ᵐ z ∂d.pointLaw k, ∀ r ≤ level s N θ k, (σ₀)*‖d.beforeFace hk X i z r‖ ≤ Z z := by
  let t := Finset.range (s.grid.k+1)
  have he : ∀ r ∈ t, ∃ Y : (ℕ → Ω) → ℝ,
      Even.Bound ν₀ p Y ((E₀)+(E₀)) ∧ ∀ᵐ z ∂d.pointLaw k,
      r ≤ level s N θ k → (σ₀)*‖d.beforeFace hk X i z r‖ ≤ Y z := by
    intro r hr
    let hk' := (pause_le s N θ k i).trans hk
    have hr' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    obtain ⟨Y,hY,hy⟩ := (hh.2.1 r hr').sub (hh.2.2 hk' r hr') hn
    refine ⟨Y,hY,?_⟩
    by_cases h : r ≤ level s N θ k
    · have hμ : d.pointLaw k ≤ (ν₀).restrict ((h₀).safe r) :=
        Measure.restrict_mono (Shot.later_safe (h₀) h) le_rfl
      filter_upwards [ae_mono (show d.pointLaw k ≤ ν₀ from Measure.restrict_le_self) hy,
        ae_mono hμ (d.state_scale (X:=X) hk' hr')] with z hz hz'
      exact fun _ => hz'.trans_le hz
    exact .of_forall fun _ h' => (h h').elim
  choose! Y hY hy using he
  let Z (z : ℕ → Ω) := ∑ r ∈ t, ‖Y r z‖
  have hb : Even.Bound ν₀ p Z (((s.grid.k:ℝ)+1)*((E₀)+(E₀))) := by
    have hu := Even.Bound.uniform_sum (T:=fun r z => ‖Y r z‖) hn t
      (fun r hr => (hY r hr).norm)
    simpa only [t,Finset.card_range,Nat.cast_succ] using hu
  let F z := ‖hb.measured.mk Z z‖
  have hm : Measurable F := hb.measured.stronglyMeasurable_mk.measurable.norm
  have ha := hb.measured.ae_eq_mk
  refine ⟨F,hm,fun _ => norm_nonneg _,hb.major hm.aestronglyMeasurable ?_,?_⟩
  · filter_upwards [ha] with z hz
    unfold F
    rw [←hz,Real.norm_of_nonneg (norm_nonneg _)]
  have he' : ∀ᵐ z ∂d.pointLaw k, ∀ r ∈ t, r ≤ level s N θ k →
      (σ₀)*‖d.beforeFace hk X i z r‖ ≤ Y r z :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun hr => hy r hr
  filter_upwards [he',ae_mono (show d.pointLaw k ≤ ν₀ from Measure.restrict_le_self) ha]
    with z hz hz'
  intro r hr
  have hr' : r ∈ t := Finset.mem_range.mpr
    (Nat.lt_succ.mpr (hr.trans (s.scheduled d.fit d.small hk).bound))
  unfold F
  rw [←hz']
  exact (hz _ hr' hr).trans (((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hr')).trans
    (le_abs_self _))

end Board
end Gauge
end Critical.Shield.Method.Vary

