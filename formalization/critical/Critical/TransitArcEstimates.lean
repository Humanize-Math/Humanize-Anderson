import Critical.TransitArcJoined
import Critical.TransitArcSource

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance joinedBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

/-- At each end the reference signal is evaluated at a selected zero mass.
The motion in the open interval still needs a local derivative estimate. -/
def SensorEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V R T : ℝ) (r : Rules) (κ K δ L ξ : ℝ) : Prop :=
  ∀ A A' : ℝ, 5*R ≤ A → 5*R ≤ A' → ∀ D > (0:ℝ), ∀ᶠ j in atTop,
    ∀ (g : Gauge W φ e B (scale j)) (g' : Gauge W φ e.half B (scale (j+1))),
      (∀ w y, Ends (γ/2) D j w y → g.ModeCosts R T w y K (scale j) δ L ξ) ∧
      (∀ w y, Ends (γ/2) D (j+1) w y → g'.ModeCosts R T w y K (scale j) δ L ξ) ∧
      ∃ F, LocalSpan W φ m B J V r (scale j) (joined g g' R T A A' F) (localPrice κ (scale j))

theorem SensorEstimates.costs
    (hs : SensorEstimates W φ m e B J V R T r κ K δ L ξ)
    (he : FastSource φ W e B) (hw : FullWindow W φ e B R T)
    (hγ : d.s.β ≤ γ) (hn : OffNodes γ q.setup.g B) :
    ZeroCosts W φ e B R T K δ L ξ ∧ SensorTests W φ m e B J V R T r κ := by
  obtain ⟨J',A,A',ha,ha',hr⟩ := hw.exists
  have hh (D : ℝ) (hD : 0 < D) : ∀ᶠ j in atTop,
      (∃ (g : Gauge W φ e B (scale j)) (g' : Gauge W φ e.half B (scale (j+1))),
        (∀ w y, Ends (γ/2) D j w y → g.ModeCosts R T w y K (scale j) δ L ξ) ∧
        (∀ w y, Ends (γ/2) D (j+1) w y → g'.ModeCosts R T w y K (scale j) δ L ξ)) ∧
      ∃ F, LocalSpan W φ m B J V r (scale j) F (localPrice κ (scale j)) ∧
        Reproduces W φ m e B J V R T D (scale j) (allowance κ (scale j)) j F ∧
        Reproduces W φ m e.half B J V R T D (scale j) (allowance κ (scale j)) (j+1) F ∧
        ∀ i : Cutoff, ∀ x, F i.length (Trajectory.Body.entry i x) =
          F i.length (Trajectory.Body.entry i 0) := by
    have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
      scale_tendsto.comp (tendsto_add_atTop_nat 1)
    filter_upwards [hr D,hs A A' ha ha' D hD,scale_tendsto.eventually he.1,
      hh.eventually he.2.1] with j h₁ h₂ ⟨g⟩ ⟨g'⟩
    obtain ⟨hl,hu,F,hF⟩ := h₂ g g'
    have h₃ := joined_match (m:=m) (F:=F) (J:=J) (V:=V) (h₁.1 g) (h₁.2 g') ha ha' hγ hn
      (by unfold allowance; positivity : 0 ≤ allowance κ (scale j))
    exact ⟨⟨g,g',hl,hu⟩,_,hF,h₃.1,h₃.2,fun i x => joined_entry i x⟩
  refine ⟨fun D hD => (hh D hD).mono fun _ h => h.1,?_⟩
  intro D hD
  filter_upwards [hh D hD] with j ⟨_,F,hF,hl,hu,h₀⟩
  refine ⟨F,hF,hl,hu,?_⟩
  intro i _ _
  refine ⟨F i.length (Trajectory.Body.entry i 0),fun x _ => ?_⟩
  rw [h₀ i x,dist_self]
  unfold allowance
  positivity

end Batch
end Critical.Shield.Method.Vary
