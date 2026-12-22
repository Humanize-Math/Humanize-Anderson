import Critical.AnnulusPointMeas
import Critical.AnnulusFreePermitted
import Critical.TangentDuoSpinEvent
import Critical.TransitFlatBoard
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared
import Critical.TangentFlatCells
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPairedMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
open Tangent.Radii

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

open Trajectory (direction)
namespace Board
variable {x : State} (d : Board s (-A,x,0) N θ M)


theorem paired_grids (hb : β ≤ 1/100000000)
    (ht : 0 < θ) (ht' : θ ≤ 1/5000) (hm : 0 < M) (hd : 0 < D₀) :
    ∀ᶠ N in atTop, ∀ {A}, N ≤ A → A ≤ 2*N →
      ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u),
        ∃ (d : Board s w N θ M) (p : FlatBoard d.room.self_of_nhds θ D₀),
          d.good = hw.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          p.good = hw.self_of_nhds.safe (s.grid.firstFace (-β*A)) ∧
          d.FilteredAtEnd ∧ p.MeasuredEnd := by
  have ht₁ : θ ≤ 1 := ht'.trans (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Tangent.Radii.fits ht ht₁).and
    ((flat_grid q.beta hb).and (FlatGrid.prepared q.beta ht hd)))
  filter_upwards [Tangent.Radii.fits ht ht₁,Tangent.Radii.prepared ht hm,
    regime (le_refl 0) ht ht',eventually_ge_atTop T] with N hf hgrid hreg hn A ha ha' s w hw
  have fit := hf ha ha'
  obtain ⟨hg,hflat,hprep⟩ := hT A (hn.trans ha)
  have hh : 0 < A := (zero_lt_one.trans fit.positive).trans_le ha
  obtain ⟨p⟩ := hflat (hg le_rfl (by linarith only [hh]))
  have he : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit hb hw (hgrid fit) he
  let b := FlatBoard.at_finish d.room.self_of_nhds p (hprep p) hw he
  have hdg := create_good_of_monotone fit hb hw (hgrid fit) he
    (fun _ hi => d.level_le le_rfl hi hreg)
  have hg' : d.good = hw.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) :=
    hdg.trans (Set.inter_univ _)
  exact ⟨d,b,hg',Set.inter_univ _,⟨Set.univ,hdg,permitted_univ m A P⟩,
    FlatBoard.at_finish_measured _ p (hprep p) hw he (permitted_univ m A P)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
