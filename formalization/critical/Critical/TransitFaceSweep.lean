import Critical.TransitFaceTies
import Critical.CapJoint

/-! Continuity of a stopped height on a fixed intermediate face,
encoded with the same ordering of the incoming and outgoing faces. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFaceSweepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
namespace MeanPath
variable {R A u y t : ℝ} {a : Course (Space Ω) m} {i j : ℕ}


namespace Series
variable (p : Series m P D)

theorem at_cut (hR : 100 < R) (hne : D.Nonempty)
    (hf : ∀ z ∈ D, Face (p.course z) y j)
    (ha : ∀ z ∈ D, AdmissibleRecord W φ q m 2 B J (p.course z))
    (hr : ∀ z ∈ D, ∃ A, Inward (p.course z) P R A) :
    ∃ F : ℝ → ℝ, ContinuousOn F D ∧ ∀ z ∈ D,
      ∃ i t, FaceStop (p.course z) P R j y i t ∧
        F z = Cap.clip R (p.height z i t / (p.course z).i.variance) := by
  classical
  choose! k u hu using fun z hz => face_stop_exists (ha z hz) R (hf z hz)
  have he (z) (hz : z ∈ D) : k z ≤ p.mesh.k ∧ u z ∈ p.mesh.arc (k z) := by
    rw [← p.size z hz,← p.arc hz]
    exact ⟨(hu _ hz).face.bound,(hu _ hz).face.inside⟩
  have ht : y+j ∈ p.mesh.all := by
    obtain ⟨z,hz⟩ := hne
    refine p.mesh.mem ?_ ?_
    · rw [← p.size z hz]; exact (hf _ hz).bound
    rw [← p.arc hz]
    exact (hf _ hz).inside
  let F := fun z => Cap.clip R (p.height z (k z) (u z) / (p.course z).i.variance)
  refine ⟨F,?_,fun z hz => ⟨k z,u z,hu z hz,rfl⟩⟩
  suffices Nonempty (Cap.Sweep R F D) from this.some.joint (by linarith)
  refine ⟨{ I := p.mesh.all ∩ Iic (y+j)
            compact := p.mesh.compact.inter_right isClosed_Iic
            first := p.mesh.r 0
            last := y+j
            start := ⟨⟨p.mesh.first.1,p.mesh.first.2 ht⟩,fun _ hz => p.mesh.first.2 hz.1⟩
            finish := ⟨⟨ht,mem_Iic.mpr le_rfl⟩,fun _ h => h.2⟩
            time := p.mesh.time
            stop := fun z => u z + k z
            stops := fun z hz => ⟨p.mesh.mem (he z hz).1 (he z hz).2,
              mem_Iic.mpr (add_le_add (hu z hz).time (Nat.cast_le.mpr (hu z hz).earlier))⟩
            q := fun z => (p.course z).i.variance
            positive := fun z _ => (p.course z).i.variance_pos
            variance := p.variance
            a := p.mesh.read p.height
            visible := (p.mesh.read_cont (F:=p.height) p.joint).mono
              (fun _ hz => ⟨hz.1,hz.2.1.1⟩)
            exit := ?_
            output := ?_
            radial := ?_ }⟩
  · intro z hz hlt
    rw [p.mesh.read_eq z _ (he z hz).1 (he z hz).2]
    rcases (hu z hz).alternative with ⟨hk,hy⟩|hh
    · rw [hk,hy] at hlt
      exact (lt_irrefl _ hlt).elim
    exact hh
  · intro z hz
    rw [p.mesh.read_eq z _ (he z hz).1 (he z hz).2]
  intro z hz t hh hlt
  obtain ⟨h₁,h₂⟩ := he z hz
  have hm := p.mesh.mono hh.1 (p.mesh.mem h₁ h₂) hlt
  rw [p.mesh.index_eq h₁ h₂,p.mesh.time_eq h₁ h₂] at hm
  rw [p.mesh.read_eq z _ h₁ h₂,p.mesh.time_eq h₁ h₂]
  obtain ⟨_,hi⟩ := hr z hz
  refine (hu z hz).radial hi hR (visible (ha _ hz)) (p.mesh.index t) hm.1
    (p.mesh.time t) ?_ hm.2
  rw [p.arc hz]
  exact (p.mesh.at_index hh.1).2

end Series
end MeanPath
end Critical.Shield.Method
