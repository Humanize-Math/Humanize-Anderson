import Critical.TransitGateCourse
import Critical.TransitSplit

/-! The dyadic cut is a node of the physical partition. This also covers
the case where it is the entry node and where the grid repeats a time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateNodeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
open Trajectory (Rules)
namespace Descent
variable {i : Cutoff} {b : MassBox φ} {t : Launch W i b} {A H : ℝ} {k n : ℕ}
    {r : Rules} {p : Descent W φ m B i k}



variable {ρ : ℝ} {a : ℝ}

theorem cut_node (hi : 1 ≤ i.length) (hk : k < i.last) (hf : p.Follows r) :
    let a := p.firstStrip hk
    ∃ j ≤ a.n, a.time j = -scale i.last ∧ ∀ x : ℝ,
      a.node (p.body 0 x) j = p.upperState hi hk x := by
  intro a
  let l := p.cutIndex hi hk
  obtain ⟨hl,ht⟩ := p.cut_valid hi hk
  obtain ⟨b,hb,_⟩ := (hf 0 (by omega)).2.2 _ hl
  have he : a.time l = -scale i.last ∨ a.time (l+1) = -scale i.last := by
    have hu : a.time l ≤ -scale i.last := ht.1
    have hv : -scale i.last ≤ a.time (l+1) := ht.2
    have h₀ : -(b:ℝ)-1 ≤ a.time l ∧ a.time (l+1) ≤ -(b:ℝ) := hb.strip
    have hd : ((2^i.last : ℕ):ℝ) = scale i.last := by simp [scale]
    rcases le_or_gt (2^i.last : ℕ) b with h|h
    · have h' : ((2^i.last : ℕ):ℝ) ≤ b := by exact_mod_cast h
      right
      linarith only [hd,h',hv,h₀.2]
    · have h' : (b:ℝ)+1 ≤ ((2^i.last : ℕ):ℝ) := by exact_mod_cast h
      left
      linarith only [hd,h',hu,h₀.1]
  rcases he with he|he
  · refine ⟨l,hl.le,he,?_⟩
    intro x
    change a.node (Trajectory.Body.entry i x) l = a.piece (Trajectory.Body.entry i x) l (-scale i.last)
    rw [← he,a.left]
  · refine ⟨l+1,hl,he,?_⟩
    intro x
    change a.node (Trajectory.Body.entry i x) (l+1) =
      a.piece (Trajectory.Body.entry i x) l (-scale i.last)
    rw [← he,a.right]

end Descent
end Critical.Shield.Method.Vary
