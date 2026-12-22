import Critical.TransitGateTip
import Critical.TransitGateBounds
import Critical.StripEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateInitialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open MeanPath


variable {M N c R ζ : ℝ} {hn : 0 < (⌊i.length⌋₊:ℝ)}
  {u : Mesh s.setup M (micro (2+1) B i)}

private theorem gate_points {L : ℝ} (p' : Record.Point L 2)
    (r' : Mesh s.half.setup L (micro (2+1) B p'.i))
    (h' : Start φ (Seed.copy W 0) s.half.setup (2+1) B L p'.i)
    (hi : p'.i = i) (hg : p'.G = 1) (hl : L ≤ 2*M) :
    GateMate (entrance W φ m B i hn u c) (course W φ s.half m.half p' r' h' c) := by
  subst i
  have he : p'.i.y*Real.sqrt p'.G.det/p'.i.length-1 = p'.i.y/p'.i.length-1 := by
    rw [hg,Matrix.det_one,Real.sqrt_one,mul_one]
  unfold course
  rw [he]
  have hG := matrixCube_of_upper p'.symm p'.cube
  have hu := gate_mate W φ m c (p'.i.y/p'.i.length-1) hG hn u r' hl
  have aux (G : KineticMatrix) (hG : matrixCube G (1/8)) (he : G = 1) :
      Alarm.physical W φ m (2+1) B M p'.i c (p'.i.y/p'.i.length-1) hG hn u =
      entrance W φ m B p'.i hn u c := by subst G; rfl
  rwa [aux _ hG hg] at hu

theorem gate_entry (g : Gauge W φ m.half B i.length)
    (hx : Trajectory.Body.Inside i.length (Trajectory.Body.entry i c))
    (hl : i.length ≤ 2*M) :
    GateMate (entrance W φ m B i hn u c) (g.sample (Trajectory.Body.entry i c)) := by
  obtain ⟨hc,_,hG⟩ := values g.pos _ hx
  rw [Gauge.sample,hc]
  exact gate_points _ _ _ (entry_cut g.pos hx) (hG.trans (Trajectory.Body.initial i c)) hl

end Batch
end Critical.Shield.Method.Vary
