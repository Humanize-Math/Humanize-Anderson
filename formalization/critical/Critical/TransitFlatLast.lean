import Critical.TransitFlatFace
import Critical.TransitFlatSpan
import Critical.TransitLevelFibre

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatLastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)




variable (g : Gauge W φ m B A)


def terminalCut := g.grid.firstFace (-β*A)

theorem cut_range :
    g.terminalCut ≤ g.grid.k ∧ g.grid.k ≤ g.terminalCut + 2 ∧
      ∀ j, g.terminalCut ≤ j → j < g.grid.k → g.grid.logPoint (j+1) = -β*A := by
  have he : g.grid.logPoint g.grid.k = -β*A := final_radius (g.sample 0)
  exact g.grid.final_span _ he.symm

theorem cut_at (x : State) :
    (g.sample x).r.firstFace (-β*A) = g.terminalCut := by
  let a := g.rolling A x
  let b := g.sample x
  have h : Sync a b := g.rolling_sync g x le_rfl rfl
  have hb : -β*A ≤ b.r.logPoint b.r.k := (final_radius b).ge
  have ha : -β*A ≤ a.r.logPoint a.r.k := (final_radius a).ge
  have hx : b.r.logPoint 0 ≤ -β*A :=
    (b.r.logPoint_mono (Nat.zero_le _)).trans_eq (final_radius b)
  exact (b.r.first_match a.r h.start.symm hx hb ha).1

def jumpAt (j : ℕ) (x : State) :=
  heightAt (g.sample x) P (j+1) (-β*A) - heightAt (g.sample x) P j (-β*A)

theorem jump_range (x : State) :
    g.lastJump x = heightAt (g.sample x) P g.grid.k (-β*A) -
      heightAt (g.sample x) P g.terminalCut (-β*A) := by
  have he : (g.sample x).r.k = g.grid.k := (g.mesh_indices x).1.symm
  dsimp only [lastJump,lastHeight,firstHeight]
  have hx : (g.sample x).r.logPoint (g.sample x).r.k = -β*A := final_radius _
  rw [hx,g.cut_at,he]

end Gauge
end Critical.Shield.Method.Vary
