import Critical.TransitLevelFibre
import Critical.ScoreSync

/-! At the base length the frozen course uses the physical mesh itself.
The start-time argument in the mesh type may be written two ways. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatBaseIdentity : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge

private theorem matching_courses {b : Course (Space Ω) m}
    (hs : Sync a b) (hx : a.x = b.x) (hn : a.N = b.N)
    (hk : a.r.k = b.r.k) (ht : a.r.t = b.r.t) : a = b := by
  have hp : a.pre = b.pre :=
    funext fun i => hs.phase i (fun l _ => congrFun ht l)
  have hi := hs.input
  have hτ := hs.start
  have ha := hs.symbol
  clear hs
  rcases a with ⟨i,x,n,t,⟨k,v,hv⟩,s,p⟩
  rcases b with ⟨i',x',n',t',⟨k',v',hv'⟩,s',p'⟩
  dsimp only at hx hn hk ht hp hi hτ ha
  subst i' x' n' hτ k' v' s' p'
  rfl

theorem fixed_at_base (s : Gauge W φ m B N) (x : State) :
    s.fixedCourse s.pos x = s.sample x := by
  have hc : Sync (s.fixedCourse s.pos x) (s.sample x) := by
    rw [s.fixed_rolling le_rfl]
    exact s.rolling_sync s x le_rfl rfl
  obtain ⟨hk,ht⟩ := s.mesh_indices x
  exact matching_courses hc rfl rfl hk ht

theorem rolling_at_base (s : Gauge W φ m B N) (x : State) :
    s.rolling N x = s.sample x :=
  (s.fixed_rolling le_rfl).symm.trans (s.fixed_at_base x)

end Gauge
end Critical.Shield.Method.Vary
