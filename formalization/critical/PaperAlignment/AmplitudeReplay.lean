import PaperAlignment.AmplitudeTest

/-! Replay of all complete insertions. The symmetry need not
permute the cells of a partially inserted grid. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
open Tangent.FreeSum TopologicalSpace
open scoped ContinuousMap
open Shield Shield.Alarm Seed
variable {β : ℝ} {s : Setup β} {m : Method s} (r : Axes)
open Screen Shield.Method
open Shield.Method.Vary.Gauge.Room (rotateTape)
variable {N τ n : ℝ} {j : ℕ}
variable {r} {a : RealAxis.HeatSymbol} (hm : SymmetricProbes m)
    (hd : SymmetricKernel m.d.φ) (p : Mesh s N τ) (ha : AxisHeat r a)

include hm hd ha in
theorem replay_rotation (hn : 0 < n) (i : Cutoff) (B c : ℝ)
    (d : Kinetic) (z : Method.Tape j) (hD : Intertwines r d.D d.D) (k : ℕ) :
    let b := m.startAt i p B c d a hn j k
    (∀ f, b.V (rotateTape r z) (r.pull f) = r.pull (b.V z f)) ∧
      Intertwines r (b.A z) (b.A (rotateTape r z)) := by
  induction k with
  | zero =>
    refine ⟨base_rotation r i B c d z,fun f => ?_⟩
    change d.D (pullDomain r f) + (base i B c d j).V (rotateTape r z) (pullDomain r f) =
      r.pull (d.D f + (base i B c d j).V z f)
    rw [hD f,pullDomain_coe,base_rotation,map_add]
  | succ k ih =>
    let T := m.replay p a j n
    let l := m.staged i p B c d a hn j k
    let b := m.startAt i p B c d a hn j k
    let e : Cells.Mask (p.tiles k).n := fun _ => true
    have hc (v : Method.Tape j) : l.K e v = Screen.multiplication (T.m k b v) :=
      T.change p hn (base i B c d j) k v
    have hk (f) : l.K e (rotateTape r z) (r.pull f) = r.pull (l.K e z f) := by
      rw [hc,hc]
      exact multiplication_action r (jittered_rotation (n:=n) hm hd p ha k b z ih.2) f
    have hU := complete_insertion r l (fun x y => cut_action r x y (p.t (k+1))) hk
    refine ⟨fun f => ?_,fun f => ?_⟩
    · change b.V (rotateTape r z) (r.pull f) + l.U e (rotateTape r z) (r.pull f) =
        r.pull (b.V z f + l.U e z f)
      exact (congrArg₂ (· + ·) (ih.1 f) (hU f)).trans (map_add _ _ _).symm
    · have he (v : Method.Tape j) (g : UnitTorusDomain) :
          (m.startAt i p B c d a hn j (k+1)).A v g = b.A v g + l.U e v g :=
        (add_assoc _ _ _).symm
      rw [he,he,ih.2 f,pullDomain_coe,map_add]
      exact congrArg (_ + ·) (hU f)

#print axioms replay_rotation
end Critical.Amplitude
