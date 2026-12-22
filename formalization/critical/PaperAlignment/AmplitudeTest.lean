import PaperAlignment.AmplitudeBase
import PaperAlignment.OrbitForm

/-! Transport of the smooth detector and the switched test. -/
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

include hm ha in
theorem run_rotation {Z : Type} [MeasurableSpace Z] (b : Sample Z)
    {u v : Z} {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hb : Intertwines r (b.A u) (b.A v)) (R : ℝ) (y : UnitTorus) :
    (m.probes w).run b a t R v (r.back.act y) = (m.probes w).run b a t R u y := by
  obtain ⟨e,he⟩ := hm w hw r
  unfold Probes.run
  apply score_reindex e
  intro i
  dsimp only
  rw [he,hb.reading ha ht]

include hm ha in
theorem test_rotation {Z : Type} [MeasurableSpace Z] (k : ℕ) (b : Sample Z)
    {u v : Z} (hb : Intertwines r (b.A u) (b.A v)) (y : UnitTorus) :
    (m.test p a n k b).F v (r.back.act y) = (m.test p a n k b).F u y := by
  have ht := p.pos (k+1)
  have hw := Real.sqrt_pos.mpr ht
  simp only [Method.test,Frozen.guarded,run_rotation hm ha b ht hw hb,
    run_rotation hm (ha.sensorRef s) b ht hw hb,hb.rayleigh (ha.sensorRef s) ht]

include hm hd ha in
theorem jittered_rotation (k : ℕ) (b : Sample (Method.Tape j)) (u : Method.Tape j)
    (hb : Intertwines r (b.A u) (b.A (rotateTape r u))) (x : UnitTorus) :
    (m.replay p a j n).m k b (rotateTape r u) x = (m.replay p a j n).m k b u (r.act x) :=
  mask_action r (m.test p a n k b) m.d hd (Real.sqrt_pos.mpr (p.pos _)) (jitter p j n k)
    (test_rotation hm p ha k b hb) (fun _ => rfl) x

end Critical.Amplitude
