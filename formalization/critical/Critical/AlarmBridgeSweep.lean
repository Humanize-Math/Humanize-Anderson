import Critical.AlarmBridgeRide
import Critical.AlarmBridgeFrame

/-! First-exit sweep on a physical strip. We package the face
identities separately to avoid expanding the random operator at every
projection. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeSweepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


namespace Ridge
variable {s} {A R l r : ℝ} {f : ℝ × ℝ → State}
def sheet (a : ℝ × ℝ → Course (Space Ω) m) (p : Cap.Faces)
    (hV : ContinuousOn (fun z => (a z).i.variance) (Rect l r))
    (hH : ∀ i ≤ p.k, ContinuousOn (fun z : (ℝ × ℝ) × ℝ => heightAt (a z.1) P i z.2)
      (Rect l r ×ˢ p.arc i))
    (hA : 4*R ≤ A)
    (hd : ∀ z ∈ Rect l r, (a z).r.k = p.k ∧ (a z).r.logPoint = p.r)
    (hn : ∀ z ∈ Rect l r, Stop (a z) P (A*(a z).i.variance)
      (needle (a z) P A).1 (needle (a z) P A).2)
    (hr : ∀ z ∈ Rect l r, RadialBound (a z) P R A) :
    Cap.Sweep R (Function.uncurry (fun t c => reading (a (t,c)) P R A)) (Rect l r) := by
  let τ (z) := needle (a z) P A
  have ha (z) (hz : z ∈ Rect l r) (i : ℕ) : (a z).r.arc i = p.arc i := by
    rw [Mesh.arc,(hd z hz).2]
    rfl
  refine p.sweep (fun z => heightAt (a z) P) (fun z => (a z).i.variance)
    (fun z => (τ z).1) (fun z => (τ z).2) hV (fun z _ => (a z).i.variance_pos) hH ?_ ?_ ?_ ?_
  · intro z hz
    rw [← (hd z hz).1,← ha z hz]
    exact ⟨(hn z hz).bound,(hn z hz).inside⟩
  · intro z hz ht
    rw [← (hd z hz).1] at ht
    exact (mul_le_mul_of_nonneg_right hA (a z).i.variance_pos.le).trans ((hn z hz).exit ht)
  · intro z _
    rfl
  · intro z hz i hi t ht ht'
    rw [← ha z hz] at ht
    exact (hr z hz _ _ (hn z hz)).2 i hi t ht ht'

theorem dimensions (s : Gauge W φ m B N) {x : State} (hx : Trajectory.Body.Safe β J N x) :
    (s.sample x).r.k = s.faces.k ∧ (s.sample x).r.logPoint = s.faces.r :=
  ⟨(s.at_body hx).same.1,(s.at_body hx).same.2.1⟩

private theorem scale_sq (s : Gauge W φ m B N) {x : State}
    (hx : Trajectory.Body.Inside N x) : (s.sample x).i.variance = x.2.1^2 := by
  change (record s.pos x).g ^ 2 = x.2.1^2
  rw [(values s.pos _ hx).2.1]

def sweep (h : s.Ridge J R A) (hf : ContinuousOn f (Rect l r))
    (hs : ∀ z ∈ Rect l r, Trajectory.Body.Safe β J N (f z)) :
    Cap.Sweep R (Function.uncurry (fun t c => s.stopped R A (f (t,c)))) (Rect l r) := by
  exact sheet (fun z => s.sample (f z)) s.faces
    ((hf.snd.fst.pow 2).congr (fun z hz => scale_sq s (hs z hz).toInside))
    (fun _ hj => s.height_joint hf hs hj) h.gap
    (fun z hz => dimensions s (hs z hz))
    (fun z hz => needle_spec (s.valid (hs z hz)) A)
    (fun z hz => h.radial _ (hs z hz))

end Ridge
end Gauge
end Critical.Shield.Method.Vary

