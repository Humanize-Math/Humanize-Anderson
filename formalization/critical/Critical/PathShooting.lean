import Critical.RadialCalibrate
import Critical.PathFixedWindow

/-! Each shot uses the selected physical experiment at the original
cutoff and stopping observations at the prescribed later lengths. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) (q : Chart) {β B J A : ℝ} (s : Seed.Plan β) (m : Method s.setup)
open Method.Vary

def Continues (B J A : ℝ) (k : ℕ) {b : MassBox φ}
    (f : ∀ i, Option (Launch W i b)) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ t : Launch W i b, f i = some t →
    ∃ c : ℕ → ℝ → Alarm.Course (Space Ω) m,
      q.plan i = t.plan c A k ∧ Passages t c 2 B J A k

variable {φ W u q s m} {k : ℕ} {b : MassBox φ} {f : ∀ i, Option (Launch W i b)}

theorem Continues.shooting (h : q.Continues φ W u s m B J A k f)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hA : 6*b.B ≤ A) (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k)
    (hr : Method.Vary.Control W φ m 2 B J b.B A k) :
    ∀ᶠ i in Cutoff.approach u, Nonempty ((q.plan i).History b (Seed.copy W 0) i) := by
  filter_upwards [h,hf,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    (q.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k)] with i hi hu hl hk
  obtain ⟨t,he,_⟩ := hu
  obtain ⟨c,hc,hp⟩ := hi t he
  rw [hc]
  exact hp.history hl hk hA hb ht hr

theorem Continues.selected (h : q.Continues φ W u s m B J A k f)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hA : 6*b.B ≤ A) (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k)
    (hr : Method.Vary.Control W φ m 2 B J b.B A k) :
    ∀ᶠ i in Cutoff.approach u, (q.plan i).Ready ∧
      ∃ (t : Launch W i b) (c : ℕ → ℝ → Alarm.Course (Space Ω) m),
        f i = some t ∧ t.Measured m 2 B J A ∧ q.plan i = t.plan c A k ∧
        ∀ l < (q.plan i).k, Method.MeanPath.Interior
          (c l (q.plan i).base) P b.B ((q.plan i).F (l+1) (q.plan i).base) := by
  filter_upwards [h,hf,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1),
    (q.model φ (Seed.copy W 0)).diverges.eventually (eventually_gt_atTop k),
    b.faces (Seed.copy W 0)] with i hi hu hl hk hs
  obtain ⟨t,he,hm⟩ := hu
  obtain ⟨c,hc,hp⟩ := hi t he
  rw [hc]
  have ha := hp.base hl hk hA hb ht hr hs
  exact ⟨ha.1,t,c,he,hm,rfl,ha.2⟩

end Critical.Trajectory.Chart
