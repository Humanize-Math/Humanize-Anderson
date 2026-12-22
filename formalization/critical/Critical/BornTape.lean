import Critical.BornRare
import Critical.AlarmMassSupport
import Critical.ContactNoise

/-! Reading a physical mask after restoration of the zero mode
preserves the single-cell probability appearing in the prefix test. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance bornTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


open Alarm.Mass Outer
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))


def readMask (k : Fin (r.tiles j).n) :=
  (m.data W φ i r j ∘ restore W) ⁻¹' m.event i r B c d a hn j k

theorem readMask_meas (k : Fin (r.tiles j).n) :
    MeasurableSet (m.readMask W φ i r B c d a hn j k) :=
  (m.data_measurable W φ i r j |>.comp (restore_measurable W))
    (m.event_measurable i r B c d a hn j k)

theorem readMask_real (k : Fin (r.tiles j).n) :
    (Seed.product P : Measure (ℕ → Ω)).real (m.readMask W φ i r B c d a hn j k) =
      (supply P).real (m.active W φ i r B c d a hn j k) := by
  have he := m.event_measurable i r B c d a hn j k
  have hm := m.data_measurable W φ i r j
  rw [m.active_eq W φ i r B c d a hn j k,readMask,measureReal_def,measureReal_def,
    ← Measure.map_apply (hm.comp (restore_measurable W)) he,m.restore_law,
    Measure.map_apply hm he]

def increase (z : ℕ → Ω) :=
  (m.restored W φ i r B c d a hn (j+1)).start.V z -
    (m.restored W φ i r B c d a hn j).start.V z

theorem increase_tape (z : ℕ → Ω) :
    m.increase W φ i r B c d a hn j z =
      (m.staged i r B c d a hn j j).U (fun _ => true) (m.data W φ i r j (restore W z)) := by
  let u := restore W z
  let v := m.data W φ i r j u
  let l := m.live W φ i r B c d a hn j
  let t := m.staged i r B c d a hn j j
  have hh : t.start.V v = l.start.V u := by
    unfold t l v
    cases j with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ i r B c d a hn (k+1) u k (Nat.le_succ k) (fun _ => true)
  change (l.sample (fun _ => true)).V u - l.start.V u = t.U (fun _ => true) v
  have he : (t.sample (fun _ => true)).V v = (l.sample (fun _ => true)).V u :=
    m.same_potential W φ i r B c d a hn j u j le_rfl (fun _ => true)
  rw [← he,← hh,CutLayer.sample,add_sub_cancel_left]

end Critical.Shield.Method
