import Critical.AlarmAlignPack
import Critical.AlarmAlignBase

/-! A chart whose records at every interior index are obtained from
the same physical descent. The short readout is not changed. The
extra assignment at the shooting midpoint agrees with the continuous
physical coordinates because that point was reached. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignLaidInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}



variable (p : Batch W φ m B r k) (v : Chart)

def laid : Chart :=
  {v with record := fun i x j =>
    if h : 1 ≤ i.length ∧ k < i.last ∧ k ≤ j ∧ j < i.last then
      pack j ((p.run i h.1 h.2.1).body (i.last+1-j) x) (v.record i x j)
    else v.record i x j}

theorem laid_read (i : Cutoff) (x : ℝ) (j : ℕ) :
    (p.laid v).stored i x j = v.stored i x j := by
  unfold Trajectory.Chart.stored laid
  dsimp only
  split <;> rfl

theorem laid_upper (i : Cutoff) (x : ℝ) :
    (p.laid v).record i x i.last = v.record i x i.last := by
  simp only [laid,lt_self_iff_false,and_false,dif_neg,not_false_eq_true]

def ContinuousData (v : Chart) (u : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ j, k ≤ j → j < i.last →
    Continuous (fun x => state j (v.record i x j))

variable {p v} {u A : ℝ} {f : ∀ i, Option (Launch W i b)}

theorem Mounted.base_data (h : p.Mounted v u J A f) :
    ∀ᶠ i in Cutoff.approach u, ∀ hi hv, ∀ j, k ≤ j → j < i.last →
      let z := (p.mount f A v).record i (p.plan f A i).base j
      state j z = p.centerBody f A i hi hv j ∧
        Trajectory.Body.Safe β J (scale j) (state j z) := by
  filter_upwards [h] with i hi
  intro hl hv j hj hj' z
  have hh := (hi hl hv j hj hj').1
  have he := state_inverse z hh.toInside (p.mounted_point f A v hl hv hj hj')
  exact ⟨he,he.symm ▸ hh⟩

theorem Mounted.laid_continuous (h : p.Mounted (p.laid v) u J A f) :
    ContinuousData (p.mount f A (p.laid v)) u k := by
  filter_upwards [h.base_data,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)]
    with i hi hl
  intro j hj hj'
  have hv := hj.trans_lt hj'
  apply ((state_cont j).comp ((pack_cont j Record.Box.origin).comp
    ((p.run i hl hv).continuous (i.last+1-j)))).congr
  intro x
  by_cases hx : x = (p.plan f A i).base
  · subst x
    obtain ⟨he,hs⟩ := hi hl hv j hj hj'
    rw [he] at hs
    exact (pack_id hs.toInside Record.Box.origin).trans he.symm
  rw [p.other_unchanged f A _ _ _ hx]
  have hw : 1 ≤ i.length ∧ k < i.last ∧ k ≤ j ∧ j < i.last := ⟨hl,hv,hj,hj'⟩
  simp only [laid,dif_pos hw]
  rfl

end Batch
end Critical.Shield.Method.Vary

