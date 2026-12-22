import Critical.AlarmMountProgress

/-! No exceptional test is imposed at the base. The fallback in
Body.record is excluded by safety on the singleton consisting of
the selected midpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmMountBodyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {p : Batch W φ m B r k} {u A : ℝ} {f : ∀ i, Option (Launch W i b)}

def Mounted (p : Batch W φ m B r k) (v : Chart) (u J A : ℝ)
    (f : ∀ i, Option (Launch W i b)) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ h h', ∀ j, k ≤ j → j < i.last →
    let y := p.centerBody f A i h h' j
    let z := (p.mount f A v).point j ((p.mount f A v).record i (p.plan f A i).base j)
    Trajectory.Body.Safe β J (scale j) y ∧
    (z.c = y.1 ∧ z.g = y.2.1 ∧ z.G = G y) ∧
    Half.One W φ m (2*b.B) (2+1) B (scale j) z.i z.c
      (z.i.y*Real.sqrt z.G.det / scale j - 1) (matrixCube_of_upper z.symm z.cube)

open Shooting

theorem Reached.mounted (hh : p.Reached u J A f) (v : Chart)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hA : 6*b.B ≤ A) (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k)
    (hr : Control W φ m 2 B J b.B A k) : p.Mounted v u J A f := by
  filter_upwards [hh,hf,b.faces (Seed.copy W 0)] with i hi ⟨t,he,_⟩ hs
  intro hl hv j hj hj'
  let d := p.run i hl hv
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n; omega
  have h : d.Step t J A := hi hl hv t he
  let z := (t.plan d.observations A k).base
  have hp := h.passages.base hl hv hA hb ht hr hs
  have hz : points (z,z) = {z} := Icc_self _
  have had := h.passages.arrived (I := (z,z)) hl hv hA hr le_rfl
    (by rw [hz]; exact singleton_subset_iff.mpr hp.1.1.1) hn.le
    (fun l h₁ => by
      rw [hz]
      intro x hx
      rw [mem_singleton_iff.mp hx]
      exact hp.1.1.2 l (h₁.trans hn.le))
  rw [hz] at had
  have safe := (h n hn z had).1
  have small := observed_small b.pos.1 (hp.2 n hn) (hp.1.1.2 (n+1) hn)
  rw [d.at_step hn,Function.comp_apply] at small
  have hlen : i.stopLength (n+1) = scale j := dyadic_index hj'
  rw [hlen] at safe
  dsimp only
  simp only [p.mounted_point f A v hl hv hj hj']
  simp only [centerBody,
    show i.last+1-j = n+1 by unfold n; omega,p.selected f A hl hv t he]
  exact ⟨safe,values (scale_pos j) _ safe.toInside,(d.gauge n hn).one small hlen (scale_pos j)⟩

def Centers (v : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B u R : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ i in Cutoff.approach u, ∀ j, k ≤ j → j < i.last →
    let z := v.point j (v.record i (v.plan i).base j)
    Half.One W φ m R (v.L+1) B (scale j) z.i z.c
      (z.i.y*Real.sqrt z.G.det / scale j - 1) (matrixCube_of_upper z.symm z.cube)

theorem Mounted.centers {v : Chart} (h : p.Mounted v u J A f) :
    Centers (p.mount f A v) φ W m B u (2*b.B) k := by
  filter_upwards [h,Cutoff.length_tendsto.eventually (eventually_ge_atTop 1)] with i hi hl
  intro j hj hj'
  exact (hi hl (hj.trans_lt hj') j hj hj').2.2

end Batch
end Critical.Shield.Method.Vary
