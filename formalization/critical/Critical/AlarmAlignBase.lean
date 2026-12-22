import Critical.AlarmMountBody

/-! The selected shooting midpoint gives the full, untruncated
terminal control on the very gauge used to descend to the given
index. This also fixes the mesh for off-centre continuation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
open Shooting MeanPath

def Gauge.AtBase (s : Gauge W φ m B N) (R : ℝ) (x : State) : Prop :=
  Through (s.sample x) P (-β*N) R ∧ |terminalValue (s.sample x) P| ≤ R

namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}


variable {p : Batch W φ m B r k} {u A : ℝ} {f : ∀ i, Option (Launch W i b)}

def reindex (s : Gauge W φ m B N) {M : ℝ} (he : N = M) :
    Gauge W φ m B M := he ▸ s

theorem at_base (s : Gauge W φ m B N) {M R z : ℝ} {x : State}
    (hi : Interior (s.sample x) P R z) (hz : |z| ≤ R) (he : N = M) :
    (reindex s he).AtBase R x := by
  subst M
  refine ⟨fun i h u hu _ => (hi.bound i h u hu).le,?_⟩
  change |terminalValue (s.sample x) P| ≤ R
  rwa [← hi.actual]

def centerGauge (p : Batch W φ m B r k) (i : Cutoff) (hi : 1 ≤ i.length)
    (hv : k < i.last) (j : ℕ) (hj : k ≤ j) (hl : j < i.last) : Gauge W φ m B (scale j) :=
  reindex ((p.run i hi hv).gauge (i.last-j) (by omega)) (dyadic_index hl)

theorem Reached.starts (hh : p.Reached u J A f)
    (hf : MeasuredFamily W φ m u B J A b f)
    (hA : 6*b.B ≤ A) (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k)
    (hr : Control W φ m 2 B J b.B A k) :
    ∀ᶠ i in Cutoff.approach u, ∀ h h', ∀ j, ∀ hj : k ≤ j, ∀ hj' : j < i.last,
      (p.centerGauge i h h' j hj hj').AtBase b.B (p.centerBody f A i h h' j) := by
  filter_upwards [hh,hf,b.faces (Seed.copy W 0)] with i hi ⟨t,he,_⟩ hs
  intro hl hv j hj hj'
  let d := p.run i hl hv
  let n := i.last-j
  have hn : n < i.last+1-k := by unfold n; omega
  have h : d.Step t J A := hi hl hv t he
  have hp := h.passages.base hl hv hA hb ht hr hs
  have h₁ := hp.2 n hn
  have h₂ := hp.1.1.2 (n+1) hn
  rw [d.at_step hn,Function.comp_apply] at h₁
  rw [centerBody,show i.last+1-j=n+1 by unfold n; omega,p.selected f A hl hv t he]
  exact at_base (d.gauge n hn) h₁ h₂ (dyadic_index hj')

end Batch
end Critical.Shield.Method.Vary

