import Critical.ClockProfileGauge
import Critical.ClockProfilePrefix

/-! Build the clock from a physical gauge stopped strictly inside the cap.
Only the prefix up to the chosen visit is used for the variance estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance projectedGaugeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}

structure Projected (s : Gauge W φ m B L) (x : State) (K N δ : ℝ) where
  visit : Visit (supply P) (fun _ : Course (Space Ω) m => True)
  source : visit.p = s.sample x
  retained : visit.Retained
  C : ℝ
  D : ℝ
  data : TwoLoop.Physical.Scheme retained (Trajectory.Body.G x)
    (1/(16*Real.pi^2)) C D N K δ

namespace Projected
variable (p : s.Projected x K N δ)

def Ready := TwoLoop.Physical.Regularity p.retained (Trajectory.Body.G x) p.C N

def run (h : p.Ready) := p.data.run h

theorem observed (h : p.Ready) (he : e.run = p.run h) : s.Observed x e K N δ :=
  ⟨_,p.visit,p.source,p.retained,p.D,p.data.track h,he.symm⟩

def Stopped (y : ℝ) := p.visit.p.r.logPoint (p.visit.j+1) ≤ y

theorem stopped_record (hx : Trajectory.Body.Safe β J L x)
    (hr : Inward (s.sample x) P R (rates.height φ β J))
    (ht : Through (s.sample x) P y R) (hy : p.Stopped y) :
    ObservedRecord W φ q m 2 B J rates p.visit.p p.visit.j := by
  let a := p.visit.p
  have ha : AdmissibleRecord W φ q m 2 B J a := by unfold a; rw [p.source]; exact s.valid hx
  rw [← p.source] at hr ht
  have h₀ : withinCap a P (rates.height φ β J*a.i.variance) (p.visit.j+1) := by
    intro k hk t h
    have hh := ht k (hk.le.trans p.visit.inside) t h
      (h.2.trans ((a.r.logPoint_mono hk).trans hy))
    exact hh.trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [hr.gap,hr.large] : 5*R < rates.height φ β J) a.i.variance_pos)
  exact ⟨ha,hr.reliable.2 _ p.visit.inside.le (fun k hk =>
      h₀ k (Nat.lt_succ_of_lt hk)),h₀⟩

theorem ready (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {K L R δ y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R →
      ∀ p : s.Projected x K N δ, p.Stopped y → 8 ≤ p.C →
        2*(|rates.L| *(2*Real.pi)^2) ≤ p.C → p.Ready := by
  filter_upwards [h.profile_uniform (scope := fun _ => True) hb d,
    eventually_ge_atTop (1024:ℝ)] with N hu hN
  intro K L R δ y s x hl hv hx hr ht p hy hc hk
  have he : p.visit.p.i.length = L := by rw [p.source,s.at_length]
  have hw := hu p.visit (hl.trans_eq he.symm) (p.stopped_record hx hr ht hy) p.retained
  have ho := (p.stopped_record hx hr ht hy).1.origin
  have hg : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hN,hl]))))
  have hs := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hg)
  constructor
  · intro j hj
    obtain ⟨Q,hQ,hk,ha⟩ := ho.reference j
    have hf : (p.visit.p.pre j).ref.D = p.visit.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
    have hm := ho.bounded j ((hj.trans p.retained.prior).trans p.visit.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos ho.start.hl ho.start.hb p.visit.p.i).le
    exact ⟨ho.regular,hj,hf,⟨_,hpos,hm⟩,fun _ hs => p.retained.field_symm ho hj hs⟩
  · intro j hj t h
    exact running_bounds (y := Real.sqrt (Trajectory.Body.G x).det) (by linarith only [hN])
      (hl.trans_eq he.symm) (he.le.trans hv) hc hk (by linarith only [hs])
      (by linarith only [hs]) (hw j hj t h).1 (hw j hj t h).2

end Projected
end Gauge
end Critical.Shield.Method.Vary
