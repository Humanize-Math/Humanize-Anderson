import Critical.Rolling
import Critical.RadialCompareTransfer

/-! Strictly before both terminal times the two schedules have
exactly the same faces, including both values at an insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath


variable {M τ τ' n n' : ℝ} {R y t : ℝ} {j : ℕ}

private theorem strict_arc (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (he : τ = τ') (hj : j ≤ r.k) (ht : t ∈ r.arc j)
    (hu : t < r.logPoint r.k) (hv : t < p.logPoint p.k) :
    j ≤ p.k ∧ t ∈ p.arc j ∧ ∀ l ≤ j, r.t l = p.t l := by
  subst τ'
  have hr : j < r.k := hj.lt_of_ne (by
    intro heq
    subst j
    exact (not_le.mpr hu) ht.1)
  have hp : j < p.k := lt_of_not_ge fun h =>
    (not_le.mpr hv) (((p.log_before r le_rfl (h.trans_lt hr)).trans (r.logPoint_mono h)).trans ht.1)
  refine ⟨hp.le,⟨(p.log_before r hp.le hr).trans ht.1,?_⟩,fun l hl =>
    le_antisymm (r.clock_before p (hl.trans hj) (hl.trans_lt hp))
      (p.clock_before r (hl.trans hp.le) (hl.trans_lt hr))⟩
  rcases eq_or_lt_of_le (show j+1 ≤ p.k from hp) with h|h
  · rw [h]
    exact hv.le
  exact ht.2.trans (r.log_before p hr h)

private theorem prefix_transfer {a b : Course (Space Ω) m}
    (h : Sync a b) (ha : y < a.r.logPoint a.r.k) (hb : y < b.r.logPoint b.r.k)
    (hu : Through b P y R) : Through a P y R := by
  intro i hi x hx hxy
  obtain ⟨hi',hx',he⟩ := strict_arc a.r b.r h.start hi hx (hxy.trans_lt ha) (hxy.trans_lt hb)
  have hh : heightAt a P i x = heightAt b P i x := by
    unfold heightAt courseField
    rw [h.symbol,h.phase i he]
  rw [hh,h.input]
  exact hu i hi' x hx' hxy

private theorem matching (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (hn : 0 < n) (hn' : 0 < n') (a b : RealAxis.HeatSymbol) (d e : Sample (Space Ω))
    (he : τ = τ') (hnn : n = n') (ha : a = b) (hd : d = e)
    (ht : ∀ l ≤ j, r.t l = p.t l) :
    VaryMass.phase r hn (m.rule W r a n) d j = VaryMass.phase p hn' (m.rule W p b n') e j := by
  subst τ' n' b e
  exact Sync.phases hn a d W m ht

namespace Gauge
variable (s : Gauge W φ m B N) (s' : Gauge W φ m B M) (x : State)

theorem rolling_sync (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) :
    Sync (s.rolling M x) (s'.sample x) := by
  let p := s.rollingPoint M x
  let b := record s'.pos x
  have hh (A : ℝ) (hp : 0 < A) (ha : A = M) :
      let d := record hp x
      d.i = b.i ∧ Readout.reference d = Readout.reference b ∧
        Seed.sample φ (Seed.copy W 0) B d.i d.c d.kinetic =
        Seed.sample φ (Seed.copy W 0) B b.i b.c b.kinetic := by
    subst A
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨hi,ha,hd⟩ := hh _ (s.pos.trans_le (le_max_left N M)) (max_eq_right hl)
  have hτ : s.startTime = micro (2+1) B b.i := by
    rw [startTime,micro,micro,record_length,b.size.length,he]
  have hn : (⌊N⌋₊:ℝ) = ⌊b.i.length⌋₊ := by rw [b.size.length,he]
  refine ⟨hi,hτ,ha,fun i ht => ?_⟩
  exact matching W m s.grid (s'.mesh x) s.rolling_good.2.1.1 (s'.start x).good.2.1.1
    (Readout.reference p) (Readout.reference b) (s.baseAt M x)
    (Seed.sample φ (Seed.copy W 0) B b.i b.c b.kinetic) hτ hn ha hd (j := i) ht

theorem through (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (hy : y < -β*M) :
    Through (s.rolling M x) P y R ↔ Through (s'.sample x) P y R := by
  have h := s.rolling_sync s' x hl he
  have h' : Sync (s'.sample x) (s.rolling M x) :=
    ⟨h.input.symm,h.start.symm,h.symbol.symm,
      fun i hi => (h.phase i (fun l h => (hi l h).symm)).symm⟩
  have hr : y < (s.rolling M x).r.logPoint (s.rolling M x).r.k := by
    rw [final_radius]
    exact hy.trans_le (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.setup.beta.le))
  have hp : y < (s'.sample x).r.logPoint (s'.sample x).r.k := by
    rw [final_radius]
    exact hy
  exact ⟨prefix_transfer h' hp hr,prefix_transfer h hr hp⟩

end Gauge
end Critical.Shield.Method.Vary
