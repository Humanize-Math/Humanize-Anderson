import Critical.AlarmAlignTube
import Critical.AlarmAlignMeasure
import Critical.AlarmAlignMath

/-! Continuation of the exact fixed-reference mean on a fixed
physical length. On the whole reached part the true scaled scalar
has a strictly smaller cap than the continuation test. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}



variable {R : ℝ} {a : Course (Space Ω) m}

/-- Estimates that hold simultaneously for all admissible points,
including points selected after observing the physical mean. -/
structure Works (J R : ℝ) : Prop where
  pos : 0 < R
  inward : ∀ x, Trajectory.Body.Safe β J N x →
    ∃ A, Inward (s.sample x) P R A
  clock : ∀ x, Trajectory.Body.Safe β J N x →
    |2*Real.pi^2/(s.sample x).i.variance-N| ≤ N/8
  scale : ∀ x, Trajectory.Body.Safe β J N x → Through (s.sample x) P (-β*N) R →
    |heightAt (s.sample x) P (s.sample x).r.k (-β*N) - Real.exp (-β*N)^2*s.mark x| ≤
      R/60*(s.sample x).i.variance

theorem terminal_small (hR : 0 < R)
    (h : Through a P (a.r.logPoint a.r.k) R)
    (he : |terminalValue a P| ≤ 2*R) : Half.Small P (2*R) a := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (u : ℝ) (hu : u ∈ a.r.arc i) :
      |heightAt a P i u| < 4*(2*R)*a.i.variance :=
    (h i hi u hu (hu.2.trans (a.r.log_terminal _))).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hR]) a.i.variance_pos)
  have hs : Stop a P (4*(2*R)*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hh i hi.le,fun t ht _ => hh _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  unfold Half.Small
  rw [hs.reading_eq]
  change |Cap.clip (2*R) (terminalValue a P)| ≤ 2*R
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp he).2,hR]),
    max_eq_right (by linarith only [(abs_le.mp he).1,hR])]
  exact he

variable {s} {f : ℝ → State}

theorem Works.extend (h : s.Works J R)
    (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β J N (f t))
    (h₀ : Through (s.sample (f 0)) P (-β*N) R)
    (hz : |terminalValue (s.sample (f 0)) P| ≤ R)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, (∀ a ∈ Icc 0 t, Through (s.sample (f a)) P (-β*N) R) →
      Real.exp (-β*N)^2 * |s.mark (f t)-s.mark (f 0)| ≤ R/4*(s.sample (f t)).i.variance) :
    ∀ t ∈ Icc (0:ℝ) 1, Through (s.sample (f t)) P (-β*N) R ∧
      Half.Small P (2*R) (s.sample (f t)) := by
  let U a := Through (s.sample (f a)) P (-β*N) R
  have hu := hs 0 (left_mem_Icc.mpr zero_le_one)
  have hstep (t) (ht : t ∈ Icc (0:ℝ) 1) (hpre : ∀ a ∈ Icc 0 t, U a) :
      |terminalValue (s.sample (f t)) P| ≤ 2*R := by
    have hh := hpre t (right_mem_Icc.mpr ht.1)
    have hbase := hz
    unfold terminalValue at hbase ⊢
    rw [s.terminal] at hbase ⊢
    exact close_mean (s.sample (f 0)).i.variance_pos (s.sample (f t)).i.variance_pos h.pos
      (h.clock _ hu) (h.clock _ (hs _ ht)) hbase (h.scale _ hu h₀)
      (h.scale _ (hs _ ht) hh) (hm t ht hpre)
  have hall : ∀ t ∈ Icc (0:ℝ) 1, U t := by
    refine s.fixed_barrier h.pos hf hs h₀ ?_
    intro t ht hpre
    obtain ⟨_,hin⟩ := h.inward _ (hs _ ht)
    apply hin.margin (hpre t (right_mem_Icc.mpr ht.1)) (s.final_face (f t))
    have hh := hstep t ht hpre
    unfold terminalValue at hh
    rw [s.terminal] at hh
    exact hh.trans (by linarith only [h.pos])
  intro t ht
  refine ⟨hall t ht,?_⟩
  apply terminal_small h.pos
  · rw [s.terminal]
    exact hall t ht
  exact hstep t ht fun a ha => hall a ⟨ha.1,ha.2.trans ht.2⟩

end Gauge
end Critical.Shield.Method.Vary
