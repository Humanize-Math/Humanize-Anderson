import PaperAlignment.PowerMicroObservation
import PaperAlignment.PowerMicroObserved

/-! The activation estimate uses only the faces up to the cell itself.
For later observations it is enough to use that one common prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 655000
set_option pp.deepTerms false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open scoped ContinuousMap
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Alarm.OffBall.Source
variable {Y : ℝ}

theorem seen_prefix {a : Course (Space Ω) m} {T : ℝ} (hi : Inward a P R T)
    (ht : Through a P Y R) (hj : j ≤ a.r.k) (hy : a.r.logPoint j ≤ Y) :
    withinCap a P (T*(coupling a.i.strength a.i.ε)^2) j ∧ priorSafe a P j := by
  have hh : Through a P (a.r.logPoint j) R :=
    fun k hk t h he => ht k hk t h (he.trans hy)
  have he := (hh.near (by linarith only [hi.large]) hi.gap
    (show Face a (a.r.logPoint j) j from ⟨hj,a.r.arc_left j⟩)).1
  exact ⟨he,hi.reliable.2 _ hj he⟩

theorem grid_prefix {x : State} {T : ℝ} (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P Y R) (hj : j ≤ s.grid.k) (hy : s.grid.logPoint j ≤ Y) :
    let a := s.sample x
    withinCap a P (T*(coupling a.i.strength a.i.ε)^2) j ∧ priorSafe a P j := by
  exact seen_prefix hi ht (by rw [← s.rolling_at_base x];exact hj)
    (by rw [← s.rolling_at_base x];exact hy)

theorem prefix_relaxed_price {a : Course (Space Ω) m}
    (ht : priorSafe a P (j+1)) (ha : Alarm.Regular a)
    (hj : j < a.r.k) (i : Fin (a.r.tiles j).n) :
    (supply P).real (a.site j i).relaxed ≤ Real.exp (-(β/2)*a.i.length) := by
  refine (ht j (Nat.lt_succ_self j) i).trans ?_
  change Seed.deviation (a.site j i).i (a.site j i).x (a.site j i).τ
    ((a.site j i).r.t ((a.site j i).j + 1)) ≤ _
  rw [← (a.site j i).price]
  have hl : β/3 ≤ (a.site j i).margin := (ha.margin _ hj).1
  have he : -(Alarm.rate (a.site j i).margin) ≤ -(β/2) := by
    unfold Alarm.rate
    linarith only [hl,q.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he a.i.length_pos.le)

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem prefix_observed {x : State} {rates : Contact.Rates}
    (hx : Trajectory.Body.Safe β J A x)
    (hi : Inward (s.sample x) P R (rates.height φ β J))
    (hf : Through (s.sample x) P Y R) (hj : j < s.grid.k) (hy : s.grid.logPoint (j+1) ≤ Y) :
    ObservedRecord W φ q m 2 B J rates (s.sample x) j := by
  obtain ⟨hc,hs⟩ := grid_prefix hi hf (show j+1 ≤ s.grid.k from hj) hy
  exact ⟨s.valid hx,fun i h => hs i (h.trans (Nat.lt_succ_self _)),hc⟩

theorem prefix_sample_price {x : State} {a : Course (Space Ω) m}
    (hbase : a = s.sample x) (hx : Trajectory.Body.Safe β J A x)
    (ht : priorSafe (s.sample x) P (j+1)) (hj : j < a.r.k) (i : Fin (a.r.tiles j).n) :
    (supply P).real (a.site j i).relaxed ≤ Real.exp (-(β/2)*A) := by
  subst a
  exact (prefix_relaxed_price ht (base_regular (x:=x) hx s) hj i).trans_eq
    (congrArg (fun t => Real.exp (-(β/2)*t)) (s.at_length x))

theorem prefix_expanded_price {x : State} (h : s.Room (-A,x,0)) {R T : ℝ}
    (hx : Trajectory.Body.Safe β J A x) (hi : Inward (s.sample x) P R T)
    (ht : Through (s.sample x) P Y R) (hj : j < s.grid.k) (hy : s.grid.logPoint (j+1) ≤ Y) (i : Fin (s.grid.tiles j).n) :
    (ν₀).real (broaden (s.potentialAt j (-A,x,0)) (h.alarmCell j i) (s.grid.t (j+1)) (gateWidth m)) ≤
      Real.exp (-(β/2)*A) := by
  have hL : h.data.i.length = A := by rw [data,record_length];simp
  refine (expanded_mask h hL hj i).trans ?_
  have hbase : s.fixedCourse h.pos x = s.sample x := by
    have hg (M : ℝ) (hp : 0 < M) (he : M = A) :
        s.fixedCourse hp x = s.sample x := by subst M; exact s.fixed_at_base x
    exact hg _ h.pos (neg_neg A)
  have hp := (grid_prefix hi ht (show j+1 ≤ s.grid.k from hj) hy).2
  exact prefix_sample_price (s:=s) (x:=x) (a:=s.fixedCourse h.pos x) (P:=P) (A:=A) (j:=j)
    hbase hx hp hj i
end Critical.Shield.Method.Vary.Gauge.Room
end
