import Critical.TransitScanMesh
import Critical.TransitMark

/-! Recover the exact physical sample used by a return at an interior vertex. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitScanRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

variable {β N M R A H L B J : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath

open Trajectory.Chart

variable {rates : Contact.Rates}

theorem recovered_point {a : Record.Point N 2} {b : Record.Point M 2}
    (hi : a.i = b.i) (hc : a.c = b.c) (hg : a.G = b.G)
    (h : ActivePoint φ W q m B J rates a) :
    ActivePoint φ W q m B J rates b := by
  have he : N = M := a.size.length.symm.trans ((congrArg Cutoff.length hi).trans b.size.length)
  subst M
  have he' : a = b := by
    cases a
    cases b
    congr
  exact he' ▸ h

theorem interior_launch {v : Chart} {i : Cutoff} {x : ℝ} {j : ℕ} (hl : v.L = 2) (hj : j < i.last)
    (h : v.Launches φ W q m i x j B J rates) :
    ActivePoint φ W q m B J rates ((v.record i x j).point j 2 (by norm_num)) := by
  obtain ⟨N,a,hi,hc,hg,_,ha⟩ := h
  rw [cutoffAt,if_pos hj] at hi
  rw [if_pos hj] at hc
  rw [matrixAt,if_pos hj] at hg
  refine recovered_point (a:=a) ?_ ?_ ?_ ha
  · exact hi
  · unfold Chart.point at hc
    have he (t : ℝ) (ht : 0 ≤ t) (h : t = 2) :
        ((v.record i x j).point j t ht).c = ((v.record i x j).point j 2 (by norm_num)).c := by
      subst t
      rfl
    exact hc.trans (he _ v.hL hl)
  · exact hg

def JumpTest (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {a : Course (Space Ω) m} {J : ℝ}, a.i.length = N →
    AdmissibleRecord W φ q m 2 B J a →
    ∀ j < a.r.k, priorSafe a P (j+1) → a.r.StepBound (heightAt a P) j a.i.variance

theorem Gauge.scan_reading {k : ℕ} {D : ℝ} (s : Gauge W φ m B N) {x : State}
    (hr : 0 < R) (hH : rates.height φ (β/2/2) D + 1 ≤ R) (ha : 6*R ≤ A)
    (ctrl : Control W φ m 2 B J R A k) (hm : M = N) (hk : scale k ≤ M)
    (hj : JumpTest W φ m B M) (hs : Trajectory.Body.Safe β J M x)
    (hp : 0 < M) (h : ActivePoint φ W q.half.half m.half.half B D rates (record hp x)) :
    |reading (s.sample x) P R A| ≤ R := by
  subst M
  have hv := s.valid hs
  exact reading_from_open hv hr hH ha (ctrl _ (hk.trans_eq (s.at_length x).symm) hv)
    (s.active_prefix h) (hj (s.at_length x) hv)

end Critical.Shield.Method.Vary
