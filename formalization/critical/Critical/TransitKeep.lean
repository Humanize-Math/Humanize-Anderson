import Critical.TransitVariance
import Critical.AlarmAlignUniform
import Critical.AlarmAlignPrice

/-! Continuation on each physical gauge preserves the original
threshold if there is another successful central shot beyond it. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitKeepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem stopped_same {A : ℝ} (hr : 0 < R) (ha : 6*R ≤ A)
    (h : Through a P (a.r.logPoint a.r.k) R)
    (he : |terminalValue a P| ≤ R) : |reading a P R A| ≤ R := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (u : ℝ) (hu : u ∈ a.r.arc i) :
      |heightAt a P i u| < A*a.i.variance :=
    (h i hi u hu (hu.2.trans (a.r.log_terminal _))).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hr,ha]) a.i.variance_pos)
  have hs : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hh i hi.le,fun t ht _ => hh _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  rw [hs.reading_eq]
  change |Cap.clip R (terminalValue a P)| ≤ R
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp he).2,hr]),
    max_eq_right (by linarith only [(abs_le.mp he).1,hr])]
  exact he

variable {s} {f : ℝ → State}

theorem Works.retain {A : ℝ} (h : s.Works J R) (ha : 6*R ≤ A)
    (hc : ∀ x, Trajectory.Body.Safe β J N x →
      |2*Real.pi^2/(s.sample x).i.variance-N| ≤ N/40)
    (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β J N (f t))
    (h₀ : Through (s.sample (f 0)) P (-β*N) R)
    (hz : |terminalValue (s.sample (f 0)) P| ≤ 17/20*R)
    (hm : ∀ t ∈ Icc (0:ℝ) 1,
      Real.exp (-β*N)^2 * |s.mark (f t)-s.mark (f 0)| ≤ R/20/4*(s.sample (f t)).i.variance) :
    ∀ t ∈ Icc (0:ℝ) 1, |reading (s.sample (f t)) P R A| ≤ R := by
  have h₁ := h.extend hf hs h₀ (hz.trans (by linarith only [h.pos])) (fun t ht _ =>
    (hm _ ht).trans (mul_le_mul_of_nonneg_right (by linarith only [h.pos])
      (s.sample (f t)).i.variance_pos.le))
  intro t ht
  have hh := (h₁ t ht).1
  refine stopped_same h.pos ha (by rw [s.terminal]; exact hh) ?_
  have hstart := hs 0 (left_mem_Icc.mpr zero_le_one)
  have hnow := hs t ht
  unfold terminalValue at hz ⊢
  rw [s.terminal] at hz ⊢
  exact preserve (s.sample (f 0)).i.variance_pos (s.sample (f t)).i.variance_pos h.pos
    (hc _ hstart) (hc _ hnow) hz (h.scale _ hstart h₀) (h.scale _ hnow hh) (hm t ht)

theorem keep_all {A : ℝ} (hr : 0 < R) (ha : 6*R ≤ A)
    (hw : ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Works J R) :
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N) (f : ℝ → State),
      ContinuousOn f (Icc 0 1) →
      (∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β J N (f t)) →
      Through (s.sample (f 0)) P (-β*N) R →
      |terminalValue (s.sample (f 0)) P| ≤ 17/20*R →
      (∀ t ∈ Icc (0:ℝ) 1, |s.mark (f t)-s.mark (f 0)| ≤ 1) →
      |reading (s.sample (f 1)) P R A| ≤ R := by
  filter_upwards [hw,clock_narrow W φ q m,absorb q.beta (by positivity : 0 < R/20) 1]
    with N hn hc hu
  intro s f hf hs h₀ hz hm
  refine (hn s).retain ha (fun _ hx => hc s hx) hf hs h₀ hz ?_ 1 (right_mem_Icc.mpr zero_le_one)
  exact fun t ht => hu (record s.pos (f t)).size _ (hm t ht)

end Gauge
end Critical.Shield.Method.Vary
