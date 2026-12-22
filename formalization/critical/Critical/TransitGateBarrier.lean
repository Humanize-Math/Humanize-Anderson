import Critical.TransitGateWindow
import Critical.TransitBandGauge
import Critical.TransitKeep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateBarrierInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



private theorem gate_refine {u v d b c μ ν : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 80 ≤ R) (hcomp : u ≤ 53/50*v) (hcharge : d^2 ≤ v)
    (h₀ : |b| ≤ R/3) (hm : |ν-μ| ≤ 1) (ha : |b-d^2*μ/u| ≤ R/60)
    (hc : |c-d^2*ν/v| ≤ R/60) : |c| < 21/50*R := by
  have hh : |d^2*μ| ≤ (R/3+R/60)*u := by
    rw [← div_le_iff₀ hu,← abs_of_pos hu,← abs_div]
    rw [abs_sub_comm] at ha
    linarith only [h₀,ha,abs_sub_abs_le_abs_sub (d^2*μ/u) b]
  have hw : |d^2*ν-d^2*μ| ≤ v := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hm).trans hcharge
  have hν : |d^2*ν/v| < (21/50*R-R/60) := by
    rw [abs_div,abs_of_pos hv,div_lt_iff₀ hv]
    linarith only [abs_sub_abs_le_abs_sub (d^2*ν) (d^2*μ),hw,hh,hv,
      mul_le_mul_of_nonneg_left hcomp (by linarith only [hr] : 0 ≤ R),
      mul_le_mul_of_nonneg_right hr hv.le]
  linarith only [hc,hν,abs_sub_abs_le_abs_sub c (d^2*ν/v)]

namespace Gauge
variable {w : Gauge W φ m B N}

/-- Continuation at the first successful stop. A single bound on the
physical shift is used only while the stopped value is in the smaller
interval. The physical observable need not be continuous outside it. -/
theorem gate_unbroken (h : w.Works J R) (hr : 80 ≤ R) (hw : w.Ridge J R A)
    (hc : ∀ x, Trajectory.Body.Safe β J N x →
      |2*Real.pi^2/(w.sample x).i.variance-N| ≤ N/40)
    (hcharge : ∀ x, Trajectory.Body.Safe β J N x →
      Real.exp (-β*N)^2 ≤ (w.sample x).i.variance)
    {f : ℝ → State} (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β J N (f t))
    (h₀ : |w.stopped R A (f 0)| ≤ R/3)
    (hstep : ∀ t ∈ Icc (0:ℝ) 1, |w.stopped R A (f t)| ≤ 21/50*R →
      |w.mark (f t)-w.mark (f 0)| ≤ 1) :
    |w.stopped R A (f 1)| ≤ 21/50*R := by
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hu : |w.stopped R A (f t)| ≤ 21/50*R) :=
    h.at_signal (hs _ ht) (retained (w.valid (hs t ht)) hw.positive hw.gap
      (hw.radial _ (hs t ht)) (show |w.stopped R A (f t)| ≤ R by linarith only [hr,hu]))
  by_contra! hbad
  have hbase := hs 0 (left_mem_Icc.mpr zero_le_one)
  have he : |w.stopped R A (f 0)| ≤ 21/50*R := by linarith only [hr,h₀]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one (hw.stopped_cont hf hs).abs
    (show (21/50*R) ∈ Icc |w.stopped R A (f 0)| |w.stopped R A (f 1)| from ⟨he,hbad.le⟩)
  change |w.stopped R A (f t)| = 21/50*R at ht'
  have hu := (w.sample (f 0)).i.variance_pos
  have hv := (w.sample (f t)).i.variance_pos
  exact (gate_refine hu hv hr (compare_narrow hu hv (hc _ hbase) (hc _ (hs _ ht)))
    (hcharge _ (hs _ ht)) h₀ (hstep t ht ht'.le) (hi _ (left_mem_Icc.mpr zero_le_one) he)
    (hi _ ht ht'.le)).ne ht'

theorem target_of_small (h : w.Works J R) (hw : w.Ridge J R A)
    (hx : Trajectory.Body.Safe β J N x) (hsmall : |w.stopped R A x| ≤ 21/50*R) :
    GateTarget β N R (w.mark x) ∧ priorSafe (w.sample x) P (w.sample x).r.k ∧
      Margin (w.sample x) P (-β*N) R := by
  have ht : Interior (w.sample x) P R (w.stopped R A x) :=
    retained (w.valid hx) hw.positive hw.gap (hw.radial _ hx)
    (show |w.stopped R A x| ≤ R by linarith only [hsmall,h.pos])
  have ha := h.at_signal hx ht
  have hp := (w.sample x).i.variance_pos
  obtain ⟨_,hs⟩ := h.inward x hx
  refine ⟨⟨_,hp,h.clock x hx,?_⟩,ht.trusted,hs.margin
    (fun _ hi _ he _ => (ht.bound _ hi _ he).le) (w.final_face x) ?_⟩
  · rw [← div_le_iff₀ hp,← abs_of_pos hp,← abs_div]
    rw [abs_sub_comm] at ha
    linarith only [ha,hsmall,h.pos,abs_sub_abs_le_abs_sub
      (Real.exp (-β*N)^2*w.mark x/(w.sample x).i.variance) (w.stopped R A x)]
  · rw [ht.actual,terminalValue,w.terminal] at hsmall
    linarith only [hsmall,h.pos]

end Gauge
end Critical.Shield.Method.Vary

