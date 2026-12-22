import PaperAlignment.CommonSegmentGrowth
import PaperAlignment.SecantOrbitSite
import Critical.TransitArcClockScalar
import Critical.TransitArcClockStart

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentClockFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

variable {M : ℝ}

theorem secant_root_windows (hb : 0 < β) :
    ∀ᶠ L in atTop, RootWindow β (Chord.allowance L) L := by
  have h₀ : root 0 = 1 := by
    unfold root
    rw [show G (0,0,(0:Lifts.MatrixData)) = 1 by ext i k; simp [G],
      Matrix.det_one,Real.sqrt_one]
  have hw : {a | root a < 1+β/100} ∈ 𝓝 (0:Lifts.MatrixData) :=
    root_cont.continuousAt.preimage_mem_nhds (gt_mem_nhds (by rw [h₀]; linarith only [hb]))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hw
  have hf : Tendsto (fun M : ℝ => 1/Real.sqrt M) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      tendsto_id.inv_tendsto_atTop.sqrt
  filter_upwards [hf.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℝ)] with M hM hm a ha
  rw [Chord.allowance_norm hm] at ha
  exact le_of_lt (he (show a ∈ Metric.ball 0 ε by
    rw [Metric.mem_ball,dist_zero_right]; exact ha.trans_lt hM))

theorem RootWindow.upper_chord (h : RootWindow β M L) (hb : 0 < β) (hu : β ≤ 1)
    (e : Chord.Ends β M L p z) (ht : r ∈ Icc (0:ℝ) 1) :
    L*(Chord.couplingAt p z r)^2 ≤ 2*Real.pi^2*(1+β/16) := by
  have hp := e.pos
  have hh := e.time_close ht
  have hh' : (1-2*β/1000)*L ≤ Chord.clockAt p z r :=
    (le_div_iff₀ hp).mp (by linarith only [(abs_le.mp hh).1])
  have hy : 0 < Chord.clockAt p z r := (by positivity : 0 < 3/4*L).trans_le (clock_range hu hp hh).1
  have ht' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 1+β/16 by positivity)
  have he : 1+β/100 ≤ (1+β/16)*(1-2*β/1000) := by
    nlinarith only [hb,mul_le_mul_of_nonneg_left hu hb.le]
  have hj : L*root (Chord.mat p z r) ≤ (1+β/16)*Chord.clockAt p z r := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ((h _ (e.matrix_close ht)).trans he) hp.le).trans
      ((le_of_eq (mul_assoc _ _ _)).trans ht')
  have ha : 0 ≤ root (Chord.mat p z r) := Real.sqrt_nonneg _
  rw [Chord.couplingAt,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hy]
  linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg Real.pi)]

theorem strip_clock_duration (hB : 0 < B) (hy : y ≤ -β*L)
    (h : 1+Real.log (8*(2+1+B+1))/2 ≤ β*L/4)
    (p z : State) (c : ℝ → ℝ) (k i : ℕ) (u : ℝ) :
    let S := v.stripTable y p z c k i u
    S.time S.n - S.time 0 ≤ (1-3*β/4)*L := by
  simp only [stripTable,stopLog,if_neg (Nat.not_succ_le_self _),if_pos (Nat.zero_le _)]
  linarith only [v.grid_origin hB,h,hy]

theorem StripProfiles.scalar_terminal
    (h : StripProfiles μ₀ S a U Z K N δ)
    (hv : S.Valid a) (hg : Geometry S a U N (net (1/100) (Real.sqrt N)/N))
    (hf : ReadyMesh (1/100) (Real.sqrt N) K A N δ)
    (hA : Meter.Trace.Near A) (ha : ‖a‖ ≤ Meter.radius)
    (hc : Meter.Trace.wireCost none*(net (1/100) (Real.sqrt N)/N) ≤ (β/8)/(2*Real.pi^2))
    (hk : K*N^(-δ) ≤ β/1000)
    (ht : S.time S.n-S.time 0 ≤ (1-3*β/4)*L)
    (hb : 0 < β) (hu : β ≤ 1) (hl : N ≤ L) (hM : L ≤ 2*N)
    {g : ℝ} (h₁ : 2 ≤ N*g^2) (h₂ : L*g^2 ≤ 2*Real.pi^2*(1+β/16))
    (h₃ : |N*g^2-N*(S.data μ₀ a U Z N).b 0| ≤ β/1000) :
    N*Meter.primary μ₀ (S.d S.n) (S.t S.n) a ∈ Icc (1:ℝ) (256/β) := by
  have h₀ : S.Intervals μ₀ a U Z N (posted S μ₀ a U Z N A h.E) h.F h.G := by
    refine ⟨?_,h.switches⟩
    intro l hl'
    obtain ⟨_,hs'⟩ := hv.start l hl'.le
    obtain ⟨_,ht⟩ := hv.stop l hl'
    exact (h.profiles l hl').bound hs'.origin ht (hv.marked l hl'.le)
      (hv.order (Nat.le_succ l)) ((Meter.Trace.radius_order (hv.order hl')).trans hg.edge)
        ha hA
  exact clock_bounds hv hg h.profiles h₀ hf.wire hc h.total hk ht hb hu hl hM h₁ h₂ h₃

#print axioms StripProfiles.scalar_terminal
end Gauge
end Critical.Shield.Method.Vary
