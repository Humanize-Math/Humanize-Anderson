import PaperAlignment.SecantProfiles

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentGrowthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The terminal velocity bound is needed before building the terminal
projection. The propagation uses only the opening and a terminal *scalar*
upper bound. -/
theorem StripProfiles.terminal_bounds (h : StripProfiles μ₀ S a U Z K N δ)
    (hv : S.Valid a) (hg : Geometry S a U N (net (1/100) (Real.sqrt N)/N))
    (ht : S.time S.n - S.time 0 ≤ 6*N)
    (hf : ReadyMesh (1/100) (Real.sqrt N) K A N δ)
    (hk : Ample K) (hA : Meter.Trace.Near A) (hδ : 0 ≤ δ)
    (hc : Meter.Control d C) (hK : d ≤ K/4) (hH : H ≤ K)
    (h₁ : Meter.Close w₀ w₁ a U ((S.data μ₀ a U Z N).b 0)
      ((S.data μ₀ a U Z N).v 0) Z N d ε H)
    (hstop : N*Meter.primary μ₀ (S.d S.n) (S.t S.n) a ≤ K/4) :
    1/K ≤ N*Meter.primary μ₀ (S.d S.n) (S.t S.n) a ∧
    |N*Meter.velocity μ₀ (S.d S.n) (S.t S.n) a U (S.P S.n) (Z/N)| ≤ cap A K := by
  have hn := hf.fine.positive
  have ha : ‖a‖ ≤ Meter.radius := by
    have hh := Metric.mem_closedBall.mp h₁.model.2
    rwa [dist_zero_right] at hh
  have hm : ‖a‖ ≤ net (1/100) (Real.sqrt N)/N :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hg.size
  obtain ⟨hl,hi,hb⟩ := hf.rate hA hk ha hm hg.direction
  have hx : 1 ≤ K := by linarith only [hk.long]
  have h₀ : 2/K ≤ N*(S.data μ₀ a U Z N).b 0 := by
    apply le_trans _ h₁.model.1.1
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hx) hc.positive,one_mul]
    linarith only [hK,hc.positive]
  have ht' : S.time S.n - S.time 0 ≤ K*N := ht.trans
    (mul_le_mul_of_nonneg_right hk.long hn.le)
  have hc' : Meter.Trace.Growth.Cap S μ₀ a U Z N K (net (1/100) (Real.sqrt N)/N) A
      (N^(-δ)) h.E h.F h.G :=
    ⟨hA,hv,hg,h.profiles,h.total,hf.width,hx,hf.large,hf.wire,ha,hl,hi,hb,ht',h₀,
      hstop,h₁.size.trans hH⟩
  have hf' : S.Intervals μ₀ a U Z N (posted S μ₀ a U Z N A h.E) h.F h.G :=
    ⟨hc'.connected,h.switches⟩
  have hy : Meter.Trace.Growth.Account S μ₀ a U Z N K (net (1/100) (Real.sqrt N)/N)
      A (N^(-δ)) h.E h.F h.G :=
    ⟨hA,hv,hg,hc'.window hf',h.profiles,h.total,
      Real.rpow_le_one_of_one_le_of_nonpos hf.fine.large (neg_nonpos.mpr hδ)⟩
  have hb := hc'.controls hf' S.n le_rfl
  constructor
  · change 1/K ≤ N*(S.data μ₀ a U Z N).b S.n
    rw [div_le_iff₀ (zero_lt_one.trans_le hx)]
    have hh := (div_le_iff₀ hb.1).mp hb.2.1
    exact hh.trans_eq (by ring)
  change |N*(S.data μ₀ a U Z N).v S.n| ≤ _
  rw [abs_mul,abs_of_pos hn,mul_comm]
  apply (le_div_iff₀ hn).mp
  exact (le_add_of_nonneg_left (one_div_pos.mpr hn).le).trans (hy.uniform hf' le_rfl)

theorem StripProfiles.increase (h : StripProfiles μ₀ S a U Z K N δ)
    (hn : 0 < N) (hk : K ≤ D₀) :
    Nonempty (StripProfiles μ₀ S a U Z D₀ N δ) := by
  refine ⟨⟨h.E,h.F,h.G,h.profiles,h.switches,h.total.trans ?_⟩⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hk hn.le) (Real.rpow_nonneg hn.le _)) zero_le_two

#print axioms StripProfiles.terminal_bounds
end Gauge
end Critical.Shield.Method.Vary
