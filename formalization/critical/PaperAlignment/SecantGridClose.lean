import PaperAlignment.SecantFirst

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantGridCloseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

theorem SecantOpening.grid_close (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hn : 1 ≤ N)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hw : 0 < arcSize N p z k)
    (hf : v.Line (secantPath p z c k i) r (secantSlope p z k i r))
    (hd : cellMassSpeed L N J (arcSize N p z k/N) (secantPath p z c k i) r)
    (hm : ‖arcMatrix p z k i r - chordAnchor p z k i‖ ≤ (L^4)⁻¹)
    (hD : 65 ≤ D₀) (hH : 1280001 ≤ H) (hε : ε ≤ 1) (he : arcFee N ≤ ε)
    {M I : ℝ} (hb : Meter.Regular (v.gridPhase 0 ∘ secantPath p z c k i)
      (v.grid.t 0) (chordAnchor p z k i) M I C)
    {Q : (ℕ → Ω) → UnitTorusOperator}
    (hp : Meter.Mark Q)
    (hq : ∀ᵐ u ∂law₀, HasDerivAt (fun t => Meter.reaction
      (v.gridPhase 0 (secantPath p z c k i t)) (v.grid.t 0) (chordAnchor p z k i) u) (Q u) r) :

    let a := chordAnchor p z k i
    let d := v.gridPhase 0 (secantPath p z c k i r)
    let F := Meter.chordBare N p z k i
    let U := secantDirection N p z k
    let Z := arcSize N p z k
    Meter.Close (F r) (deriv F r) a U (Meter.primary law₀ d (v.grid.t 0) a)
      (Meter.velocity law₀ d (v.grid.t 0) a U Q (Z/N)) Z N D₀ ε H := by
  have ht := o.tests h w hx hz hi hr hn hl hu hw hf hd hq
  have hh := zero_lt_one.trans_le hn
  have hc := ht.gap (Hs := M) hf.domain hf.lip hr hf.smooth
    ((show ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hr.1 hr.2).mono fun u h₀ =>
      ⟨h.grid_frame o.small hi h₀ 0,(hb.safe u h₀).origin⟩) hf.mass hf.clamp hp hq
  have hg := ((hf.smooth.pow 2).const_mul N).prodMk (arcMatrix_derivative hh hw i r)
  have e := Chord.safe_ends hx hz v.pos
  have hr' := Ioo_subset_Icc_self hr
  have h₀ := (first_range hh hl hu (hf.domain _ hr')).2
  obtain ⟨hs,h₁,h₂⟩ := arcFee_prices hn hl he hε hH
  refine Meter.bare_close hh hw hc h₁ ?_ ?_ ?_
    ((secantDirection_bound hh p z k).trans (by linarith only [hH])) (hm.trans hs) ?_ ?_
  · rw [show deriv (Meter.chordBare N p z k i) r = _ from hg.deriv]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,
      show (secantPath p z c k i r).2.1 = Chord.couplingAt p z (segmentAt k i r) from rfl]
    field_simp
    ring
  · rw [show deriv (Meter.chordBare N p z k i) r = _ from hg.deriv]
  · rw [abs_mul,abs_of_pos hh,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 from by norm_num)]
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left ht.strength (by norm_num : (0:ℝ) ≤ 2)) ht.slope
        (abs_nonneg _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.positive.le)) hh.le) ε) ?_
    linarith only [h₂]
  · exact first_box hD h₀ (by rw [sub_eq_zero.mpr (by rfl),abs_zero]; exact zero_le_one)
      ((e.matrix_close (segment_mem hi hr')).trans o.rates.range)
  refine first_box hD h₀ ?_ ((chord_node e hi).trans o.rates.range)
  rw [← mul_sub,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hc) hh.le).trans (h₁.trans hε)


end Gauge
end Critical.Shield.Method.Vary
