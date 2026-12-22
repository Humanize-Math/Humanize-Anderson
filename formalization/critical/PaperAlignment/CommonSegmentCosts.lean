import PaperAlignment.CommonSegmentComplete
import PaperAlignment.SecantStart
import PaperAlignment.SecantTested

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentCostsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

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



variable [StandardBorelSpace Ω] [Nonempty Ω]


variable {Q A₀ K₀ H₀ : ℝ}

/-- The two remaining inputs for a chord before closing the endpoint.
Each profile consists solely of the stepwise bounds and their total. -/
def OrbitProfiles (v : Gauge W φ m B L) (J R T : ℝ) (p z : State) (N Q K δ : ℝ) : Prop :=
  ∀ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c →
    let k := count N
    ∀ i < k,
      let a := chordAnchor p z k i
      let U := secantDirection N p z k
      let Z := arcSize N p z k
      (∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t-a‖ ≤ (L^4)⁻¹) →
      ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 →
        let S := v.stripTable (-N/100) p z c k i r
        (∀ j ≤ S.n, ∀ᵐ x ∂μ₀, HasDerivAt
          (fun u => Meter.reaction ((v.stripTable (-N/100) p z c k i u).d j) (S.t j) a x)
          (S.P j x) r) →
        0 < Z →
        v.OrbitSite (secantPath p z c k i) r (secantSlope p z k i r) (-N/100) N (Z/N) J R Q U ∧
        Nonempty (StripProfiles μ₀ S a U Z K N δ)

theorem secant_arc_fee (hd : δ < 1/200) :
    ∀ᶠ N in atTop, arcFee N ≤ N^(-(2*δ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by linarith only [hd] : (0:ℝ) < 1/100-2*δ)).eventually
      (eventually_ge_atTop (4803:ℝ))] with N hn h
  have hp := zero_lt_one.trans_le hn
  refine (arcFee_bound hn).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [← Real.rpow_add hp,add_comm (-(2*δ)),← sub_eq_add_neg]
  exact h

theorem secant_fee_window (C H : ℝ) (hk : 0 < K) (hd : 0 < δ) :
    ∀ᶠ N in atTop, C*(1+H)*N^(-(2*δ)) ≤ K*N^(-δ) := by
  have he := (tendsto_rpow_neg_atTop hd).const_mul (C*(1+H))
  rw [mul_zero] at he
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (ge_mem_nhds hk)] with N hn h
  rw [show -(2*δ) = -δ + -δ by ring,Real.rpow_add hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le _)

theorem orbit_chord_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hB : 0 < B) (hξ : 0 < ξ) (hδ : 0 < δ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2)
    (hk : Ample K₀) (hA : Meter.Trace.Near A₀)
    (hC : Meter.Control d C) (h₁ : 65 ≤ d) (h₂ : 256/β ≤ d)
    (h₃ : 2*d ≤ D₀) (h₄ : Meter.shellConstant ≤ D₀)
    (h₅ : 1280001 ≤ H₀) (h₆ : H₀ ≤ K₀) (h₇ : d ≤ K₀/4)
    (h₈ : K₀ ≤ K) (h₉ : cap A₀ K₀ ≤ K) (hK : Ample K)
    (hε : 2*ξ+δ ≤ ε) :
    ∀ᶠ N in atTop, ∀ {L J R T A Q : ℝ} {v : Gauge W φ m B L} {p z b : State},
    N ≤ L → L ≤ 2*N → OrbitRange v (-N/100) N J R δ ξ Q →
    v.ChordStrip J R A T → v.SecantOpening T N J →
    v.Observation (-N/100) → ‖kinetic b‖ ≤ β/1024 →
    p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    v.OrbitProfiles J R T p z N Q K₀ δ →
    v.ChordCosts J R T p z b N K δ D₀ ξ := by
  have hD₀ : 0 < D₀ := by linarith only [h₁,h₃]
  have hK₁ : 1 ≤ K := by linarith only [hK.long]
  filter_upwards [orbit_terminal_profile W φ m B hB hξ hδ hd hx hk hA,
    chord_fine K A₀ hδ (by linarith only [hd]),arc_margins hD₀ K hδ hξ,
    secant_arc_fee hd,secant_fee_window C K (zero_lt_one.trans_le hK₁) hδ]
    with N hclose hf hw hfee hprice L J R T A Q v p z b hl hu o w hstart ho hm hp hz h
  intro c hc k i hi a F Z U ha
  have hn := hf.fine.positive
  have hloc : ∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t-a‖ ≤ (L^4)⁻¹ := ha
  have hdist := chord_measured hp.2.2 hz.2.2 hi
  have h₀ : ‖a‖ ≤ 1/Real.sqrt N :=
    (chord_node (Chord.safe_ends hp.1 hz.1 v.pos) hi).trans
      ((Chord.allowance_norm v.pos).le.trans
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt hl)))
  by_cases hZ : 0 < Z
  · have hdone := hclose hC h₇ h₆ h₉ hl o hc w hp.1 hz.1 ho hi hZ hm hK₁ h₂ h₄
    filter_upwards [h c hc i hi hloc,hdone,
      hstart.start (y:=-N/100) hc w hp.1 hz.1 hi hf.fine.large hl hu hloc]
      with r htest hfin hopen hr g hder _
    obtain ⟨he,⟨hprof⟩⟩ := htest hr hder hZ
    have hε₀ := Real.rpow_le_one_of_one_le_of_nonpos hf.fine.large
      (neg_nonpos.mpr (mul_pos zero_lt_two hδ).le)
    have hinit := hopen hr hZ he.mass h₁ h₅ hε₀ hfee
    have hinit' := hopen hr hZ he.mass h₁ (h₅.trans (h₆.trans h₈)) hε₀ hfee
    obtain ⟨⟨hbands⟩,hF⟩ := hfin hr he (hloc r (Ioo_subset_Icc_self hr)) hinit hprof
    obtain ⟨hprof'⟩ := hprof.increase hn h₈
    have hv := hc.table_valid w hp.1 hz.1 hstart.small hi ho hr
    have hg := ho.geometry hf.fine hp.1 hz.1 hi hl c r
    refine ⟨hbands.cumulants hv (hc.strip_segment w hp.1 hz.1 hstart.small hi ho hm hr g.n) hw
      hf.fine.large hZ hdist h₀ (by linarith only [hξ,hε]) hδ.le hC h₃ le_rfl hF hprice,?_⟩
    exact hprof'.checks hv hg (ho.total hu) hf hK hA hδ.le hC
      (h₇.trans (div_le_div_of_nonneg_right h₈ (by norm_num))) le_rfl hinit' hF hprice
  exact Eventually.of_forall fun _ _ _ hZ' => (hZ hZ').elim

#print axioms orbit_chord_costs
end Gauge
end Critical.Shield.Method.Vary
