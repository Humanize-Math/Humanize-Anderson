import PaperAlignment.CommonSegmentCosts
import PaperAlignment.CommonSegmentConstruction

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSegmentTestedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def OrbitWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ Q ≥ (0:ℝ), ∀ᶠ N in atTop,
    ∀ {L : ℝ}, N ≤ L → L ≤ 2*N →
      ∀ v : Gauge W φ m B L, Nonempty (OrbitRange v (-N/100) N J R δ ξ Q)

def OrbitSecants (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), 2*ξ+δ ≤ ε → ∀ Q ≥ (0:ℝ), ∀ᶠ K in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
        v.OrbitProfiles J R T p z N Q K δ →
        v.secantError N p z b ≤
          C*N^(-δ)*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) + Real.exp (-(1/400)*N)

theorem orbit_secants (family : Family m) (norms : Collar.normalized m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B)
    (hfirst : MeasuredSecants W φ m B) (hw : OrbitWindows W φ m B δ ξ)
    (hξ : 0 < ξ) (hpos : 0 < δ) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2) :
    OrbitSecants W φ m B δ ξ := by
  let d := max 65 (256/β)
  let D₀ := max (2*d) Meter.shellConstant
  have hd₁ : 65 ≤ d := le_max_left _ _
  have hd₂ : 256/β ≤ d := le_max_right _ _
  have hD₁ : 2*d ≤ D₀ := le_max_left _ _
  have hD₂ : Meter.shellConstant ≤ D₀ := le_max_right _ _
  obtain ⟨C,hC⟩ := Meter.control_exists (show 0 < d by linarith only [hd₁])
  obtain ⟨C',hC'⟩ := Meter.control_exists (show 0 < D₀ by linarith only [hD₁,hd₁])
  obtain ⟨A₀,hA₀⟩ := Meter.Trace.nearby
  have ha : ∀ᶠ K in atTop, Ample K := by
    filter_upwards [eventually_ge_atTop (6:ℝ),eventually_ge_atTop (20*I₀),
      eventually_ge_atTop (1/(4*I₀))] with K h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  filter_upwards [chord_strips W φ m family norms hh hb (by linarith only [q.beta,hδ]) hu hc hc',
    hw,hfirst] with R hR hr h₁
  filter_upwards [hR,h₁] with T ht h₂
  filter_upwards [ht,hr,h₂,eventually_gt_atTop (800:ℝ),eventually_ge_atTop T]
    with J ⟨A,hA⟩ hwin h₃ hJ hT ε he h₀ Q hQ
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hA
  filter_upwards [ha,eventually_ge_atTop (1280001:ℝ),eventually_ge_atTop (4*d)] with K₀ hk₀ hH hsmall
  obtain ⟨K,hK,h₄,h₅⟩ := (ha.and ((eventually_ge_atTop K₀).and (eventually_ge_atTop (cap A₀ K₀)))).exists
  have hcost := orbit_chord_costs W φ m B hb hξ hpos hd hx hk₀ hA₀ hC hd₁ hd₂ hD₁ hD₂
    le_rfl hH (by linarith only [hsmall]) h₄ h₅ hK h₀
  let C₀ := max 1 (2 * lineCost C' D₀ K)
  refine ⟨C₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₃ ε he,chord_measure_size q.beta he,hwin Q hQ,hcost,
    secant_openings W φ m hb hJ hT,eventually_ge_atTop L₀,eventually_gt_atTop (0:ℝ)]
    with N hf hsize ho htest hs hL₀ hN L v hl ht b p z hp hz hprofile
  have w := hL L (hL₀.trans hl) v
  obtain ⟨_,hm⟩ := hsize hl
  obtain ⟨h₁,h₂⟩ := v.site_shot hb hu hl ht
  have h₄ := htest hl ht (ho hl ht v).some w (hs v hl ht) ⟨h₁,h₂⟩
    (hm p b hp.1.small hp.2.2) hp hz hprofile
  refine ((hf v hl ht).2.2 C' K δ D₀ ξ hC' h₀ (by linarith only [hK.long])
    hpos b p z hp hz h₄).trans (add_le_add ?_ le_rfl)
  rw [←mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (by positivity)

#print axioms orbit_secants
end Gauge
end Critical.Shield.Method.Vary
