import PaperAlignment.FiniteAnchorPrices
import PaperAlignment.FiniteAnchorScalar
import PaperAlignment.FiniteAnchorFace
import PaperAlignment.FiniteAnchorProfile

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchorCompareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return

variable {tail : TailRange}

open Reset LinearFlow LinearFlow.Meter Reset.Comparison


def AnchorComparison (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {M : ℝ} (v : Gauge W φ m B M) {x z : State},
    N ≤ M → M ≤ 2*N → Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*M) R →
    (∀ i l, |G x i l - G z i l| ≤ 1/(⌊M⌋₊:ℝ)^4) →
    ∀ j < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc j →
      1/(8*N) ≤ Frozen.measuredVar (supply P) ((v.sample x).pre j) (-N/100) z ∧
      matrixCube (Frozen.measuredMatrix (supply P) ((v.sample x).pre j) (-N/100) z) (1/32) ∧
      |couplingClock (v.anchorReading x j (-N/100) z) -
        couplingClock (v.observedClock x j (-N/100))| ≤ H/N

theorem anchor_comparison (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hg : ∀ r : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N in atTop, AnchorComparison W φ m B J R N H := by
  obtain ⟨U,V,hu,hv,hp⟩ := anchor_prices W φ m B hβ d
  obtain ⟨X,hX⟩ := anchor_profile h hb hβ d
  let r := physicalRule W φ m B J R (le_max_left 1280 X) zero_lt_one zero_lt_one
  have hd := d₀_range.1
  refine ⟨(288*U+128*V)/d₀,by positivity,?_⟩
  filter_upwards [hp,hX (r:=r) (le_max_right _ _),hg r,eventually_ge_atTop (2:ℝ)]
    with N hp hx' hg' hn
  intro M v x z hm hu hx ht hz j hj ha
  obtain ⟨hx₀,ha₀,ha₁⟩ := hx' hg' v hm hu hx ht j hj ha
  obtain ⟨y,hy,hs,hP,hE,hF⟩ := anchor_solution hx hj ha
  obtain ⟨hQ,hV'⟩ := hp.2.2 v hm hx ⟨hj.le,ha⟩ hy hs hP (hF.le.trans ha₁) hz
  rw [hF] at hV'
  have he (i l) := hQ i l
  simp_rw [hE] at he
  have hw := anchor_scalar hn hx₀ ha₀ ha₁ hp.1 hp.2.1 he hV'
  rw [hy.phase,hy.time] at hw
  rw [anchorReading,Frozen.measuredClock,observed_identity]
  unfold observedVar at hw
  exact hw

end Gauge
end Critical.Shield.Method.Vary
