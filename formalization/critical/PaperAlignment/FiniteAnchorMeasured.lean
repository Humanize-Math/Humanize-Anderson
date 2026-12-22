import PaperAlignment.FiniteAnchorCompare
import PaperAlignment.FiniteAnchorBoth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchorMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



def MeasuredClocks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ 0 < C ∧ ∀ᶠ N in atTop,
    ∀ {L : ℝ} (s : Gauge W φ m B L) {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x → Through (s.sample x) P (-β*N) R →
        (∃ i < (s.sample x).r.k, -N/100 ∈ (s.sample x).r.arc i) ∧
        ∀ z : State, (∀ i l, |G x i l - G z i l| ≤ 1/(⌊L⌋₊:ℝ)^4) →
        ∀ j < (s.sample x).r.k, -N/100 ∈ (s.sample x).r.arc j →
          1/(8*N) ≤ Frozen.measuredVar (supply P) ((s.sample x).pre j) (-N/100) z ∧
          matrixCube (Frozen.measuredMatrix (supply P) ((s.sample x).pre j) (-N/100) z) (1/32) ∧
          |couplingClock (s.anchorReading x j (-N/100) z) - Real.log (1 / Real.exp (-N/100)) -
            (couplingClock (Trajectory.Body.clock x) - L +
              Trajectory.paperCoefficient φ (Trajectory.Chart.entries (G x)))| ≤ C * N^(-δ)

theorem measured_clocks (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m)
    (hg : ∀ r : Rules, ∀ᶠ N in atTop, Gain W φ m B J R (rates.height φ β J) N r)
    (hc : CappedClocks W φ m B J R) : MeasuredClocks W φ m B J R := by
  obtain ⟨H,hH,ha⟩ := anchor_comparison h hb hβ d hg
  obtain ⟨rates',K,δ,C,hδ,hd,hc⟩ := hc
  refine ⟨δ,|C|+1+H,hδ,hd,by positivity,?_⟩
  filter_upwards [hc,ha,anchor_same_faces h hb hβ d hg,eventually_ge_atTop (1:ℝ)]
    with N hc ha hf hn
  intro L s x hl hu hx ht
  have hy : -β*L ≤ -β*N := mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le)
  have ht' : Through (s.sample x) P (-β*L) R :=
    fun k hk t ht₀ h₀ => ht k hk t ht₀ (h₀.trans hy)
  obtain ⟨⟨p,hp,he⟩,hr⟩ := hc s hl hu hx ht
  obtain ⟨i,hi,hi',hv⟩ := p.actual hx
  have hp' := hr p hp
  rw [TreeData.clockDifference,hv,he] at hp'
  rw [he] at hi'
  refine ⟨⟨i,hi,hi'⟩,?_⟩
  intro z hz j hj hj'
  obtain ⟨hv',hm,h₁⟩ := ha s hl hu hx ht' hz j hj hj'
  refine ⟨hv',hm,?_⟩
  have h₂ := hf s hl hu hx ht' i hi j hj hi' hj'
  have hn' := zero_lt_one.trans_le hn
  have h₃ : 1/N ≤ N^(-δ) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hd])
  have h₄ : H/N ≤ H*N^(-δ) := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h₃ hH
  have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn'.le (-δ))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp hp',h₃,h₄,h₅]

end Gauge
end Critical.Shield.Method.Vary
