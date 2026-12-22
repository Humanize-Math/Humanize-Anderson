import Critical.TangentQuarticPrefix
import Critical.TangentQuarticPrice
import Critical.TangentQuarticNet
import Critical.TangentQuarticMoment
import Critical.ContactEighthRange
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticPeaksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticPeaksProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Alarm.OffBall.Source
variable {e : TailRange} {rates : Contact.Rates}

theorem rare_peaks (h : PeelControl W₀ φ q m L B J rates e) (hσ : 0 < σ) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {t : ℝ} {j i : ℕ},
      a.i.length = M → AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      priorSafe a P j → nearCap a P (rates.height φ β J*a.i.variance)
        (coupling a.i.strength a.i.ε) j t → a.τ ≤ quarterTime t i →
      ∀ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y →
      ∀ x : UnitTorus, (supply P).real {z | Peak (y.rawKernel (le_refl (1/4:ℝ)) z) x
        (stepRadius t i) (M^2) (crossing M σ/4)} ≤ 1/M^11 := by
  obtain ⟨e',h'⟩ := prefix_points h
  obtain ⟨C,b,hC,hb,hk⟩ := Contact.eighth_range (Ω := Space Ω) q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨D,hD,hm⟩ := raw_modulus (Z:=Space Ω) q.beta
  filter_upwards [h' (1/b) (by positivity),point_cost e'.strength e'.rate hC hσ,
    (tendsto_roughThreshold_atTop_zero e'.f 4).eventually (ge_mem_nhds e'.top),
    eventually_ge_atTop (8:ℝ),eventually_ge_atTop (16*D),face_large q.beta] with M hp hn hz hM hd ht
  intro a t j i hma ha hf hs hc hi y hy x
  have hp' := hp hma ha hf hs hc hi y hy
  obtain ⟨U,hu,hv⟩ := prior_amplitude ha
    ((last_le a.r j (stepRadius t i^2)).trans hf.bound)
  obtain ⟨G,hG,_,ha'⟩ := ha.origin.represent j
  have hm' : 1 ≤ M := by linarith
  have hM' := zero_lt_one.trans_le hm'
  have hu' : 16*D/M^2 ≤ crossing M σ := by
    refine le_trans ?_ (crossing_lower hm' hσ)
    rw [div_le_div_iff₀ (by positivity) hM',one_mul,sq]
    exact mul_le_mul_of_nonneg_right hd hM'.le
  rw [← hma] at ht
  obtain ⟨G',hG',hh⟩ := record_channel ha hf ht
  have hw := step_small hh i
  have hj := hy.symbol.trans ha'
  have hfield z : ‖y.b.V z‖ ≤ U := by rw [hy.phase]; exact hv z
  exact peak_net hw.pos hw.unit hM hD hu' x (y.rawKernel (le_refl (1/4:ℝ)))
    (hm hw.pos hw.unit y hy.time)
    (point_charge hj hu hfield hw.pos hy.time hC hb (OffBall.Source.threshold e'.strength hm') hz
      (fun z => hk hw.pos hw.unit hw.pi hG y hj hy.time z (hy.ready z)) hp'
      (by unfold crossing; positivity) hn.1 hn.2)


end Critical.Shield.Spatial.Quartic
