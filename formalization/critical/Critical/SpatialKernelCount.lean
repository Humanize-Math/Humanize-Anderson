import Critical.SpatialKernelPrices
import Critical.SpatialScarcity

/-! Derivation of the spatial count from conditional quarter-kernel
estimates and the actual off-ball exclusion for mask cells. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}

def PeaksControlled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) : Prop :=
  ∀ D d : ℝ, 0 < D → 0 < d → ∃ κ > 0, ∀ᶠ M : ℝ in atTop,
    ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
    a.i.length = M → AdmissibleRecord W φ q m L B J a → Face a t j → priorSafe a P j →
      nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      QuietPeaks W φ a j t D d κ

theorem scarce_at (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (family : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K)
    (hpeak : PeaksControlled Wn φ m L B J (rates.height φ β J)) :
    ScarceAt Wn φ m L B J (rates.height φ β J) := by
  obtain ⟨A,C,c,hA,hC,hc',hmodel⟩ := represented Wn φ m family.profiles L B
  refine ⟨c/2,half_pos hc',?_⟩
  intro b γ d R hb' hγ hγ' hd _ hR
  have hp := zero_lt_one.trans_le hR
  obtain ⟨H,_,hflag⟩ := flagged_at h hl hb family hc hT hh hk hK hk' hp
  obtain ⟨D,δ,Q,hD,hδ,henv⟩ := peak_packets (Wn := Wn) (φ := φ) (m := m)
    hA hC hc' hb' hγ hγ' hd hp
  obtain ⟨κ,hκ,hquiet⟩ := hpeak D δ hD hδ
  obtain ⟨n,hn⟩ := steps_separate Q hκ
  refine ⟨H + limitCount n κ,?_⟩
  filter_upwards [hmodel,hflag,hquiet,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (separationCount κ:ℝ)] with M h₁ h₂ h₃ hm hm'
  intro a j t he ha hf hsafe hcap
  obtain ⟨hv,hb'⟩ := scales ha
  have hg := henv (fun _ hτ => h₁ (hv.trans he) ha hf hτ) (h₃ he ha hf hsafe hcap)
  exact rare_pair (hm.trans_eq he.symm) (h₂ he ha hf hsafe hcap.1)
    (hg.few (face_nonpos hf) hb' (hm.trans_eq he.symm) hκ
      (hm'.trans_eq he.symm) (fun _ _ _ a => a.1) (hn t))
end Critical.Shield.Spatial
