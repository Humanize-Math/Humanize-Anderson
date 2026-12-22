import Critical.SpatialScarcity
import Critical.SpatialTotalMaskPackets

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalScarcityF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalScarcityP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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

variable {ζ₀ : Depth}

theorem flagged_at (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hc : Clipping Wn φ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) (hR : 0 < R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ M in atTop,
      ∀ {a : Course (Space Ω) m} {j : ℕ} {T : ℝ}, a.i.length = M →
      AdmissibleRecord Wn φ q m L B J a → Face a T j → priorSafe a P j →
      withinCap a P (rates.height φ β J*a.i.variance) j →
      Few (supply P) (flagged a Wn j T R) (ζ₀.val*a.i.length) H := by
  obtain ⟨D,hd,hs⟩ := sites Wn φ m d.profiles hl hb
  obtain ⟨κ,hκ,hq⟩ := quiet_masks h hl hb d hc hT hh hk hK hk'
  obtain ⟨n,hn⟩ := steps_separate ((D+R+3)*Real.sqrt R) (aperture_pos hκ)
  refine ⟨limitCount n (κ/2/ζ₀.val),by unfold limitCount; positivity,?_⟩
  filter_upwards [hs,hq,mask_budget (ζ₀:=ζ₀) (Ω := Ω) q R hκ,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (separationCount (κ/2/ζ₀.val):ℝ)] with M h₁ h₂ h₃ hm hm'
  intro a j T he ha hf hp hw
  obtain ⟨hv,hb'⟩ := scales ha
  have hg := mask_packets hf.bound hR hd hκ (h₁ (hv.trans he) ha.origin)
    (h₂ he ha j hf.bound hp hw) (h₃ he (a.i.length_pos.le.trans_eq hv.symm) (hv.trans he).le) T
  exact hg.few (face_nonpos hf) hb' (hm.trans_eq he.symm) (half_pos hκ)
    (hm'.trans_eq he.symm) (fun _ _ _ a => a.1) (hn T)

end Critical.Shield.Spatial.Deep

