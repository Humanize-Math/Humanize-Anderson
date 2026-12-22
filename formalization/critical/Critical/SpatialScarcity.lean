import Critical.SpatialScarce
import Critical.SpatialMaskCount

/-! Uniform exceptional-scale counts apply at every physical
record, including the final truncated arc. -/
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

def ScarceAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ) : Prop :=
  ∃ γ₀ > (0:ℝ), ∀ b γ d K : ℝ, 0 < b → 0 < γ → γ ≤ γ₀ → 0 < d → d ≤ 1 → 1 ≤ K →
    ∃ H : ℝ, ∀ᶠ M : ℝ in atTop,
      ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → AdmissibleRecord W φ q m L B J a → Face a t j → priorSafe a P j →
      nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j t →
      Rare a W j t b γ d K H

theorem ScarceAt.scarce (h : ScarceAt Wn φ m 2 B J A) :
    Scarce Wn φ m B J A := by
  obtain ⟨γ₀,hγ₀,h⟩ := h
  refine ⟨γ₀,hγ₀,?_⟩
  intro b γ d K hb hγ hγ' hd hd' hK
  obtain ⟨H,h⟩ := h b γ d K hb hγ hγ' hd hd' hK
  refine ⟨H,?_⟩
  filter_upwards [h] with M hm
  intro s x j t hx
  exact hm (s.at_length x) (s.valid hx)

theorem scales (ha : AdmissibleRecord Wn φ q m L B J a) :
    a.N = a.i.length ∧ Real.exp (-6*a.i.length) ≤ a.τ := by
  obtain ⟨N,p,r,h,_,_,_,_,_,_,rfl⟩ := ha
  have he := Seed.micro_bottom h.hl h.hb h.bottom h.high
  exact ⟨p.size.length.symm,(congrArg (fun z : ℝ => Real.exp (-6*z)) p.size.length).le.trans he⟩

theorem flagged_at (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) (hR : 0 < R) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ M in atTop,
      ∀ {a : Course (Space Ω) m} {j : ℕ} {T : ℝ}, a.i.length = M →
      AdmissibleRecord Wn φ q m L B J a → Face a T j → priorSafe a P j →
      withinCap a P (rates.height φ β J*a.i.variance) j →
      Few (supply P) (flagged a Wn j T R) a.i.length H := by
  obtain ⟨D,hd,hs⟩ := sites Wn φ m d.profiles hl hb
  obtain ⟨κ,hκ,hq⟩ := quiet_masks h hl hb d hc hT hh hk hK hk'
  obtain ⟨n,hn⟩ := steps_separate ((D+R+3)*Real.sqrt R) (aperture_pos hκ)
  refine ⟨limitCount n (κ/2),by unfold limitCount; positivity,?_⟩
  filter_upwards [hs,hq,mask_budget (Ω := Ω) q R hκ,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (separationCount (κ/2):ℝ)] with M h₁ h₂ h₃ hm hm'
  intro a j T he ha hf hp hw
  obtain ⟨hv,hb'⟩ := scales ha
  have hg := mask_packets hf.bound hR hd hκ (h₁ (hv.trans he) ha.origin)
    (h₂ he ha j hf.bound hp hw) (h₃ he (a.i.length_pos.le.trans_eq hv.symm) (hv.trans he).le) T
  exact hg.few (face_nonpos hf) hb' (hm.trans_eq he.symm) (half_pos hκ)
    (hm'.trans_eq he.symm) (fun _ _ _ a => a.1) (hn T)
end Critical.Shield.Spatial
