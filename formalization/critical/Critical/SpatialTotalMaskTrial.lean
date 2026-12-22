import Critical.SpatialMaskTrial
import Critical.SpatialTotalPackets

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalMaskTrialF : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalMaskTrialP : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

open Alarm.OffBall Alarm.OffBall.Source
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {ζ₀ : Depth}

def QuietMasks (ζ₀ : Depth) (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (j : ℕ) (κ : ℝ) :=
  ∀ l < j, ∀ u : Fin (a.r.tiles l).n, ∀ (x : UnitTorus) (A : Set (Space Ω)),
    Reads Wn φ a x (aperture κ*Real.sqrt (a.r.t (l+1))) A →
      (supply P).real ((a.site l u).relaxed ∩ A) ≤
        Real.exp (-κ*a.i.length)*(supply P).real A + Real.exp (-(64*ζ₀.val)*a.i.length)

theorem quiet_masks (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hc : Clipping Wn φ (64*ζ₀.val) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∀ᶠ M in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = M →
      AdmissibleRecord Wn φ q m L B J a → ∀ j ≤ a.r.k,
      priorSafe a P j → withinCap a P (rates.height φ β J*a.i.variance) j →
      QuietMasks ζ₀ Wn φ a j κ := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.off_forbid hl hb d (by have := depth_pos ζ₀; positivity) hc hT hh hk hK hk'
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop T] with M hm
  intro a he ho j hj hp hcap l hl' u x A ha
  have hprev : priorSafe a P l := fun i hi => hp _ (hi.trans hl')
  let v : Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B) :=
    ⟨a,ho.origin,l,hl'.trans_le hj,u,fun i hi => (hprev i hi).safe⟩
  have hv : ObservedRecord Wn φ q m L B J rates v.p v.j :=
    ⟨ho,hprev,fun i hi => hcap i (hi.trans_le hl')⟩
  have h₂ := h₁ v A (hm.trans_eq he.symm) hv
  have h₀ : 0 ≤ Real.exp (-κ*a.i.length)*(supply P).real A :=
    mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  rw [inter_comm]
  rcases le_or_gt ((supply P).real A) (Real.exp (-(64*ζ₀.val)*a.i.length)) with hA|hA
  · exact (measureReal_mono Set.inter_subset_left).trans (hA.trans (le_add_of_nonneg_left h₀))
  have hne : A ≠ ∅ := by
    intro h
    rw [h,measureReal_empty] at hA
    exact lt_asymm (Real.exp_pos _) hA
  refine le_trans (le_of_not_ge ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact fun hf => h₂ ⟨hprev,shrink_event v hκ ha hne,hA.le,hf⟩


end Critical.Shield.Spatial.Deep

