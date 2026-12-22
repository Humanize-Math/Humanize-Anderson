import Critical.SpatialPackets
import Critical.AlarmOffForbid

/-! Conditional exclusion of a relaxed mask cell on a stopped
history. The shrinking conditioning ball can be centred anywhere. -/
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

open Alarm.OffBall Alarm.OffBall.Source
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}

def aperture (κ : ℝ) := min (κ/2) (1/2)

theorem aperture_pos (hk : 0 < κ) : 0 < aperture κ := by
  unfold aperture
  positivity

theorem shrink_event {scope : Course (Space Ω) m → Prop}
    (v : Visit (law P : Measure (Space Ω)) scope) (hk : 0 < κ)
    (he : Reads Wn φ v.p x (aperture κ*v.radius) E) (hne : E ≠ ∅) :
    Shrink Wn φ v E κ := by
  obtain ⟨l,hl,hr,hp,hh⟩ := he.resolve_left hne
  have hw : 0 < v.radius := Real.sqrt_pos.2 (v.p.r.pos _)
  have hj : l < v.j := by
    by_contra! h
    have hu : v.radius ≤ Real.sqrt (v.p.r.t (l+1)) :=
      Real.sqrt_le_sqrt (v.p.r.increasing (Nat.succ_le_succ h) hl)
    have hb : aperture κ ≤ 1/2 := min_le_right _ _
    linarith only [hu,hr,hw,mul_le_mul_of_nonneg_right hb hw.le]
  refine ⟨l,hj,x,_,mul_pos (aperture_pos hk) hw,?_,hh⟩
  have ha : aperture κ ≤ κ/2 := min_le_left _ _
  linarith only [hp,mul_le_mul_of_nonneg_right ha hw.le]

def QuietMasks (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (j : ℕ) (κ : ℝ) :=
  ∀ l < j, ∀ u : Fin (a.r.tiles l).n, ∀ (x : UnitTorus) (A : Set (Space Ω)),
    Reads Wn φ a x (aperture κ*Real.sqrt (a.r.t (l+1))) A →
      (supply P).real ((a.site l u).relaxed ∩ A) ≤
        Real.exp (-κ*a.i.length)*(supply P).real A + Real.exp (-64*a.i.length)

theorem quiet_masks (h : PeelControl Wn φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hc : Clipping Wn φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∀ᶠ M in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = M →
      AdmissibleRecord Wn φ q m L B J a → ∀ j ≤ a.r.k,
      priorSafe a P j → withinCap a P (rates.height φ β J*a.i.variance) j →
      QuietMasks Wn φ a j κ := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.off_forbid hl hb d (by norm_num) hc hT hh hk hK hk'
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
  rcases le_or_gt ((supply P).real A) (Real.exp (-64*a.i.length)) with hA|hA
  · exact (measureReal_mono Set.inter_subset_left).trans (hA.trans (le_add_of_nonneg_left h₀))
  have hne : A ≠ ∅ := by
    intro h
    rw [h,measureReal_empty] at hA
    exact lt_asymm (Real.exp_pos _) hA
  refine le_trans (le_of_not_ge ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact fun hf => h₂ ⟨hprev,shrink_event v hκ ha hne,hA.le,hf⟩

end Critical.Shield.Spatial
