import PaperAlignment.ReferenceRange
import PaperAlignment.CommonClosedStripVariation

/-! Continuity relative to a closed strip for a common fixed reference matrix. -/
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}

open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open Trajectory (physicalSpeed NearLip)
open Trajectory.Chart (fieldCost moveCost)
open scoped ENNReal

open TwoLoop.Physical
variable {x₀ : State}

variable {ε θ E : ℝ} {v : PaperField r N n η}
variable {a b : ℝ} {γ : ℝ → StripPoint}


def ClosedPowerSite (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L A η ε : ℝ)
    (n : ℕ) (x₀ : State) (p : StripPoint) : Prop :=
  PaperSite W φ m B J R N L η n p ∧ p.1 ∈ Icc A ((n:ℝ)+1) ∧
    ∀ i j, |G (fromPaper p).2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)

def ClosedPowerRegular (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N ε : ℝ) : Prop :=
  ∀ {A n} (s : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → ∀ L η x₀,
    let S := {p | ClosedPowerSite W φ m B J R N L A η ε n x₀ p}
    ContinuousOn (fun p => s.frozenVar N (fromPaper p) x₀) S ∧
    ∀ i j, ContinuousOn (fun p => s.frozenMatrix N (fromPaper p) x₀ i j) S

theorem closed_power_regular (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (he : 0 < ε) :
    ∀ᶠ N in atTop, ClosedPowerRegular W φ m B J R N ε := by
  filter_upwards [Gauge.rooms W φ m B J R, Gauge.site_window q.beta he 1 1,
    eventually_ge_atTop (65536:ℝ)] with N hroom hwin hn
  intro A n s hfloor ha L η x₀ S
  by_cases hs : S.Nonempty
  · have hd (p) (hp : p ∈ S) : A ≤ -(fromPaper p).1 := by
      simpa only [fromPaper, neg_neg] using hp.2.1.1
    obtain ⟨p,hp⟩ := hs
    have hl := (hd _ hp).trans (hp.1.1.top.trans hp.1.1.short)
    have ht := s.site_shot hb hβ ha hl
    obtain ⟨C,hC,h⟩ := ht.matrix_regular x₀
    let T := fromPaper '' S
    have href (u) (hu : u ∈ T) :
        s.Room u ∧ Gauge.Shot.Allows β u x₀ ∧ A ≤ -u.1 := by
      obtain ⟨x,hx,rfl⟩ := hu
      have hw : ∀ i j, |G (fromPaper x).2.1 i j - G x₀ i j| ≤ β/256 :=
        fun i j => (hx.2.2 i j).trans (hwin hfloor ha).2.1
      have hu := hx.1.1
      obtain ⟨_,_,hh⟩ := hu.gauge
      have hk := Gauge.site_kinetic hn hh.valid hu.bottom
      exact ⟨mem_of_mem_nhds (hroom s hfloor ha _ (hd _ hx) hu),
        ⟨Gauge.site_kinetic_shift hk hβ hw,hw⟩,hd _ hx⟩
    have hcomp (f : Input → ℝ)
        (hh : ∀ u ∈ T, ∀ w ∈ T, |f u - f w| ≤ C * dist u w) :
        ContinuousOn (fun p => f (fromPaper p)) S := by
      have hli : LipschitzOnWith ⟨C,hC⟩ f T := by
        apply lipschitzOnWith_iff_dist_le_mul.mpr
        intro u hu w hw
        rw [Real.dist_eq]
        exact hh u hu w hw
      have hc : ContinuousOn fromPaper S :=
        fun z hz => (Trajectory.fromPaper_smooth hz.1.2.2).continuousAt.continuousWithinAt
      exact hli.continuousOn.comp hc (mapsTo_image fromPaper S)
    have hu (u) (hu : u ∈ T) (w) (hw : w ∈ T) :=
      h (href _ hu).1 (href _ hw).1 (href _ hu).2.1 (href _ hw).2.1
        (href _ hu).2.2 (href _ hw).2.2
    exact ⟨hcomp (fun u => s.frozenVar N u x₀) (fun u h₁ w h₂ => (hu u h₁ w h₂).1),
      fun i j => hcomp (fun u => s.frozenMatrix N u x₀ i j)
        (fun u h₁ w h₂ => (hu u h₁ w h₂).2 i j)⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

end Critical.Shield.Method.Vary
