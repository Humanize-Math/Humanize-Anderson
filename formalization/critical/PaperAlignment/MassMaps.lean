import PaperAlignment.MassSlope



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance massMapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (secantPath p z c k i) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {K₀ C₀ : ℝ}

variable {ρ₀ : ℝ}


open scoped Interval
variable {n : ℕ} {E : ℝ}


def PrescribedPoint (v : Gauge W φ m B L) (J R u : ℝ) (x : State) (d : ℝ) : Prop :=
  Trajectory.Body.Safe β J L (d,x.2) ∧ MeanPath.Interior (v.sample (d,x.2)) P R u ∧
  v.lastHeight (d,x.2) = x.2.1^2 * u ∧
  ∀ y : ℝ, Inside L (y,x.2) → MeanPath.Interior (v.sample (y,x.2)) P R u → y = d

def MassMaps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ E > (0:ℝ),
    ∀ᶠ L in atTop, ∀ v : Gauge W φ m B L, ∀ u : ℝ, |u| < R →
    ∃ f : State → ℝ, (∀ x, CouplingMatrix β L x → v.PrescribedPoint J R u x (f x)) ∧
      ∀ p z : State, CouplingMatrix β L p → CouplingMatrix β L z →
        ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
          massWeight L * |f z - f p| ≤ E*(‖kinetic z-kinetic p‖ + |clock z-clock p|/(n:ℝ))

theorem NaturalFlows.mass_maps (h : NaturalFlows W φ m B) (hβ : β ≤ 1) :
    MassMaps W φ m B := by
  filter_upwards [h] with R ht
  obtain ⟨T,ht⟩ := ht.exists
  filter_upwards [ht] with J ⟨θ,M₁,S,E,hE,h₀⟩
  refine ⟨4*E,by positivity,?_⟩
  filter_upwards [h₀,eventually_gt_atTop (0:ℝ)] with L hL hl v u hu
  have hw := hL v le_rfl (by linarith only [hl])
  have hc : ∀ x : State, CouplingMatrix β L x → 0 < clock x := by
    intro x hx
    exact lt_of_lt_of_le (by positivity) (clock_range hβ hl hx.2.1).1
  have hex : ∀ x : State, ∃ d : ℝ, CouplingMatrix β L x → v.PrescribedPoint J R u x d := by
    intro x
    by_cases hx : CouplingMatrix β L x
    · obtain ⟨⟨c,hc₀,he⟩,_⟩ := hw x x hx hx u hu
      have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
      obtain ⟨_,hs,hi⟩ := hc₀.2 0 h₀
      have ha := he 0 h₀
      dsimp only at ha
      simp only [Chord.curve_left (hc x hx) hx.1] at hs hi ha
      exact ⟨c 0,fun _ => ⟨hs,hi,ha.1,ha.2⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using hex
  refine ⟨f,hf,?_⟩
  intro p z hp hz n hn
  obtain ⟨⟨c,hc₀,he⟩,hd⟩ := hw p z hp hz u hu
  have h₁ := (he 0 (left_mem_Icc.mpr zero_le_one)).2
  have h₂ := (he 1 (right_mem_Icc.mpr zero_le_one)).2
  simp only [Chord.curve_left (hc p hp) hp.1] at h₁
  simp only [Chord.curve_right (hc z hz) hz.1] at h₂
  rw [h₁ (f p) (hf p hp).1.toInside (hf p hp).2.1,h₂ (f z) (hf z hz).1.toInside (hf z hz).2.1]
  apply hc₀.mass_lip (θ:=θ) (M:=M₁) (S:=S)
  filter_upwards [hd c hc₀ 1 0 (by decide)] with r hr hrr
  exact hr hrr n hn

#print axioms NaturalFlows.mass_maps
end Gauge
end Critical.Shield.Method.Vary
