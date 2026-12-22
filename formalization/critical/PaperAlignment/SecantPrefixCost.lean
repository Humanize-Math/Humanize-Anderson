import PaperAlignment.SecantFinalSwitch
import PaperAlignment.SecantProfiles

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantPrefixCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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

open Meter.Trace.Growth
variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z : ℝ} {w₀ w₁ : Fast}

/-- The last interval has no new insertion, even when it has zero length. -/
structure SecantPrefixProfiles (μ : Measure (Space Ω)) (S : Meter.Table (Space Ω)) (a U : Coordinates.Kinetic)
    (Z K N δ : ℝ) where
  E : ℕ → ℝ
  F : ℕ → ℝ
  G : ℕ → ℝ
  profiles : ∀ j < S.n, Meter.Trace.Remainder μ (S.d j) (S.t j) (S.t (j+1))
    (S.time j) (S.time (j+1)) a U (S.P j) (Z/N) (E j)
  switches : ∀ j < S.n-1, Meter.Insertion μ (S.d j) (S.d (j+1)) (S.t (j+1)) a U
    (Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j)) (S.P (j+1)) (Z/N) (F j) (G j)
  total : (∑ j ∈ Finset.range (S.n-1), balance E F G j) + E (S.n-1) < K/N*(N^(-δ))/2

theorem SecantPrefixProfiles.complete (h : SecantPrefixProfiles μ₀ S a U Z K N δ)
    {j : ℕ} (hj : S.n = j+1)
    (he : S.d (j+1) = S.d j)
    (hp : S.P (j+1) =ᵐ[μ₀] Meter.changeScreen (S.d j) (S.t j) (S.t (j+1)) a (S.P j)) :
    Nonempty (StripProfiles μ₀ S a U Z K N δ) := by
  have ht := h.total
  rw [hj,Nat.add_sub_cancel] at ht
  obtain ⟨F,G,hs,hb⟩ := zero_change_cost (h.E j) (sub_pos.mpr ht) S j a U (Z/N) he hp
  let f := Function.update h.F j F
  let g := Function.update h.G j G
  refine ⟨h.E,f,g,h.profiles,?_,?_⟩
  · intro i hi
    rw [hj] at hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
    · simpa only [f,g,Function.update_self] using hs
    simp only [f,g,Function.update_of_ne hl.ne]
    exact h.switches i (by rwa [hj,Nat.add_sub_cancel])
  rw [hj,Finset.sum_range_succ]
  have hsum : ∑ i ∈ Finset.range j, balance h.E f g i =
      ∑ i ∈ Finset.range j, balance h.E h.F h.G i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hl := (Finset.mem_range.mp hi).ne
    simp only [balance,f,g,Function.update_of_ne hl]
  rw [hsum]
  have hs' : balance h.E f g j = debit (h.E j) F G := by
    simp only [balance,f,g,Function.update_self]
  rw [hs']
  linarith only [hb]

end Gauge
end Critical.Shield.Method.Vary
