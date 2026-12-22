import PaperAlignment.SecantFree
import PaperAlignment.SecantWindowRates

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFamilyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory.Chart (FreeFamily)
variable [StandardBorelSpace Ω] [Nonempty Ω]

structure SecantWindow (v : Gauge W φ m B L) (N J R T A K C Q : ℝ)
    (hu : β ≤ 1/100000000) : Prop where
  strip : v.ChordStrip J R A T
  opening : v.SecantOpening T N J
  walk : v.WalkWindow (T+1) K C hu
  free : ∀ {x : State}, Trajectory.Body.Safe β J L x →
    Method.MeanPath.Interior (v.sample x) P R 0 → v.FreeLevel x
  scale : 1 ≤ N
  low : N ≤ L
  high : L ≤ 2*N
  size : 1 ≤ K
  price : K ≤ C
  bound : 1 ≤ Q
  cap : 400*C*(1024/β^2) ≤ 1601*Q
  slack : 4*(2*C+1)*1601*Q < J

/-- K depends on the inner box T. The outer width J can be chosen
after all constants in the deterministic recurrence have been fixed. -/
def SecantFamilies (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∃ K ≥ (1:ℝ), ∀ C ≥ K, ∀ Q ≥ (1:ℝ),
    400*C*(1024/β^2) ≤ 1601*Q →
    ∀ᶠ J in atTop, ∃ A : ℝ, ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      v.SecantWindow N J R T A K C Q hu

theorem secant_families
    (d : Family m) (norms : Collar.normalized m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B)
    (hf : FreeFamily W φ m B) : SecantFamilies W φ m B hu := by
  filter_upwards [chord_strips W φ m d norms hh hb (by linarith only [q.beta,hδ]) hu hc hc']
    with R hR
  filter_upwards [hR] with T ht
  obtain ⟨K,hK,hw⟩ := walk_windows W φ m B (T+1) hu
  refine ⟨K,hK,fun C hC Q hQ hprice => ?_⟩
  filter_upwards [ht,hf R,eventually_gt_atTop (4*(2*C+1)*1601*Q),
    eventually_gt_atTop (800:ℝ),eventually_ge_atTop T] with J ⟨A,hA⟩ hfree hJ h₁ h₂
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp (hA.and hfree)
  refine ⟨A,?_⟩
  filter_upwards [hw C,secant_openings W φ m hb h₁ h₂,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop L₀] with N h₃ h₄ hn h₅ L v hl he
  obtain ⟨h₆,h₇⟩ := h₀ L (h₅.trans hl)
  exact ⟨h₆ v,h₄ v hl he,h₃ v hl,fun hx hi => h₇ v hx hi,hn,hl,he,hK,hC,hQ,hprice,hJ⟩

end Gauge
end Critical.Shield.Method.Vary
