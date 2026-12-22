import Critical.OrdinaryFullPair

/-! Switch costs on the complete record, valid at any earlier node. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}

open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}

namespace Ordinary
open Mean.PairPath OffBall.Source.Boot WickPrefix


theorem steps (h : PeelControl W φ q m L B J rates e)
    (d : Family m) {n : ℕ} (h₂ : 2 ≤ n) (h₃ : n ≤ 4) (o : Mean.PairPath.Order n) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      (full b).Steps o (tiny N^1800) := by
  let f := truncated e
  have he : f.z ≤ 1 := min_le_right _ _
  obtain ⟨K,hK,hs⟩ := Track.path_prices W φ m (L+1) B d.profiles
    f.strength f.top he f.rate h₂ h₃ (by omega : 0+2 ≤ 255*(n+1)) o
  filter_upwards [hs,upto (scope:=scope) h hK] with N h₁ h₂
  intro b ha hv
  have hx : (full b).logRadius b.j ∈ Icc ((full b).logRadius b.j)
      ((full b).logRadius (b.j+1)) := ⟨le_rfl,(full b).ordered b.j le_rfl⟩
  have hl := h₂ b ha hv b.j le_rfl _ (scan_arc (b:=b) le_rfl hx)
  exact (h₁ (full b) hv.1.origin ha _ le_rfl (MeanUpTo.advance (b:=b) hv.1.origin hl)).2

theorem step_charge (hn : 1 ≤ N) (hl : 0 ≤ L) (hj : (j:ℝ) ≤ L*N) :
    (j:ℝ)*tiny N^1800 ≤ L*tiny N^1024 := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  refine (mul_le_mul hj (pow_le_pow_of_le_one ht.le (tiny_small hn)
    (show 512+1024 ≤ 1800 by decide)) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,tiny_512 hp,← mul_assoc,mul_assoc L N,mul_inv_cancel₀ hp.ne',mul_one]

end Ordinary
end Critical.Shield.Method
