import Critical.TransitArcIsoOrder
import Critical.TransitArcFourthLaw
import Critical.TransitArcSwitchFourth
import Critical.TransitArcRooms

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBoundLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

open Alarm.Mass.Force
variable {U γ : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem fourth_safe (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hj : 0 < J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {M y L : ℝ},
      M = -w.1 → A ≤ M → M ≤ (⌊A⌋₊:ℝ)+1 → Trajectory.Body.Safe β J M w.2.1 →
      ∀ p : s.Shot y, -A/100 ≤ y → y ≤ -3 → A ≤ L →
        s.Room w ∧ FourthBound ν₀ (p.harmonic 0 w) (L^108) := by
  filter_upwards [rooms_of_safe W φ m B J hg hj,Shot.iso_moment W φ m B]
    with A hr hm s w M y L he ha hb hx p hy ht hl
  subst M
  have hw := (hr s ha hb hx).self_of_nhds
  have hp := s.pos
  have hi := (p.harmonic_lp 0 w).integrable (by norm_num)
  refine ⟨hw,?_⟩
  rw [show (108:ℕ) = 27*4 by decide,pow_mul]
  have hL : 0 < L := hp.trans_le hl
  exact FourthBound.of_sixteen hi (pow_nonneg hL.le _)
    ((hm p hw ha hy ht).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp.le hl _)))

theorem switch_fourth (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hj : 0 < J) (hp : 0 < γ) (hu : γ ≤ 1/1000) (R : ℝ) :
    ∀ᶠ N in atTop, SwitchFourth W φ m B J R N γ ((4*N)^108) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (fourth_safe hg hj)
  filter_upwards [eventually_ge_atTop (2*T+2),eventually_ge_atTop (6:ℝ),
    eventually_ge_atTop (3/γ)] with N hN hn he A M hm hM s v x hx _ p p'
  have ha : T ≤ A := by linarith only [hm.1,hN,hM,Nat.floor_le s.pos.le]
  have hl := (Nat.lt_floor_add_one A).le.trans_eq hM.symm
  have hy : -γ*N ≤ -3 := by linarith only [(div_le_iff₀ hp).mp he]
  have ht : -A/100 ≤ -γ*N := by
    linarith only [hm.1,hn,hM,Nat.floor_le s.pos.le,
      mul_le_mul_of_nonneg_right hu (by linarith only [hn] : 0 ≤ N)]
  obtain ⟨hw,hf⟩ := hT A ha (w:=(-M,x,0)) (neg_neg M).symm hl hM.le hx p ht hy
    (hl.trans hm.2)
  obtain ⟨hv,hg'⟩ := hT M (ha.trans hl) (w:=(-M,x,0)) (neg_neg M).symm le_rfl
    (Nat.lt_floor_add_one M).le hx p' (by linarith only [hl,ht]) hy hm.2
  exact ⟨fun _ h => hf.transfer ((p.rolling_law hw (neg_neg M).symm hl h).2 0),
    fun _ h => hg'.transfer (p'.nominal_law hv h 0)⟩

end Gauge
end Critical.Shield.Method.Vary
