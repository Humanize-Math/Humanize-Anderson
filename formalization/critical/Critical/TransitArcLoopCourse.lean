import Critical.TransitArcSourceCut
import Critical.OrdinaryPhysical
import Critical.TransitArcLoopPaid
import Critical.TransitArcLoopSample

/-! Uniform control of the reflected covariance along retained courses. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}




open Tangent.Cubic.Feed (plainCost Wide)
open TwoLoop.Physical.Character (rawAngle raw_angle)

theorem PeelControl.pair_course (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, N ≤ a.i.length → a.i.length = a.N →
      ObservedRecord W φ q m L B J rates a (a.r.k-1) →
      ∀ j < a.r.k, ∀ t ∈ a.r.arc j, t ≤ -(2*β)*a.i.length →
      ∀ u, a.r.logPoint 0 ≤ u → ∀ i l k,
        Tangent.Cubic.damping (radiusTime t) k *
          ‖rawAngle (supply P) (courseField a j t) (direction i l) k‖ ≤
        plainCost N u t * Tangent.Cubic.weight (radiusTime t) k := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ShortPrefix.deep (show β < 2*β by linarith only [q.beta]))
  obtain ⟨C,hC,hc⟩ := Ordinary.second_projected (scope:=fun _ => True) h hb d
  obtain ⟨U,hU⟩ := eventually_atTop.mp hc
  let K := 2*TwoLoop.Physical.Character.allowance*C
  have ha₀ : 0 ≤ 2*TwoLoop.Physical.Character.allowance :=
    by linarith only [TwoLoop.Physical.Character.allowance_lo]
  filter_upwards [Tangent.Cubic.Feed.wide,eventually_ge_atTop A,eventually_ge_atTop U,
    Tangent.Origin.grows.eventually (eventually_ge_atTop K)] with
    N hn₀ hn hU' hk a ha heq ho j hj t ht hu u h₀ i l k
  have hi : a.r.k - 1 < a.r.k := by omega
  let v : Visit (law P : Measure (Space Ω)) (fun _ : Course (Space Ω) m => True) :=
    ⟨a,trivial,a.r.k-1,hi,(a.r.tiles _).label 0,fun j hj => (ho.2.1 j hj).safe⟩
  have hv : radiusTime t ≤ v.cut := by
    refine (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hu) 2).trans ?_
    change _ ≤ (a.i.length^(-20:ℝ) * Real.sqrt (a.r.t (a.r.k-1+1)))^2
    rw [show a.r.k-1+1 = a.r.k by omega,a.r.stop,← heq]
    exact hA _ (hn.trans ha)
  have hl : a.r.t j ≤ radiusTime t := by
    have hh := ht.1
    rw [Mesh.logPoint,min_eq_left hj.le,Real.log_le_iff_le_exp
      (Real.sqrt_pos.mpr (a.r.pos j))] at hh
    exact (Real.sqrt_le_iff.mp hh).2
  obtain ⟨r⟩ := v.retain ho.1.origin.regular (((a.r.first _ hj.le).trans hl).trans hv)
  obtain ⟨hr,hx⟩ := low_contains r hj ht hv

  have he := ho.1.origin
  have hh := hU _ (hU'.trans ha) v rfl ho r _ hr _ hx
  have hm : radiusTime t ≤ 1 := by
    refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
    exact hu.trans (by linarith only [mul_pos q.beta a.i.length_pos])
  have ht₀ := raw_angle (r.inputs he hr hx) (r.stationary he d.moving hr hx) hm k i l
  rw [← retained_field he r hr hx] at ht₀ hh
  refine ht₀.trans (mul_le_mul_of_nonneg_right ?_ (Tangent.Cubic.weight_pos (Mass.pos _) _).le)
  refine (mul_le_mul_of_nonneg_left hh ha₀).trans ?_
  have h₁ : r.logRadius 0 ≤ u := by
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)] at h₀
    exact h₀
  have hprice := Tangent.Cubic.Feed.plain_price (t:=t) hn₀ ha h₁ (mul_nonneg ha₀ hC) hk
  refine le_trans (le_of_eq ?_) hprice
  change 2*TwoLoop.Physical.Character.allowance * (C/a.i.length * _) = _
  ring

end Critical.Shield.Method
