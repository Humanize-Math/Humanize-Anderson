import Critical.AnnulusFrozenTests
import Critical.AnnulusBallTimed
import Critical.StripAllInward

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalLockedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {H M : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
  {κ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}
open Alarm.OffBall


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))



open MeanPath

/-- A stopped course gives both the independence test for the enlarged
collars and the estimates required before each of its insertions. -/
theorem PeelControl.stopped_tests (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m)
    (hH : 0 ≤ H) (hc : Clipping W φ H B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hk : 1 ≤ K) (hK : 8*(10*q.setup.δ)*K < 1/100)
    (hk' : 1 < (β/6)^(1/4:ℝ)*K) :
    ∃ κ > 0, ∀ᶠ M in atTop, ∀ {a : Course (Space Ω) m} {k : ℕ} {R y : ℝ},
      a.i.length = M → AdmissibleRecord W φ q m L B J a →
      Inward a P R (rates.height φ β J) → Through a P y R →
      k ≤ a.r.k → a.r.logPoint k ≤ y →
      LockedTests W φ a k κ H ∧ ∀ j < k, ObservedRecord W φ q m L B J rates a j := by
  obtain ⟨κ,hκ,T,h₁⟩ := h.shield_forbid hl hb d hH hc hT hh hk hK hk'
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop T] with M hm a k R y he ho hi ht hk hy
  have cap : withinCap a P (rates.height φ β J*a.i.variance) k := by
    intro j hj t hr
    refine (ht j (hj.le.trans hk) t hr (hr.2.trans ((a.r.logPoint_mono hj).trans hy))).trans_lt ?_
    exact mul_lt_mul_of_pos_right (by linarith only [hi.gap,hi.large]) a.i.variance_pos
  have hp := hi.reliable.2 k hk cap
  have hs (j : ℕ) (hj : j < k) : ObservedRecord W φ q m L B J rates a j :=
    ⟨ho,fun i hl => hp i (hl.trans hj),fun i hl => cap i (hl.trans_le hj)⟩
  refine ⟨⟨hp,?_⟩,hs⟩
  intro j hj hb u _ A
  let v : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨a,ho.origin,j,hb,u,fun i hi => (hp i (hi.trans hj)).safe⟩
  exact h₁ v A (hm.trans_eq he.symm) (hs j hj)

end Critical.Shield.Method

