import Critical.AlarmOffScope

/-! The contradiction argument needs independence from the observed exterior. This formulation also covers events that read the raw Gaussian coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annulusShieldedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


def Shielded (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)) (κ : ℝ) :=
  ∃ y : UnitTorus, 0 < κ ∧ m.padding φ v.p.i v.p.r 0 ≤ κ*v.radius ∧
    ∀ k ≤ v.j, ∀ u, κ*v.radius ≤ u → m.padding φ v.p.i v.p.r k ≤ u →
      ∀ E, m.localized W φ v.p.i v.p.r k (Metric.ball y (3*u))ᶜ E → IndepSet A E (supply P)

def ShieldTrial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)
    (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)) (κ γ H : ℝ) :=
  v.Trusted ∧ Shielded W φ v A κ ∧
  Real.exp (-H*v.p.i.length) ≤ (supply P).real A ∧
  Real.exp (-γ*v.p.i.length)*(supply P).real A ≤ (supply P).real (A ∩ v.site.relaxed)

theorem Shielded.independent (h : Shielded W φ v A κ) (z : UnitTorus) :
    ∃ y : UnitTorus, 0 < κ ∧ ∀ (f : C(UnitTorus,ℝ)) (a : ℝ),
      IndepSet A {ω | a < |shifted W φ v.p.i z (cutoff (κ*v.radius) y*f) ω|} (supply P) := by
  obtain ⟨y,hκ,h₀,he⟩ := h
  let u := κ*v.radius
  let C := (Metric.ball y (3*u))ᶜ
  have hu : 0 < u := mul_pos hκ v.radius_pos
  refine ⟨y+z,hκ,?_⟩
  intro f a
  refine he 0 (Nat.zero_le _) u le_rfl h₀ _ ?_
  let g := cutoff u (y+z)*f
  let Y (b : Tape 0) := rawTest (coupling v.p.i.strength v.p.i.ε) g
    (Record.Point.translateField z (b 0))
  have hm : Measurable Y := (rawTest_measurable _ _).comp
    ((field_measurable z).comp (measurable_pi_apply _))
  refine ⟨{b | a < |Y b|},measurableSet_lt measurable_const hm.abs,rfl,?_⟩
  intro b b' he hb
  have heq : Y b = Y b' := by
    unfold Y rawTest
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    change g x * (b 0 (x-z)).re = g x * (b' 0 (x-z)).re
    by_cases hx : x-z ∈ C
    · rw [he 0 (x-z) hx]
    have hxy : dist x (y+z) ≤ 3*u := by
      rw [← dist_sub_right x (y+z) z,add_sub_cancel_right]
      exact (Metric.mem_ball.mp (not_not.mp hx)).le
    rw [show g x = 0 by rw [show g = cutoff u (y+z)*f from rfl,ContinuousMap.mul_apply,
      cutoff_zero hu hxy,zero_mul]]
    simp
  change a < |Y b'|
  rw [← heq]
  exact hb

end Critical.Shield.Alarm.OffBall

