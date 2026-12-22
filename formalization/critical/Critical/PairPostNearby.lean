import Critical.PairPostIncoming

/-! The neighborhood estimate also holds for the site that has just
been decided, provided its activation cost has already been paid. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPostNearbyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

theorem event_cost (h : Regular a)
    (hj : j < a.r.k) (hs : a.safe (supply P) j) (u : Fin (a.r.tiles j).n) :
    (supply P).real (a.site j u).event ≤ Real.exp (-(β/2)*a.i.length) := by
  refine (hs u).trans ?_
  change Seed.deviation (a.site j u).i (a.site j u).x (a.site j u).τ
    ((a.site j u).r.t ((a.site j u).j + 1)) ≤ _
  rw [← (a.site j u).price]
  have hl : β/3 ≤ (a.site j u).margin := (h.margin _ hj).1
  have ht : -(rate (a.site j u).margin) ≤ -(β/2) := by
    unfold rate
    linarith only [hl,q.setup.beta]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht a.i.length_pos.le)

theorem decision_price (ho : v.p.Origin W φ L B) (hj : v.p.safe (supply P) v.j) {R : ℝ}
    (hr : 0 < R) (x : UnitTorus) :
    (supply P).real (nearby_event v.p v.j x R) ≤
      (2*(R+3)+1)^4*Real.exp (-(β/2)*v.p.i.length) := by
  let w := crossRadius v.p.r v.j
  have hw : 0 < w := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (v.p.r.unit _ v.inside)
  let t := v.p.r.tiles v.j
  let J := neighborhood t (t.label x) (R+3)
  have h (k) (_ : k ∈ J) : (supply P).real (v.p.site v.j k).event ≤
      Real.exp (-(β/2)*v.p.i.length) :=
    event_cost ho.regular v.inside hj k
  refine (measureReal_biUnion_finset_le J (fun k => (v.p.site v.j k).event)).trans
    ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (nearby t _ hw hu (by positivity)) (Real.exp_nonneg _)

end Critical.Shield.Alarm.OffBall.Source


