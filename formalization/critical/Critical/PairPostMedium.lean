import Critical.PairPostLocal
import Critical.ContactMeanFirst

/-! A completed insertion is a genuine screened medium on the original
supply. Its potential is identified with the analytic arc potential,
even when the post-insertion arc consists of a single point. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPostMediumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {a : Course (Space Ω) m} {x y H γ : ℝ}

structure Post (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) where
  medium : Space Ω → Medium a.a (a.pre 0).ref (radiusTime x) (10*q.setup.δ)
  same : (a.pre (j+1)).ref = (a.pre 0).ref
  potential : ∀ z, (medium z).U = (a.pre (j+1)).V z
  prepared : ∀ z, Decay.Prepared (medium z).U (Real.exp x) heatCost

namespace Post
variable (p : Post a j x)

theorem inverse (z : Space Ω) :
    IsDomainInverse (Local.op a.a ((a.pre (j+1)).A z) (radiusTime x)) (p.medium z).step.R :=
  snapshot_inverse (a.pre (j+1)) (p.medium z) p.same (p.potential z)

theorem field (h : a.Origin W φ L B) (z : Space Ω) :
    courseField a (j+1) x z = (p.medium z).effective := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference (j+1)
  have hd : (a.pre (j+1)).ref.D = a.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hk : IsDomainInverse a.a.D (a.pre (j+1)).ref.G :=
    by rw [← hd]; exact (a.pre (j+1)).ref.inv
  unfold courseField Trajectory.FirstContact.arcPotential Medium.effective
  simp only [p.potential]
  refine (Mass.frozen (Mass.inverse a.a hk (t := radiusTime x)) (p.inverse z) ?_).2
  intro u
  change (a.pre (j+1)).ref.D u + (a.pre (j+1)).V z (u:UnitTorusL2) +
    Screen.corr a.a (radiusTime x) (u:UnitTorusL2) =
    a.a.D u + Screen.corr a.a (radiusTime x) (u:UnitTorusL2) + (a.pre (j+1)).V z (u:UnitTorusL2)
  rw [hd,add_right_comm]

include p in
theorem measurable (h : a.Origin W φ L B) (u : UnitTorusL2) :
    Measurable (fun z => courseField a (j+1) x z u) := by
  simp_rw [p.field h]
  exact snapshot_measurable _ _ p.same p.potential u

include p in
theorem limited (h : a.Origin W φ L B) (hj : j < a.r.k) :
    Force.Limited (fun _ : Fin 2 => courseField a (j+1) x) := by
  let M := q.setup.potential/micro L B a.i
  have hm : 0 ≤ M := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb _).le
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have ht := Mass.pos x
  refine ⟨fun _ => p.measurable h,M + M*(radiusTime x/(10*q.setup.δ))*M,by positivity,?_⟩
  intro i z
  have hU : ‖(p.medium z).U‖ ≤ M := by rw [p.potential]; exact h.bounded _ hj z
  rw [p.field h]
  have hr := (p.medium z).R_norm hd
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hU)
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hU hr (norm_nonneg _) hm)) hU (norm_nonneg _) (by positivity))))

include p in
theorem real (h : a.Origin W φ L B) (z : Space Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (courseField a (j+1) x z f) =
      courseField a (j+1) x z (unitTorusL2Conjugation f) := by
  have hi (u) : unitTorusL2Conjugation ((p.medium z).step.R u) = (p.medium z).step.R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨(p.medium z).step.R u,(p.inverse z).inDomain _⟩
    have hc := (p.inverse z).inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects (j+1) z (pos x),show Local.op a.a ((a.pre (j+1)).A z) (radiusTime x) l = u
      from (p.inverse z).apply_inverse _] at hc
    exact hc.symm
  have hk (g) : unitTorusL2Conjugation ((a.pre (j+1)).V z g) =
      (a.pre (j+1)).V z (unitTorusL2Conjugation g) := h.real (j+1) z g
  rw [p.field h,Medium.effective]
  simp only [p.potential,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,hi]

end Post

end Critical.Shield.Alarm.OffBall.Source
