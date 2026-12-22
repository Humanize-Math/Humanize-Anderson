import PaperAlignment.FormLastSnapshots
import PaperAlignment.FormLastMatch
import PaperAlignment.FormArcOperators

/-! Physical observation on a closed arc, including the final post-insertion singleton. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLastSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}


namespace ArcRead
variable {x : ℝ} {w : Visit (supply P) (CourseRange W φ m L B)}
open RealAxis.HeatSymbol

theorem real_last (h : a.Origin W φ L B) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j)
    (z : Space Ω) : PreservesReal (courseField a j x z) := by
  let b := step h hj hx
  have hi (u) : unitTorusL2Conjugation ((b z).R u) = (b z).R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨(b z).R u,(b z).eqn.inDomain _⟩
    have hc := (b z).eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [h.reflects j z (show 0 < radiusTime x from sq_pos_of_pos (Real.exp_pos x)),show Local.op a.a ((a.pre j).A z) (radiusTime x) l = u
      from (b z).eqn.apply_inverse _] at hc
    exact hc.symm
  have hk (g) : unitTorusL2Conjugation ((a.pre j).V z g) =
      (a.pre j).V z (unitTorusL2Conjugation g) := h.real j z g
  intro f
  rw [physical_potential h hj hx,Medium.effective]
  change unitTorusL2Conjugation ((-(a.pre j).V z + (a.pre j).V z * (b z).R * (a.pre j).V z) f) =
    (-(a.pre j).V z + (a.pre j).V z * (b z).R * (a.pre j).V z) (unitTorusL2Conjugation f)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,hi]


theorem last_source (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    {α : ℝ} (h : m.Profiles) (hα : 0 < α) (hσ : α ≤ 1/16) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {a : Course (Space Ω) m},
      a.Origin W φ L B → N₀ ≤ a.i.length → ∀ {j : ℕ}, j < a.r.k →
      ∀ {x : ℝ}, x ∈ a.r.arc (j+1) →
      HasTape W φ m a j (Real.exp x) H b
        (OffBall.Source.raw (mul_pos hα (Mass.pos x)) ∘ courseField a (j+1) x) := by
  obtain ⟨H,b,hH,hb,hh⟩ := OffBall.Collar.last_actual_snapshots m h hα α
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro a ho hlen j hj x hx
  obtain ⟨h₁,h₂,h₃⟩ := timing hj hx
  have h₄ : (Real.exp x)^2 ≤ a.r.t a.r.k := by
    have hu : Real.exp x ≤ Real.sqrt (a.r.t (min (j+1+1) a.r.k)) :=
      (Real.exp_le_exp.mpr hx.2).trans_eq (Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)))
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 2).trans
      ((Real.sq_sqrt (a.r.pos _).le).le.trans (a.r.increasing (min_le_right _ _) le_rfl))
  have h₅ : 4*(α*radiusTime x) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hσ (Mass.pos x).le,h₃]
  have hn := ho.high
  have he (z) : courseField a (j+1) x z =
      -(a.pre (j+1)).V z + (a.pre (j+1)).V z * (step ho hj hx z).R * (a.pre (j+1)).V z :=
    physical_potential ho hj hx z
  generalize he' : step ho hj hx = e at he
  clear he'
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change 2*D ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨p,hp',hF,hdec⟩ := hD N (by linarith only [hn,hlen]) i u hG hn' start.low
    start.hl start.hb hm hd' j hj (Real.exp_pos x) h₁ h₂ h₄ (mul_pos hα (Mass.pos x))
      le_rfl le_rfl h₅
  refine ⟨_,hF,hdec,?_⟩
  funext z
  exact congrArg (OffBall.Source.raw (mul_pos hα (Mass.pos x))) ((he z).trans
    (post_snapshot_match i m u B c hn' j W φ p hp' z (e z)))

end ArcRead
end Critical.Shield.Alarm.Selection
