import PaperAlignment.FormSourceOutputs

/-! Physical observation on a closed arc, including the final post-insertion singleton. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem timing (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) :
    a.r.t j ≤ radiusTime x ∧ radiusTime x ≤ (1+10*q.setup.δ/2)*a.r.t j ∧
    radiusTime x ≤ 1 := by
  let y := a.r.onArc hj hx
  have ha := y.before
  have hb := y.after
  change _ ≤ (Real.exp (- -x))^2 at ha
  change (Real.exp (- -x))^2 ≤ _ at hb
  rw [neg_neg] at ha hb
  refine ⟨ha,hb,?_⟩
  have hu : Real.exp x ≤ Real.sqrt (a.r.t (min (j+1) a.r.k)) :=
    (Real.exp_le_exp.mpr hx.2).trans_eq (Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)))
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 2).trans
    ((Real.sq_sqrt (a.r.pos _).le).le.trans (a.r.unit _ (min_le_right _ _)))

theorem lower (h : a.Origin W φ L B) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j)
    (ω : Space Ω) : Screen.Lower a.a (Screen.form ((a.pre j).A ω)) (radiusTime x)
      (10*q.setup.δ) := by
  obtain ⟨h₁,h₂,_⟩ := timing hj hx
  obtain ⟨N,i,c,u,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  have he : run.t j = r.t j := f.time d j
  exact run.evolution.at_radius hj (he.le.trans h₁) (by rw [he]; exact h₂)

theorem ratio (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) :
    Real.exp x / Real.sqrt (a.r.t j) ∈ Icc (1:ℝ) 2 := by
  have hp := Real.sqrt_pos.mpr (a.r.pos j)
  obtain ⟨h₁,h₂,_⟩ := timing hj hx
  refine ⟨(one_le_div hp).mpr (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,h₁⟩),
    (div_le_iff₀ hp).mpr ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (a.r.pos _).le]
  exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) (a.r.pos _).le)

def step (h : a.Origin W φ L B) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) (ω : Space Ω) :
    Stage a.a ((a.pre j).A ω) (radiusTime x) (10*q.setup.δ) :=
  Classical.choice (Alarm.stage (a.pre j) ω (Mass.pos _) (mul_pos (by norm_num) q.setup.pos)
    (lower h hj hx ω))

theorem solve (h : a.Origin W φ L B) (hj : j ≤ a.r.k) (hx : x ∈ a.r.arc j) (ω : Space Ω) :
    Readout.resolved (Local.op a.a ((a.pre j).A ω) (radiusTime x)) = (step h hj hx ω).R := by
  let y := step h hj hx ω
  have he : ∃ S, IsDomainInverse (Local.op a.a ((a.pre j).A ω) (radiusTime x)) S :=
    ⟨y.R,y.eqn⟩
  rw [Readout.resolved,dif_pos he,he.choose_spec.unique y.eqn]

end ArcRead
end Critical.Shield.Alarm.Selection
