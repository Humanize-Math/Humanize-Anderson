import Critical.AlarmTrackLimits

/-! Compare the marked response to a heat-smoothed compact probe.
At a small earlier time, the missing free part costs one power of
that time in the graph norm of the probe. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

section
variable {a : RealAxis.HeatSymbol} {b : Kinetic} {r δ α : ℝ} {G : KineticMatrix}

private theorem smooth_domain (q : UnitTorusDomain) (ha : 0 ≤ α) (hr : 0 < r) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α r ha hr q ∧
      ‖bareDomainOperator 1 y‖ ≤ ‖bareDomainOperator 1 q‖ := by
  let S := terminalSmoothing α r ha hr
  let y := Graph.ofSource (S (bareDomainOperator 1 q))
  refine ⟨y,?_,?_⟩
  · have hh := Graph.bare_ofSource (S (bareDomainOperator 1 q))
    change bareDomainOperator 1 y = S (bareDomainOperator 1 q) at hh
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (massiveFrequency_pos zero_lt_one k).ne')
    rw [← bareDomainOperator_repr,hh]
    unfold S
    rw [terminalSmoothing_repr,terminalSmoothing_repr,bareDomainOperator_repr,
      mul_left_comm]
  · unfold y
    rw [Graph.bare_ofSource]
    exact (S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (show ‖S‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _))

theorem Medium.intensity (p : Medium a b r δ) (hg : matrixCube G (1/8))
    (hc : b.D = (matrixHeat G hg).D) (hd : 0 < δ) (ha : 0 ≤ α)
    (q : UnitTorusDomain) :
    ‖p.state (terminalSmoothing α r ha p.step.pos q) -
      p.step.R (Screen.corr a r q)‖ ≤ (2+α)/δ*(r*‖bareDomainOperator 1 q‖) := by
  obtain ⟨y,hy,hb⟩ := smooth_domain q ha p.step.pos
  have he : ‖b.D y‖ ≤ 2*‖bareDomainOperator 1 q‖ := by
    rw [hc]
    have h := anisotropy hg hg (by norm_num) y
    linarith only [norm_sub_norm_le ((matrixHeat G hg).D y) (bareDomainOperator 1 y),
      h,hb,norm_nonneg (bareDomainOperator 1 q)]
  have hs : ‖Screen.corr a r ((y:UnitTorusL2)-q)‖ ≤ α*‖bareDomainOperator 1 q‖ := by
    refine ((Screen.corr a r).le_opNorm _).trans ?_
    rw [hy]
    refine (mul_le_mul (TestingScale.corr_size a p.step.pos)
      (smooth_loss ha p.step.pos q) (norm_nonneg _) (inv_nonneg.mpr p.step.pos.le)).trans_eq ?_
    have hr := p.step.pos
    field_simp
    ring
  rw [← hy,p.solve,← map_sub,diagonal,add_sub_assoc,← map_sub]
  refine (p.step.R.le_opNorm _).trans ?_
  refine (mul_le_mul (p.R_norm hd) ((norm_add_le _ _).trans (add_le_add he hs))
    (norm_nonneg _) (div_pos p.step.pos hd).le).trans_eq ?_
  ring

end

theorem Track.inverse_medium {v₀ : Visit (law P : Measure (Space Ω)) scope}
    {ω : Space Ω} (x : Track v₀ ω) (d : ℕ) :
    (x.medium d).step.R = (x.level d).stage.R := by
  apply IsDomainInverse.unique _ (x.level d).stage.eqn
  have h := (x.medium d).step.eqn
  rw [x.Hamiltonian]
  exact h

end Critical.Shield.Alarm

