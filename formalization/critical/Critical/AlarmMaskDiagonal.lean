import Critical.AlarmMaskCosts

/-! Pair the displacement with a fixed smooth test through the
diagonal operator of the reference problem. This reduces weak
convergence of the displacement to testing the effective potential
on two heat-smoothed inputs. -/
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


namespace Medium
variable {a : RealAxis.HeatSymbol} {b : Kinetic} {s α δ : ℝ} {G : KineticMatrix}
    (p : Medium a b s δ)

private theorem test_graph (hs : 0 < s) (ha : 0 ≤ α) (g : UnitTorusDomain) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α s ha hs g ∧
      ‖bareDomainOperator 1 y‖ ≤ ‖bareDomainOperator 1 g‖ := by
  let S := terminalSmoothing α s ha hs
  let y := Graph.ofSource (S (bareDomainOperator 1 g))
  have he : bareDomainOperator 1 y = S (bareDomainOperator 1 g) := Graph.bare_ofSource _
  refine ⟨y,?_,?_⟩
  · apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (massiveFrequency_pos zero_lt_one k).ne')
    rw [← bareDomainOperator_repr,he]
    unfold S
    rw [terminalSmoothing_repr,terminalSmoothing_repr,bareDomainOperator_repr,mul_left_comm]
  · rw [he]
    exact S.le_of_opNorm_le (torusFourierMultiplier_norm_le _ _ _) _ |>.trans_eq (one_mul _)

private theorem free_error (hs : 0 < s) (ha : 0 ≤ α)
    (hg : matrixCube G (1/8)) (hc : b.D = (matrixHeat G hg).D)
    (a : RealAxis.HeatSymbol) (g : UnitTorusDomain) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α s ha hs g ∧
      ‖s • diagonal a b s y - (g:UnitTorusL2)‖ ≤ (4+α)*(s*‖bareDomainOperator 1 g‖) := by
  obtain ⟨y,hy,hb⟩ := test_graph hs ha g
  have he : ‖b.D y‖ ≤ 2*‖bareDomainOperator 1 y‖ := by
    rw [hc]
    have h := anisotropy hg hg (by norm_num) y
    linarith only [norm_sub_norm_le ((matrixHeat G hg).D y) (bareDomainOperator 1 y),
      h,norm_nonneg (bareDomainOperator 1 y)]
  have hd : ‖s • diagonal a b s y - (y:UnitTorusL2)‖ ≤ s*(4*‖bareDomainOperator 1 y‖) := by
    have hh : s • diagonal a b s y - (y:UnitTorusL2) =
        s • (b.D y + (Screen.corr a s y - (s⁻¹:ℝ) • (y:UnitTorusL2))) := by
      rw [← add_sub_assoc,smul_sub,smul_inv_smul₀ hs.ne']
      rfl
    rw [hh,norm_smul,Real.norm_of_nonneg hs.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hs.le
    linarith only [he,HalfMask.corr_error hs a y]
  refine ⟨y,hy,(norm_sub_le_norm_sub_add_norm_sub _ (y:UnitTorusL2) _).trans ?_⟩
  have hl : ‖(y:UnitTorusL2)-g‖ ≤ α*s*‖bareDomainOperator 1 g‖ := by
    rw [hy]
    exact smooth_loss ha hs g
  refine (add_le_add (hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)) hs.le)) hl).trans_eq ?_
  ring

theorem displacement (ha : 0 ≤ α) (hg : matrixCube G (1/8))
    (hc : b.D = (matrixHeat G hg).D) (u : UnitTorusL2) (g : UnitTorusDomain) :
    ‖⟪p.state u-u,(g:UnitTorusL2)⟫_ℝ - s*(⟪u,p.effective
      (terminalSmoothing α s ha p.step.pos g)⟫_ℂ).re‖ ≤
      ‖p.state u-u‖*((4+α)*(s*‖bareDomainOperator 1 g‖)) := by
  obtain ⟨y,hy,hb⟩ := free_error p.step.pos ha hg hc a g
  have he : ⟪u,p.effective y⟫_ℂ = ⟪p.state u-u,diagonal a b s y⟫_ℂ := by
    rw [p.act,p.solve y,inner_neg_right,← p.symm,← p.R_symm]
    simp only [state,sub_right_comm,sub_self,zero_sub,inner_neg_left]
  rw [← hy,he,← real_pair,← real_inner_smul_right,← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rwa [norm_sub_rev]

end Medium
end Critical.Shield.Alarm

