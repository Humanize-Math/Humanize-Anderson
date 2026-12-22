import Critical.RecordRates
import Critical.TensorKinetic
import Critical.TensorMatrix

/-! The residual sample at a recorded physical point. The ten entries
of the matrix, the cutoff, coupling and mass are the only parameters. -/
noncomputable section
namespace Critical.Record
open PAM4D FixedMass Readout MeasureTheory Filter Modes ProbabilityTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Point (N L : ℝ) where
  i : Cutoff
  c : ℝ
  G : KineticMatrix
  symm : ∀ i j, G i j = G j i
  cube : ∀ i j, i ≤ j → |G i j - (1:KineticMatrix) i j| ≤ 1/8
  size : Corridor N i
  mass : |c| ≤ L * Real.exp (2*N)

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {N L : ℝ} (p : Point N L) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def g := coupling p.i.strength p.i.ε

def kinetic := matrixKinetic p.G (matrixCube_of_upper p.symm p.cube)

def sample : Sample Ω where
  ref := p.kinetic
  V ω := fixedMassPerturbation p.i.strength p.i.ε (p.c-1) (residual φ W p.i ω)
  meas u := by
    have hm : Continuous (fixedMassPerturbation p.i.strength p.i.ε (p.c-1)) :=
      continuous_const.sub (continuous_torusScaledNoiseOperator _)
    exact (hm.measurable.comp (residual_measurable φ W p.i)).apply_continuousLinearMap u
  symm ω := fixedMassPerturbation_inner_symmetric _ _ _ _ (fun x =>
    Complex.conj_eq_iff_im.mpr (by simp [residual,φ.sample_real W p.i.ε ω x]))

def noise (x : Ω × ℝ) :=
  torusScaledNoiseOperator (p.g:ℂ) (Resampling.field φ W p.i x)

theorem shift_noise (x : Ω × ℝ) :
    (p.sample φ W).V x.1 =
      ((p.c-1:ℝ):ℂ) • (1:Operator) - p.noise φ W x + ((p.g*x.2:ℝ):ℂ) • (1:Operator) := by
  change fixedMassPerturbation p.i.strength p.i.ε (p.c-1) (residual φ W p.i x.1) = _
  unfold fixedMassPerturbation noise Resampling.field torusScaledNoiseOperator
  rw [map_add,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply,torusMultiplication_const,
    smul_add,smul_smul,Complex.ofReal_mul]
  change ((p.c-1:ℝ):ℂ) • (1:Operator) -
    (p.g:ℂ) • torusMultiplication (residual φ W p.i x.1) =
    ((p.c-1:ℝ):ℂ) • (1:Operator) - ((p.g:ℂ) • torusMultiplication (residual φ W p.i x.1) +
      ((p.g:ℂ)*(x.2:ℂ)) • (1:Operator)) + ((p.g:ℂ)*(x.2:ℂ)) • (1:Operator)
  abel

theorem physical (x : Ω × ℝ) (u : UnitTorusDomain) :
    shifted (p.sample φ W).A p.g x u =
      p.kinetic.D u + ((p.c-1:ℝ):ℂ) • (u:UnitTorusL2) - p.noise φ W x u := by
  rw [shifted_apply,Sample.apply,p.shift_noise,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  change p.kinetic.D u + _ - _ = _
  abel

private theorem norm_scalar (r : ℝ) : ‖(r:ℂ) • (1:Operator)‖ ≤ |r| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro u
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs]

theorem outside (hN : 1 ≤ N) (hm : |p.c-1| ≤ Real.exp (6*N)/16)
    (hg : 0 < p.g) (hg' : p.g ≤ 1) (x : Ω × ℝ)
    (hV : ‖p.noise φ W x‖ ≤ Real.exp (6*N)/16)
    (hr : |x.2| ≤ Real.exp (6*(N/2))/4) : x ∉ (p.sample φ W).bad N := by
  have he : |x.2| ≤ Real.exp (6*N)/16 := by
    have hp : 4 ≤ Real.exp (3*N) := by linarith only [Real.add_one_le_exp (3*N),hN]
    have h := mul_le_mul_of_nonneg_right hp (Real.exp_pos (6*(N/2))).le
    rw [← Real.exp_add,show 3*N+6*(N/2) = 6*N by ring] at h
    linarith only [hr,h]
  have hgr : |p.g*x.2| ≤ Real.exp (6*N)/16 := by
    rw [abs_mul,abs_of_pos hg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg').trans he
  rintro (hb | hb)
  · apply not_le_of_gt hb
    rw [p.shift_noise]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_scalar _).trans hm) hV))
        ((norm_scalar _).trans hgr)).trans ?_)
    linarith only [Real.exp_pos (6*N)]
  · exact not_le_of_gt hb (by linarith only [he,Real.exp_pos (6*N)])

theorem clipping {a : ℝ} (hN : 1 ≤ N) (ha : 2*a+1 ≤ N/2)
    (hm : |p.c-1| ≤ Real.exp (6*N)/16) (hg : 0 < p.g) (hg' : p.g ≤ 1)
    (hV : (normalProduct P : Measure (Ω × ℝ)).real
      {x | Real.exp (6*N)/16 < ‖p.noise φ W x‖} ≤ Real.exp (-a*N)) (ha' : 0 < a) :
    (normalProduct P : Measure (Ω × ℝ)).real ((p.sample φ W).bad N) ≤ 2*Real.exp (-a*N) := by
  let μ : Measure (Ω × ℝ) := normalProduct P
  let T := {r : ℝ | Real.exp (6*(N/2))/4 < |r|}
  let S := {x : Ω × ℝ | Real.exp (6*N)/16 < ‖p.noise φ W x‖}
  have sub : (p.sample φ W).bad N ⊆ S ∪ (Set.univ ×ˢ T) := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl h
    refine Or.inr ⟨Set.mem_univ _,?_⟩
    exact lt_of_not_ge (fun hr => p.outside φ W hN hm hg hg' x (le_of_not_gt h) hr hx)
  have he : μ.real (Set.univ ×ˢ T) = (gaussianReal 0 1).real T := by
    change ((P : Measure Ω).prod (gaussianReal 0 1)).real _ = _
    rw [Measure.real,Measure.prod_prod,measure_univ,one_mul]; rfl
  have ht := gaussian_tail_at (2*a) (by linarith only [ha,ha'] : 1 ≤ N/2) ha
  rw [show -(2*a)*(N/2) = -a*N by ring] at ht
  rw [two_mul]
  exact (measureReal_mono sub).trans
    ((measureReal_union_le (μ := μ) _ _).trans (add_le_add hV (he.trans_le ht)))

end Point
end Critical.Record
