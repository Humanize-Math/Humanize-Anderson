import Critical.NodeMeasurable
import Critical.Interpolated
import FixedMass.PhysicalContourGaussianTail

/-!
# Kinetic control after the independent constant shift

The random bounded part belongs to the residual sample alone. The
additional Gaussian coordinate acts by a scalar on the full Fourier
domain. Its clipping probability is smaller than exp(−aN) for every
fixed a on the tail, uniformly in the residual probability space.
-/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory ProbabilityTheory Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type*} {A : Z → Hamiltonian} {g N : ℝ}

def shifted (A : Z → Hamiltonian) (g : ℝ) (x : Z × ℝ) : Hamiltonian :=
  A x.1 - ((g*x.2:ℝ):ℂ) • UnitTorusDomain.subtype

theorem shifted_apply (A : Z → Hamiltonian) (g : ℝ) (x : Z × ℝ) (u : UnitTorusDomain) :
    shifted A g x u = A x.1 u - ((g*x.2:ℝ):ℂ) • (u : UnitTorusL2) := rfl

theorem shifted_eig (g : ℝ) (x : Z × ℝ) (u : UnitTorusDomain) {e : ℝ}
    (hu : A x.1 u = (e:ℂ) • (u : UnitTorusL2)) :
    shifted A g x u = ((e - g*x.2:ℝ):ℂ) • (u : UnitTorusL2) := by
  rw [shifted_apply,hu,Complex.ofReal_sub,sub_smul]

variable [MeasurableSpace Z] (d : RandomPrincipal A)

def clip (N : ℝ) : Set (Z × ℝ) :=
  {x | Real.exp (6*N)/4 < ‖d.V x.1‖ ∨ Real.exp (6*N)/4 < |x.2|}

theorem measurable_clip (N : ℝ) : MeasurableSet (clip d N) := by
  have hm := RandomPrincipal.measurable_norm _ d.measurable_apply
  exact (measurableSet_lt measurable_const (hm.comp measurable_fst)).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))

theorem kinetic_of_bounds (hc : |d.c-1| ≤ 1/2) (hg : 0 < g) (hg' : g ≤ 1)
    (x : Z × ℝ) (hV : ‖d.V x.1‖ ≤ Real.exp (6*N)/4) (hr : |x.2| ≤ Real.exp (6*N)/4)
    (u : UnitTorusDomain) :
    ‖shifted A g x u - torusFreeGenerator 1 u‖ ≤
      ‖torusFreeGenerator 1 u‖/2 + Real.exp (6*N)*‖(u : UnitTorusL2)‖ := by
  have hfree : bareDomainOperator 1 = torusFreeGenerator 1 := by
    simp [bareDomainOperator]
  have he : shifted A g x u - torusFreeGenerator 1 u =
      ((d.c-1:ℝ):ℂ) • torusFreeGenerator 1 u +
        (d.V x.1 u - ((g*x.2:ℝ):ℂ) • (u : UnitTorusL2)) := by
    rw [shifted_apply,d.lowerOrder,hfree,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans ?_))
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg (torusFreeGenerator 1 u))]
  · have hgr : |g*x.2| ≤ Real.exp (6*N)/4 := by
      rw [abs_mul,abs_of_pos hg]
      exact (mul_le_of_le_one_left (abs_nonneg _) hg').trans hr
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    refine (add_le_add ((d.V x.1).le_opNorm _) le_rfl).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hV,hgr,Real.exp_pos (6*N)]) (norm_nonneg _)

theorem kinetic (hc : |d.c-1| ≤ 1/2) (hg : 0 < g) (hg' : g ≤ 1)
    (x : Z × ℝ) (hx : x ∉ clip d N) (u : UnitTorusDomain) :
    ‖shifted A g x u - torusFreeGenerator 1 u‖ ≤
      ‖torusFreeGenerator 1 u‖/2 + Real.exp (6*N)*‖(u : UnitTorusL2)‖ :=
  kinetic_of_bounds d hc hg hg' x (le_of_not_gt fun h => hx (Or.inl h))
    (le_of_not_gt fun h => hx (Or.inr h)) u

theorem clip_bound (P : ProbabilityMeasure Z) (N : ℝ) :
    (normalProduct P : Measure (Z × ℝ)).real (clip d N) ≤
      (P : Measure Z).real {z | Real.exp (6*N)/4 < ‖d.V z‖} +
        (gaussianReal 0 1).real {r : ℝ | Real.exp (6*N)/4 < |r|} := by
  let B := {z | Real.exp (6*N)/4 < ‖d.V z‖}
  let D := {r : ℝ | Real.exp (6*N)/4 < |r|}
  have he : clip d N = (B ×ˢ Set.univ) ∪ (Set.univ ×ˢ D) := by
    ext x
    simp [clip,B,D]
  rw [he]
  let μ := (P : Measure Z).prod (gaussianReal 0 1)
  refine (measureReal_union_le (μ := μ) (B ×ˢ Set.univ) (Set.univ ×ˢ D)).trans_eq ?_
  simp only [Measure.real,μ,Measure.prod_prod,measure_univ,mul_one,one_mul,B,D]

theorem gaussian_tail_at (a : ℝ) (hN : 1 ≤ N) (ha : a+1 ≤ N) :
    (gaussianReal 0 1).real {r : ℝ | Real.exp (6*N)/4 < |r|} ≤ Real.exp (-a*N) := by
  have hn : 0 ≤ N := zero_le_one.trans hN
  have hh : N^2 ≤ (Real.exp (6*N)/4)^2/(2*1) := by
    have hs := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (6*N)) 2
    linarith only [hs,hn,sq_nonneg N]
  refine (measureReal_centeredGaussian_large_coordinate_le (v := 1) (V := 1)
    (L := Real.exp (6*N)/4) (by norm_num) (by norm_num) (by positivity)).trans ?_
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hh,hN,mul_le_mul_of_nonneg_right ha hn]

theorem gaussian_tail (a : ℝ) :
    ∀ᶠ N : ℝ in atTop,
      (gaussianReal 0 1).real {r : ℝ | Real.exp (6*N)/4 < |r|} ≤ Real.exp (-a*N) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (a+1)] with N hN hn
  exact gaussian_tail_at a hN hn

theorem clipping (P : ProbabilityMeasure Z) {a C : ℝ}
    (hN : 1 ≤ N) (ha : a+1 ≤ N)
    (hV : (P : Measure Z).real {z | Real.exp (6*N)/4 < ‖d.V z‖} ≤ C*Real.exp (-a*N)) :
    (normalProduct P : Measure (Z × ℝ)).real (clip d N) ≤ (C+1)*Real.exp (-a*N) := by
  rw [add_mul,one_mul]
  exact (clip_bound d P N).trans (add_le_add hV (gaussian_tail_at a hN ha))

end Critical.Modes

