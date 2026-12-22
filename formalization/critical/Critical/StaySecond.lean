import Critical.StayQuad
import Critical.StaySeries
import Critical.StayReflect

/-! Limit of the finite pairing sums in T:ybound. Only the two
momentum-conserving pairings and the fourth cumulant contribute.
All Fourier truncations are removed at the fixed cutoff. -/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S g D c B : ℝ} (a : Source Q d S) (k l : Grid 4)

private theorem pair_int (hb : ∀ x, ‖a.W x‖ ≤ B) (j : Grid 4) :
    Integrable (a.pair k l j) (Q : Measure Ω) :=
  (integrable_const (B^2)).mono' (a.pair_meas k l j).aestronglyMeasurable
    (.of_forall fun x => (a.pair_bound k l j x).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2))

private theorem product_int (hb : ∀ x, ‖a.W x‖ ≤ B) (i j : Grid 4) :
    Integrable (fun x => conj (centeredPair Q (a.pair k l) i x) *
      centeredPair Q (a.pair k l) j x) (Q : Measure Ω) := by
  let F := a.pair k l
  let U (i : Grid 4) := B^2 + ‖∫ x, F i x ∂(Q : Measure Ω)‖
  have hh (i : Grid 4) (x : Ω) : ‖centeredPair Q F i x‖ ≤ U i :=
    (norm_sub_le _ _).trans (add_le_add
      ((a.pair_bound k l i x).trans (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)) le_rfl)
  have hm (i : Grid 4) : Measurable (centeredPair Q F i) :=
    (a.pair_meas k l i).sub measurable_const
  refine (integrable_const (U i * U j)).mono'
    (((Complex.continuous_conj.measurable.comp (hm i)).mul (hm j)).aestronglyMeasurable) ?_
  exact .of_forall fun x => by
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hh i x) (hh j x) (norm_nonneg _) ((norm_nonneg _).trans (hh i x))

variable (hg : 0 < g) (hs : 0 < S)
include hg hs

theorem centered_wave (h : Covariant Q d) (hb : ∀ x, ‖a.W x‖ ≤ B) (x : Ω) :
    HasSum (fun j => (greenSymbol a.G S g j : ℂ)*centeredPair Q (a.pair k l) j x)
      ((torusOperatorFourierBasis 1).repr (a.y g k x) l) := by
  rw [a.y_repr k l hg hs h]
  apply centered_sum Q (a.pair k l) (greenSymbol a.G S g) (a.quad k l g)
    (a.pair_int k l hb) (a.quad_series k l hg hs)
    (integrable_const (B^2 + (‖a.kernel g‖*B)^2))
  intro w t
  have hc (j) : ‖a.W w (torusOperatorMode 1 j)‖ ≤ B := by
    refine ((a.W w).le_opNorm _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    exact hb w
  exact (a.partial_bound k l hg hs w t).trans
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hc l) 2)
      (pow_le_pow_left₀ (norm_nonneg _)
        (((a.kernel g).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _))) 2))

theorem y_variance (hu : g ≤ 1) (h : Covariant Q d) (hb : ∀ x, ‖a.W x‖ ≤ B)
    (hc : 0 < c) (hd : 0 ≤ D)
    (hp : ∀ l i j : Grid 4, (∫ x, conj (centeredPair Q (a.pair k l) i x) *
        centeredPair Q (a.pair k l) j x ∂(Q : Measure Ω)).re ≤
      D*g^4*S^4*pairWeight c S a.G l*pairMajor c S g a.G k l i j) :
    Variance Q (a.y g k) (fun l =>
      (D*(2*greenCost c+(greenCost c)^2))*g^(63/16:ℝ)*S^2*pairWeight c S a.G l) := by
  have hx (l : Grid 4) (t : Finset (Grid 4)) :
      (∑ i ∈ t, ∑ j ∈ t, greenSymbol a.G S g i * greenSymbol a.G S g j *
        (∫ x, conj (centeredPair Q (a.pair k l) i x) *
          centeredPair Q (a.pair k l) j x ∂(Q : Measure Ω)).re) ≤
        D*(2*greenCost c+(greenCost c)^2)*g^(63/16:ℝ)*S^2*pairWeight c S a.G l := by
    have hh := pair_sum hc a.cube hs hg hu k l t
    have ht : 0 ≤ pairWeight c S a.G l := (Real.exp_pos _).le
    have he : g^4*g^(-1/16:ℝ) = g^(63/16:ℝ) := by
      rw [← Real.rpow_natCast g 4,← Real.rpow_add hg]
      norm_num
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ D*g^4*S^2*pairWeight c S a.G l)).trans_eq ?_)
    · rw [← mul_assoc,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hp l i j)
          (mul_pos (a.positive hg hs i) (a.positive hg hs j)).le).trans_eq (by ring)
    · rw [← he]
      ring
  have he (l) := centered_series Q (a.pair k l) (greenSymbol a.G S g)
    (fun x => (torusOperatorFourierBasis 1).repr (a.y g k x) l)
    (a.product_int k l hb) (a.centered_wave k l hg hs h hb) (hx l)
  exact ⟨fun l => (he l).1,fun l => (he l).2⟩

end Critical.Stay.Source
