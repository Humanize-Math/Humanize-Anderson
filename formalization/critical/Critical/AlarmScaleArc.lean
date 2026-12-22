import Critical.AlarmScaleFlux

/-! Moving from the natural smoothing time to the final one preserves
the L¹ bound term by term. The ordinary orders above two have an
integrable scale scaling, independently of the length of the arc. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleArcProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    {V D : ℝ → Z → UnitTorusOperator} {a b x y K : ℝ}

def scaling (n : ℕ) (x : ℝ) := (Real.exp x)^(2*n-4)

theorem scaling_pos (n : ℕ) (x : ℝ) : 0 < scaling n x := by unfold scaling; positivity

theorem scaling_mono (n : ℕ) : Monotone (scaling n) :=
  fun _ _ h => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h) _

theorem scaling_cont (n : ℕ) : Continuous (scaling n) := Real.continuous_exp.pow _

theorem scaling_integral (hn : 3 ≤ n) (ha : a ≤ x) :
    (∫ t in Ioc a x, scaling n t) ≤ scaling n x - scaling n a := by
  let k := 2*n-4
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have he (t : ℝ) : Real.exp ((k:ℝ)*t) = scaling n t := Real.exp_nat_mul _ _
  have hd (t : ℝ) : HasDerivAt (scaling n) ((k:ℝ)*scaling n t) t := by
    have hu := ((hasDerivAt_id' t).const_mul (k:ℝ)).exp
    simp only [mul_one,he,mul_comm (scaling n t)] at hu
    exact hu
  have hf := (scaling_cont n).integrableOn_Icc (μ := volume) (a := a) (b := x)
  have hg := hf.mono_set Ioc_subset_Icc_self
  refine (integral_mono hg (hg.const_mul (k:ℝ))
    (fun t => le_mul_of_one_le_left (scaling_pos _ _).le hk)).trans_eq ?_
  rw [← intervalIntegral.integral_of_le ha]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    (scaling_cont n).continuousOn (fun t _ => hd t)
    (((continuous_const (y := (k:ℝ))).mul (scaling_cont n)).intervalIntegrable a x)

def Production (μ : Measure Z) (V D : Z → UnitTorusOperator) (n : ℕ) (t K : ℝ) : Prop :=
  ∀ i : Fin n,
    (∫ z, ‖physicalHeatCumulant μ (peeling t) (vary V D i) z‖) ≤ K * scaling n t

namespace Segment

variable (h : Segment V D a b) {μ : Measure Z} [IsProbabilityMeasure μ]
include h

theorem speed (hx : x ≤ y) (hk : Production μ (V x) (D x) n x K) :
    (∫ z : Ends (Fin n), ‖generator μ (V x) (D x) y z‖) ≤ (n:ℝ)*K*scaling n x := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  let f (i : Fin n) (z : Ends (Fin n)) :=
    ‖physicalHeatCumulant μ (peeling y) (vary (V x) (D x) i) z‖
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (f i) volume :=
    ((h.limit x i).cont μ (peeling y)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu (z : Ends (Fin n)) : ‖generator μ (V x) (D x) y z‖ ≤ ∑ i, f i z :=
    norm_sum_le _ _
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (integrable_finset_sum _ hi) (.of_forall hu)).trans ?_
  rw [integral_finset_sum _ hi]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    ((h.limit x i).compare μ hx).trans (hk i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem displace (hx : x ∈ Icc a b) (hn : 3 ≤ n) (hK : 0 ≤ K)
    (hk : ∀ t ∈ Icc a x, Production μ (V t) (D t) n t K) :
    (∫ z : Ends (Fin n), ‖tensor μ (V x) x z - tensor μ (V a) x z‖) ≤
      (n:ℝ)*K*(scaling n x-scaling n a) := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  let f (t : ℝ) (z : Ends (Fin n)) := ‖generator μ (V t) (D t) x z‖
  have hi : Integrable (uncurry f) ((volume.restrict (Ioc a x)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((h.cont μ x (n := n)).norm.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      ((isCompact_Icc (a := a) (b := x)).prod isCompact_univ)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (le_refl _))
  have hu (z : Ends (Fin n)) : ‖tensor μ (V x) x z - tensor μ (V a) x z‖ ≤
      ∫ t in Ioc a x, f t z := by
    rw [h.evolve μ hx.1 hx.2]
    exact norm_integral_le_integral_norm _
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_right (.of_forall hu)).trans ?_
  refine (integral_integral_swap hi).symm.le.trans ?_
  have hg : Integrable (fun t => (n:ℝ)*K*scaling n t) (volume.restrict (Ioc a x)) :=
    ((scaling_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  refine (integral_mono_ae hi.integral_prod_left hg ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact h.speed ht.2 (hk _ ⟨ht.1.le,ht.2⟩)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (scaling_integral hn hx.1) (by positivity)

end Segment
end Critical.Shield.Alarm.Mass.Force
