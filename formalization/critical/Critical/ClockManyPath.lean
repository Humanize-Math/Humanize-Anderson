import Critical.ClockManyTransport

/-! Prefix propagation preserves the rapid initial-layer decay. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance manyArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance manyArcProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    {V D : ℝ → Z → UnitTorusOperator} {a b x y K : ℝ}


namespace Segment

variable (h : Segment V D a b) {μ : Measure Z} [IsProbabilityMeasure μ]
include h

theorem summed_displacement (hx : x ∈ Icc a b) (hn : 3 ≤ n) (hK : 0 ≤ K)
    (hk : ∀ t ∈ Ioo a b, (∫ z : Ends (Fin n), ‖generator μ (V t) (D t) t z‖) ≤ K * scaling n t) :

    (∫ z : Ends (Fin n), ‖tensor μ (V x) x z - tensor μ (V a) x z‖) ≤
      K*(scaling n x-scaling n a) := by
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
  have hg : Integrable (fun t => K*scaling n t) (volume.restrict (Ioc a x)) :=
    ((scaling_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  refine (integral_mono_ae hi.integral_prod_left hg ?_).trans ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have hu : t ∈ Ioo a b := ⟨ht.1,ht.2.trans_le hx.2⟩
    exact (Mean.Tree.generator_contract μ h hu ht.2.le).trans (hk _ hu)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (scaling_integral hn hx.1) (by positivity)

end Segment


variable {μ : Measure Z} [IsProbabilityMeasure μ]

structure Summed (μ : Measure Z) (V D : ℕ → ℝ → Z → UnitTorusOperator)
    (r : ℕ → ℝ) (l n : ℕ) (d k e : ℝ) : Prop where
  hk : 0 ≤ k
  he : 0 ≤ e
  order : 3 ≤ n
  increasing : ∀ j ≤ l, r j ≤ r (j+1)
  smooth : ∀ j ≤ l, Segment (V j) (D j) (r j) (r (j+1))
  initial : loadAt μ (V 0 (r 0)) n (r 0) ≤ d * scaling n (r 0)
  speed : ∀ j ≤ l, ∀ t ∈ Ioo (r j) (r (j+1)),
    (∫ z : Ends (Fin n), ‖generator μ (V j t) (D j t) t z‖) ≤ k * scaling n t
  jumps : ∀ j < l, rangeAt μ (V (j+1) (r (j+1))) (V j (r (j+1))) n (r (j+1)) ≤
    e * scaling n (r (j+1))

namespace Summed

variable {V D : ℕ → ℝ → Z → UnitTorusOperator} {r : ℕ → ℝ} {l : ℕ} {d k e : ℝ}
  (s : Summed μ V D r l n d k e)
include s

theorem segment {j : ℕ} (hj : j ≤ l) (hu : loadAt μ (V j (r j)) n (r j) ≤
    d*scaling n (r 0)+(k+(j:ℝ)*e)*scaling n (r j)) {x : ℝ} (hx : x ∈ Icc (r j) (r (j+1))) :
    loadAt μ (V j x) n x ≤ d*scaling n (r 0)+(k+(j:ℝ)*e)*scaling n x := by
  have h := s.smooth j hj
  have hs := h.summed_displacement hx s.order s.hk (s.speed j hj)
  have hh := h.value.limit (r j) n
  have he := (hh.compare μ hx.1).trans hu
  refine (loadAt_tri (h.value.limit x n) hh μ x).trans ((add_le_add hs he).trans ?_)
  have he' := s.he
  linarith only [mul_le_mul_of_nonneg_left (scaling_mono n hx.1) (show 0 ≤ (j:ℝ)*e by positivity)]

theorem start (j : ℕ) (hj : j ≤ l) : loadAt μ (V j (r j)) n (r j) ≤
    d*scaling n (r 0)+(k+(j:ℝ)*e)*scaling n (r j) := by
  induction j with
  | zero =>
    have hk := s.hk
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact s.initial.trans (le_add_of_nonneg_right (mul_nonneg hk (scaling_pos _ _).le))
  | succ j ih =>
    have h := Nat.le_of_succ_le hj
    have hu := s.segment h (ih h) (x := r (j+1)) ⟨s.increasing _ h,le_rfl⟩
    refine (loadAt_tri ((s.smooth _ hj).value.limit _ n)
      ((s.smooth _ h).value.limit _ n) μ _).trans ((add_le_add (s.jumps j hj) hu).trans_eq ?_)
    rw [Nat.cast_succ]; ring

theorem bound (j : ℕ) (hj : j ≤ l) (x : ℝ) (hx : x ∈ Icc (r j) (r (j+1))) :
    loadAt μ (V j x) n x ≤ d*scaling n (r 0)+(k+(l:ℝ)*e)*scaling n x :=
  (s.segment hj (s.start _ hj) hx).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) s.he)) (scaling_pos _ _).le))

end Summed
end Critical.Shield.Alarm.Mass.Force

