import Critical.AlarmScaleArray
import FixedMass.OrdinaryCumulantFlow

/-! Regularity needed for differentiating a covariance of operators.
The bounds here are deterministic and may depend on the full cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleSmoothFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ}
    {V D : ℝ → Z → UnitTorusOperator} {a b x y : ℝ}

structure Windowed (V : ℝ → Z → UnitTorusOperator) : Prop where
  meas : ∀ t f, Measurable (fun z => V t z f)
  cont : ∀ z, Continuous (fun t => V t z)
  bound : ∃ B, 0 ≤ B ∧ ∀ t z, ‖V t z‖ ≤ B

theorem Windowed.limit (h : Windowed V) (x : ℝ) (n : ℕ) :
    Limited (fun _ : Fin n => V x) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  exact ⟨fun _ => h.meas _,B,hB,fun _ => hb x⟩

def vary (V D : Z → UnitTorusOperator) (i j : Fin n) :=
  if j = i then D else V

theorem Windowed.vary (h : Windowed V) (g : Windowed D) (i j : Fin n) :
    Windowed (fun t => Force.vary (V t) (D t) i j) := by
  by_cases he : j = i
  · simp only [Force.vary,if_pos he]
    exact g
  · simp only [Force.vary,if_neg he]
    exact h

theorem Windowed.array {U : ℝ → Fin n → Z → UnitTorusOperator}
    (h : ∀ i, Windowed (fun t => U t i)) :
    ∃ B, 0 ≤ B ∧ ∀ t i z, ‖U t i z‖ ≤ B := by
  choose B hB hb using fun i => (h i).bound
  exact ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hB i,fun t i z =>
    (hb i t z).trans (Finset.single_le_sum (f := B) (fun k _ => hB k) (Finset.mem_univ _))⟩

theorem Windowed.joint (μ : Measure Z) [IsFiniteMeasure μ]
    {U : ℝ → Fin n → Z → UnitTorusOperator} (h : ∀ i, Windowed (fun t => U t i)) (y : ℝ) :
    Continuous (fun p : ℝ × Ends (Fin n) => physicalHeatCumulant μ (peeling y) (U p.1) p.2) := by
  let H := physicalHeatVector (L := 1) (peeling y)
  let Y (i : Fin n) (p : ℝ × Ends (Fin n)) (z : Z) :=
    physicalHeatSmoothedKernel (peeling y) (U p.1 i z) (p.2 (i,false),p.2 (i,true))
  have hc (i : Fin n) (z : Z) : Continuous (fun p => Y i p z) := by
    have hu : Continuous (fun p : ℝ × Ends (Fin n) => U p.1 i z) :=
      ((h i).cont z).comp continuous_fst
    have ht (u : Bool) : Continuous (fun p : ℝ × Ends (Fin n) => H (p.2 (i,u))) :=
      (continuous_physicalHeatVector _).comp ((continuous_apply _).comp continuous_snd)
    exact (ht false).inner (hu.clm_apply (ht true))
  have hm (i : Fin n) (p : ℝ × Ends (Fin n)) : Measurable (Y i p) :=
    measurable_kernelPair ((h i).meas p.1) (H (p.2 (i,false))) (H (p.2 (i,true)))
  obtain ⟨K,hK,hk⟩ := exists_norm_physicalHeatSmoothedKernel_le (peeling y)
  obtain ⟨B,_,hb⟩ := Windowed.array h
  apply continuous_iff_continuousOn_univ.mpr
  exact uvOrderedCumulant_continuousOn_of_sample_envelope (P := μ) Y
    (B := fun _ => K*B) (fun l => integrable_const ((K*B)^l))
    (fun i z => (hc i z).continuousOn) hm fun i p _ z =>
      (hk _ _).trans (mul_le_mul_of_nonneg_left (hb _ _ _) hK)

def fixTime (a b t : ℝ) := max a (min b t)

theorem fixTime_range (h : a ≤ b) (t : ℝ) : fixTime a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem fixTime_same (h : x ∈ Icc a b) : fixTime a b x = x := by
  rw [fixTime,min_eq_right h.2,max_eq_right h.1]

theorem Windowed.of_interval (hab : a ≤ b) (V : ℝ → Z → UnitTorusOperator)
    (hm : ∀ t ∈ Icc a b, ∀ f, Measurable (fun z => V t z f))
    (hc : ∀ z, ContinuousOn (fun t => V t z) (Icc a b))
    (hb : ∃ B, ∀ t ∈ Icc a b, ∀ z, ‖V t z‖ ≤ B) :
    Windowed (V ∘ fixTime a b) := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨fun t => hm _ (fixTime_range hab t),fun z => ?_,
    |B|,abs_nonneg _,fun t z => (hB _ (fixTime_range hab t) z).trans (le_abs_self _)⟩
  exact (hc z).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) (fixTime_range hab)

end Critical.Shield.Alarm.Mass.Force
