import Critical.AlarmScaleArc

/-! Piecewise transport at the natural heat radius. The accumulation
of the smooth sources is bounded by the scale integral, while the
insertions enter additively without any multiplier. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance scaleRunFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance scaleRunProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {n l : ℕ} {μ : Measure Z} [IsProbabilityMeasure μ]
    {V D : ℕ → ℝ → Z → UnitTorusOperator} {r : ℕ → ℝ} {a b k e d : ℝ}

def loadAt (μ : Measure Z) (V : Z → UnitTorusOperator) (n : ℕ) (x : ℝ) :=
  ∫ z : Ends (Fin n), ‖tensor μ V x z‖

def rangeAt (μ : Measure Z) (V U : Z → UnitTorusOperator) (n : ℕ) (x : ℝ) :=
  ∫ z : Ends (Fin n), ‖tensor μ V x z - tensor μ U x z‖

theorem loadAt_tri {U W : Z → UnitTorusOperator} (h : Limited (fun _ : Fin n => U))
    (g : Limited (fun _ : Fin n => W)) (μ : Measure Z) [IsProbabilityMeasure μ] (x : ℝ) :
    loadAt μ U n x ≤ rangeAt μ U W n x + loadAt μ W n x := by
  letI : BorelSpace (Ends (Fin n)) := ends_borel
  have hc : Continuous (tensor (I := Fin n) μ U x) := h.cont μ (peeling x)
  have he : Continuous (tensor (I := Fin n) μ W x) := g.cont μ (peeling x)
  have hi := (hc.sub he).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := he.norm.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  unfold loadAt rangeAt
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.add hj)
    (.of_forall fun z => sub_le_iff_le_add.mp (norm_sub_norm_le _ _))

theorem loadAt_cost (μ : Measure Z)
    (U : Z → UnitTorusOperator) (hn : 3 ≤ n) (x : ℝ) :
    cost 0 x (tensor (I := Fin n) μ U x) = loadAt μ U n x / scaling n x := by
  simp only [cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul,loadAt,scaling]
  nth_rw 1 [show 2*n = (2*n-4)+4 by omega]
  rw [pow_add,mul_div_mul_right _ _ (pow_ne_zero _ (Real.exp_pos _).ne')]

structure Schedule (μ : Measure Z) (V D : ℕ → ℝ → Z → UnitTorusOperator)
    (r : ℕ → ℝ) (l n : ℕ) (d k e : ℝ) : Prop where
  hd : 0 ≤ d
  hk : 0 ≤ k
  he : 0 ≤ e
  order : 3 ≤ n
  increasing : ∀ j ≤ l, r j ≤ r (j+1)
  smooth : ∀ j ≤ l, Segment (V j) (D j) (r j) (r (j+1))
  initial : loadAt μ (V 0 (r 0)) n (r 0) ≤ d * scaling n (r 0)
  speed : ∀ j ≤ l, ∀ t ∈ Icc (r j) (r (j+1)), Production μ (V j t) (D j t) n t k
  jumps : ∀ j < l, rangeAt μ (V (j+1) (r (j+1))) (V j (r (j+1))) n (r (j+1)) ≤
    e * scaling n (r (j+1))

namespace Schedule

variable (s : Schedule μ V D r l n d k e)
include s

theorem segment {j : ℕ} (hj : j ≤ l) (hu : loadAt μ (V j (r j)) n (r j) ≤
    (d+(n:ℝ)*k+(j:ℝ)*e) * scaling n (r j)) {x : ℝ} (hx : x ∈ Icc (r j) (r (j+1))) :
    loadAt μ (V j x) n x ≤ (d+(n:ℝ)*k+(j:ℝ)*e)*scaling n x := by
  have h := s.smooth j hj
  have hs := h.displace hx s.order s.hk (fun t ht =>
    s.speed j hj t ⟨ht.1,ht.2.trans hx.2⟩)
  have hh := h.value.limit (r j) n
  have he := (hh.compare μ hx.1).trans hu
  refine (loadAt_tri (h.value.limit x n) hh μ x).trans ((add_le_add hs he).trans ?_)
  have hd := s.hd
  have he' := s.he
  linarith only [mul_le_mul_of_nonneg_left (scaling_mono n hx.1) (show 0 ≤ d+(j:ℝ)*e by positivity)]

theorem start (j : ℕ) (hj : j ≤ l) : loadAt μ (V j (r j)) n (r j) ≤
    (d+(n:ℝ)*k+(j:ℝ)*e)*scaling n (r j) := by
  induction j with
  | zero =>
    have hk := s.hk
    refine s.initial.trans (mul_le_mul_of_nonneg_right ?_ (scaling_pos _ _).le)
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    have h := Nat.le_of_succ_le hj
    have hu := s.segment h (ih h) (x := r (j+1)) ⟨s.increasing _ h,le_rfl⟩
    refine (loadAt_tri ((s.smooth _ hj).value.limit _ n)
      ((s.smooth _ h).value.limit _ n) μ _).trans ((add_le_add (s.jumps j hj) hu).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

theorem charge (j : ℕ) (hj : j ≤ l) (x : ℝ) (hx : x ∈ Icc (r j) (r (j+1))) :
    cost 0 x (tensor (I := Fin n) μ (V j x) x) ≤ d+(n:ℝ)*k+(l:ℝ)*e := by
  rw [loadAt_cost μ _ s.order,(div_le_iff₀ (scaling_pos n x))]
  exact (s.segment hj (s.start _ hj) hx).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) s.he)) (scaling_pos _ _).le)

end Schedule
end Critical.Shield.Alarm.Mass.Force
