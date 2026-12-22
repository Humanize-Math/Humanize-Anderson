import Critical.AlarmTransport
import Critical.AlarmMeanStripped

/-! The target heat smoothing is held fixed across the earlier
intervals. Each flow contributes only its weighted derivative and
each correction contributes the exact L¹ cost of its jump. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

def jumpCost (t : ℕ → ℝ) (f : ℕ → ℝ → UnitTorusL2) (j : ℕ) :=
  volumeCost (f (j+1) (t (j+1)) - f j (t (j+1)))

theorem transport_pieces {t : ℕ → ℝ} {f : ℕ → ℝ → UnitTorusL2}
    {k : ℕ} {y A : ℝ} (hA : 0 ≤ A)
    (hy : y ∈ Icc (t k) (t (k+1))) (h : ∀ j ≤ k, t j ≤ t (j+1))
    (hf : ∀ j ≤ k, ContinuousOn (f j) (Icc (t j) (t (j+1))))
    (hd : ∀ j ≤ k, ∀ x ∈ Ioo (t j) (t (j+1)), x ≤ y →
      ∃ d, HasDerivAt (f j) d x ∧ volumeCost d ≤ A * Real.exp (x-y)) :
    volumeCost (f k y) ≤ volumeCost (f 0 (t 0)) + A +
      ∑ j ∈ Finset.range k, jumpCost t f j := by
  let F : ℝ → ℝ := fun x => A*Real.exp (x-y)
  have he (j : ℕ) (hj : j ≤ k) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) (hxy : x ≤ y) :
      volumeCost (f j x) - F x ≤ volumeCost (f j (t j)) - F (t j) := by
    refine volumeCost_transport ((hf j hj).mono (Icc_subset_Icc_right hx.2))
      (show ContinuousOn F (Icc (t j) x) by unfold F; fun_prop) ?_ (right_mem_Icc.mpr hx.1)
    intro z hz
    obtain ⟨d,h₁,h₂⟩ := hd j hj z ⟨hz.1,hz.2.trans_le hx.2⟩ (hz.2.le.trans hxy)
    refine ⟨d,F z,h₁,?_,h₂⟩
    simpa only [F,mul_one] using (((hasDerivAt_id' z).sub_const y).exp.const_mul A)
  have hi (j : ℕ) (hj : j ≤ k) (hjy : t j ≤ y) :
      volumeCost (f j (t j)) - F (t j) ≤ volumeCost (f 0 (t 0)) +
        ∑ l ∈ Finset.range j, jumpCost t f l := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,add_zero]
      exact sub_le_self _ (mul_nonneg hA (Real.exp_pos _).le)
    | succ j ih =>
      have hc := h j (Nat.le_of_succ_le hj)
      have hh := he j (Nat.le_of_succ_le hj) _ (right_mem_Icc.mpr hc) hjy
      have hh' := ih (Nat.le_of_succ_le hj) (hc.trans hjy)
      have ht : volumeCost (f (j+1) (t (j+1))) ≤
          volumeCost (f j (t (j+1))) + jumpCost t f j := volumeCost_shift _ _
      rw [Finset.sum_range_succ]
      linarith only [hh,hh',ht]
  have hr := (he k le_rfl _ hy le_rfl).trans (hi k le_rfl hy.1)
  have hv : F y = A := by simp [F]
  rw [hv] at hr
  linarith only [hr]

theorem cubic_weight {x y : ℝ} (hxy : x ≤ y) (s : ℝ) {A : ℝ} (hA : 0 ≤ A) (B : ℝ) :
    radiusTime x * (A+B*Real.exp (-(x-s))) ≤
      radiusTime y * (A+B*Real.exp (-(y-s))) * Real.exp (x-y) := by
  have he (z : ℝ) : radiusTime x * Real.exp z = Real.exp (2*x+z) := by
    rw [radiusTime,sq,← Real.exp_add,← Real.exp_add, two_mul]
  have hg (z : ℝ) : radiusTime y * Real.exp z = Real.exp (2*y+z) := by
    rw [radiusTime,sq,← Real.exp_add,← Real.exp_add,two_mul]
  have h₁ : radiusTime x ≤ radiusTime y * Real.exp (x-y) := by
    rw [hg,radiusTime,sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hxy])
  have h₂ : radiusTime x * Real.exp (-(x-s)) =
      radiusTime y * (Real.exp (-(y-s)) * Real.exp (x-y)) := by
    rw [he,← Real.exp_add,hg]
    ring_nf
  linarith only [mul_le_mul_of_nonneg_right h₁ hA,congrArg (fun z => z*B) h₂]

def twoAt {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (V : Z → UnitTorusOperator) (b y : ℝ) :=
  diagonalError μ V y b

def slot (a : RealAxis.HeatSymbol) (x y : ℝ) : UnitTorusL2 :=
  (4:ℂ) • green a (radiusTime x) (diagonal y) +
    ((2*link a x 0:ℝ):ℂ) • diagonal y

def threeAt {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (b x y : ℝ) :=
  connectedThird μ V y - ((b^2:ℝ):ℂ) • slot a x y

theorem threeAt_self {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (b y : ℝ) :
    threeAt μ V a b y y = splitError μ V a y b := rfl

end Critical.Shield.Alarm.Mass
