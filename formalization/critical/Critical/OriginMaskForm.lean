import Critical.OriginMaskCosine

/-! Second differences of quadratic readings tested on local waves.
This step requires neither a sign condition on the derivative nor
a symmetry condition on the multiplier. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Alarm Alarm.Mass Set

variable {σ κ : ℝ} {x : UnitTorus}

def quadratic (T : Op) (f : H) := ⟪T f,f⟫_ℂ

theorem quadratic_turn (T : Op) (f : H) (k : I) (x : UnitTorus) :
    quadratic T (turn k x • f) = quadratic T f := by
  rw [quadratic,quadratic,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,Complex.conj_mul',turn_norm]
  norm_num

theorem Trio.cost {u v w : H} (h : Trio u v w C σ)
    (T : Op) (hb : ‖T‖ ≤ D) :
    ‖quadratic T w - 2*quadratic T u + quadratic T v‖ ≤ 4*D*C^2*σ^6 := by
  have he : quadratic T w - 2*quadratic T u + quadratic T v =
      (quadratic T (v-u) + quadratic T (w-u)) +
      (⟪T (v-u+(w-u)),u⟫_ℂ + ⟪T u,v-u+(w-u)⟫_ℂ) := by
    simp only [quadratic,map_add,map_sub,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right]
    ring
  have hD := (norm_nonneg _).trans hb
  have hb' (f g : H) (R S : ℝ) (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ S) :
      ‖⟪T f,g⟫_ℂ‖ ≤ D*R*S :=
    (norm_inner_le_norm _ _).trans (mul_le_mul ((T.le_opNorm _).trans (mul_le_mul hb hf
      (norm_nonneg _) hD)) hg (norm_nonneg _) (mul_nonneg hD ((norm_nonneg _).trans hf)))
  have hc : ‖⟪T (v-u+(w-u)),u⟫_ℂ‖ ≤ D*(C*σ^4)*(C*σ^2) := hb' _ _ _ _ h.both h.center
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  exact (add_le_add (add_le_add (hb' _ _ _ _ h.up h.up) (hb' _ _ _ _ h.down h.down))
    (add_le_add hc (hb' _ _ _ _ h.center h.both))).trans_eq (by ring)

def cellMap (b : Cover r) (i : Fin b.n) (Φ : Op) : H →ₗ[ℂ] H where
  toFun f := slice b i (Φ f)
  map_add' f g := by
    rw [map_add,← sub_neg_eq_add,← sub_neg_eq_add,slice_sub]
    rw [show -Φ g = 0-Φ g by rw [zero_sub],slice_sub]
    have h₀ : slice b i 0 = 0 := norm_le_zero_iff.mp
      ((slice_norm b i 0).trans_eq norm_zero)
    rw [h₀,zero_sub]
  map_smul' c f := by
    rw [map_smul]
    apply Lp.ext
    filter_upwards [slice_ae b i (c • Φ f),slice_ae b i (Φ f),
      Lp.coeFn_smul c (Φ f),Lp.coeFn_smul c (slice b i (Φ f))] with y hy hf hc he
    change (slice b i (c • Φ f)) y = (c • slice b i (Φ f)) y
    rw [hy,he,Pi.smul_apply,hf]
    by_cases h : b.label y = i <;> simp [h,hc]

theorem multiplier_cost (q : C(UnitTorus,ℝ)) (hd : 0 ≤ D) (hb : ∀ x, |q x| ≤ D) :
    ‖Screen.multiplication q‖ ≤ D := by
  refine (torusMultiplication_norm_le _).trans (ContinuousMap.norm_le _ hd |>.mpr ?_)
  intro x
  change ‖(q x:ℂ)‖ ≤ D
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hb x

theorem cell_null (b : Cover r) (i : Fin b.n) (Φ : Op) (q : C(UnitTorus,ℝ))
    (hs : ∀ y, b.label y = i → q y = 0) (f : H) :
    quadratic (Screen.multiplication q) (cellMap b i Φ f) = 0 := by
  let g : C(UnitTorus,ℂ) := ⟨fun x => (q x:ℂ),Complex.continuous_ofReal.comp q.continuous⟩
  have he : torusMultiplication g (slice b i (Φ f)) = 0 := by
    apply Lp.ext
    filter_upwards [slice_ae b i (Φ f),torusMultiplication_coe g (slice b i (Φ f)),
      Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy ht h₀
    rw [ht,hy,h₀]
    by_cases h : b.label y = i
    · simp [g,hs y h]
    · simp [h]
  change ⟪torusMultiplication g (slice b i (Φ f)),slice b i (Φ f)⟫_ℂ = _
  rw [he,inner_zero_left]

theorem cell_quadratic (b : Cover r) (Φ : Op) (q : C(UnitTorus,ℝ))
    (M t : ℝ) (f : H) :
    quadratic (Screen.correction M t Φ (Screen.multiplication q)) f =
      ((M/t:ℝ):ℂ)*∑ i, quadratic (Screen.multiplication q) (cellMap b i Φ f) := by
  let g : C(UnitTorus,ℂ) := ⟨fun x => (q x:ℂ),Complex.continuous_ofReal.comp q.continuous⟩
  have hh (i : Fin b.n) : quadratic (Screen.multiplication q) (cellMap b i Φ f) =
      ⟪slice b i (torusMultiplication g (Φ f)),Φ f⟫_ℂ := by
    have hm : torusMultiplication g (slice b i (Φ f)) = slice b i (torusMultiplication g (Φ f)) := by
      apply neg_injective
      have h := slice_mul b i g (Φ f)
      rw [← zero_sub,slice_sub,show slice b i 0 = 0 from norm_le_zero_iff.mp
        ((slice_norm b i 0).trans_eq norm_zero),zero_sub] at h
      exact h.symm
    change ⟪torusMultiplication g (slice b i (Φ f)),slice b i (Φ f)⟫_ℂ = _
    rw [hm,slice_inner]
  simp_rw [hh]
  rw [← sum_inner,slice_sum,quadratic,Screen.correction,ContinuousLinearMap.smul_apply,
    inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_left]
  rfl

end Critical.Shield.Method.Vary.Gauge.Shot
