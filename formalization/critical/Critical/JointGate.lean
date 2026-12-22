import Critical.JointLadder

/-! A single earlier mask contributes its variation times the local
Dirichlet solution's mass on the union of the two active sets. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 90000

variable (F G : ℕ → C(UnitTorus,ℝ)) (l : ℕ)

theorem measurable_union : MeasurableSet (activeUnion F G l) :=
  (measurableSet_eq_fun (F l).continuous.measurable measurable_const).compl.union
    (measurableSet_eq_fun (G l).continuous.measurable measurable_const).compl

def charge (w : UnitTorusL2) :=
  ∫ x, (activeUnion F G l).indicator (fun y => ‖w y‖^2) x ∂(volume : Measure UnitTorus)

theorem charge_le (w : UnitTorusL2) : charge F G l w ≤ ‖w‖^2 := by
  have hi := (Lp.memLp w).integrable_norm_pow (p := 2) (by decide)
  rw [← complexL2_integral_norm_sq]
  refine integral_mono (hi.indicator (measurable_union F G l)) hi fun x => ?_
  by_cases hx : x ∈ activeUnion F G l
  · rw [Set.indicator_of_mem hx]
  rw [Set.indicator_of_not_mem hx]
  exact sq_nonneg _

private theorem product_integrable (f : C(UnitTorus,ℝ)) (u : UnitTorusL2) :
    Integrable (fun x => f x * ‖u x‖^2) (volume : Measure UnitTorus) := by
  have hi := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  refine (hi.const_mul ‖f‖).mono'
    (f.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (sq_nonneg _)

theorem gate_bound (Φ : Operator) (u : UnitTorusL2)
    {t M Y : ℝ} (ht : 0 < t) (hm : 0 ≤ M)
    (h : ∀ᵐ x ∂(volume : Measure UnitTorus),
      Φ u x ≠ 0 → x ∈ activeUnion F G l → |F l x - G l x| ≤ t*Y) :
    |Local.quad (Screen.correction M t Φ (Screen.multiplication (F l)) -
      Screen.correction M t Φ (Screen.multiplication (G l))) u| ≤
      M*Y*charge F G l (Φ u) := by
  have hi := (Lp.memLp (Φ u)).integrable_norm_pow (p := 2) (by decide)
  have hb : |(∫ x, F l x * ‖Φ u x‖^2 ∂(volume : Measure UnitTorus)) -
      (∫ x, G l x * ‖Φ u x‖^2 ∂(volume : Measure UnitTorus))| ≤
      t*Y*charge F G l (Φ u) := by
    rw [← integral_sub (product_integrable _ _) (product_integrable _ _),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((hi.indicator (measurable_union F G l)).const_mul (t*Y)) ?_).trans_eq ?_
    · filter_upwards [h] with x hx
      rw [← sub_mul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
      by_cases he : x ∈ activeUnion F G l
      · rw [Set.indicator_of_mem he]
        by_cases hz : Φ u x = 0
        · simp [hz]
        exact mul_le_mul_of_nonneg_right (hx hz he) (sq_nonneg _)
      rw [Set.indicator_of_not_mem he]
      have h₁ : F l x = 0 := Classical.byContradiction fun h₁ => he (Or.inl h₁)
      have h₂ : G l x = 0 := Classical.byContradiction fun h₂ => he (Or.inr h₂)
      simp [h₁,h₂]
    · rw [integral_const_mul]
      rfl
  rw [Local.quad,← inner_conj_symm,Complex.conj_re,ContinuousLinearMap.sub_apply,
    inner_sub_right,Screen.correction_inner,Screen.correction_inner,
    Screen.multiplication_inner,Screen.multiplication_inner,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.ofReal_re,
    ← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hm ht.le)]
  exact (mul_le_mul_of_nonneg_left hb (div_nonneg hm ht.le)).trans_eq (by field_simp; ring)

variable {β N n L B τ : ℝ} {i : Cutoff} {s : Setup β}

theorem smooth_support (r : Mesh s N τ) (hn : 0 < n) (l : ℕ)
    {f : UnitTorusL2} {y : UnitTorus} {R : ℝ}
    (hf : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ testing R y → f z = 0) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), smoothAt r hn l f x ≠ 0 →
      dist x y ≤ R + Real.sqrt (r.t (l+1))/10 := by
  let t := r.t (l+1)
  have ht := r.pos (l+1)
  have hσ := div_pos ht (sq_pos_of_pos hn)
  let σ := t/n^2
  let hu := torusHeatKernel_bounded (L := 1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ (χ_range t) z).trans (hu.choose_spec.2 z)) f
  filter_upwards [he] with x hx
  intro h
  by_contra! hxy
  apply h
  unfold smoothAt Screen.CutHeat.operator
  rw [hx,boundedIntegralKernelFn]
  apply integral_eq_zero_of_ae
  filter_upwards [hf] with z hz
  rw [Pi.zero_apply]
  by_cases h₁ : z ∈ testing R y
  · have h₂ : Real.sqrt t/10 ≤ dist x z := by
      change dist z y ≤ R at h₁
      unfold t
      linarith only [hxy,h₁,dist_triangle x z y]
    rw [Screen.CutHeat.kernel,χ_outer ht x z h₂,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [hz h₁,mul_zero]

theorem gate_row (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i)) (hn : 0 < n)
    {k : ℕ} (hk : k < r.k) (hl : l < k)
    {x y : UnitTorus} (hy : dist x y ≤ Real.sqrt (r.t (k+1)))
    (hx : x ∈ activeUnion F G k)
    {D Y M E T : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h₁ : ∀ a, m.edge r n D F G (k,x) a → rowSize r F G a ≤ Y)
    (h₂ : ∀ a, rowSize r F G a ≤ M)
    (u : UnitTorusL2) (hu : ‖u‖ ≤ T)
    (hs : ∀ᵐ z ∂(volume : Measure UnitTorus),
      z ∉ testing (m.C*n*Real.sqrt (r.t (k+1))) y → u z = 0)
    (hf : D*r.t (l+1) < r.t (k+1) → charge F G l (smoothAt r hn l u) ≤ E*T^2) :
    |Local.quad (Screen.correction s.M (r.t (l+1)) (smoothAt r hn l)
      (Screen.multiplication (F l)) - Screen.correction s.M (r.t (l+1))
      (smoothAt r hn l) (Screen.multiplication (G l))) u| ≤
      s.M * (Y + E*M) * T^2 := by
  have ht := r.pos (l+1)
  have hM' := s.nonneg
  have hrow (z : UnitTorus) (b : ℝ) (hz : rowSize r F G (l,z) ≤ b) :
      |F l z - G l z| ≤ r.t (l+1)*b := by
    change (if l < r.k then |F l z-G l z| / r.t (l+1) else 0) ≤ b at hz
    rw [if_pos (hl.trans hk),div_le_iff₀ ht] at hz
    rwa [mul_comm]
  rcases le_or_gt (r.t (k+1)) (D*r.t (l+1)) with ht'|ht'
  · refine (gate_bound F G l (smoothAt r hn l) u ht hM' (Y := Y) ?_).trans ?_
    · filter_upwards [smooth_support r hn l hs] with z hz
      intro hz' he
      apply hrow z Y
      refine h₁ (l,z) ⟨hk,hx,⟨hl,ht',?_⟩,he⟩
      have hv := Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) hk)
      change dist z x ≤ _
      rw [dist_comm] at hy
      linarith only [hz hz',hv,Real.sqrt_nonneg (r.t (k+1)),hy,dist_triangle z y x]
    · have h₃ : ‖smoothAt r hn l u‖ ≤ T :=
        ((smoothAt r hn l).le_opNorm _).trans ((mul_le_of_le_one_left
          (norm_nonneg _) (smoothAt_contract i r hn l)).trans hu)
      exact (mul_le_mul_of_nonneg_left ((charge_le _ _ _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) h₃ 2)) (by positivity : 0 ≤ s.M*Y)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hE hM)) hM') (sq_nonneg _))
  · refine (gate_bound F G l (smoothAt r hn l) u ht hM'
      (.of_forall fun z _ _ => hrow z M (h₂ _))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hf ht') (by positivity : 0 ≤ s.M*M)).trans ?_
    linarith only [mul_nonneg (mul_nonneg hM' hY) (sq_nonneg T)]

end Critical.Shield.Method
