import Critical.DecayRitzUniform
import Critical.SpatialRestartGreenWeight

noncomputable section
namespace Critical.Decay.Cone
open FixedMass PAM4D MeasureTheory Modes Readout Shield
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance annularReverseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {w β B b δ κ K : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}

private theorem small {A : ℝ} (hd : 0 < δ) (hB : 0 ≤ B) (hb : 0 < b)
    (hβ : 0 < β) (hA : 0 ≤ A) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ b ∧
      4*A*κ ≤ min β 1 ∧ (A*κ)^2*(6+B+B) ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*(6+B+B)+1)))
  let κ := min (min c d) b
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min (lt_min hc hs) hb
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ b).trans (min_le_left c d))
  have hl := pow_le_pow_left₀ hk.le ((min_le_left _ b).trans (min_le_right c d)) 2
  rw [show d^2 = δ/(2*(A^2*(6+B+B)+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,min_le_right _ _,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩

private theorem shell_error {Z : Type*} [MeasurableSpace Z] (s : Sample Z) (z₀ : Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (href : s.ref.D = (matrixKinetic G hG).D)
    (hV : Prepared (s.V z₀) w B) (ha : KernelCost a w β B)
    {ψ : C(UnitTorus,ℝ)} {k : ℝ} (hψ : Gauge ψ k) (hle : 4*k*w ≤ min β 1)
    (hsmall : k^2*(6+B+B) ≤ δ/2/w^2) :
    Error (Local.op a (s.A z₀) (w^2)) ψ (δ/2/w^2) := by
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [← href] at hid
  have he : Error (s.A z₀) ψ (6*k^2+k^2*B) :=
    hid.add (hV hψ (hle.trans (min_le_right _ _))) (s.symm z₀) (s.apply z₀)
  have hs (u v : UnitTorusL2) :
      ⟪Screen.corr a (w^2) u,v⟫_ℂ = ⟪u,Screen.corr a (w^2) v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  have h := he.add (ha hψ (hle.trans (min_le_left _ _))) hs (Local.op_apply a (s.A z₀) (w^2))
  exact h.mono (by linarith only [hsmall])


private theorem symmetric {Z : Type*} [MeasurableSpace Z] (s : Sample Z) (z : Z)
    {R : UnitTorusOperator} (h : IsDomainInverse (Local.op a (s.A z) (w^2)) R)
    (u v : UnitTorusL2) : ⟪R u,v⟫_ℂ = ⟪u,R v⟫_ℂ := by
  let L : UnitTorusL2 → UnitTorusDomain := fun f => ⟨R f,h.inDomain f⟩
  let A := Local.op a (s.A z) (w^2)
  have he (f) : A (L f) = f := h.apply_inverse f
  have hh (f g : UnitTorusDomain) :
      ⟪A f,(g:UnitTorusL2)⟫_ℂ = ⟪(f:UnitTorusL2),A g⟫_ℂ := by
    unfold A
    rw [Local.op_apply,Local.op_apply,inner_add_left,inner_add_right,
      ← ContinuousLinearMap.adjoint_inner_right (Screen.corr a (w^2)),LocalAverage.corr_self]
    exact congrArg (· + _) (s.symmetric z f g)
  have hr := hh (L u) (L v)
  rw [he,he] at hr
  exact hr.symm

private theorem scale (hw : 0 < w) (h₁ : w ≤ 1) (hb : 0 < b) (hκ : κ ≤ b)
    (x : UnitTorus) (u : UnitTorusL2) :
    ‖weight (screeningDistanceWeight x w κ) u‖ ≤
      ‖weight (screeningDistanceWeight x w b) u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight
    (screeningDistanceWeight x w κ)) u,torusMultiplication_coe
    (unitTorusExponentialWeight (screeningDistanceWeight x w b)) u] with y he hg
  rw [weight,he,hg,norm_mul,norm_mul]
  change ‖(Real.exp (screeningDistanceWeight x w κ y):ℂ)‖ * ‖u y‖ ≤
    ‖(Real.exp (screeningDistanceWeight x w b y):ℂ)‖ * ‖u y‖
  simp only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hn : 0 ≤ screeningDistanceWeight x w b y :=
    le_trans (by positivity) (screeningDistanceWeight_bounds x y hw h₁ hb.le).1
  have hid : screeningDistanceWeight x w κ y = κ/b*screeningDistanceWeight x w b y := by
    simp only [screeningDistanceWeight,ContinuousMap.coe_mk]
    rw [← mul_assoc,show κ/b*(b/w) = κ/w by field_simp]
  rw [hid]
  exact mul_le_of_le_one_left hn ((div_le_one hb).mpr hκ)

theorem weighted_inverse (hd : 0 < δ) (hB : 0 ≤ B) (hb : 0 < b) (hβ : 0 < β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 →
    ∀ {Z : Type*} [MeasurableSpace Z] (s : Sample Z) (z₀ : Z)
      {G : KineticMatrix} (hG : matrixCube G (1/8)),
      s.ref.D = (matrixKinetic G hG).D → Prepared (s.V z₀) w B →
      ∀ a : RealAxis.HeatSymbol, KernelCost a w β B →
        Screen.Lower a (Screen.form (s.A z₀)) (w^2) δ →
      ∀ {R : UnitTorusOperator}, IsDomainInverse (Local.op a (s.A z₀) (w^2)) R →
      ∀ (x : UnitTorus) (p : UnitTorusL2),
        ‖weight (screeningDistanceWeight x w κ) (R p)‖ ≤
          2/δ*w^2*‖weight (screeningDistanceWeight x w b) p‖ := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨κ,hκ,hb',h₀,h₂⟩ := small hd hB hb hβ hA
  refine ⟨κ,hκ,?_⟩
  intro w hw h₁ Z _ s z₀ G hG href hV a ha hgap R hi x p
  have hl : 4*(A*κ/w)*w ≤ min β 1 := by
    rw [show 4*(A*κ/w)*w = 4*A*κ by field_simp; ring]
    exact h₀
  have hu : (A*κ/w)^2*(6+B+B) ≤ δ/2/w^2 := by
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  have hψ := hg x hw hκ.le
  have he := shell_error s z₀ hG href hV ha hψ hl hu
  have hh (v : UnitTorusDomain) : δ/w^2 * ‖(v:UnitTorusL2)‖^2 ≤
      (⟪Local.op a (s.A z₀) (w^2) v,(v:UnitTorusL2)⟫_ℂ).re := by
    have hc := hgap v
    rw [Screen.mass,Screen.level,Screen.form] at hc
    rw [Local.op_apply,inner_add_left,Complex.add_re]
    linarith only [hc]
  have hv (u : UnitTorusL2) := weighted hi hh
    (div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)) hψ.smooth he u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hv
  have hx := Shield.Method.Vary.Gauge.Board.Green.inverse_growth
    (by positivity : 0 ≤ 2/δ*w^2) (symmetric s z₀ hi) hv p
  simp only [radial,neg_neg] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (scale hw h₁ hb hb' x p) (by positivity))

end Critical.Decay.Cone
