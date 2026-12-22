import Critical.DecayWeight

/-! A single smooth weight controls both the local jets and the
nonlocal variation measured in the torus metric. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

structure Gauge (ψ : C(UnitTorus, ℝ)) (k : ℝ) : Prop where
  smooth : Smooth ψ
  nonneg : 0 ≤ k
  jet : ∀ i x, ‖unitCutoffJet (unitTorusExponentialWeight ψ) i 1 x‖ ≤ k*Real.exp (ψ x)
  lipschitz : ∀ x y, |ψ x - ψ y| ≤ (4*k)*dist x y

private def complexify (ψ : C(UnitTorus, ℝ)) : C(UnitTorus,ℂ) :=
  ⟨fun z => (ψ z:ℂ),Complex.continuous_ofReal.comp ψ.continuous⟩

private theorem jet_norm (ψ : C(UnitTorus,ℝ))
    (hψ : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x))) (i : Fin 4) (z : UnitTorus) :
    ‖unitCutoffJet (unitTorusExponentialWeight (-ψ)) i 1 z‖ =
      ‖unitCutoffJet (complexify ψ) i 1 z‖*Real.exp (-ψ z) := by
  let x := torusRepresentative4 1 z
  let e : Coordinates 4 := Pi.single i (1:ℝ)
  let f (t : ℝ) := ψ (torusProjection4 1 (x+t • e))
  have hl : ContDiff ℝ ∞ (fun t : ℝ => x+t • e) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hs : ContDiff ℝ ∞ f := hψ.comp hl
  have hd : HasDerivAt f (deriv f 0) 0 := (hs.differentiable (by simp) _).hasDerivAt
  have hf := ((Real.hasDerivAt_exp (-f 0)).comp 0 hd.neg).ofReal_comp
  have ha : ContDiff ℝ ∞ (fun v => complexify ψ (torusProjection4 1 v)) :=
    Complex.ofRealCLM.contDiff.comp hψ
  have hb : ContDiff ℝ ∞ (fun v => unitTorusExponentialWeight (-ψ) (torusProjection4 1 v)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hψ.neg)
  have h₁ := smoothDirectionalJet_hasDerivAt e x ha 0 0
  have h₂ := smoothDirectionalJet_hasDerivAt e x hb 0 0
  simp only [smoothDirectionalJet,zero_smul,add_zero] at h₁ h₂
  have hm : unitCutoffJet (complexify ψ) i 1 z = ((deriv f 0:ℝ):ℂ) := h₁.unique hd.ofReal_comp
  have hn : unitCutoffJet (unitTorusExponentialWeight (-ψ)) i 1 z =
      ((Real.exp (-f 0)*(-deriv f 0):ℝ):ℂ) := h₂.unique hf
  have h₀ : f 0 = ψ z := by simp [f,x]
  rw [hm,hn,h₀,Complex.ofReal_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (Real.exp_pos _).le,Complex.ofReal_neg,norm_neg,mul_comm]

private theorem gauge (ψ : C(UnitTorus,ℝ))
    (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x))) {k : ℝ} (hk : 0 ≤ k)
    (hj : ∀ i x, ‖unitCutoffJet (complexify ψ) i 1 x‖ ≤ k) :
    Gauge (-ψ) k := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hs.neg),hk,?_,?_⟩
  · intro i x
    rw [jet_norm ψ hs]
    exact mul_le_mul_of_nonneg_right (hj i x) (Real.exp_pos _).le
  · intro x y
    have hh : ContDiff ℝ ∞ (fun v => complexify ψ (torusProjection4 1 v)) :=
      Complex.ofRealCLM.contDiff.comp hs
    have hl := norm_unitTorusCutoff_sub_le_of_jet_bound (complexify ψ) hh hk hj x y
    change ‖(ψ x:ℂ)-(ψ y:ℂ)‖ ≤ _ at hl
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hl
    change |-ψ x - -ψ y| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    exact hl.trans_eq (by ring)

theorem exists_gauge : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : UnitTorus, ∀ {w κ : ℝ},
    0 < w → 0 ≤ κ → Gauge (radial z w κ) (A*κ/w) := by
  obtain ⟨A,hA,hj⟩ := exists_screeningDistanceWeight_jet_bound
  exact ⟨A,hA,fun z _ _ hw hk => gauge _ (screeningDistanceWeight_smooth z hw _)
    (by positivity) (hj z hw hk)⟩

end Critical.Decay

