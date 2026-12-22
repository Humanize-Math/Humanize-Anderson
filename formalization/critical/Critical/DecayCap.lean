import Critical.DecayRadial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A capped radial logarithmic weight for the Dirichlet cutoff.
Capping the logarithm keeps the exponential constant on the exterior. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Filter
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

def cap (s : ℝ) : ℝ := s*Real.smoothTransition (-s)

theorem cap_smooth : ContDiff ℝ ∞ cap :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp contDiff_id.neg)

theorem cap_zero {s : ℝ} (hs : 0 ≤ s) : cap s = 0 := by
  rw [cap,Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hs),mul_zero]

theorem cap_id {s : ℝ} (hs : s ≤ -1) : cap s = s := by
  rw [cap,Real.smoothTransition.one_of_one_le (by linarith only [hs]),mul_one]

theorem cap_bound (s : ℝ) : cap s ≤ 1+s := by
  rcases le_or_gt s (-1) with hs|hs
  · rw [cap_id hs]
    linarith
  rcases le_total 0 s with h|h
  · rw [cap_zero h]
    linarith only [hs]
  exact (mul_nonpos_of_nonpos_of_nonneg h (Real.smoothTransition.nonneg _)).trans
    (by linarith only [hs])

theorem cap_deriv : ∃ D : ℝ, 0 ≤ D ∧ ∀ s, ‖deriv cap s‖ ≤ D := by
  have hc : Continuous (deriv cap) := cap_smooth.continuous_deriv (by simp)
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 1,zero_le_one.trans (le_max_right _ _),fun s => ?_⟩
  rcases lt_or_ge s (-1) with hl|hl
  · have hh : cap =ᶠ[𝓝 s] id := by
      filter_upwards [gt_mem_nhds hl] with x hx
      exact cap_id (show x < -1 from hx).le
    rw [hh.deriv_eq,deriv_id,norm_one]
    exact le_max_right _ _
  rcases lt_or_ge 0 s with hu|hu
  · have hh : cap =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [lt_mem_nhds hu] with x hx
      exact cap_zero (show 0 < x from hx).le
    rw [hh.deriv_eq,deriv_const',norm_zero]
    exact zero_le_one.trans (le_max_right _ _)
  exact (hD s ⟨hl,hu⟩).trans (le_max_left _ _)

def shell (z : UnitTorus) (w κ R : ℝ) : C(UnitTorus,ℝ) :=
  ⟨fun x => cap (screeningDistanceWeight z w κ x - (2*κ/3)*(R/w)),
    cap_smooth.continuous.comp ((screeningDistanceWeight z w κ).continuous.sub continuous_const)⟩

theorem shell_smooth (z : UnitTorus) {w : ℝ} (hw : 0 < w) (κ R : ℝ) :
    ContDiff ℝ ∞ (fun x => shell z w κ R (torusProjection4 1 x)) :=
  cap_smooth.comp ((screeningDistanceWeight_smooth z hw κ).sub contDiff_const)

theorem shell_zero (z : UnitTorus) {w κ : ℝ} (hw : 0 < w) (h₁ : w ≤ 1)
    (hk : 0 ≤ κ) (R : ℝ) (x : UnitTorus) (hx : R < dist x z) :
    shell z w κ R x = 0 := by
  refine cap_zero (sub_nonneg.mpr (le_trans ?_ (screeningDistanceWeight_bounds z x hw h₁ hk).1))
  rw [show (2*κ/3)*(R/w) = κ/w*(2*R/3) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx.le (by norm_num)) (by norm_num)) (by positivity)

private def asComplex (ψ : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
  ⟨fun x => (ψ x:ℂ),Complex.continuous_ofReal.comp ψ.continuous⟩

private theorem jet_formula {ψ : C(UnitTorus,ℝ)}
    (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x)))
    (i : Fin 4) (x : UnitTorus) :
    let a (s : ℝ) := ψ (torusProjection4 1 (torusRepresentative4 1 x +
      s • (Pi.single i (1:ℝ) : Coordinates 4)))
    HasDerivAt a (deriv a 0) 0 ∧
      ‖unitCutoffJet (asComplex ψ) i 1 x‖ = ‖deriv a 0‖ ∧
      ‖unitCutoffJet (unitTorusExponentialWeight ψ) i 1 x‖ =
        ‖deriv a 0‖*Real.exp (ψ x) := by
  intro a
  let y := torusRepresentative4 1 x
  let v : Coordinates 4 := Pi.single i (1:ℝ)
  have hl : ContDiff ℝ ∞ (fun t : ℝ => y+t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have ha : ContDiff ℝ ∞ a := hs.comp hl
  have hd : HasDerivAt a (deriv a 0) 0 := (ha.differentiable (by simp) _).hasDerivAt
  have hf := ((Real.hasDerivAt_exp (a 0)).comp 0 hd).ofReal_comp
  have hm : ContDiff ℝ ∞ (fun x => asComplex ψ (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp hs
  have hn : ContDiff ℝ ∞ (fun x => unitTorusExponentialWeight ψ (torusProjection4 1 x)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hs)
  have h₁ := smoothDirectionalJet_hasDerivAt v y hm 0 0
  have h₂ := smoothDirectionalJet_hasDerivAt v y hn 0 0
  simp only [smoothDirectionalJet,zero_smul,add_zero] at h₁ h₂
  have he : unitCutoffJet (asComplex ψ) i 1 x = ((deriv a 0:ℝ):ℂ) := h₁.unique hd.ofReal_comp
  have hj : unitCutoffJet (unitTorusExponentialWeight ψ) i 1 x =
      ((Real.exp (a 0)*deriv a 0:ℝ):ℂ) := h₂.unique hf
  have h₀ : a 0 = ψ x := by simp [a]
  refine ⟨hd,by rw [he,Complex.norm_real],?_⟩
  rw [hj,h₀,Complex.norm_real,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]

private theorem cap_jet {ψ : C(UnitTorus,ℝ)} {d D : ℝ}
    (hs : ContDiff ℝ ∞ (fun x => ψ (torusProjection4 1 x)))
    (hb : ∀ s, ‖deriv cap s‖ ≤ D) (i : Fin 4) (x : UnitTorus) :
    let φ : C(UnitTorus,ℝ) := ⟨fun u => cap (ψ u - d),
      cap_smooth.continuous.comp (ψ.continuous.sub continuous_const)⟩
    ‖unitCutoffJet (asComplex φ) i 1 x‖ ≤ D*‖unitCutoffJet (asComplex ψ) i 1 x‖ := by
  intro φ
  have ht : ContDiff ℝ ∞ (fun x => φ (torusProjection4 1 x)) :=
    cap_smooth.comp (hs.sub contDiff_const)
  obtain ⟨ha,he,_⟩ := jet_formula hs i x
  obtain ⟨hc,hh,_⟩ := jet_formula ht i x
  have hu := ((cap_smooth.differentiable (by simp)) _).hasDerivAt.comp 0 (ha.sub_const d)
  rw [hh,he,hc.unique hu,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem shell_gauge : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : UnitTorus, ∀ {w κ : ℝ},
    0 < w → 0 ≤ κ → ∀ R, Gauge (shell z w κ R) (A*κ/w) := by
  obtain ⟨D,hD,hd⟩ := cap_deriv
  obtain ⟨A,hA,hj⟩ := exists_screeningDistanceWeight_jet_bound
  refine ⟨D*A,by positivity,?_⟩
  intro z w κ hw hk R
  let ψ := shell z w κ R
  have hs := shell_smooth z hw κ R
  have he (i x) : ‖unitCutoffJet (asComplex ψ) i 1 x‖ ≤ D*A*κ/w := by
    refine (cap_jet (d := (2*κ/3)*(R/w)) (screeningDistanceWeight_smooth z hw κ) hd i x).trans ?_
    exact (mul_le_mul_of_nonneg_left (hj z hw hk i x) hD).trans_eq (by ring)
  refine ⟨Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hs),by positivity,?_,?_⟩
  · intro i x
    obtain ⟨_,h₁,h₂⟩ := jet_formula hs i x
    rw [h₂,← h₁]
    exact mul_le_mul_of_nonneg_right (he i x) (Real.exp_pos _).le
  · intro x y
    have hh : ContDiff ℝ ∞ (fun v => asComplex ψ (torusProjection4 1 v)) :=
      Complex.ofRealCLM.contDiff.comp hs
    have hl := norm_unitTorusCutoff_sub_le_of_jet_bound (asComplex ψ) hh
      (show 0 ≤ D*A*κ/w by positivity) he x y
    change ‖(ψ x:ℂ)-(ψ y:ℂ)‖ ≤ _ at hl
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hl
    exact hl.trans_eq (by ring)

end Critical.Decay

