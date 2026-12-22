import Critical.CollarIMS

/-! A bounded nonnegative smooth cutoff supplies the weight 1 + θ
for the IMS estimate. All jet bounds are in physical units. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open scoped ContinuousMap ContDiff

def complexify (θ : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
  ⟨fun x => (θ x:ℂ),Complex.continuous_ofReal.comp θ.continuous⟩

structure Shape (k : ℝ) where
  θ : C(UnitTorus,ℝ)
  interval : ∀ x, θ x ∈ Set.Icc (0:ℝ) 1
  smooth : ContDiff ℝ ∞ (fun v => complexify θ (torusProjection4 1 v))
  jet : ∀ i x, ‖unitCutoffJet (complexify θ) i 1 x‖ ≤ k

namespace Shape
variable {k : ℝ} (p : Shape k)

def cut : Cut := unitDomainCutoff (complexify p.θ) p.smooth

def logarithm : C(UnitTorus,ℝ) :=
  ⟨fun x => Real.log (1+p.θ x),(continuous_const.add p.θ.continuous).log (fun x =>
    (add_pos_of_pos_of_nonneg zero_lt_one (p.interval x).1).ne')⟩

theorem exp (x) : Real.exp (p.logarithm x) = 1+p.θ x :=
  Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (p.interval x).1)

theorem as_weight (u : UnitTorusDomain) :
    Decay.weight p.logarithm u = (u:UnitTorusL2)+(p.cut u:UnitTorusL2) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight p.logarithm) u,
    torusMultiplication_coe (complexify p.θ) u,
    Lp.coeFn_add (u:UnitTorusL2) (p.cut u:UnitTorusL2)] with x he hf hg
  rw [hg]
  change torusMultiplication (unitTorusExponentialWeight p.logarithm) (u:UnitTorusL2) x =
    (u:UnitTorusL2) x + torusMultiplication (complexify p.θ) (u:UnitTorusL2) x
  rw [he,hf]
  change (Real.exp (p.logarithm x):ℂ)*_ = _ + (p.θ x:ℂ)*_
  rw [p.exp,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul]

theorem contract (u : UnitTorusDomain) : ‖(p.cut u:UnitTorusL2)‖ ≤ ‖(u:UnitTorusL2)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (complexify p.θ) u] with x he
  change ‖torusMultiplication (complexify p.θ) (u:UnitTorusL2) x‖ ≤ _
  rw [he,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (show ‖(p.θ x:ℂ)‖ ≤ 1 by
    rw [Complex.norm_real,Real.norm_of_nonneg (p.interval x).1]; exact (p.interval x).2)

theorem self (u v : UnitTorusDomain) :
    ⟪(u:UnitTorusL2),(p.cut v:UnitTorusL2)⟫_ℂ = ⟪(p.cut u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ :=
  torusMultiplication_symmetric (complexify p.θ) (fun _ => Complex.conj_ofReal _) u v

private theorem log_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1+x)-Real.log (1+y) ≤ |x-y| := by
  rw [← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one (by positivity),add_sub_add_left_eq_sub]
  exact (div_le_iff₀ (by positivity)).mpr ((le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right hy)))

theorem gauge (hk : 0 ≤ k) : Decay.Gauge p.logarithm k := by
  have he (v) : unitTorusExponentialWeight p.logarithm (torusProjection4 1 v) =
      1+complexify p.θ (torusProjection4 1 v) := by
    change (Real.exp (p.logarithm _):ℂ) = _
    rw [p.exp,Complex.ofReal_add,Complex.ofReal_one]
    rfl
  have hs : Decay.Smooth p.logarithm := by
    unfold Decay.Smooth
    simp_rw [he]
    exact contDiff_const.add p.smooth
  refine ⟨hs,hk,?_,?_⟩
  · intro i z
    let x := torusRepresentative4 1 z
    let e : Coordinates 4 := Pi.single i (1:ℝ)
    have h₁ := smoothDirectionalJet_hasDerivAt e x hs 0 0
    have h₂ := smoothDirectionalJet_hasDerivAt e x p.smooth 0 0
    simp only [smoothDirectionalJet,zero_smul,add_zero] at h₁ h₂
    have he' : unitCutoffJet (unitTorusExponentialWeight p.logarithm) i 1 z =
        unitCutoffJet (complexify p.θ) i 1 z := by
      apply h₁.unique
      exact (h₂.const_add (1:ℂ)).congr_of_eventuallyEq (.of_forall fun s => he _)
    rw [he',p.exp]
    exact (p.jet i z).trans (le_mul_of_one_le_right hk (le_add_of_nonneg_right (p.interval z).1))
  · intro x y
    have hb := norm_unitTorusCutoff_sub_le_of_jet_bound (complexify p.θ) p.smooth hk p.jet x y
    change ‖(p.θ x:ℂ)-(p.θ y:ℂ)‖ ≤ _ at hb
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
    refine le_trans ?_ (hb.trans_eq (by ring))
    change |Real.log (1+p.θ x) - Real.log (1+p.θ y)| ≤ _
    exact abs_sub_le_iff.mpr ⟨log_bound (p.interval x).1 (p.interval y).1,
      (log_bound (p.interval y).1 (p.interval x).1).trans_eq (abs_sub_comm _ _)⟩

end Shape
end Critical.Collar
