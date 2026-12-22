import Critical.MaskOptimizerMap

/-! Response of the Dirichlet reading to a bounded perturbation of the
operator on the full torus. All estimates use the operator norm. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

def shift (A : Hamiltonian) (V : UnitTorusOperator) : Hamiltonian :=
  A + V.toLinearMap.comp UnitTorusDomain.subtype

theorem shift_apply (A : Hamiltonian) (V : UnitTorusOperator) (u : UnitTorusDomain) :
    shift A V u = A u + V (u:UnitTorusL2) := rfl

theorem shift_zero (A : Hamiltonian) : shift A 0 = A := by
  ext u : 1
  simp [shift_apply]

theorem shift_add (A : Hamiltonian) (U V : UnitTorusOperator) :
    shift A (U+V) = shift (shift A U) V := by
  ext u : 1
  simp only [shift_apply,ContinuousLinearMap.add_apply,add_assoc]

def quad (V : UnitTorusOperator) (v : UnitTorusL2) := (⟪V v,v⟫_ℂ).re

theorem quad_bound (V : UnitTorusOperator) (v : UnitTorusL2) :
    |quad V v| ≤ ‖V‖*‖v‖^2 := by
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (V v) v)).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (V.le_opNorm v) (norm_nonneg _)

theorem quad_diff (V : UnitTorusOperator) (x y : UnitTorusL2) :
    |quad V x - quad V y| ≤ ‖V‖ * dist x y * (dist x y + 2*‖y‖) := by
  have he : quad V x - quad V y =
      (⟪V (x-y),x⟫_ℂ).re + (⟪V y,x-y⟫_ℂ).re := by
    simp only [quad,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  rw [he,dist_eq_norm]
  calc
    _ ≤ ‖V‖*‖x-y‖*‖x‖ + ‖V‖*‖y‖*‖x-y‖ :=
      (abs_add_le _ _).trans (add_le_add
        (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)))
        (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _))))
    _ ≤ ‖V‖*‖x-y‖*(‖x-y‖+‖y‖) + ‖V‖*‖y‖*‖x-y‖ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [sub_add_cancel] using norm_add_le (x-y) y) (by positivity)) le_rfl
    _ = _ := by ring

theorem continuous_quad (V : UnitTorusOperator) : Continuous (quad V) :=
  Complex.continuous_re.comp (V.continuous.inner continuous_id)

theorem trial_shift (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ)
    (p : UnitTorusL2) (V : UnitTorusOperator) (u : UnitTorusDomain) :
    trial a (shift A V) t p u = trial a A t p u - quad V (u:UnitTorusL2) := by
  simp only [trial,Screen.level,Screen.form,shift_apply,inner_add_left,Complex.add_re,quad]
  ring

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ}

theorem shift_lower (_ht : 0 < t) (hg : Screen.Lower a (Screen.form A) t δ)
    {V : UnitTorusOperator} (hV : ‖V‖ ≤ δ/(2*t)) :
    Screen.Lower a (Screen.form (shift A V)) t (δ/2) := by
  intro u
  have hh := (abs_le.mp (quad_bound V (u:UnitTorusL2))).1
  have hu := hg u
  have hb := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖(u:UnitTorusL2)‖)
  rw [show δ/(2*t) = δ/t/2 by ring] at hb
  simp only [Screen.level,Screen.form,shift_apply,inner_add_left,Complex.add_re,quad,
    Screen.mass] at hu hh ⊢
  rw [show δ/2/t = δ/t/2 by ring]
  linarith only [hh,hu,hb]

variable {S : Set UnitTorus} {p v : UnitTorusL2}

theorem Optimizer.compare (h : Optimizer a A t S p v) (V : UnitTorusOperator)
    (hb : BddAbove (values a (shift A V) t S p)) :
    value a A t S p - quad V v ≤ value a (shift A V) t S p := by
  obtain ⟨u,hu,hv⟩ := h.approx
  refine le_of_tendsto (hu.2.sub (((continuous_quad V).tendsto _).comp hv))
    (.of_forall fun n => ?_)
  have hle : trial a (shift A V) t p (u n) ≤ value a (shift A V) t S p :=
    le_csSup hb ⟨u n,hu.1 n,rfl⟩
  rwa [trial_shift] at hle

theorem reading_one_side (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (V : UnitTorusOperator) (hg' : Screen.Lower a (Screen.form (shift A V)) t δ) :
    reading a A t S p - reading a (shift A V) t S p ≤ (t*‖p‖^2/δ^2)*‖V‖ := by
  let v := dirichlet S ht hd hg p
  have hv : Optimizer a A t S p v := dirichlet_spec S ht hd hg p
  have hh := hv.compare V (bounded S p ht hd hg')
  rw [reading,reading,← sub_div]
  calc
    _ ≤ quad V v / t := div_le_div_of_nonneg_right (by linarith only [hh]) ht.le
    _ ≤ ‖V‖*((t/δ)*‖p‖)^2 / t :=
      div_le_div_of_nonneg_right (((le_abs_self _).trans (quad_bound V v)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv.norm_le ht hd hg) 2)
          (norm_nonneg _))) ht.le
    _ = _ := by field_simp; ring

theorem reading_lipschitz (S : Set UnitTorus) (p : UnitTorusL2)
    (ht : 0 < t) (hd : 0 < δ) (hg : Screen.Lower a (Screen.form A) t δ)
    (V : UnitTorusOperator) (hg' : Screen.Lower a (Screen.form (shift A V)) t δ) :
    |reading a (shift A V) t S p - reading a A t S p| ≤ (t*‖p‖^2/δ^2)*‖V‖ := by
  have he : shift (shift A V) (-V) = A := by rw [← shift_add,add_neg_cancel,shift_zero]
  have hr := reading_one_side S p ht hd hg' (-V) (by rw [he]; exact hg)
  rw [he,norm_neg] at hr
  exact abs_sub_le_iff.mpr ⟨hr,reading_one_side S p ht hd hg V hg'⟩

end Critical.Shield.Local

