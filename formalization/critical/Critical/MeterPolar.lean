import Critical.MeterScores

/-! Polarization in the energy of the actual Dirichlet problem.
Near maximizers are close for every relatively bounded quadratic
perturbation, including changes in the unbounded principal part. -/
noncomputable section
namespace Critical.Shield.Local
open FixedMass PAM4D MeasureTheory Filter Readout VaryMatrix
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {a b c : RealAxis.HeatSymbol} {A B C : Hamiltonian}
    {t δ r K ε θ : ℝ} {S : Set UnitTorus} {p : UnitTorusL2}
    {u v : UnitTorusDomain}

abbrev energy (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) :=
  Screen.level a (Screen.form A) t

def rate (b : RealAxis.HeatSymbol) (B : Hamiltonian) (c : RealAxis.HeatSymbol)
    (C : Hamiltonian) (t θ : ℝ) (u : UnitTorusDomain) :=
  (energy b B t u - energy c C t u)/θ

def close (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) (S : Set UnitTorus)
    (p : UnitTorusL2) (u : UnitTorusDomain) (ε : ℝ) :=
  Screen.Supported u S ∧ value a A t S p - trial a A t p u ≤ ε

theorem energy_eq (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ)
    (u : UnitTorusDomain) :
    energy a A t u = (⟪op a A t u,(u:UnitTorusL2)⟫_ℂ).re := by
  rw [energy,Screen.level,Screen.form,op_apply,inner_add_left,Complex.add_re]

private theorem parallel (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t r : ℝ)
    (u v : UnitTorusDomain) :
    energy a A t (u + (r:ℂ) • v) + energy a A t (u - (r:ℂ) • v) =
      2*(energy a A t u + r^2*energy a A t v) := by
  simp only [energy_eq,map_add,map_sub,map_smul,Submodule.coe_add,Submodule.coe_sub,
    Submodule.coe_smul_of_tower,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.sub_re,
    Complex.add_re,Complex.re_ofReal_mul]
  ring

private theorem mixed (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t r : ℝ)
    (u v : UnitTorusDomain) :
    energy a A t (u-v + (r:ℂ) • (u+v)) - energy a A t (u-v - (r:ℂ) • (u+v)) =
      4*r*(energy a A t u-energy a A t v) := by
  simp only [energy_eq,map_add,map_sub,map_smul,Submodule.coe_add,Submodule.coe_sub,
    Submodule.coe_smul_of_tower,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.sub_re,
    Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem close.bounded (hu : close a A t S p u ε) (ht : 0 < t) (hd : 0 < δ)
    (h : Screen.Lower a (Screen.form A) t δ) :
    energy a A t u ≤ 2*(value a A t S p + ε) := by
  have hh := test S p ht hd h (supported_smul hu.1 ((1/2:ℝ):ℂ))
  rw [trial_scale] at hh
  have hl := hu.2
  unfold trial at hl hh
  unfold energy
  linarith only [hl,hh]

theorem close.distance (hu : close a A t S p u ε) (hv : close a A t S p v ε)
    (ht : 0 < t) (hd : 0 < δ) (h : Screen.Lower a (Screen.form A) t δ) :
    energy a A t (u-v) ≤ 4*ε := by
  have hh := test S p ht hd h (supported_smul (supported_add hu.1 hv.1) ((1/2:ℝ):ℂ))
  rw [trial_scale] at hh
  have h₁ := hu.2
  have h₂ := hv.2
  simp only [trial_eq,energy_eq,map_add,map_sub,Submodule.coe_add,Submodule.coe_sub,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    Complex.add_re,Complex.sub_re] at hh h₁ h₂ ⊢
  linarith only [hh,h₁,h₂]

private theorem plus_bound (hu : close a A t S p u ε) (hv : close a A t S p v ε)
    (ht : 0 < t) (hd : 0 < δ) (h : Screen.Lower a (Screen.form A) t δ) :
    energy a A t (u+v) ≤ 8*(value a A t S p + ε) := by
  have hh := parallel a A t 1 u v
  rw [Complex.ofReal_one,one_smul,one_pow,one_mul] at hh
  have hn : 0 ≤ energy a A t (u-v) :=
    (mul_nonneg (div_nonneg hd.le ht.le) (sq_nonneg _)).trans (h (u-v))
  linarith only [hu.bounded ht hd h,hv.bounded ht hd h,hh,hn]

theorem close.polar (hu : close a A t S p u (r^2)) (hv : close a A t S p v (r^2))
    (ht : 0 < t) (hd : 0 < δ) (h : Screen.Lower a (Screen.form A) t δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 ≤ K)
    (hb : ∀ f, |rate b B c C t θ f| ≤ K * energy a A t f) :
    |rate b B c C t θ u - rate b B c C t θ v| ≤
      K*(2+4*(value a A t S p + 1))*r := by
  let f := u-v + (r:ℂ) • (u+v)
  let g := u-v - (r:ℂ) • (u+v)
  have he : rate b B c C t θ f - rate b B c C t θ g =
      4*r*(rate b B c C t θ u - rate b B c C t θ v) := by
    unfold rate f g
    rw [← sub_div,sub_sub_sub_comm,mixed,mixed]
    ring
  have hp : energy a A t f + energy a A t g =
      2*(energy a A t (u-v) + r^2*energy a A t (u+v)) := parallel _ _ _ _ _ _
  apply le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
  conv_lhs => rw [← abs_of_pos (show 0 < 4*r by positivity),← abs_mul,← he]
  apply (abs_sub _ _).trans
  apply (add_le_add (hb f) (hb g)).trans
  rw [← mul_add,hp]
  have hm := plus_bound hu hv ht hd h
  have hp' : energy a A t (u+v) ≤ 8*(value a A t S p + 1) :=
    hm.trans (by linarith only [show r^2 ≤ 1 by nlinarith only [hr,hr']])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (hu.distance hv ht hd h) (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2)) hk).trans_eq ?_
  ring

end Critical.Shield.Local
