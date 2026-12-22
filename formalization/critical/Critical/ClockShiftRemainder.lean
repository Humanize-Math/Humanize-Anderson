import Critical.ClockShiftDirect
import Critical.ClockAxisError

/-! A single spectral remainder relative to Wdirect suffices in the zero and kinetic modes. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}





namespace Backward
open Quadrature

variable {c e b S E H : ℝ}


def covarianceDefect (r : v.Retained) (j : ℕ) (G : KineticMatrix) (t : ℝ)
    (k l : Grid 4) :=
  axisRatio r j t k l - direct G (shift r j t) (radiusTime t) (B r j G t) k l

def CovarianceBound (r : v.Retained) (j : ℕ) (G : KineticMatrix) (C c ω l u t : ℝ) : Prop :=
  let R := covarianceDefect r j G t
  ∀ k,
    |R 0 k| ≤ C/320*envelope c ω l u t * Real.exp (arg G (radiusTime t) k/2) ∧
    ∀ i m, let p := direction i m
    |(R p k+R (-p) k)/2-R 0 k| ≤ radiusTime t *
      (C/160*Profile.price (B r j G t) ω l u t * Real.exp (arg G (radiusTime t) k/2))

theorem CovarianceBound.zero (hy : CovarianceBound r j G C c ω l u t) :
    ProfileBound r j G t (C/320*envelope c ω l u t) := by
  intro k
  have he := (hy k).1
  rw [covarianceDefect,direct_zero] at he
  exact he

theorem CovarianceBound.axis (hy : CovarianceBound r j G C c ω l u t)
    (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hc : 1000000 ≤ c) (hC : 256 ≤ C) (hw : 0 < ω)
    (hu : radiusTime t ≤ 1/c^112)
    (hb : 0 < B r j G t) (hb' : B r j G t ≤ 1/c^14) (hb'' : 1/B r j G t ≤ c^18)
    (hD : ∀ i k, |shift r j t i k| ≤ 2/c^12) :
    AxisBound r j G t (C/80*Profile.price (B r j G t) ω l u t) := by
  let ρ := Real.exp t
  let F := Profile.price (B r j G t) ω l u t
  have hp := Real.exp_pos t
  have h₀ : 1 ≤ c := by linarith only [hc]
  have h₁ := zero_lt_one.trans_le h₀
  have hρ : ρ ≤ 1/c^56 := by
    have hh : ρ^2 ≤ (1/c^56)^2 := by rw [one_div_pow,← pow_mul]; exact hu
    exact le_of_sq_le_sq hh (by positivity)
  have hr := hρ.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀))
  have hd : ∀ i m, |shift r j t i m| ≤ 2 := fun i m =>
    (hD i m).trans (div_le_self (by norm_num) (one_le_pow₀ h₀))
  have hb₀ : |B r j G t| ≤ 1 := by
    rw [abs_of_pos hb]
    exact hb'.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀))
  have hi : 43200000000*ρ ≤ C/160*F := by
    have hf : 0 ≤ F := by unfold F Profile.price; positivity
    refine le_trans ?_ (le_mul_of_one_le_left hf (show 1 ≤ C/160 by linarith only [hC]))
    refine le_trans ?_ ((floor hw).trans (covered h₀ hb hb''))
    refine (mul_le_mul_of_nonneg_left hρ (by norm_num : (0:ℝ) ≤ 43200000000)).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : 43200000000 ≤ c^33 :=
      (show 43200000000 ≤ c^2 by nlinarith only [hc]).trans (pow_le_pow_right₀ h₀ (by decide))
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ c^23 by positivity)]
  intro i m k
  let p := direction i m
  let H := jet G (shift r j t) (radiusTime t) (B r j G t) p k
  have hh : |curvature r j t p k-H| ≤ C/160*F*Real.exp (arg G (radiusTime t) k/2) := by
    have hz := (hy k).2 i m
    simp only [covarianceDefect] at hz
    unfold H jet curvature
    rw [← sub_div,abs_div,abs_of_pos (Mass.pos t),div_le_iff₀ (Mass.pos t),mul_comm _ (radiusTime t)]
    convert hz using 2
    unfold p
    ring
  have he := jet_error hG hs hd (direction_bound i m) (show 0 < ρ from hp) hr
    (show radiusTime t = ρ^2 from rfl) hb₀ k
  have hf : 0 < gauss G (radiusTime t) 1 k := Real.exp_pos _
  have hx : 0 < gauss G (radiusTime t) (1/2) k := Real.exp_pos _
  have hq : gauss G (radiusTime t) 1 k * Real.exp (arg G (radiusTime t) k/2) =
      gauss G (radiusTime t) (1/2) k := by
    rw [gauss,gauss,← Real.exp_add]
    congr 1
    ring
  refine (abs_sub_le _ (gauss G (radiusTime t) 1 k*H) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hf]
  have hf₀ := mul_le_mul_of_nonneg_left hh hf.le
  rw [mul_left_comm,hq] at hf₀
  refine (add_le_add hf₀ he).trans ?_
  change _ ≤ C/80*F*_
  linarith only [mul_le_mul_of_nonneg_right hi hx.le]

end Backward
end Critical.TwoLoop.Physical

