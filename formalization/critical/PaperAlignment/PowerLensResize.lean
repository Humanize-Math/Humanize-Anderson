import PaperAlignment.PowerLensBounds
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensResizeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

variable {n : ℕ} {σ r M m D d : ℝ} {f : Cell n → ℂ}

theorem Data.reprice (h : Data m f d) (hM : 0 ≤ M) (hm : M ≤ m)
    (hd : 0 ≤ d) (hd' : d ≤ D) : Data M f D := by
  refine ⟨fun i => (h.bound i).trans hd',?_⟩
  refine le_trans ?_ (h.square.trans (pow_le_pow_left₀ hd hd' 2))
  refine Finset.sum_le_sum fun i _ => ?_
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) 2

theorem data_radius (hr : 0 < r) (hs : 0 < σ) (hu : σ ≤ 1) :
    (1/(n:ℝ))^2/r^2 ≤ (1/(n:ℝ))^2/(σ*r)^2 :=
  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hr.le hu) 2)

theorem Controlled.resize [NeZero n] (h : Controlled (σ*r) f d)
    (hr : 0 < r) (hs : 0 < σ) (hu : σ ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ D*σ^2) : Controlled r f D := by
  have hm := data_radius (n:=n) hr hs hu
  have hD := nonneg_of_mul_nonneg_left (hd.trans hd') (pow_pos hs 2)
  have he : d ≤ D*σ := hd'.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_le_mul_of_nonneg_left hu hs.le]) hD)
  have hx (a : Cell n) : σ*relative (σ*r) a = relative r a := by
    unfold relative
    field_simp;ring
  have hp (a : Cell n) : 0 ≤ relative (σ*r) a := by unfold relative; positivity
  refine ⟨h.size.reprice (by positivity) hm hd (he.trans (mul_le_of_le_one_right hD hu)),?_,?_⟩
  · intro a
    refine (h.first a).reprice (by positivity) hm (mul_nonneg hd (hp a)) ?_
    exact (mul_le_mul_of_nonneg_right he (hp a)).trans_eq (by rw [mul_assoc,hx])
  intro a
  refine (h.second a).reprice (by positivity) hm (mul_nonneg hd (sq_nonneg _)) ?_
  exact (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans_eq
    (by rw [mul_assoc,←mul_pow,hx])

namespace Aperture

/-- A fixed normalization, independent of both the scale and the offsets. -/
def factor (σ : ℝ) :=
  min column_bound.choose (min (profile_bound.choose*σ^2) (diff_columns.choose*σ)) /
    ((1+control.choose+sample_bound.choose*128)*(1+toll σ))

theorem factor_nonneg (σ : ℝ) (hs : 0 ≤ σ) : 0 ≤ factor σ := by
  have h₁ := column_bound.choose_spec.1
  have h₂ := profile_bound.choose_spec.1
  have h₃ := diff_columns.choose_spec.1
  have h₄ := control.choose_spec.1
  have h₅ := sample_bound.choose_spec.1
  have h₆ := toll_nonneg σ
  unfold factor
  positivity

private theorem recover {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    y * (x / (y*z) * z) = x := by field_simp;ring

theorem factor_bounds {σ : ℝ} (hs : 0 < σ) :
    factor σ*toll σ ≤ column_bound.choose ∧
    control.choose*(factor σ*toll σ) ≤ profile_bound.choose*σ^2 ∧
    sample_bound.choose*128*(factor σ*toll σ) ≤ diff_columns.choose*σ := by
  have h₄ := control.choose_spec.1
  have h₅ := sample_bound.choose_spec.1
  have h₆ := toll_nonneg σ
  have h₇ := factor_nonneg σ hs.le
  let D := 1+control.choose+sample_bound.choose*128
  have hd : 0 < D := by unfold D;positivity
  have hp : D*(factor σ*toll σ) ≤
      min column_bound.choose (min (profile_bound.choose*σ^2) (diff_columns.choose*σ)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show toll σ ≤ 1+toll σ from le_add_of_nonneg_left zero_le_one) h₇) hd.le).trans_eq ?_
    change D * (factor σ * (1+toll σ)) = _
    change (1+control.choose+sample_bound.choose*128) * (_ * _) = _
    exact recover hd (by positivity)
  have hh := le_min_iff.mp hp
  have hy := le_min_iff.mp hh.2
  have hn := mul_nonneg h₇ h₆
  unfold D at hh hy
  exact ⟨(le_mul_of_one_le_left hn (by linarith only [h₄,h₅])).trans hh.1,
    (mul_le_mul_of_nonneg_right (by linarith only [h₅]) hn).trans hy.1,
    (mul_le_mul_of_nonneg_right (by linarith only [h₄]) hn).trans hy.2⟩

end Aperture
end Critical.Tangent.FreeSum.Weight
end
