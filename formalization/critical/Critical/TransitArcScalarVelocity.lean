import Critical.TransitArcScalarRows
import Critical.TransitArcScalarCoeff

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Tangent Tangent.Origin Set
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
set_option maxHeartbeats 440000

namespace EarlyRows
variable {N g b σ l μ H : ℝ} {F T : Bloc →ₗ[ℝ] ℝ} {L : MatrixData}

private theorem triple (x y z : ℝ) :
    |x+y+z| ≤ |x|+|y|+|z| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)

theorem mass_bound (a : EarlyRows N g b F T) (ht : 1 ≤ root N)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |l| ≤ 800*σ*g)
    (hf : |F (0,μ,2*g*l,σ • L)| ≤ σ/root N^30) :
    |μ| ≤ 1000*σ/root N^4 := by
  have hg := a.positive
  have hp := zero_lt_one.trans_le ht
  have he : ((0,μ,2*g*l,σ • L) : Bloc) =
      μ • ((0,1,0,0) : Bloc) + (l/g) • ((0,0,2*g^2,0) : Bloc) + σ • ((0,0,0,L) : Bloc) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
    field_simp
    ring
  rw [he,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hf
  let x := μ * F (0,1,0,0)
  let y := (l/g) * F (0,0,2*g^2,0)
  let z := σ * F (0,0,0,L)
  have hy : |y| ≤ (800*σ)*(1/root N^4) := by
    unfold y
    rw [abs_mul,abs_div,abs_of_pos hg]
    exact mul_le_mul ((div_le_iff₀ hg).mpr hl) a.noise (abs_nonneg _) (by positivity)
  have hz : |z| ≤ σ*(1/root N^4) := by
    unfold z
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((a.matrix L).trans (mul_le_of_le_one_right
      (by positivity) hL)) hs.le
  have hx : |x| ≤ |x+y+z|+|y|+|z| := by
    simpa only [abs_neg,show x+y+z+ -y + -z = x by ring] using triple (x+y+z) (-y) (-z)
  have hh : |x| ≤ 802*σ/root N^4 := by
    have hu : σ/root N^30 ≤ σ/root N^4 :=
      div_le_div_of_nonneg_left hs.le (by positivity) (pow_le_pow_right₀ ht (by decide))
    exact hx.trans ((add_le_add (add_le_add (hf.trans hu) hy) hz).trans_eq (by ring))
  have hk : 19/20 ≤ |F (0,1,0,0)| := by
    linarith only [(abs_le.mp a.scalar).2,neg_le_abs (F (0,1,0,0))]
  unfold x at hh
  rw [abs_mul] at hh
  have hu := (mul_le_mul_of_nonneg_left hk (abs_nonneg μ)).trans hh
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu,abs_nonneg μ]

theorem response (a : EarlyRows N g b F T) (ht : 1 ≤ root N)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |l| ≤ 800*σ*g)
    (hf : |F (0,μ,2*g*l,σ • L)| ≤ σ/root N^30) :
    |T (0,μ,2*g*l,σ • L)/σ - 2*g*l/σ| ≤ 25000*g^2/root N^4 := by
  have hm := a.mass_bound ht hs hL hl hf
  have hg := a.positive
  have hp := zero_lt_one.trans_le ht
  have he : ((0,μ,2*g*l,σ • L) : Bloc) =
      μ • ((0,1,0,0) : Bloc) + (2*l) • ((0,0,g,0) : Bloc) + σ • ((0,0,0,L) : Bloc) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
    ring
  have h₁ := mul_le_mul hm a.mass (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
    a.disorder (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ((a.kinetic L).trans (mul_le_of_le_one_right
    (by positivity) hL)) hs.le
  let x := μ * T (0,1,0,0)
  let y := (2*l) * (T (0,0,g,0)-g)
  let z := σ * T (0,0,0,L)
  have hv : |x+y+z| ≤ 24000*σ*g^2/root N^4 + 12*σ*g^2/root N^5 := by
    refine (triple x y z).trans ?_
    unfold x y z
    rw [abs_mul,abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_pos hs]
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
    have h₄ : 0 ≤ σ*g^2/root N^5 := by positivity
    simp only [div_eq_mul_inv] at h₄ ⊢
    linarith only [h₄]
  rw [← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,he,map_add,map_add,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have hw : μ*T (0,1,0,0)+2*l*T (0,0,g,0)+σ*T (0,0,0,L)-2*g*l = x+y+z := by
    unfold x y z
    ring
  rw [hw]
  refine hv.trans ?_
  have h₅ : σ*g^2/root N^5 ≤ σ*g^2/root N^4 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ ht (by decide))
  have h₆ : 0 ≤ σ*g^2/root N^4 := by positivity
  simp only [div_eq_mul_inv] at h₅ h₆ ⊢
  linarith only [h₅,h₆]

end EarlyRows
end Critical.Shield.Method.Vary.Gauge
