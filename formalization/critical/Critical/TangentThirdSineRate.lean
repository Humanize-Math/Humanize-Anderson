import Critical.TangentThirdSine

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SineRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SineRateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Slope Shield.Alarm
open TwoLoop.Return.Difference
namespace Central
local notation "I" => PAM4D.Grid 4
local notation "𝓕" => HilbertBasis.repr (torusOperatorFourierBasis 1)
variable {h : ℝ} {a : UnitTorus} {R : ℝ} (l : Fin 4)

theorem sin_rate (p : ℝ) : |Real.sin p-p| ≤ 2*|p|^3 := by
  by_cases hp : |p| ≤ 1
  · have hh := Real.sin_bound hp
    have hu := pow_le_pow_of_le_one (abs_nonneg _) hp (by decide : (3:ℕ) ≤ 4)
    have hv : |Real.sin p-p| ≤ |Real.sin p-(p-p^3/6)| + |p^3/6| := by
      convert abs_sub _ (p^3/6) using 2
      ring
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6),abs_pow] at hv
    linarith only [hh,hu,hv,pow_nonneg (abs_nonneg p) 3]
  have hh : |p| ≤ |p|^3 := le_self_pow₀ (le_of_not_ge hp) (by decide)
  have he : |Real.sin p| ≤ |p| := Real.abs_sin_le_abs
  linarith only [abs_sub (Real.sin p) p,he,hh]

theorem speed_bound (hh : 0 < h) (p : ℝ) : |speed h p| ≤ |p| := by
  rw [speed,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul,abs_of_pos hh,mul_comm])

theorem speed_error (hh : 0 < h) (p : ℝ) :
    |speed h p - p| ≤ 2*h^2*|p|^3 := by
  rw [speed,div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh]
  exact (sin_rate _).trans_eq (by rw [abs_mul,abs_of_pos hh];ring)

theorem product_error {p q x : ℝ} (hh : 0 < h) (hp : p^2 ≤ 2*x) (hq : q^2 ≤ 2*x) :
    |p*q - speed h p*speed h q| ≤ 16*h^2*x^2 := by
  have hx : 0 ≤ x := by linarith only [hp,sq_nonneg p]
  have hm : |p| * |q| ≤ 2*x := by nlinarith only [sq_abs p,sq_abs q,hp,hq,sq_nonneg (|p|-|q|)]
  rw [show p*q - speed h p*speed h q =
    (p-speed h p)*q + speed h p*(q-speed h q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm p,abs_sub_comm q]
  refine (add_le_add (mul_le_mul_of_nonneg_right (speed_error hh p) (abs_nonneg _))
    (mul_le_mul (speed_bound hh p) (speed_error hh q) (abs_nonneg _) (abs_nonneg _))).trans ?_
  calc
    _ = 2*h^2*(|p| * |q|)*(p^2+q^2) := by
      conv_rhs => rw [← sq_abs p,← sq_abs q]
      ring
    _ ≤ 2*h^2*(2*x)*(4*x) := mul_le_mul
      (mul_le_mul_of_nonneg_left hm (by positivity)) (by linarith only [hp,hq])
        (by positivity) (by positivity)
    _ = _ := by ring

def replacement (G : KineticMatrix) (h : ℝ) (k : I) :=
  matrixForm (G-1) (fun i => speed h (periodicFrequency 1 k i))

theorem replacement_error {G Q : KineticMatrix}
    (hg : matrixCube G 1) (hq : matrixCube Q (1/8)) (hh : 0 < h) (k : I) :
    |matrixSymbol G k - matrixSymbol 1 k - replacement G h k| ≤
      256*h^2*(matrixSymbol Q k)^2 := by
  rw [matrixSymbol,matrixSymbol,add_sub_add_left_eq_sub,replacement]
  unfold matrixForm
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  let C := 16*h^2*(matrixSymbol Q k)^2
  have he : ∑ _i : Fin 4, ∑ _j : Fin 4,C = 256*h^2*(matrixSymbol Q k)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,C]
    norm_num
    ring
  refine le_trans ?_ he.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  dsimp only [Matrix.sub_apply]
  rw [← sub_mul,← sub_mul,mul_assoc,mul_assoc,← mul_sub,abs_mul]
  exact (mul_le_mul (hg i j) (product_error hh (one_freq i hq k) (one_freq j hq k))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Central

end Residual
end Critical.Trajectory.FirstContact.Outer
