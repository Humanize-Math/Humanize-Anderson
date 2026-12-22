import Critical.AnnulusFreeShortage
import Critical.AnnulusFreeAllowance
import Critical.AnnulusPointRoute


noncomputable section
namespace Critical.Tangent.FreeSum
open Real Filter Topology
set_option maxHeartbeats 420000


open Critical.Shield.Method.Vary.Gauge.Board
variable {N M θ D H e : ℝ}

theorem clipped_room (hq : Shortage N θ M) (hQ : 4096 ≤ allowance N θ)
    (ht : θ ≤ 1/100000000) (hd : 0 ≤ D) (hh : 0 ≤ H) :
    let R := D+reserve N H/2
    let B := 2*cellPrice N M * R
    let r := N^(-1/7:ℝ)*H
    2*(B+r) ≤ allowance N θ*R/8 ∧
      (B*(N⁻¹)^(1/(2:ℝ)-1/128)+r)+(B*(N⁻¹)^(1/(2:ℝ)-1/128)+r)
        ≤ (N^θ)⁻¹ * R := by
  intro R B r
  let Q := allowance N θ
  let P := (N^θ)⁻¹
  have hn := zero_lt_one.trans_le hq.large
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have h₁ : 64*cellPrice N M ≤ Q := by
    unfold Q
    nlinarith only [hQ,hq.square,hq.budget,sq_nonneg (localCap N θ-8),
      mul_nonneg Turn.stop_nonneg hc]
  have hR : 0 ≤ R := by unfold R reserve; positivity
  have hB : 0 ≤ r := by unfold r; positivity
  have hP : P ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have hθ : 0 ≤ θ := by
      by_contra! h
      have := Real.rpow_le_one_of_one_le_of_nonpos hq.large
        (show θ/128 ≤ 0 by linarith)
      unfold allowance at hQ
      linarith
    exact Real.one_le_rpow hq.large hθ
  have hsmall : 4*r ≤ P*R := by
    have hu : Q*N^(-1/7:ℝ) ≤ P*(N^(1/5000:ℝ)*N^(-1/8:ℝ)) := by
      unfold Q P allowance
      rw [←Real.rpow_neg hn.le,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hq.large (by linarith only [ht])
    have hh' := mul_le_mul_of_nonneg_right hu hh
    rw [mul_assoc] at hh'
    have hq' := mul_le_mul_of_nonneg_right hQ hB
    change 4096*r ≤ Q*r at hq'
    have hpd : 0 ≤ P*D := by unfold P; positivity
    unfold R reserve
    unfold r at hq' hB ⊢
    linarith only [hh',hq',hpd,hB]
  constructor
  · have hh' := hsmall.trans (mul_le_of_le_one_left hR hP)
    change 4096 ≤ Q at hQ
    change 2*(2*cellPrice N M*R+r) ≤ Q*R/8
    have h₃ := mul_le_mul_of_nonneg_right h₁ hR
    have h₄ := mul_le_mul_of_nonneg_right ((by norm_num : (8:ℝ) ≤ 4096).trans hQ) hR
    linear_combination h₃/16 + h₄/16 + hh'/2
  have hw : Q^2 * (N⁻¹)^(1/(2:ℝ)-1/128) ≤ P := by
    unfold Q P allowance
    rw [←Real.rpow_mul_natCast hn.le,Real.inv_rpow hn.le,
      ←Real.rpow_neg hn.le,←Real.rpow_neg hn.le,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hq.large (by push_cast; linarith only [ht])
  have h₂ : 8*cellPrice N M ≤ Q^2 := by
    have hq' : 1 ≤ Q := le_trans (by norm_num) hQ
    exact (by linarith only [h₁,hc] : 8*cellPrice N M ≤ Q).trans
      (le_self_pow₀ hq' (by decide : (2:ℕ) ≠ 0))
  have hh' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (N⁻¹)^(1/(2:ℝ)-1/128))).trans hw) hR
  change _ ≤ P*R
  unfold B
  linear_combination hh'/2 + hsmall/2

end Critical.Tangent.FreeSum
