import Critical.NodeAbsorb

/-! Perturbation by the bounded physical operator W. The small
sources p and q are its values on the removed part of the
reference solution. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {T W : UnitTorusOperator} {σ H : ℝ} {p q : UnitTorusL2}

structure Update (R T W : UnitTorusOperator) (σ H : ℝ) : Prop where
  left : ∀ f, T f = R f - R (W (T f))
  right : ∀ f, T f = R f - T (W (R f))
  bounded : ‖T‖ ≤ σ⁻¹
  size : 1 + ‖W‖ * σ⁻¹ ≤ H

private theorem payment {D σ X Y U J V F H : ℝ} (ht : 0 < t) (hs : 0 < σ)
    (hl : 0 ≤ U) (hv : 0 ≤ V) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hd : 1 + V*σ⁻¹ ≤ H)
    (hm : t*F ≤ D) (hf : t*σ*Y^2 ≤ D) (hk : t*σ*X^2 ≤ D) (hu : t*σ*U^2 ≤ D)
    (he : J ≤ F + (V*U*X + (V*U + X*V)*(H*(Y+U)))) :
    t*J ≤ (1+8*H^2)*D := by
  have hh : 1 ≤ H := (le_add_of_nonneg_right (by positivity)).trans hd
  have hw : V ≤ H*σ := by
    rw [← div_le_iff₀ hs,div_eq_mul_inv]
    exact (le_add_of_nonneg_left zero_le_one).trans hd
  refine (mul_le_mul_of_nonneg_left he ht.le).trans ?_
  rw [mul_add,add_mul 1 (8*H^2),one_mul]
  exact add_le_add hm (balance ht hs hh hw hl hv hx hy hk hf hu)

namespace Update
variable (d : Update R T W σ H)
include d

theorem response (hs : 0 < σ) (hp : ‖p‖ ≤ ‖W‖*L) (hl : 0 ≤ L)
    (f : UnitTorusL2) : ‖T (f+p)‖ ≤ H*(‖R f‖ + L) := by
  rw [map_add,d.right f]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (T.le_opNorm p)).trans ?_)
  have ha := (T.le_opNorm (W (R f))).trans
    (mul_le_mul d.bounded (W.le_opNorm _) (norm_nonneg _) (inv_nonneg.mpr hs.le))
  refine (add_le_add (add_le_add le_rfl ha)
    (mul_le_mul d.bounded hp (norm_nonneg _) (inv_nonneg.mpr hs.le))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right d.size (by positivity : 0 ≤ ‖R f‖+L))
  linarith only [hl]

theorem test (hs : 0 < σ) (hl : 0 ≤ L)
    (hp : ‖p‖ ≤ ‖W‖*L) (hq : ‖q‖ ≤ ‖W‖*L)
    (hi : ∀ x, ⟪k,R x⟫_ℂ = ⟪S k,x⟫_ℂ) :
    ‖⟪k+q,T (f+p)⟫_ℂ‖ ≤ ‖⟪k,R f⟫_ℂ‖ +
      (‖W‖*L*‖S k‖ + (‖W‖*L + ‖S k‖*‖W‖)*(H*(‖R f‖+L))) := by
  let y := T (f+p)
  have he : ⟪k+q,y⟫_ℂ =
      (⟪k,R f⟫_ℂ + ⟪S k,p⟫_ℂ) + (⟪q,y⟫_ℂ - ⟪S k,W y⟫_ℂ) := by
    rw [inner_add_left,← hi,← hi,← inner_add_right,← map_add]
    have hb : ⟪k,y⟫_ℂ = ⟪k,R (f+p)⟫_ℂ - ⟪k,R (W y)⟫_ℂ :=
      (congrArg (fun z => ⟪k,z⟫_ℂ) (d.left (f+p))).trans (inner_sub_right _ _ _)
    rw [hb]
    abel
  rw [he,← add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    ((norm_sub_le _ _).trans ?_))
  · rw [mul_comm _ ‖S k‖]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.response hs hp hl f) (by positivity))
  rw [add_mul,mul_assoc ‖S k‖]
  exact add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)))

theorem estimate {D : ℝ} (ht : 0 < t) (hs : 0 < σ) (hl : 0 ≤ L)
    (hp : ‖p‖ ≤ ‖W‖*L) (hq : ‖q‖ ≤ ‖W‖*L)
    (hi : ∀ x, ⟪k,R x⟫_ℂ = ⟪S k,x⟫_ℂ) (hm : t*‖⟪k,R f⟫_ℂ‖ ≤ D)
    (hf : t*σ*‖R f‖^2 ≤ D) (hk : t*σ*‖S k‖^2 ≤ D) (hu : t*σ*L^2 ≤ D) :
    t*‖⟪k+q,T (f+p)⟫_ℂ‖ ≤ (1+8*H^2)*D := by
  exact payment ht hs hl (norm_nonneg W) (norm_nonneg (S k)) (norm_nonneg (R f))
    d.size hm hf hk hu (d.test (f := f) (S := S) (k := k) (p := p) (q := q) hs hl hp hq hi)

end Update
end Critical.Collar.Node
