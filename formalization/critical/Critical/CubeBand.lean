import Critical.CubePolynomial
import Critical.CubeDiagonal
import Critical.CubeTail

/-! At the band edge the Taylor error and the discarded Fourier tail
both have an exponential margin. The bound is uniform over all local
multipliers of norm at most one. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

def degree (u E : ℝ) := ⌈(2*u + E) / Real.log 2⌉₊

theorem degree_bound (u E : ℝ) :
    Real.exp (2*u) / 2^degree u E ≤ Real.exp (-E) := by
  have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    (Nat.le_ceil ((2*u+E)/Real.log 2))
  rw [div_le_iff₀ (by positivity)]
  conv_rhs => rhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul]
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold degree
  linarith only [h]

variable {σ C E u R : ℝ} {T A : UnitTorusOperator} {z : UnitTorus}

theorem band (hσ : 0 < σ) (hu : 0 ≤ u) (hR : R^2*E ≤ u^2*σ)
    (k : Grid 4) (hk : σ*frequency k ≤ E) (x : UnitTorus) (hx : dist x z ≤ R) (i : Fin 4) :
    ‖phase z k x i‖ ≤ u := by
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : ‖liftAt z x i‖ ≤ R := (norm_le_pi_norm _ i).trans ((lift_norm z x).le.trans hx)
  rw [phase,norm_mul,Complex.norm_real]
  refine (mul_le_mul (angular_bound k i) hb (norm_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (dist_nonneg.trans hx)) hu).mp
  rw [mul_pow,Real.sq_sqrt hf]
  apply le_of_mul_le_mul_right _ hσ
  linarith only [hR,mul_le_mul_of_nonneg_left hk (sq_nonneg R)]

theorem column (h : Restricts T z R) (d : Decays A σ C) (hC : 0 ≤ C)
    (hσ : 0 < σ) (hE : 0 ≤ E) (hu : 0 ≤ u) (hR : R^2*E ≤ u^2*σ) (k : Grid 4) :
    ∃ v ∈ space z T (degree u E), ‖(T*A) (basis k)-v‖^2 ≤
      (256*C^2*Real.exp (-E)) * Real.exp (-σ*frequency k) := by
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨c,hc,hc'⟩ := d k
  have ht := Real.exp_pos (-σ*frequency k)
  have he := Real.exp_pos (-E)
  have ht' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hσ.le hf))
  rw [← neg_mul] at ht'
  have he' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)
  change ∃ v ∈ _, ‖T (A (basis k))-v‖^2 ≤ _
  rw [show A (basis k) = c • basis k from hc,map_smul]
  rcases le_or_gt (σ*frequency k) E with hl|hl
  · obtain ⟨v,hv,hv'⟩ := h.low k (band hσ hu hR k hl) ((degree_bound u E).trans he')
    refine ⟨c • v,Submodule.smul_mem _ _ hv,?_⟩
    rw [← smul_sub,norm_smul]
    have hb := hv'.trans (mul_le_mul_of_nonneg_right (degree_bound u E) (by norm_num : (0:ℝ) ≤ 16))
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hc' hb (norm_nonneg _) (by positivity)) 2).trans ?_
    have hl₁ := mul_le_of_le_one_left ht.le ht'
    have hl₂ := mul_le_of_le_one_left he.le he'
    calc
      _ = 256*C^2*(Real.exp (-E)*Real.exp (-E)) *
          (Real.exp (-σ*frequency k)*Real.exp (-σ*frequency k)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hl₂ (by positivity)) hl₁
        (by positivity) (by positivity)
  · refine ⟨0,Submodule.zero_mem _,?_⟩
    have hh : ‖T (basis k)‖ ≤ 1 := (T.le_opNorm _).trans (by
      rw [basis.orthonormal.norm_eq_one,mul_one]; exact h.norm)
    rw [sub_zero,norm_smul]
    have hb := (mul_le_of_le_one_right (norm_nonneg _) hh).trans hc'
    refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
    have hle : Real.exp (-σ*frequency k) ≤ Real.exp (-E) :=
      Real.exp_le_exp.mpr (by linarith only [hl])
    rw [mul_pow,sq (Real.exp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 256))
      hle ht.le (by positivity)) ht.le

theorem spectral :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {σ C E u R : ℝ} {T A : UnitTorusOperator} {z : UnitTorus},
      Restricts T z R → Decays A σ C → 0 ≤ C → 0 < σ → σ ≤ 1 →
      0 ≤ E → 0 ≤ u → R^2*E ≤ u^2*σ →
      Nonempty (Approx (T*A) ((degree u E:ℝ)^4) (256*C^2*Real.exp (-E)*(B/σ^2))) := by
  obtain ⟨B,hB,h⟩ := heat_sum
  refine ⟨B,hB,?_⟩
  intro σ C E u R T A z ht hd hC hσ h₁ hE hu hR
  refine project _ (rank z T (degree u E))
    (fun k => (256*C^2*Real.exp (-E)) * Real.exp (-σ*frequency k)) ?_
    (column ht hd hC hσ hE hu hR)
  intro s
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h hσ h₁ s) (by positivity)

end Critical.Cube
