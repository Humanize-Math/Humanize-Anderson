import Critical.Endpoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Section 9. The microscopic determinant on the four-dimensional
kinetic matrix. Only the identity permutation contributes terms of
degree zero and one. A quadratic estimate on the other terms supplies
the explicit error in the square-root correction. -/
noncomputable section
namespace Critical.TwoLoop.Endpoint
open Finset
set_option maxHeartbeats 470000

private theorem abs_sum_diag {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, |v i| ≤ t)
    (s : Finset (Fin 4)) : |∑ i ∈ s, v i| ≤ (s.card:ℝ)*t := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hv i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]

private theorem diag_remainder {v : Fin 4 → ℝ} {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hv : ∀ i, |v i| ≤ t) (s : Finset (Fin 4)) :
    |(∏ i ∈ s, (1+v i)) - (1 + ∑ i ∈ s, v i)| ≤
      ((2:ℝ)^s.card - 1 - s.card) * t^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let P := ∏ j ∈ s, (1+v j)
    let u := ∑ j ∈ s, v j
    have h1 : |1+v i| ≤ 2 := (abs_add_le _ _).trans (by
      rw [abs_one]
      linarith only [hv i,hu])
    have ha := mul_le_mul h1 ih (abs_nonneg _) (by norm_num)
    have hb := mul_le_mul (hv i) (abs_sum_diag hv s) (abs_nonneg _) ht
    rw [prod_insert hi,sum_insert hi,card_insert_of_not_mem hi,pow_succ,Nat.cast_succ]
    calc
      _ = |(1+v i)*(P-(1+u)) + v i*u| := by
        change |(1+v i)*P - (1 + (v i+u))| = _
        congr 1
        ring
      _ ≤ |(1+v i)*(P-(1+u))| + |v i*u| := abs_add_le _ _
      _ ≤ 2 * (((2:ℝ)^s.card - 1 - s.card)*t^2) + t*((s.card:ℝ)*t) := by
        rw [abs_mul,abs_mul]
        exact add_le_add ha hb
      _ = _ := by ring

variable {V : Matrix (Fin 4) (Fin 4) ℝ} {t : ℝ}

private theorem offdiag (ht : 0 ≤ t) (hu : t ≤ 1) (hv : ∀ i j, |V i j| ≤ t)
    (σ : Equiv.Perm (Fin 4)) (h : σ ≠ 1) :
    |Equiv.Perm.sign σ • ∏ i, (1+V) (σ i) i| ≤ t^2 * 2^2 := by
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! hh
    exact h (Equiv.ext hh)
  have hj : σ (σ i) ≠ σ i := σ.injective.ne hi
  have hi' := mem_univ i
  have hj' : σ i ∈ (univ : Finset (Fin 4)).erase i := mem_erase.mpr ⟨hi,mem_univ _⟩
  let S := (univ.erase i).erase (σ i)
  have hS : S.card = 2 := by
    rw [show S = (univ.erase i).erase (σ i) from rfl,card_erase_of_mem hj',
      card_erase_of_mem hi',card_univ,Fintype.card_fin]
  have small (k : Fin 4) (hk : σ k ≠ k) : |(1+V) (σ k) k| ≤ t := by
    simpa only [Matrix.add_apply,Matrix.one_apply,if_neg hk,zero_add] using hv (σ k) k
  have big (k : Fin 4) : |(1+V) (σ k) k| ≤ 2 := by
    by_cases hk : σ k = k
    · rw [Matrix.add_apply,Matrix.one_apply,if_pos hk]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      linarith only [hv (σ k) k,hu]
    · exact (small k hk).trans (by linarith only [hu])
  have hb : (∏ k ∈ S, |(1+V) (σ k) k|) ≤ 2^2 := by
    refine (prod_le_prod (fun k _ => abs_nonneg _) (fun k _ => big k)).trans ?_
    rw [prod_const,hS]
  have hp : |∏ k, (1+V) (σ k) k| ≤ t^2 * 2^2 := by
    rw [Finset.abs_prod,← mul_prod_erase _ _ hi',← mul_prod_erase _ _ hj',← mul_assoc,sq t]
    exact mul_le_mul (mul_le_mul (small i hi) (small _ hj) (abs_nonneg _) ht)
      hb (prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg ht ht)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
    simpa only [he,Units.smul_def,Units.val_one,Units.val_neg,one_smul,neg_smul,abs_neg] using hp

/-- Uniform second-order determinant remainder on the entrywise box. -/
theorem det_remainder (ht : 0 ≤ t) (hu : t ≤ 1) (hv : ∀ i j, |V i j| ≤ t) :
    |(1+V).det - (1 + V.trace)| ≤ 103*t^2 := by
  let term (σ : Equiv.Perm (Fin 4)) := Equiv.Perm.sign σ • ∏ i, (1+V) (σ i) i
  have ht1 : term 1 = ∏ i, (1+V i i) := by simp [term,Matrix.one_apply]
  have he : |∑ σ ∈ univ.erase 1, term σ| ≤ 23 * (t^2 * 2^2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun σ hσ => offdiag ht hu hv σ (mem_erase.mp hσ).1)).trans ?_)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num [Nat.factorial]
  have hd : |(∏ i, (1+V i i)) - (1 + V.trace)| ≤ 11*t^2 := by
    have h := diag_remainder (v := fun i => V i i) ht hu (fun i => hv i i) univ
    norm_num [Matrix.trace,Matrix.diag_apply] at h ⊢
    exact h
  rw [Matrix.det_apply,← add_sum_erase _ term (mem_univ 1),ht1,abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp he]

private theorem sqrt_error {d u : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/32)
    (hx : |u| ≤ 4*t) (hd : |d-(1+u)| ≤ 103*t^2) :
    |Real.sqrt d - (1+u/2)| ≤ 214*t^2 := by
  have hp : 0 ≤ d := by
    linarith only [(abs_le.mp hd).1,(abs_le.mp hx).1,hu,pow_le_pow_left₀ ht hu 2]
  have hs : u^2 ≤ (4*t)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hh : |d-(1+u/2)^2| ≤ 107*t^2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hd,hs,sq_nonneg u,sq_nonneg t]
  have hl : 1/2 ≤ Real.sqrt d + (1+u/2) := by
    linarith only [Real.sqrt_nonneg d,(abs_le.mp hx).1,hu]
  have hm := mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _))
    (abs_nonneg (Real.sqrt d - (1+u/2)))
  rw [← abs_mul,show (Real.sqrt d - (1+u/2)) * (Real.sqrt d + (1+u/2)) =
    (Real.sqrt d)^2 - (1+u/2)^2 by ring,Real.sq_sqrt hp] at hm
  linarith only [hm,hh]

theorem sqrt_det_remainder (ht : 0 ≤ t) (hu : t ≤ 1/32) (hv : ∀ i j, |V i j| ≤ t) :
    |Real.sqrt ((1+V).det) - (1 + V.trace/2)| ≤ 214*t^2 := by
  refine sqrt_error ht hu ?_ (det_remainder ht (by linarith only [hu]) hv)
  simpa only [Matrix.trace,Matrix.diag_apply,card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    abs_sum_diag (v := fun i => V i i) (fun i => hv i i) univ

/-- Raw kinetic measurement and the trace expansion at the lower end
of the two-loop interval. The error budgets are in determinant units. -/
def TraceTest (p : Endpoint) (K a : ℝ) : Prop :=
  ∃ (V : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ),
    p.run.value 0 = Real.sqrt ((1+V).det)/(p.D*p.b₀) ∧
    0 ≤ t ∧ t ≤ 1/32 ∧ (∀ i j, |V i j| ≤ t) ∧
    |V.trace - p.D*p.b₀/4| ≤ K*a*(p.D*p.b₀) ∧
    t^2 ≤ K*a*(p.D*p.b₀)/512

private theorem scale_sqrt {s d u E : ℝ} (hs : 0 < s)
    (hd : |Real.sqrt d - (1+u/2)| ≤ 214*t^2)
    (hu : |u-s/4| ≤ E*s) (ht : t^2 ≤ E*s/512) :
    |Real.sqrt d/s - (1/s + 1/8)| ≤ E := by
  have he : Real.sqrt d/s - (1/s+1/8) = (Real.sqrt d-(1+s/8))/s := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp hu,ht,sq_nonneg t]

theorem TraceTest.bound {p : Endpoint} {K a : ℝ} (h : p.TraceTest K a) :
    |p.run.value 0 - (1/(p.D*p.b₀)+1/8)| ≤ K*a := by
  obtain ⟨V,t,he,ht,hu,hv,hr,hs⟩ := h
  have hb : 0 < p.b₀ := by
    rw [p.hlow,show p.q+p.q^2*p.U = p.q*(1+p.q*p.U) by ring]
    exact mul_pos p.hq p.hsmall
  rw [he]
  exact scale_sqrt (mul_pos p.hD hb) (sqrt_det_remainder ht hu hv) hr hs

end Critical.TwoLoop.Endpoint

