import Critical.ClockManyPrices

/-! Redistribute_six decay over all twelve endpoints and expose eleven relative coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance manySpanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {n l : ℕ} {κ w K D : ℝ} {C : Ends (Fin n) → ℂ}

theorem extent_six {z : Ends (Fin n)} (hn : n ≤ 6) (hd : 0 ≤ D)
    (h : ∀ i j, dist (z i) (z j) ≤ D) : extent z ≤ 144*D := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  norm_cast
  nlinarith

theorem distribute_six {z : Fin l → UnitTorus} (hl : l ≤ 11) (hw : 0 < w)
    (hk : 0 < κ) (hd : 0 ≤ D) {d : ℝ} (he : d ≤ 144*D)
    (h : ∀ i, dist (z i) 0 ≤ D) :
    Real.exp (4*(κ/4096)*(d/w))*Real.exp (-(κ*(D/w))) ≤
      ∏ i, radial (κ/16) w (z i) := by
  rw [← Real.exp_add]
  simp only [radial,← Real.exp_sum,Real.exp_le_exp]
  have hs : (∑ i, dist (z i) 0) ≤ 11*D := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hd
  simp only [Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_div]
  have hm := div_pos hk hw
  convert (mul_le_mul_of_nonneg_left (show 4*(1/4096)*d-D ≤
    -(1/16)*(∑ i, dist (z i) 0) by linarith only [hs,he,hd]) hm.le) using 1 <;> ring

theorem Spread.relative_six (h : Spread κ w K C) (hw : 0 < w) (hk : 0 < κ)
    (hK : 0 ≤ K) (hn : n ≤ 6) (hl : l ≤ 11)
    (e : Fin n × Bool ≃ Fin (l+1)) (z : Fin l → UnitTorus) :
    weighed (κ/4096) w C (Fin.cons 0 z ∘ e) ≤
      K / w^(6*n) * ∏ i, radial (κ/16) w (z i) := by
  let y : Ends (Fin n) := Fin.cons 0 z ∘ e
  let D (ij : (Fin n × Bool) × (Fin n × Bool)) := dist (y ij.1) (y ij.2)
  letI : Nonempty (Fin n × Bool) := ⟨e.symm 0⟩
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have he (a b) : dist (y a) (y b) ≤ dist (y i) (y j) := hh (a,b) (Finset.mem_univ _)
  have hz (a : Fin l) : dist (z a) 0 ≤ dist (y i) (y j) := by
    have hu := he (e.symm a.succ) (e.symm 0)
    simpa only [y,comp_apply,Equiv.apply_symm_apply,Fin.cons_zero,Fin.cons_succ] using hu
  have hd := extent_six hn dist_nonneg he
  refine (mul_le_mul_of_nonneg_left (h y i j)
    (Real.exp_pos (4*(κ/4096)*(extent y/w))).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (distribute_six hl hw hk dist_nonneg hd hz) (by positivity)

end Critical.Shield.Alarm.Mass.Force

