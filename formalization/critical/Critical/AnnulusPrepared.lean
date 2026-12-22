import Critical.AnnulusScales

/-! Simultaneous construction of all paired grids along the shooting schedule. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
open Cylindrical.Local.Lattice
set_option maxHeartbeats 260000

variable {N A θ C : ℝ} {K : ℕ}


def lattice (N A θ : ℝ) (K : ℕ) (i : Fin K) := order N A θ i

theorem prepared (ht : 0 < θ) (hc : 0 < C) :
    ∀ᶠ N in atTop, ∀ {A}, Fit N A θ → ∀ {K}, K ≤ count N A θ →
      Prepared (lattice N A θ K) (annulus N θ) A (window N C) := by
  filter_upwards [annular_powers ht hc] with N hn
  obtain ⟨hl,hh,he,hr,_,hu⟩ := hn
  intro A h K hk
  have hw : 0 < window N C := by
    unfold window
    exact mul_pos (by norm_num) (mul_pos hc (Real.log_pos h.positive))
  have hs : (2:ℝ)*annulus N θ ≤ N := by
    refine hu.trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le h.positive.le
      (show θ/2 ≤ 1 by linarith only [h.power_le])).trans_eq (Real.rpow_one N)
  have he' : 2*N ≤ Real.exp (A/100) :=
    he.trans (Real.exp_le_exp.mpr (by linarith only [h.low]))
  have hN := zero_lt_one.trans h.positive
  have ha := hN.trans_le h.low
  refine ⟨ha.le,Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hr,hw]),hw,hr,?_,?_,?_,?_⟩
  · intro i
    have h₁ := he'.trans (h.order_low (i.isLt.trans_le hk))
    have h₂ : (4:ℝ)*annulus N θ ≤ order N A θ i := by linarith only [hs,h₁]
    unfold lattice
    exact_mod_cast h₂
  · have hh' : 2/θ*(N/Real.log N) ≤ 2*N := by
      rw [div_mul_div_comm,div_le_iff₀ (mul_pos ht (Real.log_pos h.positive))]
      exact le_mul_of_one_le_right (by positivity) hh
    exact (Nat.cast_le.mpr hk).trans (h.duration.trans (hh'.trans
      (he'.trans (Real.exp_le_exp.mpr (by linarith only [ha])))))
  · intro i
    exact h.order_high hl (i.isLt.trans_le hk)
  · exact hs.trans ((show N ≤ 2*N by linarith only [hN]).trans
      (he'.trans (Real.exp_le_exp.mpr (by linarith only [ha]))))

end Critical.Tangent.Radii

