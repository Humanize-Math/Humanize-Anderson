import Critical.TangentFlatGeometry
import Critical.AnnulusPrepared

noncomputable section
namespace Critical.Tangent.Radii.FlatGrid
open Filter Set Topology
open Cylindrical.Local.Lattice
set_option maxHeartbeats 370000

variable {β A θ C : ℝ} (p : FlatGrid A β θ)

def cells (i : Fin p.part.count) := ⌈Real.exp (-p.atTime i)⌉₊

theorem limits (hl : 100 ≤ Real.log A) (i : Fin p.part.count) :
    Real.exp (β*A) ≤ p.cells i ∧ (p.cells i:ℝ) ≤ Real.exp A := by
  obtain ⟨hl',hu⟩ := p.interval i
  have he : 0 < count A A θ := by exact_mod_cast p.fit.blocks
  have hx : Real.exp (-p.atTime i) ≤ (order A A θ 0:ℝ) := by
    refine (Real.exp_le_exp.mpr (neg_le_neg hl')).trans_eq ?_
    rw [firstTime,Real.exp_neg,Real.exp_log (p.fit.pos (Nat.zero_le _)),← inv_order he,inv_inv]
  refine ⟨(Real.exp_le_exp.mpr (by linarith only [hu] : β*A ≤ -p.atTime i)).trans
    (Nat.le_ceil _),?_⟩
  exact (Nat.cast_le.mpr (Nat.ceil_le.mpr hx)).trans (p.fit.order_high hl he)

theorem number (hp : 0 < β) (ht : 1 ≤ θ*Real.log A) : (p.part.count:ℝ) ≤ 2*A := by
  have ha := zero_lt_one.trans p.fit.positive
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) ht).trans (p.part.total.1.trans
    (by linarith only [p.fit.first_interval.1,mul_pos hp ha]))

theorem prepared (hp : 0 < β) (ht : 0 < θ) (hc : 0 < C) :
    ∀ᶠ A in atTop, ∀ p : FlatGrid A β θ,
      Prepared p.cells (annulus A θ) A (window A C) := by
  have hj := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (half_pos hp))
  filter_upwards [annular_powers ht hc,hj,eventually_ge_atTop (2/β)] with A hn hj hg p
  obtain ⟨hl,hh,he,hr,_,hu⟩ := hn
  have ha := zero_lt_one.trans p.fit.positive
  have hw : 0 < window A C := by
    unfold window
    exact mul_pos (by norm_num) (mul_pos hc (Real.log_pos p.fit.positive))
  have hs : (2:ℝ)*annulus A θ ≤ A := by
    refine hu.trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le p.fit.positive.le
      (show θ/2 ≤ 1 by linarith only [p.fit.power_le])).trans_eq (Real.rpow_one A)
  have he' : 2*A ≤ Real.exp (β*A) := by
    rw [Real.rpow_one] at hj
    refine le_trans (b:=Real.exp 1*Real.exp (Real.log A)) ?_ ?_
    · rw [Real.exp_log ha]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1:ℝ)]) ha.le
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [(div_le_iff₀ ha).mp hj,(div_le_iff₀ hp).mp hg]
  refine ⟨ha.le,Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hr,hw]),hw,hr,?_,?_,?_,?_⟩
  · intro i
    have h₁ := he'.trans (p.limits hl i).1
    have h₂ : (4:ℝ)*annulus A θ ≤ p.cells i := by linarith only [hs,h₁]
    exact_mod_cast h₂
  · exact (p.number hp hh).trans (he.trans (Real.exp_le_exp.mpr (by linarith only [ha])))
  · intro i
    exact (p.limits hl i).2
  exact hs.trans ((show A ≤ 2*A by linarith only [ha]).trans
    (he.trans (Real.exp_le_exp.mpr (by linarith only [ha]))))

end Critical.Tangent.Radii.FlatGrid
