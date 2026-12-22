import Critical.ClockMotion
import Critical.ClockSwitch

/-!
§10. Integrate both sets of measured derivatives, including the
changes of scheme, before comparing to physical kinetic entries.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open Modes Filter Topology
set_option maxHeartbeats 420000

def SwitchOK (K N δ c : ℝ) : Prop :=
  ∀ d : ℝ, 1 ≤ d → d ≤ N →
    K*N^5 * fieldCost K N c +
      4*N*(fieldCost K N c + sensitivity K N δ d * moveCost K N δ) ≤
      (1+4*K^2)*N^(-δ)/d

variable {K D N δ c L x y : ℝ} {p : Partition K N δ c}

theorem SwitchOK.eventually (hK : 1 ≤ K) (hδ : 0 < δ) (hu : δ < 1/4) (hc : 0 < c) :
    ∀ᶠ N in atTop, SwitchOK K N δ c := switch_cost hK hδ hu hc

theorem Partition.Readings.measure {G H : KineticMatrix}
    (h : p.Readings G H x y) (hs : SwitchOK K N δ c)
    (hK : 1 ≤ K) (hD : 12*(1+4*K^2) ≤ D) (hn : 1 ≤ N) (hδ : 0 < δ)
    (hl : N ≤ L) (hu : L ≤ 4*N) :
    |x-y| ≤ D*N^(-δ) ∧ MatrixStep G H (D/L) := by
  have hk := zero_lt_one.trans_le hK
  have hp := zero_lt_one.trans_le hn
  have hz : 0 < 1+4*K^2 := by positivity
  have hr : 1+4*K^2 ≤ D := by linarith only [hD,hz]
  have hw : K ≤ 1+4*K^2 := by nlinarith only [sq_nonneg (2*K-1)]
  have he : (1+4*K^2)/N ≤ D/L/3 := by
    have hL := hp.trans_le hl
    have h₁ := mul_le_mul_of_nonneg_left hu hz.le
    have h₂ := mul_le_mul_of_nonneg_right hD hp.le
    rw [show D/L/3 = D/(L*3) by ring, div_le_div_iff₀ hp (by positivity)]
    linarith only [h₁,h₂]
  obtain ⟨hy,U,V,hm⟩ := h
  constructor
  · have hh := (hy.total hk hp zero_lt_one).trans (hs 1 le_rfl hn)
    rw [div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hp.le _))
  refine ⟨U,V,fun i j hij => ?_⟩
  have hq := (div_le_div_of_nonneg_right hw hp.le).trans he
  obtain ⟨h₁,h₂,h₃⟩ := hm i j hij
  refine ⟨h₁.trans hq,h₂.trans hq,((h₃.total hk hp hp).trans (hs N hn le_rfl)).trans ?_⟩
  have ht := (Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr hδ.le)).trans_eq
    (Real.rpow_zero N)
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hz.le ht) hp.le).trans he

end Critical.Trajectory.Chart
