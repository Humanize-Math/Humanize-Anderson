import PaperAlignment.LinearMeasurement

/-! No derivative hypothesis on the velocity is needed after the covariance
and kinetic endpoint estimates have been obtained. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology
set_option maxHeartbeats 550000
variable {N K W δ D ξ ε C : ℝ} {a m L : Kinetic} {v z y x u : Fast}

theorem Change.moved (h : Change D N W ξ (a-m) x y u v)
    (hc : Control D C) (hN : 1 ≤ N) (hw : 0 ≤ W)
    (hξ : 2*ξ+δ ≤ ε) (ha : ‖m-a‖ ≤ 2*N^(-ε)) :
    ‖N • tangent x u - N • tangent y v‖ ≤ 2*price C D*N^(-δ)*W := by
  have hn := zero_lt_one.trans_le hN
  have hd := hc.positive
  have hp := zero_lt_one.trans_le hc.large
  rw [norm_sub_rev] at ha
  exact (h.cost hc hn).trans (Secant.anchor_product hN hξ
    (by unfold price; positivity) le_rfl ha)

theorem Change.linear (h : Change D N W ξ (a-m) x y u v)
    (hc : Control D C) (hN : 1 ≤ N) (hw : 0 ≤ W)
    (hξ : 2*ξ+δ ≤ ε) (ha : ‖m-a‖ ≤ 2*N^(-ε))
    (hk : 0 < K) (hδ : 0 < δ)
    (hz : AtAnchor (N • tangent y v) z W K N (N^(-δ))) :
    ‖N • tangent x u - z‖ ≤ (2*price C D + 3*K + loss K)*N^(-δ)*W := by
  have hn := zero_lt_one.trans_le hN
  have hr := (Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hδ.le)).trans_eq
    (Real.rpow_zero N)
  have he := hz.bound hk hn hr (Real.rpow_nonneg hn.le _) hw
  have hf := h.moved hc hN hw hξ ha
  have ht := dist_triangle (N • tangent x u) (N • tangent y v) z
  simp only [dist_eq_norm] at ht
  linarith only [ht,hf,he]

end Critical.LinearFlow.Meter
