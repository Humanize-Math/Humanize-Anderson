import Critical.SpatialRestartOrbitPrice
noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set Origin LinearFlow
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {W : Channels Ω} {Y : ℝ → Channels Ω}
variable {K A C N σ d e r b v R₀ R₁ E : ℝ} {x L Q : Coordinates.Kinetic}
local notation "H" => Origin.root N
variable {tick : ℕ → ℝ} {i j : ℕ} {y δ : ℝ} {B V : ℕ → ℝ → ℝ}


theorem rotating_integral {F : ℕ → ℝ → ℝ}
    (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (hn : Wide N) (hs : 0 ≤ σ)
    (hr₀ : -3*N ≤ r) (hy : y ≤ 0) (h₀ : ‖V i r‖ ≤ 2*σ)
    (hf : Each tick i j r y (fun n u => HasDerivAt (V n) (F n u) u ∧
      ‖F n u‖ ≤ driftRate N (σ + ‖V n u‖) r u))
    (hY : jumps tick V i j ≤ driftScale N σ) :
    ‖V j y-V i r‖ ≤ 25*σ/(H)^2 := by
  obtain ⟨l,t,hl,ht,hv,hp⟩ := gain_peak (Y:=V) (F:=F) 0 (0:ℝ) hi hij hr
    (fun n hn u hu hv => (hf n hn u hu hv).1)
  simp only [Each,amplify,sub_zero,mul_zero,zero_mul,Real.exp_zero,div_one] at hp
  have hn' := zero_lt_one.trans_le hn.1
  let T := V l t
  have hs₁ := add_nonneg hs (norm_nonneg T)
  have he (k : ℕ) (hk : k ∈ Icc i j) (z : ℝ) (hz : z ∈ Icc (tick k) (tick (k+1)))
      (hu : z ∈ Icc r y) :
      ‖V k z - V i r‖ ≤ 5*driftScale N (σ+‖T‖) := by
    have h := mesh_price (Y:=V) (F:=F)
      hm hi hz hu.1 hk.1 (drift_deriv N (σ+‖T‖) r)
      (fun n h₁ u h₂ h₃ => by
        have hn'₁ : n ∈ Icc i j := ⟨h₁.1,h₁.2.trans hk.2⟩
        have hu' : u ∈ Icc r y := ⟨h₃.1,h₃.2.trans hu.2⟩
        obtain ⟨h₄,h₅⟩ := hf n hn'₁ u h₂ hu'
        refine ⟨h₄,h₅.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (add_le_add le_rfl (hp n hn'₁ u h₂ hu')) (sq_nonneg _))
            (by positivity : 0 ≤ 1/N + Real.exp (r-u)))
    have hd := drift_total hn' hs₁ hr₀ (hu.2.trans hy)
    have hj₀ := ((jumps_prefix _ _ _ hk.2).trans hY).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg T)) (sq_nonneg _))
    exact h.trans ((add_le_add hd hj₀).trans_eq (by unfold driftScale;ring))
  have hb : ‖T‖ ≤ 4*σ := by
    have hu := mul_le_mul_of_nonneg_right hn.small_drift hs₁
    have hh := he l hl t ht hv
    change ‖T - V i r‖ ≤ _ at hh
    unfold driftScale at hh
    simp only [div_eq_mul_inv] at hu hh
    linarith only [hu,h₀,hh,norm_sub_norm_le T (V i r),hs]
  refine (he j ⟨hij,le_rfl⟩ y hj (right_mem_Icc.mpr hr)).trans ?_
  unfold driftScale
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hb]) (sq_nonneg _)

theorem advance_rotating {W₀ : ℝ} (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (hn : Wide N) (hc : RotatingSize N C K A)
    (hd : δ < 1/200) (hr₀ : -3*N ≤ r) (hy : y ≤ 0) (hw : 1 ≤ W₀)
    (h₀ : |value N d e B V i r| ≤ 2*W₀)
    (hf : Each tick i j r y (fun n u => Turning C K A N d e r (B n) (V n) u))
    (h₁ : jumps tick (value N d e B V) i j ≤ driftScale N 1) :
    |value N d e B V j y - value N d e B V i r| ≤ N^(-(2*δ))*W₀/64 := by
  let Y := value N d e B V
  let D := 1+C^2*A
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg C) hc.fee)
  have hw' := zero_lt_one.trans_le hw
  have hDw : D ≤ W₀*D := le_mul_of_one_le_left (zero_le_one.trans hD) hw
  have hW : W₀ ≤ W₀*D := le_mul_of_one_le_right hw'.le hD
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [← Real.norm_eq_abs]
  refine (rotating_integral (V:=Y) (F:=fun n => deriv (Y n)) (σ:=W₀*D)
    hm hi hj hij hr hn (hw'.le.trans hW) hr₀ hy ?_ ?_ ?_).trans ?_
  · rw [Real.norm_eq_abs]
    exact h₀.trans (mul_le_mul_of_nonneg_left hW zero_le_two)
  · intro n hₙ z hz hu
    obtain ⟨h₂,h₃⟩ := (hf n hₙ z hz hu).control hn hc
    exact ⟨h₂,h₃.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (add_le_add hDw le_rfl) (sq_nonneg _))
      (by positivity : 0 ≤ 1/N+Real.exp (r-z)))⟩
  · exact h₁.trans (div_le_div_of_nonneg_right (hw.trans hW) (sq_nonneg _))
  have ht : (H)⁻¹ ≤ N^(-(2*δ)) := by
    rw [Origin.root,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hn.1 (by linarith only [hd])
  have hd' : 1600*D ≤ H := by
    have h := hc.room
    change 6720*D ≤ H at h
    linarith only [h,hD]
  refine le_trans (b:=(H)⁻¹*W₀/64) ?_
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hw'.le) (by norm_num))
  rw [inv_mul_eq_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd' (mul_pos hw' hh).le]

end Critical.Tangent.Cubic.Feed.Scalar

