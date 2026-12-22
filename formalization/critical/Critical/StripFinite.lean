import Critical.StripPhysical
import Critical.ClockFinite

/-! Endpoint comparison at arbitrary lengths. The finite part is
charged only twice, including when the last segment is truncated. -/
noncomputable section
namespace Critical.Trajectory.Body
open Filter Set Chart FixedMass TwoLoop
open scoped FixedMass Topology
set_option maxHeartbeats 320000
variable {x z : Body} {L M N D δ u y β J K : ℝ} {e f : Endpoint}

theorem finite_difference (hx : Inside L x) (hz : Inside M z)
    (hf : FiniteTest (G x) (G z) e f K) (hm : ‖kinetic x-kinetic z‖ ≤ D/N)
    (hK : 1 ≤ K) (hD : K ≤ D) (hs : RangeOK K D N δ) (hu : δ < 1/4) :
    |e.A/e.D-f.A/f.D| ≤ D*N^(-δ) := by
  obtain ⟨F,hd,hf,hp,hr⟩ := hf
  have hc : Convex ℝ finiteCube := convex_closedBall _ _
  have hh := hc.norm_image_sub_le_of_norm_fderivWithin_le hd hf
    (entries_mem_of_cube (cube z hz.matrix)) (entries_mem_of_cube (cube x hx.matrix))
  rw [hp,hr,Real.norm_eq_abs,entries_G,entries_G] at hh
  have hn := zero_lt_one.trans_le hs.large
  have he : D/N ≤ N^(-δ) := by
    refine (div_le_div_of_nonneg_right hs.root hn.le).trans ?_
    rw [Real.sqrt_eq_rpow,← Real.rpow_sub_one hn.ne']
    exact Real.rpow_le_rpow_of_exponent_le hs.large (by linarith only [hu])
  exact hh.trans (mul_le_mul hD (hm.trans he) (norm_nonneg _) (zero_le_one.trans (hK.trans hD)))

def loss (D : ℝ) := 4*Endpoint.charge D

theorem loss_ge (hD : 1 ≤ D) : D ≤ loss D := by
  unfold loss
  linarith only [Endpoint.charge_ge hD,hD]

theorem compare_clock (hx : Safe β J L x) (hz : Safe β J M z)
    (hb : β ≤ 1) (hl : N ≤ L) (hl' : L ≤ 4*N) (hn : N ≤ M) (hn' : M ≤ 4*N)
    (he : AtPoint e L x) (hf : AtPoint f M z)
    (h₁ : Measured e K N δ) (h₂ : Measured f K N δ)
    (ht : e.run.time e.run.n = f.run.time f.run.n)
    (hc : FiniteTest (G x) (G z) e f K)
    (hK : 1 ≤ K) (hD : K ≤ D) (hd : 128 ≤ D)
    (hs : RangeOK K D N δ) (hu : δ < 1/4)
    (hm : ‖kinetic x-kinetic z‖ ≤ D/N)
    (hy : |e.run.value e.run.n - f.run.value f.run.n| ≤ D*N^(-δ)) :
    |deviation L x-deviation M z| ≤ loss D*N^(-δ) := by
  have hpart := finite_difference hx.toInside hz.toInside hc hm hK hD hs hu
  obtain ⟨p,hp,hpr,hpd,hpa,hpe⟩ := he.price hx hb hl hl' h₁ hK hD hd hs
  obtain ⟨q,hq,hqr,hqd,hqa,hqe⟩ := hf.price hz hb hn hn' h₂ hK hD hd hs
  have hh := mul_le_mul_of_nonneg_right (Endpoint.charge_ge (hK.trans hD))
    (Real.rpow_nonneg (zero_le_one.trans hs.large) (-δ))
  have he' : loss D*N^(-δ)/4 = Endpoint.charge D*N^(-δ) := by unfold loss; ring
  apply p.compare q
  · rwa [hpr,hqr]
  · rwa [hp,sub_self,abs_zero,add_zero,he']
  · rwa [hq,sub_self,abs_zero,add_zero,he']
  · rw [he',hpr,hqr]
    exact (clock_lipschitz (e.run.large _ le_rfl) (f.run.large _ le_rfl)).trans (hy.trans hh)
  rw [he',Endpoint.finite,Endpoint.finite,finitePart,finitePart,hpd,hpa,hqd,hqa,
    sub_sub_sub_cancel_left,abs_sub_comm]
  exact hpart.trans hh

end Critical.Trajectory.Body
