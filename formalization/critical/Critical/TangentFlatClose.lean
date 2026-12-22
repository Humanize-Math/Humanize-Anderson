import Critical.TangentFlatStart

noncomputable section
namespace Critical.Tangent.Match.Readings
set_option maxHeartbeats 320000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Budget} {r : Readings E} {U : ℝ} {x : Velocity E}

theorem FlatSteps.close_stationary (h : r.FlatSteps p x U)
    (hi : StationaryStart (r.m 0) (r.D 0) (r.F 0) p.g p.C)
    (hx : x.1 = 0) (hu : |x.2.2.1/p.g| + ‖x.2.2.2‖ ≤ U) :
    |x.2.1| + (r.series x).largest p.J ≤ (2*p.C+1)*U := by
  obtain ⟨hd,hm,hf⟩ := hi x hx
  have he : expense x.2.1 (x.2.2.1/p.g) ‖x.2.2.2‖ ≤ U+|x.2.1| := by
    rw [expense,abs_norm]
    linarith only [hu]
  have hs : expense x.2.1 (x.2.2.1/p.g) ‖x.2.2.2‖ / 20 ≤
      p.slack (r.flatHeight p x U)+(U+|x.2.1|)/20 :=
    (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 20)).trans
      (le_add_of_nonneg_left (div_nonneg h.nonneg (mul_nonneg (by norm_num) p.constant)))
  exact (h.flat (hd.trans (mul_le_mul_of_nonneg_left he p.constant))
    (hm.trans hs) (hf.trans hs)).absorb

end Critical.Tangent.Match.Readings
