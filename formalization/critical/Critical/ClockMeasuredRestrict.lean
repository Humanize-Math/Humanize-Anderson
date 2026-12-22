import Critical.ClockAdjacent

/-! A measurement made on a larger strip also pays the error
budget on a smaller strip. The only extra check at the initial
point is the logarithmic start time. -/
noncomputable section
namespace Critical.Trajectory.Chart
open Filter Set TwoLoop
set_option maxHeartbeats 320000

variable {K D N M δ : ℝ} {e : Endpoint}

theorem Measured.restrict (h : Measured e K M δ) (hk : 0 ≤ K) (hd : K ≤ D)
    (hn : 0 < N) (hm : N ≤ M) (hδ : 0 < δ)
    (ht : e.run.time 0 + e.L ≤ D*Real.log N) :
    Measured e D N δ := by
  have ha : K*M^(-δ) ≤ D*N^(-δ) := by
    have hu := Real.rpow_le_rpow_of_nonpos hn hm (neg_nonpos.mpr hδ.le)
    exact (mul_le_mul_of_nonneg_left hu hk).trans
      (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hn.le _))
  have hq := e.hq
  have hb : 0 < e.b₀ := by
    rw [e.hlow,show e.q+e.q^2*e.U=e.q*(1+e.q*e.U) by ring]
    exact mul_pos hq e.hsmall
  have hD := e.hD
  refine ⟨ht,h.constant.trans hd,?_,?_,?_⟩
  · obtain ⟨⟨m,b,Z,h₁,h₂,h₃,h₄⟩,h₅,h₆⟩ := h.cubic
    have he := mul_le_mul_of_nonneg_left ha hq.le
    have he' := mul_le_mul_of_nonneg_left ha (sq_nonneg e.q)
    refine ⟨⟨m,b,Z,h₁.trans ?_,h₂.trans ?_,h₃.trans ?_,h₄.trans ?_⟩,
      h₅.trans ?_,h₆.trans ?_⟩ <;> linarith only [he,he',ha]
  · obtain ⟨V,t,he,h₀,h₁,h₂,h₃,h₄⟩ := h.trace
    have hi := mul_le_mul_of_nonneg_right ha (mul_pos hD hb).le
    exact ⟨V,t,he,h₀,h₁,h₂,h₃.trans hi,h₄.trans (div_le_div_of_nonneg_right hi (by norm_num))⟩
  obtain ⟨q⟩ := h.flow
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log hn hm) hδ.le
  have hw := q.positive
  refine ⟨⟨q.ω,q.initial,q.final,hw,hl.trans q.before,hl.trans q.after,q.lower,q.upper,
    q.jumps.trans ha,fun j hj => (q.size j hj).trans hd,?_,?_,?_⟩⟩
  · intro j hj t ht
    exact (q.variance j hj t ht).trans ((div_le_div_of_nonneg_right hd (hn.le.trans hm)).trans
      (div_le_div_of_nonneg_left (hk.trans hd) hn hm))
  · intro j hj t ht
    have hi := (e.run.p j).positive
    have hb' := (e.run.p j).variance t ht
    apply (q.varError j hj t ht).trans
    gcongr
  intro j hj t ht
  have hi := (e.run.p j).positive
  have hb' := (e.run.p j).variance t ht
  apply (q.kinError j hj t ht).trans
  gcongr

theorem Measured.increase (h : Measured e K N δ) (hk : 0 ≤ K) (hd : K ≤ D)
    (hn : 1 ≤ N) (hδ : 0 < δ) : Measured e D N δ :=
  h.restrict hk hd (zero_lt_one.trans_le hn) le_rfl hδ
    (h.start.trans (mul_le_mul_of_nonneg_right hd (Real.log_nonneg hn)))

end Critical.Trajectory.Chart
