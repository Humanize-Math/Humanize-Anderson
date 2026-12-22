import Critical.Corollary

/-! The distance of the elliptic window from the critical value and
the smaller change corresponding to one unit of the finite parameter. -/
noncomputable section
namespace Critical.Cutoff
open Filter Topology FixedMass
set_option maxHeartbeats 550000

variable {ι : Type*} {l : Filter ι} {i j : ι → Cutoff} {u v : ℝ}

private theorem posCritical : 0 < lambdaCritical :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos

private theorem scale_error (u : ℝ) (i : Cutoff) :
    lambdaCritical * lambdaError u i =
      i.length * (i.strength - lambdaCritical) +
        lambdaCritical * (21/64 * Real.log i.length + u/2) := by
  have hc := posCritical
  have hl := i.length_pos
  unfold lambdaError
  field_simp
  ring

theorem distance_below (h : Tendsto i l (approach u)) :
    Tendsto (fun n => (i n).length * (lambdaCritical - (i n).strength) /
      Real.log (i n).length) l (𝓝 (21*lambdaCritical/64)) := by
  have ht := Real.tendsto_log_atTop.comp (length_tendsto.comp h)
  have he := (lambdaform u (length_tendsto.comp h)).mp (tendsto_iff.mp h).2
  have hl := ((tendsto_const_nhds (x := 21*lambdaCritical/64)).add
    (((tendsto_const_nhds (x := lambdaCritical * (u/2))).sub
      (he.const_mul lambdaCritical)).div_atTop ht))
  rw [add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < Real.log (i n).length at hn
  simp only [Function.comp_def,scale_error]
  field_simp
  ring

theorem physical_strength (h : Tendsto i l (approach u)) :
    Tendsto (fun n => (i n).length * Real.sqrt (i n).length *
        (coupling (i n).strength (i n).ε - lambdaCritical / Real.sqrt (i n).length) +
      lambdaCritical * (21/64 * Real.log (i n).length + u/2)) l (𝓝 0) := by
  have he := ((lambdaform u (length_tendsto.comp h)).mp (tendsto_iff.mp h).2).const_mul
    lambdaCritical
  rw [mul_zero] at he
  refine he.congr' (.of_forall fun n => ?_)
  rw [scale_error]
  congr 1
  change _ = _ * ((i n).strength / Real.sqrt (i n).length - _)
  have hp := Real.sqrt_pos.mpr (i n).length_pos
  field_simp
  ring

theorem window_width (hi : Tendsto i l (approach u)) (hj : Tendsto j l (approach v))
    (hs : ∀ᶠ n in l, (j n).ε = (i n).ε) :
    Tendsto (fun n => (i n).length * ((j n).strength - (i n).strength)) l
      (𝓝 (-(lambdaCritical/2)*(v-u))) := by
  have ei := (lambdaform u (length_tendsto.comp hi)).mp (tendsto_iff.mp hi).2
  have ej := (lambdaform v (length_tendsto.comp hj)).mp (tendsto_iff.mp hj).2
  have hh := ((ej.const_mul lambdaCritical).sub (ei.const_mul lambdaCritical)).add_const
    (-(lambdaCritical/2)*(v-u))
  rw [mul_zero,sub_self,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hs] with n hn
  have hh' : (j n).length = (i n).length := by rw [length,length,hn]
  rw [scale_error,scale_error,hh']
  ring

theorem displaced_constant (a : ℝ) (hL : Tendsto (fun n => (i n).length) l atTop)
    (hc : ∀ᶠ n in l, (i n).strength = lambdaCritical * (1-a/(i n).length)) :
    Tendsto (fun n => (i n).length * ((i n).y - (i n).length - 2*a)) l (𝓝 (3*a^2)) ∧
    Tendsto (fun n => error 0 (i n)) l atBot := by
  have ht := (tendsto_const_nhds (x := a)).div_atTop hL
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hh
  have h₁ : Tendsto (fun n => (i n).length * ((i n).y - (i n).length - 2*a)) l
      (𝓝 (3*a^2)) := by
    have hq := (((tendsto_const_nhds (x := (3:ℝ))).sub (ht.const_mul 2)).const_mul
      (a^2)).div (hh.pow 2) (by norm_num)
    rw [mul_zero,sub_zero,one_pow,div_one,mul_comm (a^2)] at hq
    refine hq.congr' ?_
    filter_upwards [hc,hh.eventually (lt_mem_nhds zero_lt_one)] with n hn hp
    have hl := (i n).length_pos
    have hπ := Real.pi_pos
    rw [y,hn,mul_pow,lambdaCritical_sq]
    change 0 < 1-a/(i n).length at hp
    have hd : (i n).length - a ≠ 0 := sub_ne_zero.mpr
      (ne_of_gt ((div_lt_one hl).mp (sub_pos.mp hp)))
    field_simp
    ring
  refine ⟨h₁,?_⟩
  have h₂ : Tendsto (fun n => (i n).y - (i n).length) l (𝓝 (2*a)) := by
    have hv := (h₁.div_atTop hL).add_const (2*a)
    rw [zero_add] at hv
    exact hv.congr' (.of_forall fun n => by rw [mul_div_cancel_left₀ _
      (i n).length_pos.ne',sub_add_cancel])
  have h₃ := (Real.tendsto_log_atTop.comp hL).const_mul_atTop (by norm_num : (0:ℝ) < 21/32)
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [h₂.eventually (gt_mem_nhds (show 2*a < 2*a+1 by linarith)),
    h₃.eventually (eventually_ge_atTop (2*a+1-b))] with n hn hm
  simp only [Function.comp_def] at hm
  change (i n).y - (i n).length < 2*a+1 at hn
  unfold error
  linarith

end Critical.Cutoff
