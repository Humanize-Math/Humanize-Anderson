import Critical.AnnulusEvenCore
import Critical.AnnulusEvenExcess

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open Filter MeasureTheory Set Critical.Tangent.Even
set_option maxHeartbeats 480000
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {S : Set Z}

theorem precision_gain :
    ∀ᶠ N : ℝ in atTop, ∀ {A H : ℝ}, N ≤ A → 0 ≤ H →
      N^(-80:ℝ)*H + 2*(N^(-80:ℝ)*H) +
        N^(-1/6:ℝ)*H*(Real.exp (-A/80))^(1/(2:ℝ)-1/128) ≤ N^(-64:ℝ)*H := by
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/100000 by norm_num))
  filter_upwards [eventually_ge_atTop (4:ℝ),he] with N hn hq A H ha hh
  have hn' : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn'
  rw [Real.rpow_one,div_le_iff₀ hp] at hq
  have hs : (Real.exp (-A/80))^(1/(2:ℝ)-1/128) ≤ N^(-80:ℝ) := by
    rw [←Real.exp_mul,Real.rpow_def_of_pos hp,Real.exp_le_exp]
    linarith only [hq,ha,hp]
  have hw : N^(-1/6:ℝ)*H ≤ H := mul_le_of_le_one_left hh
    (Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num))
  have hg : 4*N^(-80:ℝ) ≤ N^(-64:ℝ) := by
    have hu := hn.trans (le_self_pow₀ hn' (by decide : (16:ℕ) ≠ 0))
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ N^(-80:ℝ))).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_add hp]
    norm_num
  linarith only [mul_le_mul_of_nonneg_right hg hh,
    mul_le_mul hw hs (by positivity) hh]

theorem precision_on_quiet {ρ : Measure (Z × Z)} [IsProbabilityMeasure ρ]
    (h₁ : MeasurePreserving Prod.fst ρ μ)
    (h₂ : MeasurePreserving Prod.snd ρ μ) (hs : MeasurableSet S)
    {Q : Set Z} (hq : MeasurableSet Q) {A B τ : ℝ} {F : Z × Z → ℂ}
    (hτ : 2*μ.real (S \ Q) ≤ τ)
    (hh : Capped (ρ.restrict (Q ×ˢ Q)) 128 F A)
    (hg : Capped (ρ.restrict (S ×ˢ S)) 128 F B) :
    Capped (ρ.restrict (S ×ˢ S)) 2 F (A+B*τ^(1/(2:ℝ)-1/128)) := by
  let U := (S ×ˢ S) \ (Q ×ˢ Q)
  have he : U ⊆ Prod.fst ⁻¹' (S \ Q) ∪ Prod.snd ⁻¹' (S \ Q) := by
    rintro z ⟨h,h'⟩
    by_cases hz : z.1 ∈ Q
    · exact .inr ⟨h.2,fun hx => h' ⟨hz,hx⟩⟩
    exact .inl ⟨h.1,hz⟩
  have ht : ρ.real U ≤ τ := by
    refine ((measureReal_mono he).trans (measureReal_union_le _ _)).trans ?_
    simp only [Measure.real,h₁.measure_preimage (hs.diff hq).nullMeasurableSet,
      h₂.measure_preimage (hs.diff hq).nullMeasurableSet,←two_mul]
    exact hτ

  obtain ⟨X,hX,h₀⟩ := hh
  obtain ⟨Y,hY,h₃⟩ := hg
  have hS := hs.prod hs
  have hQ := hq.prod hq
  have hU : MeasurableSet U := hS.diff hQ
  have hleft := (hX.indicator hQ).limit (by decide : 2 ≤ 128)
  have hright := (((hY.indicator hS).shorten (by decide : 2 ≤ 128)
    (by decide) U).mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      measureReal_nonneg ht (by norm_num : (0:ℝ) ≤ 1/(2:ℕ) - 1/(128:ℕ))) hY.pos)).indicator hU
  refine ⟨_,(hleft.add hright (by decide)).mono_measure Measure.restrict_le_self,?_⟩
  refine (ae_restrict_iff' hS).mpr ?_
  filter_upwards [(ae_restrict_iff' hQ).mp h₀,(ae_restrict_iff' hS).mp h₃] with z hz hz' hu
  by_cases hv : z ∈ Q ×ˢ Q
  · rw [Set.indicator_of_mem hv,Set.indicator_of_not_mem
      (show z ∉ U from fun h => h.2 hv),add_zero]
    exact hz hv
  rw [Set.indicator_of_not_mem hv,Set.indicator_of_mem (show z ∈ U from ⟨hu,hv⟩),
    Set.indicator_of_mem hu,zero_add]
  exact hz' hu

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
