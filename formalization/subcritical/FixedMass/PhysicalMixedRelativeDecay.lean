import FixedMass.PhysicalMixedRelativeCumulant

/-! The global diameter decay behind the mixed weighted integral bound. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalRelativeMixedCumulant_global_decay {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A : ℝ} {ell : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hCard : 0 < Fintype.card I) (e : I × Bool ≃ Fin (ell+1)) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      |coupling strength ε| ≤ 1 → screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      ∀ (isNoise : I → Bool) (z : Fin ell → UnitTorus),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε counterterm q
        ∘ physicalMixedSlotChoice isNoise
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ‖physicalRelativeCumulant μ ht V e z‖ ≤
        (B/(r^6)^Fintype.card I)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_scaledPhysicalMixedCumulant_exponential_endpoint_distance
    (P := P) (I := I) hm hδ hα hα₁ hA hCard
  refine ⟨B,γ,hB,hγ,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hr₁ hπ hTime strength counterterm L q hg hReach isNoise z μ U ht V hGap
  let F := physicalRelativeCumulant μ ht V e z
  let d := (r^6)^Fintype.card I
  let g := coupling strength ε
  let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 z
  let a (i : I) := x (e (i,false))
  let b (i : I) := x (e (i,true))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hScaled :
      (d : ℂ)*F = uvOrderedCumulant μ
        (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (a i) (b i)) := by
    have hSlots : (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (a i) (b i)) =
        fun i p ↦ (↑(r^6) : ℂ)*physicalHeatSmoothedKernel ht (V i p) (a i,b i) := by
      funext i p
      cases hi : isNoise i <;> simp [scaledPhysicalMixedHeatSlot,hi,scaledEffectiveKernelSlot,
        scaledMicroscopicNoiseKernelSlot,V,physicalMixedSlotChoice,physicalMixedVZOperators,U,g]
    rw [hSlots, uvOrderedCumulant_mul_slots,Finset.prod_const,Finset.card_univ,← Complex.ofReal_pow]
    rfl
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun p : Fin (ell+1) × Fin (ell+1) ↦ dist (x p.1) (x p.2))
  have hAt (j : Fin (ell+1)) :
      (if (e.symm j).2 then b (e.symm j).1 else a (e.symm j).1) = x j := by
    have h := e.apply_symm_apply j
    generalize hj : e.symm j = u at *
    rcases u with ⟨i,s⟩
    cases s <;> simpa [a,b,x] using congrArg x h
  have h := hDecay φ W hBclamp hε hr hr₁ hπ hTime strength counterterm L q hg hReach
    a b isNoise (e.symm p.1) (e.symm p.2) hGap
  rw [hAt,hAt,← hp,← hScaled,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le] at h
  have h' : d*‖F‖ ≤ B*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
    simpa only [uvVertexDiameter,x,neg_mul] using h
  change ‖F‖ ≤ (B/d)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r)))
  exact ((le_div_iff₀ hd).2 (by simpa only [mul_comm] using h')).trans_eq (by ring)

end FixedMass
