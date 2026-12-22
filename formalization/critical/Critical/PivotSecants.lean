import Critical.MeterDirections

/-! Strict directional limits are linear as equivalence classes of
random variables. The exceptional set can depend on the sequence
and the direction. Each identity uses only three sequences. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 320000

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
    {μ : Measure Ω} {x : E} {f : E → Ω → F} {D : E → Ω → F}

def StrictLimits (μ : Measure Ω) (f : E → Ω → F) (x : E) (D : E → Ω → F) : Prop :=
  ∀ v, ∀ p : ℕ → E × ℝ, Tendsto p atTop (offsets x) →
    ∀ᵐ z ∂μ, Tendsto (fun n => (p n).2⁻¹ • (f ((p n).1+(p n).2 • v) z - f (p n).1 z))
      atTop (𝓝 (D v z))

theorem StrictLimits.shift (h : StrictLimits μ f x D) (v w : E) (c : ℝ) :
    ∀ᵐ z ∂μ, D (v+c • w) z = D v z + c • D w z := by
  by_cases hc : c = 0
  · subst c
    simp
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n) : t n ≠ 0 := by unfold t; positivity
  let p n := (x,t n)
  have hp : Tendsto p atTop (offsets x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds ht,.of_forall hn⟩
  let q n := (x+t n • v,t n*c)
  have hq : Tendsto q atTop (offsets x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => mul_ne_zero (hn n) hc⟩
    exact ((offsets_move v).comp hp).prodMk_nhds (by simpa only [zero_mul] using ht.mul_const c)
  filter_upwards [h (v+c • w) p hp,h v p hp,h w q hq] with z h₁ h₂ h₃
  apply tendsto_nhds_unique h₁
  refine (h₂.add (h₃.const_smul c)).congr (fun n => ?_)
  dsimp only [p,q]
  rw [← mul_smul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hc,one_mul,← smul_add,
    sub_add_sub_cancel',smul_add,mul_smul,add_assoc]

end Critical.Tangent
