import Critical.AnnulusWeakGreen

/-! A weak operator derivative suffices on a deterministic Cameron–Martin line.
Only the base point needs a specified inverse. Invertibility nearby follows by openness. -/
noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}
open Shield.Method.Vary.Lens.Annular
variable {Ω : Type} {W R : Ω → Operator} {K : ℝ} {a : Ω}
open Shield.Method.Vary

theorem weak_green_line (c : Elliptic W R K) (hv : LipschitzWith C V)
    (ha : V z = W a) {D : E →L[ℝ] Operator} (hd : Derivative V z D) (u : E) :
    HasDerivAt (fun r : ℝ => green c.a c.L (V (z + r • u)))
      (Gauge.Shot.MotionData.sandwich (R a) (D u)) 0 := by
  let f := fun t : ℝ => z + t • u
  have hf : HasDerivAt f u 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add z)
  have hl : LipschitzWith ‖u‖₊ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    dsimp only [f]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
      norm_smul,dist_eq_norm,coe_nnnorm,mul_comm]
  let G (r) := green c.a c.L (V (f r))
  have hz : f 0 = z := by simp [f]
  have hg : G 0 = R a := by dsimp only [G];rw [hz,ha,c.val]
  have h₀ : IsUnit (denominator c.a c.L (V (f 0))) := by rw [hz,ha];exact c.unit a
  have hc : ContinuousAt G 0 :=
    (smooth h₀).continuousAt.comp (f:=V ∘ f) (hv.continuous.comp hl.continuous).continuousAt
  have hu : ∀ᶠ r in 𝓝[≠] (0:ℝ), IsUnit (denominator c.a c.L (V (f (0+r)))) := by
    have hh : Continuous (fun r => denominator c.a c.L (V (f r))) := by
      exact continuous_const.add (((hv.continuous.comp hl.continuous).add continuous_const).mul
        continuous_const)
    simp only [zero_add]
    exact mem_nhdsWithin_of_mem_nhds (((Units.isOpen (R:=Operator)).preimage hh).mem_nhds h₀)
  have hm : Tendsto (fun r => G (0+r)) (𝓝[≠] (0:ℝ)) (𝓝 (R a)) := by
    simp only [zero_add]
    rw [← hg]
    exact hc.continuousWithinAt
  have hh := moving_sandwich (c.compact a) (c.symm a) (mul_nonneg C.property (‖u‖₊).property)
    (velocity_bound hv hl) (velocity_weak hv hf (show Derivative V (f 0) D by rw [hz]; exact hd)) hm
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hh.neg.congr' ?_
  filter_upwards [hu] with r hr
  change -(G (0+r) * velocity V f 0 r * R a) = r⁻¹ • (green c.a c.L (V (f (0+r))) -
    green c.a c.L (V (f 0)))
  rw [← hg,gap hr h₀]
  change -(G (0+r) * velocity V f 0 r * G 0) = r⁻¹ • (G (0+r) * _ * G 0)
  rw [velocity,mul_smul_comm,smul_mul_assoc,← smul_neg,← neg_mul,← mul_neg,neg_sub]

end Critical.Tangent.Cylindrical
