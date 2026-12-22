import Critical.AnnulusWeakPath

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularWeakGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → Operator} {C : ℝ≥0} {z : E}


open Shield.Method.Vary.Lens.Annular

variable {Ω : Type} {W R : Ω → Operator} {K : ℝ} {a : ℝ → Ω}
    {f : ℝ → E} {t : ℝ} {u : E}
open Shield.Method.Vary


theorem weak_green (c : Elliptic W R K) (hv : LipschitzWith C V)
    {L : ℝ≥0} (hl : LipschitzWith L f)
    (he : ∀ᵐ r : ℝ, V (f r) = W (a r)) (ha : V (f t) = W (a t))
    (hf : HasDerivAt f u t) {D : E →L[ℝ] Operator} (hd : Derivative V (f t) D) :
    HasDerivAt (fun r => green c.a c.L (V (f r)))
      (Gauge.Shot.MotionData.sandwich (R (a t)) (D u)) t := by
  let G (r) := green c.a c.L (V (f r))
  have hg : G t = R (a t) := by dsimp only [G];rw [ha,c.val]
  have hc : Continuous G :=
    c.green_continuous (V:=fun r => V (f r)) (hv.continuous.comp hl.continuous) he
  have hu (r) := c.unit_of_ae (V:=fun r => V (f r))
    (hv.continuous.comp hl.continuous) he r
  have hm : Tendsto (fun r => G (t+r)) (𝓝[≠] (0:ℝ)) (𝓝 (R (a t))) := by
    rw [← hg]
    have hj : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hh := (hc.tendsto (t+0)).comp ((tendsto_const_nhds (x:=t)).add hj)
    simpa only [add_zero] using hh
  have hh := moving_sandwich (c.compact (a t)) (c.symm (a t)) (mul_nonneg C.property L.property)
    (velocity_bound hv hl) (velocity_weak hv hf hd) hm
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hh.neg.congr' (.of_forall fun r => ?_)
  dsimp only
  rw [← hg,gap (hu (t+r)) (hu t)]
  change -(G (t+r) * velocity V f t r * G t) = r⁻¹ • (G (t+r) * _ * G t)
  rw [velocity,mul_smul_comm,smul_mul_assoc,← smul_neg,← neg_mul,← mul_neg,neg_sub]

end Critical.Tangent.Cylindrical
