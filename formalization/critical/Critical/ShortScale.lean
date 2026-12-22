import Critical.ShortActual
import Critical.ShortSmooth

/-!
# Comparing short screened inverses along the recorded process, §13

The second radius Mw has its own layer and screening heat. Both
resolvents are expressed in w units. The two differences below are
formed from the same reference symbol and the two recorded potentials.
-/

noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

/-- The inverse at Mw in the original w units. -/
def upper (ω : Ω × ℝ) : UnitTorusOperator := ShortLift.R w (y'.G ω)

private def heatChange (_ : ShortAt b w) : UnitTorusOperator :=
  (reference b.p).L (-Real.log w) -
  (reference b.p).L (-Real.log (N^(1/50:ℝ)*w))

def Dstar : UnitTorusOperator := ((w^2:ℝ):ℂ) • y.heatChange

def Ustar (ω : Ω × ℝ) : UnitTorusOperator :=
  ((w^2:ℝ):ℂ) • (y'.U ω - y.U ω)

private def free (_ : ShortAt b w) : Readout.Hamiltonian :=
  (reference b.p).screened (-Real.log w) (reference b.p).D

private theorem free_inverse (ha : reference b.p = HeatVectors.a z) :
    IsDomainInverse y.free ((reference b.p).shortGreen (-Real.log w)) := by
  rw [free,ha]
  exact HeatVectors.green_inverse z _

private theorem lower_inverse (ω : Ω × ℝ) :
    IsDomainInverse (y.free + (y.U ω).toLinearMap.comp UnitTorusDomain.subtype) (y.G ω) := by
  have he : y.free + (y.U ω).toLinearMap.comp UnitTorusDomain.subtype = y.T ω := by
    apply LinearMap.ext
    intro u
    rw [y.apply]
    rfl
  rw [he]
  exact y.inverse ω

private theorem free_change :
    y.free - y.heatChange.toLinearMap.comp UnitTorusDomain.subtype = y'.free := by
  apply LinearMap.ext
  intro u
  change y.free u - y.heatChange (u:UnitTorusL2) = y'.free u
  rw [free,free,HeatSymbol.screened_apply,HeatSymbol.screened_apply,
    heatChange,ContinuousLinearMap.sub_apply]
  abel

private theorem upper_inverse (ω : Ω × ℝ) :
    IsDomainInverse (y.free + (y.U ω).toLinearMap.comp UnitTorusDomain.subtype -
      y.heatChange.toLinearMap.comp UnitTorusDomain.subtype +
      (y'.U ω - y.U ω).toLinearMap.comp UnitTorusDomain.subtype) (y'.G ω) := by
  have he : y.free + (y.U ω).toLinearMap.comp UnitTorusDomain.subtype -
      y.heatChange.toLinearMap.comp UnitTorusDomain.subtype +
      (y'.U ω - y.U ω).toLinearMap.comp UnitTorusDomain.subtype =
      y'.free + (y'.U ω).toLinearMap.comp UnitTorusDomain.subtype := by
    rw [← y.free_change y']
    apply LinearMap.ext
    intro u
    change y.free u + y.U ω (u:UnitTorusL2) - y.heatChange (u:UnitTorusL2) +
      (y'.U ω (u:UnitTorusL2) - y.U ω (u:UnitTorusL2)) =
      y.free u - y.heatChange (u:UnitTorusL2) + y'.U ω (u:UnitTorusL2)
    abel
  rw [he]
  exact y'.lower_inverse ω

private theorem lower_free (ha : reference b.p = HeatVectors.a z) :
    (y.random hw h₁ z).K =
      (y.random hw h₁ z).down ((reference b.p).shortGreen (-Real.log w)) := by
  rw [ha]
  rfl

theorem effective (ha : reference b.p = HeatVectors.a z) (ω : Ω × ℝ) :
    let d := y.random hw h₁ z
    d.W ω - d.K = d.K * d.V ω * d.K := by
  exact (y.random hw h₁ z).effective_identity ω hw (y.lower_free hw h₁ z ha)
    (y.free_inverse z ha) (y.lower_inverse ω)

/-- The deterministic comparison in smoothMd. The exterior factors are
the only hypotheses beyond the choice of the two radii and the common
reference matrix. -/
theorem smooth (ha : reference b.p = HeatVectors.a z) (ω : Ω × ℝ)
    {T S X Y : UnitTorusOperator}
    (hx : T.adjoint * (1 + y'.upper ω * y.Dstar) * (y.random hw h₁ z).K = X*S)
    (hy : (y.random hw h₁ z).K * (1 + y.Dstar * (y.random hw h₁ z).K') * T = S*Y) :
    let d := y.random hw h₁ z
    ‖T.adjoint * (d.R ω-d.K') * T‖ ≤ ‖T.adjoint * (d.R ω-y'.upper ω) * T‖ +
      (‖X‖ * ‖S*d.V ω*S‖ * ‖Y‖ +
      ‖T.adjoint * (y'.upper ω * y.Ustar y' ω * d.W ω * (1 + y.Dstar * d.K')) * T‖) := by
  let d := y.random hw h₁ z
  have hJ : d.K' = d.down ((reference b.p).shortGreen (-Real.log (N^(1/50:ℝ)*w))) := by
    rw [ha]
    rfl
  have hj := y'.free_inverse z ha
  rw [← y.free_change y'] at hj
  exact d.smooth ω hw (y.lower_free hw h₁ z ha) hJ (y.free_inverse z ha)
    (y.lower_inverse ω) hj (y.upper_inverse y' ω) hx hy

private theorem size_scaled {v : ℝ} (t : ShortAt b v) (_hw : 0 < w) (hv : 0 < v)
    (ω : Ω × ℝ) :
    ‖ShortLift.R w (t.G ω)‖ ≤ (v/w)^2/(10*b.layers.δ) := by
  refine (norm_smul_le (((w^2)⁻¹:ℝ):ℂ) (t.G ω)).trans ?_
  rw [Complex.norm_real,← inv_pow,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (t.size ω hv) (sq_nonneg _)).trans_eq ?_
  rw [← mul_div_assoc,← mul_pow,inv_mul_eq_div]

include hw in
theorem upper_size (ω : Ω × ℝ) :
    ‖y'.upper ω‖ ≤ (N^(1/50:ℝ))^2/(10*b.layers.δ) := by
  have hN := zero_lt_one.trans_le b.param.hn
  have hv := mul_pos (Real.rpow_pos_of_pos hN (1/50:ℝ)) hw
  have hs := y'.size_scaled hw hv ω
  rw [mul_div_cancel_right₀ _ hw.ne'] at hs
  exact hs

theorem W_size (ω : Ω × ℝ) :
    ‖(y.random hw h₁ z).W ω‖ ≤ 1/(10*b.layers.δ) := by
  have hs := y.size_scaled hw hw ω
  rw [div_self hw.ne',one_pow] at hs
  exact hs

/-- The gap estimate at the terminal radius is obtained by taking the
last step of the same run as the selected observation step. -/
private def endpoint : ShortAt b (Real.exp (-(b.β*N))) where
  m := b.layers.k
  stop := le_rfl
  principal := y.principal
  run ω := by
    obtain ⟨p,hp,_,ht⟩ := y.run ω
    rw [Real.log_exp,neg_neg]
    exact ⟨p,hp,ht,ht⟩

theorem R_size (ω : Ω × ℝ) :
    ‖(y.random hw h₁ z).R ω‖ ≤ (Real.exp (-(b.β*N))/w)^2/(10*b.layers.δ) := by
  have hi := y.endpoint.inverse ω
  rw [T,Real.log_exp,neg_neg] at hi
  have he := hi.unique (PositiveEnd.inverse_spec b y.evolution ω)
  have hs := y.endpoint.size_scaled hw (Real.exp_pos _) ω
  rw [he] at hs
  exact hs

end Critical.ShortTest.ShortAt

