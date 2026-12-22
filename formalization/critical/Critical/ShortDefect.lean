import Critical.HeatInput
import FixedMass.ScreeningCorrectionKernel

/-!
# The equation defect of the local test in Section 13

The terminal screening term is estimated by the L¹ to L² norm of its
Fourier multiplier. For the other changes the potentials agree on
vectors supported in the inactive region. Thus only the exponentially
small tail of the lifted vector is exposed to their global norms.
-/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout RealAxis Filter
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

namespace HeatVectors

private theorem correction_sq {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    (t * correctionSymbol t x)^2 ≤ 4 * Real.exp (-(t*x/2)) := by
  have he := mul_le_mul_of_nonneg_left (correctionSymbol_le_halfHeat ht hx) ht.le
  rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'] at he
  refine (pow_le_pow_left₀ (mul_nonneg ht.le (correctionSymbol_pos ht hx).le) he 2).trans ?_
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  have hh := freeHeatSymbol_le_one (half_pos ht).le hx.le
  refine mul_le_mul_of_nonneg_left ((pow_le_of_le_one (freeHeatSymbol_pos _ _).le hh
    (by decide : (2:ℕ) ≠ 0)).trans_eq ?_) (by norm_num)
  rw [freeHeatSymbol,neg_mul,div_mul_eq_mul_div]

/-- At time t the frequency sum gives the factor t⁻². -/
theorem screen_L1 (z : Record.Box) (s : ℝ) (u : UnitTorusL2) {B : ℝ} (hB : 0 ≤ B)
    (hu : (∫ x, ‖u x‖ ∂(volume : Measure UnitTorus)) ≤ B) :
    (HeatSymbol.time s)^2 * ‖(a z).L s u‖ ≤ 2*Real.sqrt traceC*B := by
  let t := HeatSymbol.time s
  have ht : 0 < t := HeatSymbol.time_pos s
  let v := (a z).L s u
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ‖e v k‖^2) (‖v‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (e v)
  have he (k : Grid 4) : (t^2)^2 * ‖e v k‖^2 ≤
      4*B^2 * (t^2 * Real.exp (-(t*matrixSymbol z.matrix k/2))) := by
    have hx : 0 < (a z).ω k := (a z).pos k
    have hk : ‖e v k‖ = correctionSymbol t ((a z).ω k) * ‖e u k‖ := by
      unfold e v
      rw [HeatSymbol.L,torusFourierMultiplier_repr,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (correctionSymbol_pos (HeatSymbol.time_pos _) hx).le]
    rw [hk]
    have hb : ‖e u k‖ ≤ B := (coeff_L1 u k).trans hu
    change _ ≤ 4*B^2 * (t^2 * Real.exp (-(t*(a z).ω k/2)))
    calc
      _ = (t * correctionSymbol t ((a z).ω k))^2 * ‖e u k‖^2 * t^2 := by ring
      _ ≤ (4*Real.exp (-(t*(a z).ω k/2))) * B^2 * t^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (correction_sq ht hx)
          (pow_le_pow_left₀ (norm_nonneg _) hb _) (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hsum : (t^2)^2 * ‖v‖^2 ≤ 4*B^2*traceC := by
    apply le_of_tendsto (tendsto_const_nhds.mul hh)
    refine .of_forall fun I => ?_
    have ht' := mul_le_mul_of_nonneg_left (heat_trace.choose_spec.2 ht z I)
      (by positivity : 0 ≤ 4*B^2)
    rw [Finset.mul_sum,Finset.mul_sum] at ht'
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ => he k).trans ht'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt traceC_nonneg]
  exact hsum.trans_eq (by ring)

end HeatVectors

namespace ShortAt

private theorem tail {u : UnitTorusL2} {χ Z : UnitTorus → ℝ} {B r : ℝ} {s : Set UnitTorus}
    (hs : MeasurableSet s) (hr : 0 ≤ r)
    (hz : MemLp Z 2 (volume : Measure UnitTorus))
    (hB : Real.sqrt (∫ x, ‖Z x‖^2) ≤ B)
    (he : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖u x‖ = ‖χ x‖ * ‖Z x‖)
    (hc : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ s → ‖χ x‖ ≤ r) :
    ∃ v : UnitTorusL2, (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ s → v x = 0) ∧
      ‖u-v‖ ≤ r*B := by
  let v : UnitTorusL2 := ((Lp.memLp u).indicator hs).toLp (s.indicator (u : UnitTorus → ℂ))
  have hv : (v : UnitTorus → ℂ) =ᵐ[volume] s.indicator (u : UnitTorus → ℂ) :=
    ((Lp.memLp u).indicator hs).coeFn_toLp
  refine ⟨v,?_,?_⟩
  · filter_upwards [hv] with x hx h
    rw [hx]
    simp [Set.indicator,h]
  · have hb := (Real.sqrt_nonneg _).trans hB
    apply le_of_sq_le_sq _ (mul_nonneg hr hb)
    rw [← complexL2_integral_norm_sq,mul_pow]
    have hp : (∫ x, ‖Z x‖^2) ≤ B^2 :=
      (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (sq_nonneg r))
    rw [← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (u-v)).integrable_norm_pow (p := 2) (by decide))
      ((hz.integrable_norm_pow (p := 2) (by decide)).const_mul _) ?_
    filter_upwards [hv,he,hc,Lp.coeFn_sub u v] with x hv' hx hh he'
    rw [he',Pi.sub_apply,hv',← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h,sub_self,norm_zero]
      exact mul_nonneg hr (norm_nonneg _)
    rw [show s.indicator (u : UnitTorus → ℂ) x = 0 by simp [Set.indicator,h],sub_zero,hx]
    exact mul_le_mul_of_nonneg_right (hh h) (norm_nonneg _)

/-- The exponentially small remote tail absorbs an arbitrary fixed
exponential amplitude, at every fixed short-test exponent. -/
theorem eventual_defect_price (A β r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, Real.exp (A*N-c*N^2) ≤
      (Real.exp (-r*N) / Real.exp (-(β*N)))^4 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop ((A+4*r-4*β)/c)]
    with N hn hh
  rw [← Real.exp_sub,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hh) hn]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

/-- Use the actual number of layers and the deterministic kinetic
budget. A linear bound on the layer count suffices. -/
theorem defect_price (A B β r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in atTop, ∀ k : ℕ, (k:ℝ) ≤ A*N → Real.exp ((k:ℝ)+4*B-c*N^2) ≤
      (Real.exp (-r*N) / Real.exp (-(β*N)))^4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventual_defect_price (A+4*|B|) β r hc]
    with N hn hh
  intro k hk
  refine le_trans (Real.exp_le_exp.mpr ?_) hh
  linarith only [hk,le_abs_self B,le_mul_of_one_le_right (abs_nonneg B) hn]

include y in
theorem inactive (ω : Ω × ℝ) (i : ℕ) (hi : i < b.layers.k) (u : UnitTorusL2)
    (hz : (b.layers.layer i).K (fun _ => true) ω ((b.layers.layer i).Φ u) = 0) :
    (b.atLayer (i+1)).V ω u = (b.atLayer i).V ω u := by
  obtain ⟨r,-⟩ := y.run ω
  change (b.layers.layer (i+1)).start.V ω u = (b.layers.layer i).start.V ω u
  rw [r.potential_update i hi,ContinuousLinearMap.add_apply,CutLayer.U,Screen.correction,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,hz,map_zero,smul_zero,add_zero]

include hw in
/-- No additional amplitude hypothesis on the lifted equation is needed.
The layer joins and their deterministic budget give the same estimate
for the potential at every intermediate index. -/
theorem amplitude (ω : Ω × ℝ) (i : ℕ) (hi : i ≤ b.layers.k) :
    w^2*(‖(b.atLayer i).V ω‖ + ‖y.U ω‖) ≤ Real.exp ((b.layers.k:ℝ)+4*b.layers.B) := by
  obtain ⟨r,-,⟨-,hw'⟩,-⟩ := y.run ω
  rw [HeatVectors.time_eq hw] at hw'
  have hv (j : ℕ) (hj : j ≤ b.layers.k) :
      ‖(b.layers.layer j).start.V ω‖ ≤ ‖(b.layers.layer 0).start.V ω‖ +
        ∑ l ∈ Finset.range j, 4*(b.layers.layer l).M/(b.layers.layer l).t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [r.potential_update j hj,Finset.sum_range_succ,← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hj)) (r.increment j hj))
  have hb (j : ℕ) (hj : j ≤ b.layers.k) : r.τ * ‖(b.atLayer j).V ω‖ ≤ b.layers.B := by
    refine (mul_le_mul_of_nonneg_left (hv j hj) r.time.le).trans ?_
    rw [mul_add]
    refine le_trans (add_le_add r.clipped (mul_le_mul_of_nonneg_left ?_ r.time.le)) r.budget
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun l _ _ =>
      div_nonneg (mul_nonneg (by norm_num) (b.layers.layer l).amplitude)
        (b.layers.layer l).time.le
  have hc : 1+10*b.layers.δ/2 ≤ 2 := by linarith only [r.small]
  have ht (j : ℕ) (hj : j ≤ b.layers.k) : r.t j ≤ Real.exp (j:ℝ)*r.τ := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,Real.exp_zero,one_mul]
      exact le_rfl
    | succ j ih =>
      rw [Nat.cast_succ,add_comm (j:ℝ) 1,Real.exp_add,mul_assoc]
      exact (r.times j hj).2.trans (mul_le_mul (hc.trans (by linarith only [Real.add_one_le_exp 1]))
        (ih (Nat.le_of_succ_le hj)) (r.ht j).le (Real.exp_pos _).le)
  have he : w^2 ≤ 2*Real.exp (b.layers.k:ℝ)*r.τ := by
    rw [mul_assoc]
    exact hw'.trans (mul_le_mul hc ((ht y.m y.stop).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (Nat.cast_le.mpr y.stop)) r.time.le))
      (r.ht y.m).le (by norm_num))
  calc
    _ ≤ 2*Real.exp (b.layers.k:ℝ)*r.τ * (‖(b.atLayer i).V ω‖ + ‖y.U ω‖) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = 2*Real.exp (b.layers.k:ℝ) *
        (r.τ*‖(b.atLayer i).V ω‖ + r.τ*‖y.U ω‖) := by ring
    _ ≤ 2*Real.exp (b.layers.k:ℝ)*(b.layers.B+b.layers.B) :=
      mul_le_mul_of_nonneg_left (add_le_add (hb i hi) (hb y.m y.stop)) (by positivity)
    _ = Real.exp (b.layers.k:ℝ) * (4*b.layers.B) := by ring
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (4*b.layers.B)])
        (Real.exp_pos _).le

local notation "δ₀" => Real.exp (-(b.β*N))

/-- The region can depend on the sample. In this region every step
after the observation at w acts trivially. Outside it the weight
is small enough to pay for both endpoint potentials. -/
structure Defect (ω : Ω × ℝ) (K : ℝ) where
  B : ℝ
  c : ℝ
  χ : UnitTorus → ℝ
  Z : UnitTorus → ℝ
  region : Set UnitTorus
  measurable : MeasurableSet region
  chi : MemLp χ 2 (volume : Measure UnitTorus)
  finite : MemLp Z 2 (volume : Measure UnitTorus)
  envelope : ∀ᵐ x ∂(volume : Measure UnitTorus),
    ‖(y.lift hw h₁ z ω : UnitTorusL2) x‖ = ‖χ x‖ * ‖Z x‖
  spatial : Real.sqrt (∫ x, ‖χ x‖^2) ≤ w^2
  weighted : Real.sqrt (∫ x, ‖Z x‖^2) ≤ B
  remote : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ region → ‖χ x‖ ≤ Real.exp (-(c*N^2))
  silent : ∀ i, y.m ≤ i → i < b.layers.k → ∀ u : UnitTorusL2,
    (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ region → u x = 0) →
      (b.layers.layer i).K (fun _ => true) ω ((b.layers.layer i).Φ u) = 0
  price : Real.exp ((b.layers.k:ℝ)+4*b.layers.B-c*N^2) ≤ (w/δ₀)^4
  cost : (2*Real.sqrt HeatVectors.traceC+1)*B ≤ K

variable {y hw h₁ z} {ω : Ω × ℝ} {K : ℝ}

private theorem Defect.remote_bound (h : y.Defect hw h₁ z ω K) :
    w^2 * ‖((b.atLayer b.layers.k).V ω - y.U ω) (y.lift hw h₁ z ω)‖ ≤ h.B*(w/δ₀)^4 := by
  let T := (b.atLayer b.layers.k).V ω - y.U ω
  let u := (y.lift hw h₁ z ω : UnitTorusL2)
  have hB := (Real.sqrt_nonneg _).trans h.weighted
  obtain ⟨v,hv,ht⟩ := tail h.measurable (Real.exp_pos _).le h.finite h.weighted h.envelope h.remote
  have he (i : ℕ) (hi : y.m ≤ i) (hj : i ≤ b.layers.k) :
      (b.atLayer i).V ω v = y.U ω v := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      exact (y.inactive ω i hj v (h.silent i hi hj v hv)).trans (ih (Nat.le_of_succ_le hj))
  have hz : T v = 0 := by
    rw [show T = (b.atLayer b.layers.k).V ω - y.U ω from rfl,
      ContinuousLinearMap.sub_apply,he _ y.stop le_rfl,sub_self]
  have hb : w^2 * ‖T‖ ≤ Real.exp ((b.layers.k:ℝ)+4*b.layers.B) :=
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
      (y.amplitude hw ω b.layers.k le_rfl)
  calc
    _ = w^2 * ‖T (u-v)‖ := by rw [map_sub,hz,sub_zero]
    _ ≤ w^2 * ‖T‖ * ‖u-v‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (sq_nonneg _)
    _ ≤ Real.exp ((b.layers.k:ℝ)+4*b.layers.B) * (Real.exp (-(h.c*N^2)) * h.B) :=
      mul_le_mul hb ht (norm_nonneg _) (Real.exp_pos _).le
    _ = h.B * Real.exp ((b.layers.k:ℝ)+4*b.layers.B-h.c*N^2) := by
      rw [← mul_assoc,← Real.exp_add,sub_eq_add_neg,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.price hB

theorem Defect.bound (h : y.Defect hw h₁ z ω K) (ha : reference b.p = HeatVectors.a z) :
    ‖y.defect hw h₁ z ω‖ ≤ K*(w/δ₀)^4 := by
  let u := (y.lift hw h₁ z ω : UnitTorusL2)
  let T := (b.atLayer b.layers.k).V ω - y.U ω
  let L := (HeatVectors.a z).L (b.β*N)
  have he : y.defect hw h₁ z ω = ((w^2:ℝ):ℂ) • (L u + T u) := by
    rw [defect,ShortLift.e,PositiveEnd.T,HeatSymbol.screened_apply,Sample.apply,
      y.base ω b.layers.k le_rfl,ha]
    unfold L T u
    rw [ContinuousLinearMap.sub_apply]
    congr 1
    abel
  have hB := (Real.sqrt_nonneg _).trans h.weighted
  have hmass := HeatVectors.weighted_L1 h.chi h.finite h.envelope h.spatial h.weighted
  have hL : (δ₀^2)^2 * ‖L u‖ ≤ 2*Real.sqrt HeatVectors.traceC*(w^2*h.B) :=
    HeatVectors.screen_L1 z (b.β*N) u (mul_nonneg (sq_nonneg _) hB) hmass
  have hfree : w^2 * ‖L u‖ ≤ 2*Real.sqrt HeatVectors.traceC*h.B*(w/δ₀)^4 := by
    have hp : 0 < δ₀ := Real.exp_pos _
    calc
      _ = (w^2/(δ₀^2)^2) * ((δ₀^2)^2 * ‖L u‖) := by field_simp; ring
      _ ≤ (w^2/(δ₀^2)^2) * (2*Real.sqrt HeatVectors.traceC*(w^2*h.B)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by field_simp; ring
  rw [he,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add hfree h.remote_bound).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right h.cost (by positivity : 0 ≤ (w/δ₀)^4))

end ShortAt

end Critical.ShortTest
