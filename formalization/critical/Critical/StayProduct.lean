import Critical.StayPhysical

/-!
# The product with the second corrector at first contact

Split the kernel in units of the microscopic length. On the high portion write
the kernel as ρ g u, where ρ incorporates spatial decay and volume scaling.
The cutoff implies g^(1/4) ‖u‖ ≥ 1 there. Taking its 28th power gains g^7,
which pays for the deterministic g⁻⁴ bound of the corrector. The remaining
row moment includes an extra g to absorb logarithmic losses.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {d : Modes.Sample Ω}
  {S g K : ℝ} {k : Grid 4} {b : Source Q d S}

def highMoment (M g ρ : ℝ) (u : ℂ) : ℝ := M * |ρ| * g * ‖u‖^29

def highRows (M g : ℝ) (ρ : UnitTorus → UnitTorus → ℝ)
    (u : UnitTorus → UnitTorus → ℂ) (z : UnitTorus) : ℝ :=
  ∫ y, highMoment M g (ρ z y) (u z y)

def highMass (M g : ℝ) (ρ : UnitTorus → UnitTorus → ℝ)
    (u : UnitTorus → UnitTorus → ℂ) : ℝ :=
  ∫ z, (highRows M g ρ u z)^2

/-- A low operator with the Schur bound and the normalized high kernel.
Only the high kernel and its spatial weight enter the row moment. -/
structure Split (b : Source Q d S) (g K : ℝ) (k : Grid 4) where
  lo : Ω → UnitTorusOperator
  ρ : UnitTorus → UnitTorus → ℝ
  u : Ω → UnitTorus → UnitTorus → ℂ
  M : ℝ
  nonneg : 0 ≤ M
  low : ∀ᵐ x ∂(Q : Measure Ω), ‖lo x‖ ≤ g^(3/4:ℝ)
  sup : ∀ᵐ x ∂(Q : Measure Ω), ∀ᵐ y ∂(volume : Measure UnitTorus),
    ‖b.p₂ g k x y‖ ≤ M / g^4
  kernel : ∀ᵐ x ∂(Q : Measure Ω), ∀ f : UnitTorusL2, ∀ᵐ z ∂(volume : Measure UnitTorus),
    ((b.W x - lo x) f) z = ∫ y, (ρ z y : ℂ) * (g : ℂ) * u x z y * f y
  threshold : ∀ᵐ x ∂(Q : Measure Ω), ∀ᵐ z ∂(volume : Measure UnitTorus),
    ∀ᵐ y ∂(volume : Measure UnitTorus), u x z y = 0 ∨ g^(3/4:ℝ) ≤ g*‖u x z y‖
  row : ∀ᵐ x ∂(Q : Measure Ω), ∀ᵐ z ∂(volume : Measure UnitTorus),
    Integrable (fun y => highMoment M g (ρ z y) (u x z y))
  rows : ∀ᵐ x ∂(Q : Measure Ω), Integrable (fun z => (highRows M g ρ (u x) z)^2)
  mass : Integrable (fun x => highMass M g ρ (u x)) (Q : Measure Ω)
  moment : (∫ x, highMass M g ρ (u x) ∂(Q : Measure Ω)) ≤ K/4

namespace Split

theorem markov (hg : 0 < g) {v : ℂ}
    (ht : v = 0 ∨ g^(3/4:ℝ) ≤ g*‖v‖) : ‖v‖ ≤ g^7*‖v‖^29 := by
  rcases ht with rfl | hv
  · simp
  have hh : 1 ≤ g^(1/4:ℝ)*‖v‖ := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hg (3/4:ℝ))
    rw [mul_one,← mul_assoc,← Real.rpow_add hg,show (3/4:ℝ)+1/4 = 1 by norm_num,
      Real.rpow_one]
    exact hv
  have he : (g^(1/4:ℝ))^28 = g^7 := by
    rw [← Real.rpow_mul_natCast hg.le,show (1/4:ℝ)*(↑(28:ℕ) : ℝ) = ↑(7:ℕ) by norm_num,
      Real.rpow_natCast]
  have hw : 1 ≤ (g^(1/4:ℝ)*‖v‖)^28 := one_le_pow₀ hh
  rw [mul_pow,he] at hw
  rw [show (29:ℕ) = 28+1 by rfl,pow_succ ‖v‖ 28,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) hw

theorem high_point (hg : 0 < g) {M ρ : ℝ} {v f : ℂ}
    (ht : v = 0 ∨ g^(3/4:ℝ) ≤ g*‖v‖) (hf : ‖f‖ ≤ M / g^4) :
    ‖(ρ : ℂ) * (g : ℂ) * v * f‖ ≤ g^3 * highMoment M g ρ v := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (markov hg ht) (by positivity : 0 ≤ |ρ| * g))
    hf (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold highMoment
  field_simp
  ring

variable (h : Split b g K k)
include h

theorem high_bound (hg : 0 < g) :
    ∀ᵐ x ∂(Q : Measure Ω),
      ‖(b.W x - h.lo x) (b.p₂ g k x)‖^2 ≤ g^6 * highMass h.M g h.ρ (h.u x) := by
  filter_upwards [h.sup,h.kernel,h.threshold,h.row,h.rows] with x hs hc ht hr hi
  let v := (b.W x - h.lo x) (b.p₂ g k x)
  have hv : Integrable (fun z : UnitTorus => ‖v z‖^2) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) (by decide)
  rw [← complexL2_integral_norm_sq,highMass,← integral_const_mul]
  refine integral_mono_ae hv (hi.const_mul _) ?_
  filter_upwards [hc (b.p₂ g k x),ht,hr] with z hz ht' hr'
  have hu : ‖v z‖ ≤ g^3 * highRows h.M g h.ρ (h.u x) z := by
    unfold v highRows
    rw [hz,← integral_const_mul]
    refine norm_integral_le_of_norm_le (hr'.const_mul _) ?_
    filter_upwards [ht',hs] with y hy hy'
    exact high_point hg hy hy'
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
  rw [mul_pow,← pow_mul]

omit h in
theorem second_bound (_split : Split b g K k) (hg : 0 < g) (hu : g ≤ 1) (hk : 0 < K)
    (hp : Second (Q : Measure Ω) (b.p₂ g k) (K/4*g^(31/8:ℝ))) :
    Second (Q : Measure Ω) (b.p₂ g k) (K*g^(7/4:ℝ)) := by
  exact ⟨hp.integrable,hp.bound.trans (mul_le_mul (by linarith : K/4 ≤ K)
    (Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num : (7/4:ℝ) ≤ 31/8))
    (by positivity) hk.le)⟩

/-- No independence between the second corrector and the kernel split
is needed. The low contribution uses the second moment of the corrector,
and the high contribution uses its deterministic supremum bound. -/
theorem product_bound (hg : 0 < g) (hu : g ≤ 1) (hk : 0 < K)
    (hp : Second (Q : Measure Ω) (b.p₂ g k) (K/4*g^(31/8:ℝ))) :
    Second (Q : Measure Ω) (b.product g k) (K*g^(43/8:ℝ)) := by
  let L := 2 * (g^(3/4:ℝ))^2
  have he : ∀ᵐ x ∂(Q : Measure Ω), ‖b.product g k x‖^2 ≤
      L * ‖b.p₂ g k x‖^2 + (2*g^6) * highMass h.M g h.ρ (h.u x) := by
    filter_upwards [h.low,h.high_bound hg] with x hl hh
    let f := b.p₂ g k x
    let X := h.lo x f
    let Y := (b.W x - h.lo x) f
    have hc : b.product g k x = X + Y := by
      simp only [product,X,Y,f,ContinuousLinearMap.sub_apply]
      abel
    have hx : ‖X‖^2 ≤ (g^(3/4:ℝ))^2 * ‖f‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((h.lo x).le_opNorm f).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) 2
    change ‖Y‖^2 ≤ g^6 * highMass h.M g h.ρ (h.u x) at hh
    rw [hc]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2).trans ?_
    change _ ≤ 2 * (g^(3/4:ℝ))^2 * ‖f‖^2 + _
    linarith only [sq_nonneg (‖X‖ - ‖Y‖),hx,hh]
  have hi : Integrable (fun x => L * ‖b.p₂ g k x‖^2 +
      (2*g^6) * highMass h.M g h.ρ (h.u x)) (Q : Measure Ω) :=
    (hp.integrable.const_mul L).add (h.mass.const_mul (2*g^6))
  have hr : Integrable (fun x => ‖b.product g k x‖^2) (Q : Measure Ω) :=
    hi.mono' ((b.mproduct g k).norm.pow_const 2).aestronglyMeasurable
      (he.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨hr,(integral_mono_ae hr hi he).trans ?_⟩
  rw [integral_add (hp.integrable.const_mul _) (h.mass.const_mul _),
    integral_const_mul,integral_const_mul]
  have hL : 0 ≤ L := by unfold L; positivity
  have hpow : (g^(3/4:ℝ))^2 * g^(31/8:ℝ) = g^(43/8:ℝ) := by
    rw [← Real.rpow_mul_natCast hg.le,← Real.rpow_add hg]
    norm_num
  have hs : g^6 ≤ g^(43/8:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hg hu (by norm_num)
  refine (add_le_add (mul_le_mul_of_nonneg_left hp.bound hL)
    (mul_le_mul_of_nonneg_left h.moment (by positivity : 0 ≤ 2*g^6))).trans ?_
  unfold L
  linear_combination K/2*hpow + K/2*hs


end Split
end Critical.Stay.Source
