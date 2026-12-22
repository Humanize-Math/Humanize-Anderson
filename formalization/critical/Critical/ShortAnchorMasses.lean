import Critical.ShortAnchorAllocation

/-! Reduction to two unweighted integrals on endpoint space. The mixed
term uses the tenth moment estimate already required by the local
expansion. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


private theorem res_int {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (r : Density μ endpointLaw) (c : ℝ) :
    Integrable (residual₃ hw z r c) tripleLaw :=
  r.mean_three.sub ((leading_integrable hw z).const_mul _)

private theorem third_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (r : Density μ endpointLaw) {c K : ℝ}
    (hn : 1 ≤ N) (hk : 0 ≤ K) (hc : 0 ≤ c) (hu : c ≤ K/N)
    (ht : (∫ p, |residual₃ hw z r c p| ∂tripleLaw) ≤ K*w^8*N^(-(17/8:ℝ))) :
    (∫ p, |r.moment₃ p| ∂tripleLaw) ≤ (K+6*K^2)*w^8*N^(-(2:ℝ)) := by
  have hh (p) : |r.moment₃ p| ≤ |residual₃ hw z r c p| + c^2*w^8*|leadingDensity hw z p| := by
    have h := abs_add_le (residual₃ hw z r c p) (c^2*w^8 * leadingDensity hw z p)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ c^2*w^8),residual₃,sub_add_cancel] at h
    exact h
  have hi := (res_int hw z r c).abs
  have hj := (leading_integrable hw z).abs.const_mul (c^2*w^8)
  refine (integral_mono r.mean_three.abs (hi.add hj) hh).trans ?_
  refine (integral_add hi hj).trans_le ?_
  rw [integral_const_mul]
  exact (add_le_add ht (mul_le_mul_of_nonneg_left (Green.leading_mass hw z)
    (by positivity))).trans (Allocation.third hk hn hc hu)

private def anchored {X : Type} [MeasurableSpace X] {m : Measure ((Ends × Ends) × X)}
    {A : Ends → ℝ} {D : X → ℝ} {U : (Ends × Ends) × X → ℝ}
    {L M R C price : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (ha : ∀ p, |A p| ≤ L) (hd : ∀ p, |D p| ≤ M)
    (hi : Integrable (fun p => |A p.1.1| * |U p|) m ∧
      (∫ p, |A p.1.1| * |U p| ∂m) ≤ C*(∫ p, |U p| ∂m))
    (hu : (∫ p, |U p| ∂m) ≤ R) (hp : L*M*(C*R) ≤ price) :
    Anchor m (slotProd (slotProd A A) D) U price (fun p => p.1.1) where
  weight p := |A p|
  nonneg _ := abs_nonneg _
  multiplier := L*M
  positive := mul_nonneg hl hm
  localized p := by
    simp only [slotProd,abs_mul]
    rw [mul_assoc,mul_comm (L*M)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha _) (hd _) (abs_nonneg _) hl)
      (abs_nonneg _)
  integrable := hi.1
  mass := (mul_le_mul_of_nonneg_left
    (hi.2.trans (mul_le_mul_of_nonneg_left hu hc)) (mul_nonneg hl hm)).trans hp

variable {y hw h₁ z} {B K T ρ : ℝ}

def Masses.anchors (d : y.Masses hw h₁ z K ρ) (ht : y.Tenth hw h₁ z T)
    (h : ShiftLayers b) (hρ : 0 ≤ ρ) (hk : 0 ≤ K) (hT : 0 ≤ T)
    (hb : 0 ≤ B) (he : EdgeEnvelope B) :
    y.Anchors hw h₁ z (μ₀) (allocation B K T) ρ := by
  have hn := b.param.hn
  have hp := zero_lt_one.trans_le hn
  have ha := EdgeEnvelope.point hw h₁ z hb he
  have hf := EdgeEnvelope.pinned hw h₁ z he
  have h₃ (x) := (y.shift_moments hw h₁ z h x).1
  have h₄ (x) := (y.shift_moments hw h₁ z h x).2
  have hr (x p) : residual₃ hw z (r₀) d.a (along₃ x p) = residual₃ hw z (r₀) d.a p := by
    rw [residual₃,residual₃,h₃,Green.leading_shift]
  have hu := third_mass hw z (r₀) hn hk ((div_nonneg hρ hp.le).trans d.leading) d.size d.third
  refine ⟨d.a,d.leading,?_,?_,?_⟩
  · exact anchored (by positivity) (by positivity) (sq_nonneg _) ha ha
      (hf.triple (res_int hw z (r₀) d.a) hr) d.third (Allocation.central hw hk hn)
  · exact anchored (by positivity) (by positivity) (sq_nonneg _) ha
      (EdgeEnvelope.right y hw h₁ z hb he)
      (hf.four (r₀).connected_int h₄) d.fourth (Allocation.fourth hw hk hn)
  · exact anchored (by positivity) (by positivity) (sq_nonneg _) ha
      (EdgeEnvelope.left y hw h₁ z hb he (by positivity) ht.mean)
      (hf.triple (r₀).mean_three h₃) hu (Allocation.mixed hw hb hk hT hn)

end Critical.ShortTest.ShortAt
