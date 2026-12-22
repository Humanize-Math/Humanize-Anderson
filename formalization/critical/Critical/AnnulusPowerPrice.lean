import Critical.AnnulusPowerPair
import Critical.SpatialRestartModerateSpec

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance moderatePricePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance moderatePricePriceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}
open Reset Method.MeanPath Deep

def pairedPayment (o : Optic (Space Ω) β) (a : Course (Space Ω) m)
    (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (t d e ξ : ℝ) (z : Space Ω) (i : ℕ) (x : UnitTorus) :=
  min (payment o a W₀ j t d ξ z i x) (payment o a W₀ j t e ξ z i x)

def exceptionalPrice {I : Type} (f : UnitTorus → I) (E F : I → Set (Space Ω)) (e Z₀ : ℝ)
    (z : Space Ω) (x : UnitTorus) : ℝ :=
  Z₀^16 * (e^16 * flag (E (f x)) z + flag (F (f x)) z)

variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem price_estimate16 {f : UnitTorus → I} (hm : Measurable f)
    {E F : I → Set (Space Ω)} {e : ℝ} (hd : 0 < d) 
    (h₁ : ∀ x, z ∉ E (f x) → Discount o a W₀ j (stepRadius t i) d z x)
    (h₂ : ∀ x, z ∉ F (f x) → Discount o a W₀ j (stepRadius t i) e z x)
    {b u δ₁ δ₂ D K : ℝ}
    (h₃ : ∀ y, (∫ x, flag (E (f x)) z * window (o.ξ/(6*r)) x y) ≤
        Real.exp (o.ξ/6)*((2*δ₁*D+b*u)*r^4))
    (h₄ : ∀ y, (∫ x, flag (F (f x)) z * window (o.ξ/(6*r)) x y) ≤
        Real.exp (o.ξ/6)*((2*δ₂*D+b*u)*r^4))
    (hk : (priceFactor o q ξ)^16 * Real.exp (o.ξ/6) *
      (e^16*(2*δ₁*D+b*u)+(2*δ₂*D+b*u)) ≤ K) :
    let Q := exceptionalPrice f E F e (priceFactor o q ξ) z
    Integrable Q ν ∧
    (∀ x, 0 ≤ Q x ∧ (priceFactor o q ξ * d < pairedPayment o a W₀ j t d e ξ z i x →
      pairedPayment o a W₀ j t d e ξ z i x ^16 ≤ Q x)) ∧
    ∀ y, (∫ x, Q x * window (o.ξ/(6*r)) x y) ≤ K*r^4 := by
  let Z₀ := priceFactor o q ξ
  let g (i : I) := flag (E i) z
  let h (i : I) := flag (F i) z
  intro Q
  have hh (g : I → ℝ) : Integrable (fun x => g (f x)) ν := by
    simpa only [mul_one] using (mass_formula hm g (integrable_const (1:ℝ))).1
  refine ⟨(((hh g).const_mul _).add (hh h)).const_mul _,?_,?_⟩
  · intro x
    have hu := flag_nn (E (f x)) z
    have hv := flag_nn (F (f x)) z
    refine ⟨by unfold Q exceptionalPrice; positivity,?_⟩
    intro hlt
    obtain ⟨hx,_⟩ := lt_min_iff.mp hlt
    have hz : z ∈ E (f x) := by
      by_contra hn
      simp only [payment,multiplier,if_pos (h₁ x hn),lt_self_iff_false] at hx
    refine (pow_le_pow_left₀ ((mul_nonneg (price_nn o q ξ) hd.le).trans hlt.le)
      (min_le_right _ _) 16).trans ?_
    rw [payment]
    dsimp only [Q,exceptionalPrice]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [flag,indicator_of_mem hz,mul_one]
    unfold multiplier
    split
    · exact le_add_of_nonneg_right hv
    · rename_i hn
      have hy : z ∈ F (f x) := of_not_not fun h => hn (h₂ x h)
      rw [flag,indicator_of_mem hy,one_pow]
      exact le_add_of_nonneg_left (by positivity)
  intro y
  let Y (x : UnitTorus) := window (o.ξ/(6*r)) x y
  have hc : Continuous Y := by unfold Y window; fun_prop
  have hY := hc.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
  have heq (x : UnitTorus) : Q x * window (o.ξ/(6*r)) x y =
      Z₀^16 * (e^16*(flag (E (f x)) z*Y x) + flag (F (f x)) z*Y x) := by
    unfold Q exceptionalPrice
    simp only [Z₀,Y,mul_assoc,add_mul]
  simp_rw [heq]
  rw [integral_const_mul,integral_add ((mass_formula hm g hY).1.const_mul _)
    (mass_formula hm h hY).1, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h₃ y) (by positivity : 0 ≤ e^16)) (h₄ y))
    (by positivity : 0 ≤ Z₀^16)).trans ?_
  exact le_trans (by unfold Z₀; apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ r^4))

end Critical.Shield.Spatial.Quartic
