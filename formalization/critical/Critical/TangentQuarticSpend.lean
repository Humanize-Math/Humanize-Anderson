import Critical.TangentQuarticScales
import Critical.TangentQuarticWeighted
import Critical.TangentQuarticBounds
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticSpendFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticSpendProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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




/-- A single test controls a full cell without any measurability
assumption on the price itself. -/
def Visits (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m)
    (o : Optic (Space Ω) β) (M s d : ℝ) (j : ℕ) :=
  (∃ h < a.r.k, m.padding φ a.i a.r h ≤ M^8*s) ∧
  ∀ y, ∃ E, Reads W φ a y (M^8*s) E ∧ (supply P).real E ≤ 1/M^10 ∧
    ∀ z ∉ E, ∀ x, dist x y ≤ s → Discount o a W j s d z x

def upper (f : UnitTorus → Z) (E : Z → Set (Space Ω)) (d Z₀ : ℝ)
    (z : Space Ω) (x : UnitTorus) : ℝ := Z₀^4*(d^4 + flag (E (f x)) z)

variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem upper_price {f : UnitTorus → I} (hm : Measurable f)
    {E : I → Set (Space Ω)}
    (hd : ∀ x, z ∉ E (f x) → Discount o a W₀ j (stepRadius t i) d z x)
    {b u δ D K : ℝ}
    (hy : ∀ y, (∫ x, window (o.ξ/(6*r)) x y) ≤ D*r^4)
    (he : ∀ y, (∫ x, flag (E (f x)) z * window (o.ξ/(6*r)) x y) ≤
        Real.exp (o.ξ/6)*((2*δ*D+b*u)*r^4))
    (hk : (priceFactor o q ξ)^4*(d^4*D + Real.exp (o.ξ/6)*(2*δ*D+b*u)) ≤ K) :
    let Q := upper f E d (priceFactor o q ξ) z
    Integrable Q ν ∧ (∀ x, payment o a W₀ j t d ξ z i x ^4 ≤ Q x) ∧
    ∀ y, (∫ x, Q x * window (o.ξ/(6*r)) x y) ≤ K*r^4 := by
  let Z₀ := priceFactor o q ξ
  let g (i : I) := flag (E i) z
  intro Q
  have hh : Integrable (fun x => g (f x)) ν := by
    simpa only [mul_one] using (mass_formula hm g (integrable_const (1:ℝ))).1
  refine ⟨((integrable_const (d^4)).add hh).const_mul (Z₀^4),?_,?_⟩
  · intro x
    unfold payment
    dsimp only [Q,upper]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold multiplier
    split
    · exact le_add_of_nonneg_right (flag_nn _ _)
    · rename_i hn
      have hx : z ∈ E (f x) := of_not_not fun h => hn (hd x h)
      rw [flag,indicator_of_mem hx,one_pow]
      exact le_add_of_nonneg_left (by positivity)
  intro y
  let Y (x : UnitTorus) := window (o.ξ/(6*r)) x y
  have hc : Continuous Y := by unfold Y window; fun_prop
  have hY := hc.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
  have heq (x : UnitTorus) : Q x * window (o.ξ/(6*r)) x y =
      Z₀^4*(d^4*Y x + flag (E (f x)) z*Y x) := by
    unfold Q upper
    simp only [Z₀,Y,mul_assoc,add_mul]
  simp_rw [heq]
  rw [integral_const_mul,integral_add (hY.const_mul _)
    (mass_formula hm g hY).1,integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
  rw [mul_assoc ((priceFactor o q ξ)^4),add_mul,mul_assoc (d^4) D _,mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hy y) (by positivity)) (he y)) (by positivity)


end Critical.Shield.Spatial.Quartic
