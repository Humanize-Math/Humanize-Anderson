import Critical.JointCellAdvance
import Critical.JointCellEntries

/-! The second use of the exact resolvent identity gains a full
quadratic moment. Only the left field needs stochastic information. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcAdvancePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator} {N : ℝ}
open Scale

def Rates (μ : Measure Z) {s : ℝ} (hs : 0 < s) (w : ℝ)
    (V : Z → UnitTorusOperator) (N A : ℝ) :=
  ∀ p : ℕ, 0 < p → Entries μ p hs w V (A*Scale.price N p)

def upgrade (K A D : ℝ) := 4*(A+2*K*A*D)

theorem Advances.twice [IsProbabilityMeasure μ] {K : ℝ} (hk : 1 ≤ K) (h : Advances K)
    {M : RealAxis.HeatSymbol} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hM : M = matrixHeat G hG)
    (hab : a ≤ b) (hl : b-a ≤ 1) (ht : radiusTime b ≤ 2*radiusTime a)
    (hu : Real.exp b ≤ 1) (hπ : 2*Real.pi*Real.exp b ≤ 1)
    (he : ∀ z, U z-V z = V z*links M a b*U z)
    (hm : ∀ f, Measurable (fun z => V z f)) (hn : ∀ f, Measurable (fun z => U z f))
    (hv : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ)
    (hv' : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hA : 0 < A) (hD : 0 < D) (hN : 1 ≤ N)
    (hV : Rates μ (Force.peeling a) (Real.exp a) V N A)
    (hU : ∀ p, Entries μ p (Force.peeling a) (Real.exp a) U D) :
    ∀ p, 0 < p → Entries μ p (Force.peeling a) (Real.exp a)
      (fun z => U z-V z) (scalar (8*(K*A*upgrade K A D)) N 8 p) := by
  have hK := zero_lt_one.trans_le hk
  have hD' : 0 < upgrade K A D := by unfold upgrade; positivity
  have hx : Rates μ (Force.peeling a) (Real.exp a) U N (upgrade K A D) := by
    intro p hp
    have h₀ := Scale.pos hN p
    have h₁ := Scale.pos hN (2*p)
    have h₂ : 0 < 2*p := Nat.mul_pos (by decide) hp
    have h₃ := h (μ := μ) (V := V) (U := U) hG hM hab hl ht hu hπ he hm hn hv hv'
      (mul_pos hA h₁) hD hp (hV _ h₂) (hU _)
    have h₄ := (hV p hp).add h₃ (Real.exp_pos _) hp (by positivity)
      (by positivity) hn (fun z => by rw [add_comm,sub_add_cancel])
    refine h₄.mono (Real.exp_pos _) (by positivity) ?_
    unfold upgrade
    linarith only [mul_le_mul_of_nonneg_left (Scale.double hN p)
      (by positivity : 0 ≤ K*A*D)]
  intro p hp
  have h₂ : 0 < 2*p := Nat.mul_pos (by decide) hp
  have h₁ := Scale.pos hN (2*p)
  have h₃ := h (μ := μ) (V := V) (U := U) hG hM hab hl ht hu hπ he hm hn hv hv'
    (mul_pos hA h₁) (mul_pos hD' h₁) hp (hV _ h₂) (hx _ h₂)
  refine h₃.mono (Real.exp_pos _) (by positivity) ?_
  have h₄ : (Scale.price N (2*p))^2 ≤ 4*scalar 1 N 8 p := by
    refine (pow_le_pow_left₀ h₁.le (Scale.double hN p) 2).trans_eq ?_
    rw [mul_pow,price_sq hN]
    norm_num
  rw [scalar_eq]
  have h₅ := scalar_nonneg hN p
  linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ K*A*upgrade K A D),
    show 0 ≤ K*A*upgrade K A D*scalar 1 N 8 p by positivity]


end Critical.Shield.Alarm.OffBall.Source.Arc
