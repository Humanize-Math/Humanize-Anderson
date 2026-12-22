import PaperAlignment.StayPhysical
import PaperAlignment.StayInterval

/-! The fixed strip endpoints in T:stay. Running the proof up to exponent
β/2 covers e^(-α n) simultaneously for every α ≥ β, including β itself. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem startRadius_formula (B : ℝ) (hB : 0 < B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, startRadius B n = c₀ * Real.exp (-(n:ℝ)-1) := by
  refine ⟨(Real.sqrt (8*((2+1)+B+1)))⁻¹,by positivity,?_⟩
  intro n
  rw [startRadius,div_eq_mul_inv,mul_comm]

theorem T_stay_strip_matrix (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan (β/2)) (m : Method q.setup) (Cₘ A₁ : ℝ), 0 < Cₘ ∧ 0 < A₁ ∧
      ∀ F : C(UnitTorus, ℝ), ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ G : KineticMatrix, (∀ a b, G a b = G b a) →
      matrixCube G (1/Real.sqrt i.length) →
      |i.y*Real.sqrt G.det/i.length - 1| ≤ β/1000 →
      ∃ hG : matrixCube G (1/8), ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (matrixHamiltonian W φ i c G hG z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
      |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        ∀ α ≥ β, m.StripCap W φ q B A₁ i c hG n α := by
  filter_upwards [T_stay_matrix W φ (β/2) (half_pos hβ) (by linarith only [hu])]
    with B h
  obtain ⟨q,m,Cₘ,A₁,hC,hA,h⟩ := h
  refine ⟨q,m,Cₘ,A₁,hC,hA,?_⟩
  intro F hs δ hδ
  filter_upwards [h F hs δ hδ,eventually_ge_atTop (1:ℕ)] with n hv hn
  intro i hi G hsym hcube hx
  obtain ⟨hG,hh⟩ := hv i hi G hsym hcube (hx.trans_eq (by ring))
  refine ⟨hG,fun c => ⟨(hh c).1,?_⟩⟩
  intro R hR hd
  obtain ⟨hm,hc⟩ := (hh c).2 R hR hd
  exact ⟨hm,fun α ha => hc.strip hn hi (by linarith only [ha])⟩

/-- The scalar setting in the paper, with the original physical inverse. -/
theorem T_stay_strip (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan (β/2)) (m : Method q.setup) (Cₘ A₁ : ℝ), 0 < Cₘ ∧ 0 < A₁ ∧
      ∀ F : C(UnitTorus, ℝ), ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ i : Cutoff, i.length ∈ Set.Icc (n:ℝ) (n+1:ℝ) →
      ∀ x₀ : ℝ, x₀ ≤ β/1000 →
      |((2*Real.pi^2)⁻¹*i.length*(coupling i.strength i.ε)^2)⁻¹-1| ≤ x₀ →
      ∀ c : ℝ, δ ≤ 1 - M P (realEntry (inverse φ W i c) (Outer.testVector F)) →
      |c-1| < Cₘ*(coupling i.strength i.ε)^2*(i.ε⁻¹)^2/2 ∧
        ∀ α ≥ β, m.StripCap W φ q B A₁ i c (G:=1) (by intro a b; norm_num) n α := by
  filter_upwards [T_stay_strip_matrix W φ β hβ hu] with B h
  obtain ⟨q,m,Cₘ,A₁,hC,hA,h⟩ := h
  refine ⟨q,m,Cₘ,A₁,hC,hA,?_⟩
  intro F hs δ hδ
  filter_upwards [h F hs δ hδ] with n hn
  intro i hi x₀ hx hxi c hd
  rw [Outer.x_scalar] at hxi
  have sym : ∀ a b, (1:KineticMatrix) a b = (1:KineticMatrix) b a := by
    intro a b
    simp only [Matrix.one_apply,eq_comm]
  obtain ⟨hG,hh⟩ := hn i hi 1 sym (by intro a b; rw [sub_self,abs_zero]; positivity)
    (hxi.trans hx)
  apply (hh c).2 (inverse φ W i c) _ hd
  have he : (matrixKinetic 1 hG).D = bareDomainOperator 1 := Seed.free_eq
  have ho (z : Ω) : matrixHamiltonian W φ i c 1 hG z =
      fixedMassOperator 1 i.strength i.ε (c-1) (φ.sample W i.ε z) := by
    ext u : 1
    rw [matrixHamiltonian,he,LinearMap.add_apply,fixedMassOperator_eq_bare_add_bounded]
    rfl
  exact (inverse_valid φ W i c).mono fun z hz => by rw [ho]; exact hz

end Critical.Shield.Method


