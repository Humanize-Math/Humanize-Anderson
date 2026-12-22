import Critical.TangentThirdOperator

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdOperatorPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

variable {a} {H₀ : Hamiltonian}
open TwoLoop.Return.Difference

def unitJet (a : Contact Z δ) : Hamiltonian := (a.S:ℂ)⁻¹ • UnitTorusDomain.subtype

def FormAt (a : Contact Z δ) (w C : ℝ) (H₀ : Hamiltonian) : Prop :=
  ∃ (M : Op) (s : I → ℝ), Multiplies a H₀ M s ∧ Stencil a M w C

theorem scalar_form (hQ : matrixCube Q (1/8)) (ha : a.a = matrixHeat Q hQ)
    (hw : 0 < t) : FormAt a t 1 (unitJet a) := by
  have hh := Residual.contract a hQ ha
  refine ⟨Residual.normalized a,fun _ => a.S⁻¹,⟨?_,?_,?_⟩,scalar_stencil hh.2 hw⟩
  · intro i
    rw [Complex.ofReal_inv]
    rfl
  · exact fun _ _ => rfl
  · rw [show (fun i => a.S⁻¹*shortAt a i)=(fun i => a.S⁻¹*greenAt Q a.S i) by
      funext i;rw [shortAt,ha];rfl]
    exact hh.1

theorem kinetic_form (hQ : matrixCube Q (1/8)) (ha : a.a = matrixHeat Q hQ)
    (hw : 0 < t) (ht : a.S=t^2) (v : State) (hv : ‖Trajectory.Body.kinetic v‖ ≤ 1) :
    FormAt a t 256 (kineticJet v) := by
  refine ⟨jetFree v Q hQ a.S a.positive,fun i => -principalAt v i,
    ⟨kinetic_plane a v,kinetic_action a v hQ ha,?_⟩,
    Central.kinetic_stencil (cube v hv) hQ ha hw ht⟩
  have he : (fun i => -principalAt v i*shortAt a i) = GreenJet.symbol (G v) Q a.S := by
    funext i
    rw [GreenJet.symbol,principal_eq,shortAt,ha]
    rfl
  rw [he]
  exact jetFree_translated v hQ a.positive

variable {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Z)}
  {φ : UnitTorusMollifier} {i : Cutoff} {γ w R L κ c : ℝ} {Λ : Z → ℝ} {j : ℕ}
  {S : Z → Tape (j+1)} {π : Tape (j+1) → Tape j}

theorem FormAt.priced (hform : FormAt a w C H₀)
    (h : ThirdSite P S Λ a t w D L κ R c)
    (hf : Ordinary φ W i S Λ π a.S γ w t R)
    (hh : ThirdLocal.Clean φ W i a γ c w t R)
    (hg : 0 < γ) (hp : minimum (1/δ) ≤ t) (hc : C ≤ t)
    (ha : angularFee (1/δ) C ≤ t)
    (he : t^(1000:ℤ)*Real.exp (-((κ/2)/264)*L) ≤ t^(-300:ℤ))
    (hm : mixCost (2*C) L κ*(t^(-42:ℤ))^4 ≤ t^(-161:ℤ)) :
    (∀ i j, InFourth P (responsePair a H₀ i j)) ∧
      Cubic.Price a.S (t^(-161:ℤ)) (assembled P a.field (responsePair a H₀)) := by
  obtain ⟨M,s,hM,hj⟩ := hform
  rw [hM.rewrite]
  exact h.amplify _ hf hh hg hp hj hc ha he (hM.small hj.bound) hm

end Critical.Shield.Method.Vary.Gauge.Shot
