import Critical.AnnulusFrozenPlace

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenCoefficientsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical Turn
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenCoefficientsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenCoefficientsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]
    {n : ℕ} {Γ I : Type} [MeasurableSpace Γ] {A K δ ε : ℝ} {F : Tape → ℝ}


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem RawMajor.expand (h : RawMajor W ρ p F (c*a) (c*b) (c*r))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hc : c ≤ C) :
    RawMajor W ρ p F (C*a) (C*b) (C*r) :=
  h.mono (mul_le_mul_of_nonneg_right hc ha) (mul_le_mul_of_nonneg_right hc hb)
    (mul_le_mul_of_nonneg_right hc hr)

def totalWeight (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (w : I × I → ℝ) :=
  ∑ i ∈ s, ‖w i‖ * ‖-d.weight i.1 i.2 / d.denom i.1‖

theorem coefficients_of_cell (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (w : I × I → ℝ) (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ i ∈ s, w i ≠ 0 → Cell W (v.readings W j) d i.1 t ρ a b r) :
    let m := (v.readings W j).motion W (d.stencil n)
    let c := totalWeight d s w
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K r) ∧
      ∀ᵐ z ∂ν₀, ‖∑ i ∈ s, w i * ‖m.term t i z‖‖ ≤ Z (project W z) := by
  intro m c
  apply envelope_sum (p := 128) (a := pairFee K a) (b := pairFee K b)
    (r := pairLoss A K r) (by decide) s
    (fun i => ‖w i‖ * ‖-d.weight i.1 i.2 / d.denom i.1‖)
    (fun i z => w i * ‖m.term t i z‖) (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i hi
  by_cases hw : w i = 0
  · simp only [hw,zero_mul,norm_zero]
    exact ⟨_,RawMajor.zero W ρ 128,.of_forall fun _ => le_rfl⟩
  obtain ⟨Z,hZ,hz⟩ := (hv i hi hw).term (hs hi) hk
  refine ⟨fun x => ‖w i‖ * Z x,by simpa only [mul_assoc] using hZ.scale (norm_nonneg (w i)),?_⟩
  filter_upwards [hz] with z h'
  rw [norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)


theorem coefficients (j : Fin (n+1) → Channel) (v : Raw.Scan Ω Γ I A)
    (d : Cylindrical.Local.GridPairs Γ I A) (s : Finset (I × I)) (hs : s ⊆ d.active)
    (w : I × I → ℝ) (t : Γ) (hk : 2 ≤ K)
    (hv : ∀ i ∈ s, w i ≠ 0 → Allowance W ρ 128 (v.G i.1 t) a b r δ) :
    let m := (v.readings W j).motion W (d.stencil n)
    let c := totalWeight d s w
    ∃ Z : Tape → ℝ, RawMajor W ρ 128 Z (c*pairFee K a) (c*pairFee K b) (c*pairLoss A K (r+δ)) ∧
      ∀ᵐ z ∂ν₀, ‖∑ i ∈ s, w i * ‖m.term t i z‖‖ ≤ Z (project W z) := by
  intro m c
  exact coefficients_of_cell j v d s hs w t hk (fun i hi hw =>
    recurrent_cell j v d i.1 t (hv i hi hw))

end Pieces
end Critical.Tangent.Even
