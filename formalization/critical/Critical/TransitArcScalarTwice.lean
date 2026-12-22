import Critical.TransitArcScalarFourthStep

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {ι : Type} [Fintype ι]
variable {s r y A D : ℝ}
open Shield.Alarm.Mass (radiusTime pos)
open Warm (leg leg_pos)
open Feed (Rising Each relativeJumps)

variable {tick fee : ℕ → ℝ}  {i m : ℕ}
local notation "n" => Fintype.card ι

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Y : ℕ → ℝ → Channels Ω} {H g T : ℝ}
variable [DecidableEq ι] (p q : ι → I)


def FastFourth (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (p q : ι → I)
    (H g T r : ℝ) (j : ℕ) (u : ℝ) : Prop :=
  let Z := tube (radiusTime u) p q
  let B := width (radiusTime u) 4
  DifferentiableAt ℝ (basic μ Y p q j) u ∧ DifferentiableAt ℝ (marked μ Y p q j) u ∧
  Z * ‖deriv (basic μ Y p q j) u‖ ≤ B * refined H g (g^5) r u ∧
  Z * ‖deriv (marked μ Y p q j) u‖ ≤ B * refined H g (T*g^4) r u

def Fourth (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (p q : ι → I)
    (H g T r : ℝ) (j : ℕ) (u : ℝ) : Prop :=
  let Z := tube (radiusTime u) p q
  let B := width (radiusTime u) 4
  Z * ‖basic μ Y p q j u‖ ≤ B * fourthLimit H g (g^4) r u ∧
  Z * ‖marked μ Y p q j u‖ ≤ B * fourthLimit H g (T*g^3) r u

theorem twice {cost : ℕ → ℝ} (hh : 1 ≤ H) (hg : 0 < g) (ht : 0 < T)
    (hn : n = 4) (hu : g ≤ 1)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (h₀ : crude μ (Y i r) (radiusTime r) H g T)
    (hd : Each tick i m r y (FastFourth μ Y p q H g T r))
    (h₁ : Jumps p q tick (basic μ Y p q) i m fee)
    (h₂ : Jumps p q tick (marked μ Y p q) i m cost)
    (ha : ∑ j ∈ Finset.Ico i m, fee j ≤ H^3*g^6)
    (hb : ∑ j ∈ Finset.Ico i m, cost j ≤ H^3*(T*g^5)) :
    Each tick i m r y (Fourth μ Y p q H g T r) := by
  obtain ⟨hl,hr⟩ := h₀.read (by omega : 1 ≤ n) (by omega : n ≤ 6) p q
  rw [hn] at hl hr
  have hp := fourth_step (Y:=basic μ Y p q) (y:=y) p q hn hh hg hu
    (by positivity : 0 < g^4) hm hi (fun j hj u ht he => (hd j hj u ht he).1)
    (by
      intro j hj u ht he
      rw [← pow_succ]
      exact (hd j hj u ht he).2.2.1)
    hl h₁ (by rw [← pow_add];exact ha)
  have hq := fourth_step (Y:=marked μ Y p q) (y:=y) p q hn hh hg hu
    (by positivity : 0 < T*g^3) hm hi (fun j hj u ht he => (hd j hj u ht he).2.1)
    (by
      intro j hj u ht he
      rw [mul_assoc T,← pow_succ]
      exact (hd j hj u ht he).2.2.2)
    (by rw [← mul_assoc H T]; exact hr) h₂ (by rw [mul_assoc T,← pow_add];exact hb)
  intro j hj u hu ht
  exact ⟨hp j hj u hu ht,hq j hj u hu ht⟩

end Critical.Tangent.Cubic.Ordered
