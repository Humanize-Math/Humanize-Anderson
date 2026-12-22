import Critical.TransitArcScalarAdvance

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

def basic (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (p q : ι → I)
    (j : ℕ) (u : ℝ) := raw μ (nodes (Y j u) p q)
def marked (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (p q : ι → I)
    (j : ℕ) (u : ℝ) := linear μ (nodes (Y j u) p q)

def Speeds (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (p q : ι → I)
    (H g T : ℝ) (j : ℕ) (u : ℝ) : Prop :=
  let Z := tube (radiusTime u) p q
  let B := width (radiusTime u) (Fintype.card ι)
  DifferentiableAt ℝ (basic μ Y p q j) u ∧ DifferentiableAt ℝ (marked μ Y p q j) u ∧
  Z * ‖deriv (basic μ Y p q j) u‖ ≤ B * (H^3*g^(Fintype.card ι+1)) ∧
  Z * ‖deriv (marked μ Y p q j) u‖ ≤ B * (H^3*(T*g^Fintype.card ι))

def Improved (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (p q : ι → I)
    (H g T r : ℝ) (j : ℕ) (u : ℝ) : Prop :=
  let Z := tube (radiusTime u) p q
  let B := width (radiusTime u) (Fintype.card ι)
  Z * ‖basic μ Y p q j u‖ ≤ B * grow (H^3*g^(Fintype.card ι+1))
    (H*g^Fintype.card ι) r u ∧
  Z * ‖marked μ Y p q j u‖ ≤ B * grow (H^3*(T*g^Fintype.card ι))
    (H*T*g^(Fintype.card ι-1)) r u

theorem improve {cost : ℕ → ℝ} (hh : 0 < H) (hg : 0 < g) (ht : 0 < T)
    (hn : 3 ≤ n) (hu : n ≤ 5)
    (hm : Monotone tick) (hi : r ∈ Icc (tick i) (tick (i+1)))
    (h₀ : crude μ (Y i r) (radiusTime r) H g T)
    (hd : Each tick i m r y (Speeds μ Y p q H g T))
    (h₁ : Jumps p q tick (basic μ Y p q) i m fee)
    (h₂ : Jumps p q tick (marked μ Y p q) i m cost)
    (ha : ∑ j ∈ Finset.Ico i m, fee j ≤ H^3*g^(n+1))
    (hb : ∑ j ∈ Finset.Ico i m, cost j ≤ H^3*(T*g^n)) :
    Each tick i m r y (Improved μ Y p q H g T r) := by
  obtain ⟨hl,hr⟩ := h₀.read (by omega : 1 ≤ n) (by omega : n ≤ 6) p q
  have hp := advance (Y:=basic μ Y p q) (y:=y) p q hn
    (by positivity : 0 < H^3*g^(n+1)) (by positivity : 0 ≤ H*g^n) hm hi
    (fun j hj u ht he => (hd j hj u ht he).1)
    (fun j hj u ht he => (hd j hj u ht he).2.2.1) hl h₁ ha
  have hq := advance (Y:=marked μ Y p q) (y:=y) p q hn
    (by positivity : 0 < H^3*(T*g^n)) (by positivity : 0 ≤ H*T*g^(n-1)) hm hi
    (fun j hj u ht he => (hd j hj u ht he).2.1)
    (fun j hj u ht he => (hd j hj u ht he).2.2.2) hr h₂ hb
  intro j hj u hu ht
  exact ⟨hp j hj u hu ht,hq j hj u hu ht⟩

end Critical.Tangent.Cubic.Ordered
