import Critical.TransitArcScalarCoarse

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
open Feed (connector_shade)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D E : ℕ → ℝ} {P Q : ℝ}
variable {Γ : Type} [MeasurableSpace Γ] {r : Action μ Γ}
theorem movement {H x k : ℝ} {d : ℕ} (hn : d ≤ 5) (hh : 4000000000 ≤ H)
    (ht : 256 * Stay.traceMass ≤ H) (hx : 0 ≤ x) (hk : k ≤ 16) :
    slope d (H*x) (k*(H^2*x)) ≤ H^3*x := by
  have hp : 0 < H := by linarith only [hh]
  have hc : (d:ℝ) ≤ 5 := by exact_mod_cast hn
  have hu : (2:ℝ)^(d-1) ≤ 16 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : d-1 ≤ 4)).trans (by norm_num)
  have he : 128*Stay.traceMass ≤ H := by linarith only [ht,hp]
  unfold slope slotCost
  refine le_trans (b:=(d:ℝ)*(H*(H*x)+16*(16*(H^2*x)))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ H^2*x))
        (by positivity : 0 ≤ (2:ℝ)^(d-1))).trans
        (mul_le_mul_of_nonneg_right hu (by positivity)))
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ H*(H*x)+16*(16*(H^2*x)))).trans ?_
  have h₀ : (1285:ℝ) ≤ H := by linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ H^2*x)]

variable {H g T : ℝ}

theorem crude.lower (h : crude μ V (radiusTime t) H g T) (hh : 0 ≤ H)
    (hg : 0 ≤ g) (ht : 0 ≤ T) {d : ℕ} (hd : d ≤ 6) :
    Book μ V (radiusTime t) d (fun j => H*g^j) (fun j => H*T*g^(j-1)) :=
  Book.weaken h (pos t) hd (fun _ => by positivity) (fun _ => by positivity)
    (fun _ _ _ => ⟨le_rfl,le_rfl⟩)

local notation "s" => radiusTime t
local notation "n" => Fintype.card ι

variable {B : Ω → ℝ} {Y : ℝ → Channels Ω}
variable [IsProbabilityMeasure μ]

theorem crude.speed (h : crude μ (Y t) (s) H g T) (hn : n ≤ 5)
    (hh : 4000000000 ≤ H) (ht : 256 * Stay.traceMass ≤ H)
    (hg : 0 ≤ g) (hu : 0 ≤ T)
    (hr : ∀ i j, r.Frequency i j (Y t i j).value)
    (he : Equation μ a t B Y) (p q : ι → I) :
    let Z := tube (s) p q
    Z * ‖deriv (fun u => raw μ (nodes (Y u) p q)) t‖ ≤
      width (s) n * (H^3*g^(n+1)) ∧
    Z * ‖deriv (fun u => linear μ (nodes (Y u) p q)) t‖ ≤
      width (s) n * (H^3*(T*g^n)) := by
  intro Z
  have hp : 0 ≤ H := by linarith only [hh]
  have hw := (width_pos (pos t) n).le
  have hl := h.lower hp hg hu (show n+1 ≤ 6 by omega)
  obtain ⟨h₁,h₂⟩ := hl.speed (crude.pairs n) hr he p q
  constructor
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      (movement hn hh ht (pow_nonneg hg (n+1)) (by norm_num)) hw)
  rw [Nat.add_sub_cancel,mul_assoc H T,mul_assoc (H^2) T] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (movement hn hh ht (mul_nonneg hu (pow_nonneg hg n)) le_rfl) hw)

end Critical.Tangent.Cubic.Ordered
