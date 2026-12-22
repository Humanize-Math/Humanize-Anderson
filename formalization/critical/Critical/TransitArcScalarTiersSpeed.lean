import Critical.TransitArcScalarTiers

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

variable {H g T u : ℝ} {B : Ω → ℝ} {Y : ℝ → Channels Ω}
variable [IsProbabilityMeasure μ]
local notation "s" => radiusTime t
local notation "n" => Fintype.card ι

def refined (H g x u t : ℝ) :=
  H^3 * (x * grow (H^2*g) 1 u t)

theorem tiers.speed (h : tiers μ (Y t) H g T u t) (hn : n = 4)
    (hh : 4000000000 ≤ H) (ht : 256 * Stay.traceMass ≤ H)
    (hg : 0 ≤ g) (hu : 0 ≤ T)
    (hr : ∀ i j, r.Frequency i j (Y t i j).value)
    (he : Equation μ a t B Y) (p q : ι → I) :
    let Z := tube (s) p q
    Z * ‖deriv (fun z => raw μ (nodes (Y z) p q)) t‖ ≤
      width (s) 4 * refined H g (g^5) u t ∧
    Z * ‖deriv (fun z => linear μ (nodes (Y z) p q)) t‖ ≤
      width (s) 4 * refined H g (T*g^4) u t := by
  intro Z
  have hc : Book μ (Y t) (s) (n+1)
      (fun k => H*g^k*factor H g u t k)
      (fun k => H*T*g^(k-1)*factor H g u t k) := by rw [hn];exact h
  have hd : PairCap n (fun k => H*g^k*factor H g u t k)
      (fun k => H*T*g^(k-1)*factor H g u t k)
      (H^2*(g^5*grow (H^2*g) 1 u t))
      (H^2*(T*g^4*grow (H^2*g) 1 u t)) := by rw [hn];exact tiers.pairs _ _ _ _ _
  obtain ⟨hl,hm⟩ := hc.speed hd hr he p q
  have hw := (width_pos (pos t) 4).le
  have hz : 0 ≤ grow (H^2*g) 1 u t := by unfold grow;positivity
  have hf : factor H g u t (4+1) = grow (H^2*g) 1 u t := if_pos (by decide)
  rw [hn,hf,mul_assoc H] at hl
  rw [hn,hf,mul_assoc H T,mul_assoc H] at hm
  constructor
  · exact hl.trans (mul_le_mul_of_nonneg_left
      (movement (by decide) hh ht (by positivity) (by norm_num)) hw)
  exact hm.trans (mul_le_mul_of_nonneg_left
    (movement (by decide) hh ht (by positivity) le_rfl) hw)

end Critical.Tangent.Cubic.Ordered
