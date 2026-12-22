import Critical.TransitArcScalarContacts

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 160000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
open Feed (connector_shade)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D E : ℕ → ℝ} {P Q : ℝ}
variable {Γ : Type} [MeasurableSpace Γ] {r : Action μ Γ}
local notation "s" => radiusTime t
local notation "n" => Fintype.card ι

variable (p q : ι → I) (i : ι)

def Hit (w f : I → ℝ) (ρ : ℝ) (l : ℕ) (D E : ℕ → ℝ) (X Y : I → ℂ) : Prop :=
  ∀ k, w k * ‖X k‖ ≤ width ρ l * D l ∧ f k * ‖Y k‖ ≤ width ρ l * E l

theorem Book.hit {ρ : ℝ} (h₀ : Book μ V ρ (n+1) D E) {S : Finset ι} (hS : S.card+1 ≤ n+1) (u v : I → I) :
    Hit (fun k => tube ρ (put p (u k) S) (put q (v k) S))
      (fun k => tube ρ (put p (u k) S) (put q (v k) S))
      ρ (S.card+1) D E
      (fun k => raw μ (one (nodes V p q) (V (u k) (v k)) S))
      (fun k => linear μ (one (nodes V p q) (V (u k) (v k)) S)) :=
  by
    simp only [Hit]
    intro k
    exact h₀.single p q hS (u k) (v k)

omit [DecidableEq ι] in
theorem glue {X Y : I → ℝ} {F G F' G' : I → ℂ} {Z : ℝ} {l m : ℕ}
    (hn : l+m = n+1) (hd : ∀ i, 0 ≤ D i) (he : ∀ i, 0 ≤ E i)
    (hp : D l * D m ≤ P) (hq : E l * D m ≤ Q) (hq' : D l * E m ≤ Q)
    (hz : 0 ≤ Z) (u v : I) (hu : ∀ j, j ≠ u → F j = 0) (hv : ∀ j, j ≠ v → G j = 0)
    (hy : ∀ k, 0 ≤ Y k) (hx : ∀ k, X k * Y k = Z * shade (s) k)
    (hf : Hit X X (s) l D E F F') (hg : Hit Y Y (s) m D E G G') :
    Both a t Z n P Q F G F' G' :=
  Ticket.contacts hn (hd l) (hd m) (he l) (he m) hp hq hq' hz u v hu hv hy hx hf hg

end Critical.Tangent.Cubic.Ordered
