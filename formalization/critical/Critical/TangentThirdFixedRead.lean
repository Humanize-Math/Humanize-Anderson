import Critical.TangentThirdFixedSum

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3FixedReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3FixedReadTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


variable {E₀ : Type} [MeasurableSpace E₀] {obs : UnitTorus → Ω → E₀}
variable {Λ : Type} [MeasurableSpace Λ] {δ : ℝ} {a₀ : Contact Λ δ} {o : Ω → Λ}

def varied (a₀ : Contact Λ δ) (o : Ω → Λ) (T : Ω → Op) (a b : I) :=
  entry a₀ o T (e a) (e b)

omit [MeasurableSpace Ω] in
theorem varied_decompose (p : Seed.Cover w) (a b : I) :
    varied a₀ o T a b = tiles (fun i j => entry a₀ o T (slice p i (e a)) (slice p j (e b))) := by
  ext1 z
  let Y : Op := 1-a₀.G (o z)*a₀.b.V (o z)
  have heq (f g : H) : entry a₀ o T f g z = ⟪Y f,T z (Y g)⟫_ℂ := rfl
  simp only [tiles,Finset.sum_apply,varied,heq,← inner_sum,← map_sum,slice_sum,← sum_inner]

/-- The factor 3 is the disjoint list of positions of the derivative in the third cumulant. -/
theorem fixed_read (ha : 0 < A) (hd : 0 ≤ D)
    (ht : 0 < t) (hw : 0 < w) (hu : w ≤ 1) (hl : 0 < L)
    (hs : FixedIndep P obs (L*w))
    (h₁ : ∀ {x y f g}, Probe w x f → Probe w y g →
      FixedCell P obs (entry a₀ o T f g) x y (w^2*A) (L*w) t ∧
      RMS P (entry a₀ o T f g) (w^2*D))
    (h₂ : ∀ {x y f g}, Probe w x f → Probe w y g →
      FixedCell P obs (slab V f g) x y (w^2*A) (L*w) t) :
    (∀ i j, InFourth P (varied a₀ o T i j)) ∧
    Price (w^2) (3*fixedCost A D L t w) (assembled P V (varied a₀ o T)) := by
  obtain ⟨p⟩ := Seed.cover hw
  have hc := mode_probe hw p
  have hn := fixed_cost_nn (L:=L) (w:=w) ha.le hd ht.le
  constructor
  · intro i j
    rw [varied_decompose p]
    exact tiles_finite fun k l => (h₁ (hc k i) (hc l j)).1.moment.finite
  have hslot (a b c d r u : I) :
      ‖τ₃ μ (varied a₀ o T a b) (note V c d) (note V r u)‖ ≤ fixedCost A D L t w*w^2 := by
    rw [varied_decompose p,decompose p V c d,decompose p V r u]
    exact fixed_sum (p:=p)
      (fun i j => (h₁ (hc i a) (hc j b)).1)
      (fun i j => h₂ (hc i c) (hc j d))
      (fun i j => h₂ (hc i r) (hc j u))
      (fun i j => (h₁ (hc i a) (hc j b)).2) ha hd ht hw hu hl hs
  refine ⟨by positivity,by positivity,fun k => ?_⟩
  have he : w^2 ≤ Tangent.Cubic.weight (w^2) k :=
    Tangent.Cubic.warm_small (sq_nonneg _) k
  unfold assembled
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hslot _ _ _ _ _ _) (hslot _ _ _ _ _ _)))
    (hslot _ _ _ _ _ _)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by positivity))


end Residual
end Critical.Trajectory.FirstContact.Outer
