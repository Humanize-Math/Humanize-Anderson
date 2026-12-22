import Critical.AnnulusTube

/-! Simultaneous realizations at every measurable family of centers. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularMovingTubeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





variable {Γ : Type} [MeasurableSpace Γ] {S : Γ → Set UnitTorus}


variable {x y : UnitTorus} {R s : ℝ} {l : ℕ}


variable {c : Γ → UnitTorus}

theorem moving_ball (hc : Measurable c) (r : ℝ) :
    MeasurableSet {p : Γ × UnitTorus | p.2 ∈ ball (c p.1) r} := by
  exact measurableSet_lt (measurable_snd.dist (hc.comp measurable_fst)) measurable_const

theorem moving_region (n l : ℕ) (hc : Measurable c) (hR : 0 < R) :
    Moving (fun t => region n l (c t) hR) := by
  refine Window.moving (w:=fun t => tube n l (c t) R) (fun t => tube_open n l (c t) hR) ?_
  intro i
  by_cases hi : i.val ≤ l
  · simp only [tube,if_pos hi]
    exact moving_ball hc R
  · simp [tube,hi]

theorem moving_slot (i : Fin n) {f : Γ → RealTorusL2} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun t => oneSlot i (f t)) := by
  have hh : Measurable (fun t (j : Fin n) => if i = j then f t else 0) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : i = j
    · simpa only [if_pos h] using hf.measurable
    · simp only [if_neg h]; exact measurable_const
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Fin n => RealTorusL2)).comp_stronglyMeasurable
    hh.stronglyMeasurable

theorem moving_test (n : ℕ) (hc : Measurable c) (s : ℝ) :
    StronglyMeasurable (fun t => test n (c t) s) :=
  moving_slot _ (cell_moves (S:=fun t => ball (c t) (s/2)) (fun _ => measurableSet_ball)
    (moving_ball hc _))

structure GridPairs (Γ I : Type) [MeasurableSpace Γ] (A : ℝ) where
  active : Finset (I × I)
  weight : I → I → ℝ
  denom : I → ℝ
  level : I → ℕ
  cell : I → ℝ
  radius : I → ℝ
  center : I → Γ → UnitTorus
  measured : ∀ i, Measurable (center i)
  pos : ∀ i, 0 < cell i
  width : ∀ i, 0 < radius i
  apart : ∀ t, ∀ p ∈ active,
    radius p.1 + cell p.2 / 2 ≤ dist (center p.1 t) (center p.2 t)
  count : (active.card:ℝ) ≤ Real.exp (8*A)
  coeff : ∀ p ∈ active, |weight p.1 p.2/denom p.1| ≤ Real.exp (4*A)

namespace GridPairs
variable {I : Type} {A : ℝ} (g : GridPairs Γ I A)

def stencil (n : ℕ) : Stencil Γ I (n+1) A where
  active := g.active
  weight := g.weight
  denom := g.denom
  region i t := region n (g.level i) (g.center i t) (g.width i)
  moving i := moving_region n _ (g.measured i) _
  h i t := test n (g.center i t) (g.cell i)
  measured i := moving_test n (g.measured i) (g.cell i)
  unit _ p _ := test_one n _ (g.pos p.2)
  perpendicular t p hp := perpendicular n _ _ (g.apart t p hp)
  count := g.count
  coeff := g.coeff

theorem after (n l : ℕ) (hl : ∀ p ∈ g.active, g.level p.1 < l) :
    ∀ t, ∀ p ∈ (g.stencil n).active,
      coord (n+1) l ((g.stencil n).h p.2 t) = 0 ∧
        ∀ u, coord (n+1) l ((g.stencil n).region p.1 t u) = 0 :=
  fun _ p hp => ⟨test_later n _ _ (lt_of_le_of_lt (Nat.zero_le _) (hl p hp)),
    region_later n _ _ (g.width p.1) (hl p hp)⟩

end GridPairs
end Critical.Tangent.Cylindrical.Local

