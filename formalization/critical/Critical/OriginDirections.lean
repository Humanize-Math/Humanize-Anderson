import Critical.OriginColumns

/-! Initial mean bounds from physical Fourier tests of the error.
The length column has the first contracted kernel subtracted.
Only differences are tested, to avoid taking an absolute mass. -/
noncomputable section
namespace Critical.Tangent.Origin
open PAM4D Lifts Match
set_option maxHeartbeats 370000
variable {a b g H K M : ℝ} {T : Readings MatrixData}
variable {S : Velocity MatrixData →ₗ[ℝ] (Grid 4 → ℝ)}
variable {Y : Grid 4 → ℝ}

structure Directions (F : Velocity MatrixData → ℝ)
    (S : Velocity MatrixData →ₗ[ℝ] (Grid 4 → ℝ)) (Y : Grid 4 → ℝ)
    (a b g H K : ℝ) : Prop extends InitialCost F where
  length : ShortTests (S (1,a,b,0) - Y) (H/2 - F (1,a,b,0))
  mass : ShortTests (S (0,1,0,0)) (K - F (0,1,0,0))
  noise : ShortTests (S (0,0,g,0)) (K - F (0,0,g,0))
  matrix : ∀ u, ShortTests (S (0,0,0,u) - TwoLoop.Physical.bowl (tensor u))
    (K*‖u‖ - F (0,0,0,u))

theorem Directions.mean (h : Directions (T.F 0) S Y a b g H K)
    (hs : ∀ x, T.z 0 x = project (S x))
    (hy : ShortTests Y (H/2)) :
    Columns (meanCost T) a b g H K := by
  refine ⟨mean_cost h.toInitialCost,?_,?_,?_,?_⟩
  · have hb := h.length.project
    rw [map_sub] at hb
    change ‖T.z 0 (1,a,b,0) - 0‖ + _ ≤ _
    rw [sub_zero,hs]
    have hz := norm_sub_norm_le (project (S (1,a,b,0))) (project Y)
    linarith only [hb,hy.project,hz]
  · change ‖T.z 0 (0,1,0,0) - 0‖ + _ ≤ _
    rw [sub_zero,hs]
    exact le_sub_iff_add_le.mp h.mass.project
  · change ‖T.z 0 (0,0,g,0) - 0‖ + _ ≤ _
    rw [sub_zero,hs]
    exact le_sub_iff_add_le.mp h.noise.project
  · intro u
    change ‖T.z 0 (0,0,0,u) - u‖ + _ ≤ _
    rw [hs]
    have hm := (h.matrix u).project
    rw [map_sub,exact_quadratic] at hm
    exact le_sub_iff_add_le.mp hm

theorem ShortTests.translate (h : ShortTests Y M) (c : ℝ) :
    ShortTests (fun k => Y k + c) M := by
  intro d hd
  rw [show 2*(Y 0 + c) - (Y d + c) - (Y (-d) + c) = 2*Y 0-Y d-Y (-d) by ring]
  exact h _ hd

theorem ShortTests.from_differences (h : ∀ d : Grid 4, TwoLoop.Return.Difference.Short d →
    |Y 0 - (Y d + Y (-d))/2| ≤ M/2) : ShortTests Y M := by
  intro d hd
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h d hd)]

end Critical.Tangent.Origin
