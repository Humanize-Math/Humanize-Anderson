import Critical.TangentVelocity

/-! Ten kinetic coordinates. Keep the final matrix itself as one of
the entries of the boundary map. Only its norm occurs in the estimates. -/
noncomputable section
namespace Critical.Tangent

set_option maxHeartbeats 650000

abbrev Data (E : Type*) := ℝ × ℝ × E

structure MatrixTrial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Budget) (M : ℝ) where
  series : ℝ → Data E → Series
  endpoint : (ℝ × Data E) →ₗ[ℝ] Data E
  mass : ∀ l x, (endpoint (l,x)).1 = (series l x).m p.J
  variance : ∀ l x, (endpoint (l,x)).2.1 = (series l x).v p.J
  kinetic : ∀ l x, ‖(endpoint (l,x)).2.2‖ = (series l x).z p.J
  chain : ∀ l x, Blocks p (series l x) (|l| * M) x.1 x.2.1 ‖x.2.2‖

namespace MatrixTrial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Budget} {M n : ℝ}

omit [FiniteDimensional ℝ E] in
theorem terminal (t : MatrixTrial E p M) (l : ℝ) (x : Data E)
    (h : t.endpoint (l,x) = 0) : Terminal p (t.series l x) :=
  ⟨by rw [← t.mass,h]; rfl,by rw [← t.kinetic,h,Prod.snd_zero,Prod.snd_zero,norm_zero],
    by rw [← t.variance,h]; rfl⟩

theorem solve (t : MatrixTrial E p M) (l : ℝ) : ∃! x, t.endpoint (l,x) = 0 := by
  let T := t.endpoint.comp (LinearMap.inr ℝ ℝ (Data E))
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := (t.chain 0 x).trivial (t.terminal 0 x hx) (by simp)
    exact Prod.ext h₁ (Prod.ext h₂ (norm_eq_zero.mp h₃))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi (-t.endpoint (l,0))
  have he (y : Data E) : t.endpoint (l,y) = t.endpoint (l,0)+T y := by
    change _ = t.endpoint (l,0) + t.endpoint (0,y)
    rw [← map_add]
    simp
  refine ⟨x,?_,?_⟩
  · change t.endpoint (l,x) = 0
    rw [he,hx,add_neg_cancel]
  intro y hy
  change t.endpoint (l,y) = 0 at hy
  rw [he] at hy
  exact hi ((eq_neg_of_add_eq_zero_right hy).trans hx.symm)

theorem direction (t : MatrixTrial E p (p.g*n^(-1/50:ℝ)))
    (hn : 1 ≤ n) (ha : p.A^10 ≤ n^(1/200:ℝ)) {flat d : ℝ}
    (hf : |flat + d*(p.g^2)^2| ≤ p.C*(p.g^2)^2*n^(-1/50:ℝ)) :
    ∃ x : Data E, t.endpoint (1,x) = 0 ∧
      |flat + p.g*x.2.1 + d*(p.g^2)^2| ≤ cost p.C*(p.g^2)^2*n^(-1/200:ℝ) ∧
      ‖x.2.2‖ ≤ 184*(1+p.C)*p.g^2*n^(-1/200:ℝ) ∧
      (t.series 1 x).D p.J ≤ 4*(1+p.C)*(p.g*n^(-1/50:ℝ))*p.W p.J := by
  obtain ⟨x,hx,_⟩ := t.solve 1
  refine ⟨x,hx,?_⟩
  have he := t.chain 1 x
  rw [abs_one,one_mul] at he
  simpa only [abs_norm] using he.velocity (t.terminal 1 x hx) hn ha hf

end MatrixTrial
end Critical.Tangent
