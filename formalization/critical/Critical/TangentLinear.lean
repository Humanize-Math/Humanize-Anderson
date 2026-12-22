import Critical.TangentDecay
import Critical.Transport

/-! The three terminal conditions determine the three free initial
coordinates. Only the terminal map is required to be linear. All
moment norms may depend nonlinearly on the direction. -/
noncomputable section
namespace Critical.Tangent

abbrev Triple := ℝ × ℝ × ℝ

def Series.ends (s : Series) (j : ℕ) : Triple := (s.m j,s.z j,s.v j)

theorem terminal_iff {p : Budget} {s : Series} :
    Terminal p s ↔ s.ends p.J = 0 := by
  constructor
  · intro h
    simp [Series.ends,h.m,h.z,h.v]
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg (fun x : Triple => x.2.1) h,
      congrArg (fun x : Triple => x.2.2) h⟩

structure Trial (p : Budget) (M : ℝ) where
  series : ℝ → Triple → Series
  terminal : (ℝ × Triple) →ₗ[ℝ] Triple
  ends : ∀ l x, terminal (l,x) = (series l x).ends p.J
  chain : ∀ l x, Blocks p (series l x) (|l| * M) x.1 x.2.1 x.2.2

namespace Trial
variable {p : Budget} {M : ℝ} (t : Trial p M)

def last : Triple →ₗ[ℝ] Triple :=
  t.terminal.comp (LinearMap.inr ℝ ℝ Triple)

theorem injective : Function.Injective t.last := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have he : Terminal p (t.series 0 x) := terminal_iff.mpr ((t.ends 0 x).symm.trans hx)
  obtain ⟨h₁,h₂,h₃⟩ := (t.chain 0 x).trivial he (by simp)
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem solvable (l : ℝ) : ∃! x, Terminal p (t.series l x) := by
  have hh : Function.Surjective t.last := LinearMap.injective_iff_surjective.mp t.injective
  obtain ⟨x,hx⟩ := hh (-t.terminal (l,0))
  have he (y : Triple) : Terminal p (t.series l y) ↔ t.last y = -t.terminal (l,0) := by
    rw [terminal_iff,← t.ends,← add_eq_zero_iff_eq_neg]
    change t.terminal (l,y) = 0 ↔ t.terminal (0,y) + t.terminal (l,0) = 0
    rw [← map_add]
    simp
  exact ⟨x,(he x).mpr hx,fun y hy => t.injective (((he y).mp hy).trans hx.symm)⟩

def choice (l : ℝ) := Classical.choose (t.solvable l).exists

theorem solved (l : ℝ) : Terminal p (t.series l (t.choice l)) :=
  Classical.choose_spec (t.solvable l).exists

theorem control :
    let x := t.choice 1
    expense x.1 x.2.1 x.2.2 ≤ 184*(1+p.C)*p.A*p.g*M ∧
    |x.2.1| ≤ (220+92*p.C)*p.A^2*p.g^2*(4*(1+p.C)*M) ∧
    ∀ i ≤ p.J, (t.series 1 x).D i ≤ 4*(1+p.C)*M*p.W i := by
  let h := t.chain 1 (t.choice 1)
  have he := t.solved 1
  simpa only [abs_one,one_mul] using
    And.intro (h.all_coordinates he) (And.intro (h.clock_coordinate he) (h.decay he))

end Trial
end Critical.Tangent
