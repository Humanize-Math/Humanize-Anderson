import Critical.WardIdentity

/-! The real white-noise recurrence as an identity of complex
integrals on all subsets of the original labels. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Ward
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type} [DecidableEq J] {s : Finset J} {j : J}
  {F G H : J → Ω → ℂ} {A B D : Ω → ℂ}
variable {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
local notation "ν" => (P : Measure Ω)

def lift (v : RealTorusL2) (x : Ω) : ℂ := W.evaluate v x

theorem lift_int {U : Type} [Fintype U] (v : U → RealTorusL2) :
    Integrable (fun x => ∏ l, lift W (v l) x) ν :=
  integrable_prod_real_cast_of_moments (fun l => W.evaluate (v l))
    (fun l => W.measurable_evaluate (v l))
    (fun l => whiteNoise_terminal_abs_moment_integrable W (v l))

omit [DecidableEq J] in
theorem lift_plain (f : J → RealTorusL2) (s : Finset J) :
    Integrable (slots (lift W ∘ f) s) ν := by
  refine (lift_int W (fun l : s => f l.val)).congr ?_
  filter_upwards with x
  exact Finset.prod_attach s (fun j => lift W (f j) x)

omit [DecidableEq J] in
theorem lift_marked (v : RealTorusL2) (f : J → RealTorusL2) (s : Finset J) :
    Integrable (tested (lift W v) (lift W ∘ f) s) ν := by
  let g (l : Option s) := l.elim v (fun j => f j.val)
  refine (lift_int W g).congr ?_
  filter_upwards with x
  rw [Fintype.prod_option]
  exact congrArg (lift W v x * ·) (Finset.prod_attach s (fun j => lift W (f j) x))

theorem lift_identity [Fintype J] (v : RealTorusL2) (f : J → RealTorusL2) :
    Identity ν (lift W v) (lift W ∘ f) := by
  refine ⟨lift_plain W f,lift_marked W v f,?_⟩
  intro s
  have hh := congrArg Complex.ofReal (W.integral_marked_product v f s)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,← integral_complex_ofReal,
    Complex.ofReal_prod] at hh
  rw [show (∫ x, tested (lift W v) (lift W ∘ f) s x ∂ν) =
    (∫ x, (↑(W.evaluate v x) : ℂ)*∏ l ∈ s, (W.evaluate (f l) x : ℂ) ∂ν) by rfl,hh]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold summand
  have he : (∫ x, tested (lift W v) (lift W ∘ f) {l} x ∂ν) = (⟪v,f l⟫_ℝ : ℂ) := by
    simp only [tested,slots,Finset.prod_singleton,Function.comp_apply,lift,
      ← Complex.ofReal_mul,integral_complex_ofReal,W.integral_product_pair]
  rw [he]
  rfl

end Critical.Trajectory.FirstContact.Outer.Ward
