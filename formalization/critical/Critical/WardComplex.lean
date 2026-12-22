import Critical.WardReal

/-! The recurrence for arbitrary complex combinations of pairs
of real tests. No independence between the positions is needed. -/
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

theorem Identity.mix_mark (ha : Identity μ A F) (hb : Identity μ B F) :
    Identity μ (mix A B) F := by
  have he (s : Finset J) :
      tested (mix A B) F s = mix (tested A F s) (tested B F s) := by
    ext x : 1
    unfold tested mix
    ring
  have hi (s) := mix_integral (ha.marked s) (hb.marked s)
  refine ⟨ha.plain,fun s => by rw [he];exact (hi s).1,?_⟩
  intro s
  rw [he,(hi s).2,ha.ward,hb.ward,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold summand
  rw [he,(hi _).2]
  ring

def mixed (v w : RealTorusL2) := mix (lift W v) (lift W w)

def table (f g : J → RealTorusL2) (s : Finset J) (p : J → RealTorusL2) (l : J) :=
  if l ∈ s then mixed W (f l) (g l) else lift W (p l)

theorem table_identity [Fintype J] (v : RealTorusL2) (f g : J → RealTorusL2) (s : Finset J) :
    ∀ p : J → RealTorusL2, Identity ν (lift W v) (table W f g s p) := by
  induction s using Finset.induction_on with
  | empty =>
    intro p
    simpa only [table,Finset.not_mem_empty,if_false,Function.comp_def] using lift_identity W v p
  | @insert j s hj ih =>
    intro p
    let a := Function.update p j (f j)
    let b := Function.update p j (g j)
    refine Split.combine (j := j) ?_ (ih a) (ih b)
    constructor
    · simp [table,hj,mixed,a,b]
    intro l hl
    simp [table,hl,a,b]

theorem complex_identity [Fintype J] (v w : RealTorusL2) (f g : J → RealTorusL2) :
    Identity ν (mixed W v w) (fun l => mixed W (f l) (g l)) := by
  have he : table W f g Finset.univ f = (fun l => mixed W (f l) (g l)) := by
    funext l
    simp [table]
  rw [← he]
  exact (table_identity W v f g _ _).mix_mark (table_identity W w f g _ _)

end Critical.Trajectory.FirstContact.Outer.Ward
