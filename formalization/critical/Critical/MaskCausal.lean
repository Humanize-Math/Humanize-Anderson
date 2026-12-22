import Critical.SeedPaint

/-! A rule may inspect the entire input operator, including the
corrections chosen at earlier radii. Solving this recursion constructs
the continuous random amplitude of every layer at once. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Seed
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 120000

structure Rule (Z : Type) [MeasurableSpace Z] where
  m : ℕ → Sample Z → Z → C(UnitTorus, ℝ)
  meas : ∀ j d, @Measurable _ _ _ (borel _) (m j d)
  range : ∀ j d ω z, m j d ω z ∈ Set.Icc (0:ℝ) 1

namespace Rule
variable {Z : Type} [MeasurableSpace Z] {β τ N n : ℝ} {s : Setup β}
  (f : Rule Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z)

private def frozen (j : ℕ) (u : Sample Z) : Paint Z where
  m _ := f.m j u
  meas _ := f.meas j u
  range _ := f.range j u

def update (j : ℕ) (u : Sample Z) : Sample Z :=
  (((f.frozen j u).flow r hn).atStep j u).sample (fun _ => true)

def state : ℕ → Sample Z
  | 0 => d
  | j+1 => f.update r hn j (state j)

def paint : Paint Z where
  m j := f.m j (f.state r hn d j)
  meas j := f.meas j _
  range j := f.range j _

def flow := (f.paint r hn d).flow r hn

private def step (j : ℕ) (u : Sample Z) (c : CellsData Z (r.tiles j).n) : Sample Z :=
  let l : CutLayer Z (r.tiles j).n :=
    { start := u
      M := s.M
      t := r.t (j+1)
      σ := r.t (j+1)/n^2
      amplitude := s.nonneg
      time := r.pos _
      pos := div_pos (r.pos _) (sq_pos_of_pos hn)
      χ := (c.dose (r.pos (j+1))).χ
      measurable := (c.dose (r.pos (j+1))).measurable
      range := (c.dose (r.pos (j+1))).range
      K := (c.dose (r.pos (j+1))).K
      mask := (c.dose (r.pos (j+1))).mask
      empty := (c.dose (r.pos (j+1))).empty
      meas := (c.dose (r.pos (j+1))).meas }
  l.sample (fun _ => true)

private theorem next (p : Paint Z) (j : ℕ) (u : Sample Z) :
    ((p.flow r hn).atStep j u).sample (fun _ => true) =
      step r hn j u ((p.masks r).cell j) := rfl

theorem before (j : ℕ) : (f.flow r hn d).before d j = f.state r hn d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Flow.before,ih,state,update,flow,next,next]
    apply congrArg (step r hn j _)
    rfl

theorem equation (j : ℕ) :
    (f.paint r hn d).m j = f.m j (((f.flow r hn d).layer d j).start) := by
  change _ = f.m j ((f.flow r hn d).before d j)
  rw [before]
  rfl

theorem principal (j : ℕ) : ((f.flow r hn d).before d j).ref = d.ref := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem change (j : ℕ) (ω : Z) :
    (((f.flow r hn d).layer d j).full ω).K =
      Screen.multiplication (f.m j (((f.flow r hn d).layer d j).start) ω) := by
  rw [← f.equation]
  exact (f.paint r hn d).full r hn d j ω

end Rule
end Critical.Shield
