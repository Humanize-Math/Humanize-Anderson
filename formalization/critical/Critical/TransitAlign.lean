import Critical.TransitHold

noncomputable section
namespace Critical.Trajectory.Chart
open Set PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal Interval
local instance transitAlignInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

namespace Match

def Solves (F : ℝ → ℝ) (D y x : ℝ) : Prop := |x| ≤ D ∧ F x = y

def Forward (F : ℝ → ℝ) (D y c x : ℝ) : Prop :=
  Solves F D y x ∧ 0 ≤ (F c-y)*(x-c)

def First (F : ℝ → ℝ) (D y c x : ℝ) : Prop :=
  Forward F D y c x ∧ ∀ z, Forward F D y c z → |x-c| ≤ |z-c|

open Classical in
def shoot (F : ℝ → ℝ) (D y c : ℝ) : ℝ :=
  if h : ∃ x, First F D y c x then h.choose
  else if g : ∃ x, Solves F D y x then g.choose else c

variable {F : ℝ → ℝ} {D y c : ℝ}

theorem first (h : ∃ x, First F D y c x) : First F D y c (shoot F D y c) := by
  rw [shoot,dif_pos h]
  exact h.choose_spec

theorem solved (h : ∃ x, Solves F D y x) : Solves F D y (shoot F D y c) := by
  by_cases hh : ∃ x, First F D y c x
  · exact (first hh).1.1
  rw [shoot,dif_neg hh,dif_pos h]
  exact h.choose_spec

theorem bound (F : ℝ → ℝ) (y : ℝ) (hc : |c| ≤ D) : |shoot F D y c| ≤ D := by
  by_cases h : ∃ x, Solves F D y x
  · exact (solved h).1
  have hh : ¬∃ x, First F D y c x := fun ⟨x,hx⟩ => h ⟨x,hx.1.1⟩
  rwa [shoot,dif_neg hh,dif_neg h]

end Match

def alongMean (j : ℕ) (z : Record.Box) : ℝ → ℝ :=
  let b := q.point j z
  q.physicalMean φ W d B s m (q.radialChoice d B s) j b.i b.G

def Same (j : ℕ) (p z : Record.Box) : Prop :=
  (q.point j p).i = (q.point j z).i ∧ (q.point j p).G = (q.point j z).G

open Classical in
/-- On the same operator family use the first mass itself. In the case
of different data, select the closest forward zero of the difference
when it exists. This choice is independent of the two generating paths. -/
def align (j : ℕ) (p z : Record.Box) : ℝ :=
  if q.Same j p z then (q.point j p).c
  else Match.shoot (q.alongMean φ W d B s m j z) (q.L*Real.exp (2*scale j))
    (q.localMean φ W d B s m j p) (q.point j z).c

variable (j : ℕ) (p z : Record.Box)

theorem align_bound :
    |q.align φ W d B s m j p z| ≤ q.L*Real.exp (2*scale j) := by
  rw [align]
  split
  · exact (q.point j p).mass
  exact Match.bound _ _ (q.point j z).mass

theorem align_same (hi : (q.point j p).i = (q.point j z).i)
    (hG : (q.point j p).G = (q.point j z).G) :
    q.align φ W d B s m j p z = (q.point j p).c := by
  rw [align,if_pos (show q.Same j p z from ⟨hi,hG⟩)]

theorem align_exact (h : ∃ x : ℝ, |x| ≤ q.L*Real.exp (2*scale j) ∧
    q.alongMean φ W d B s m j z x = q.localMean φ W d B s m j p) :
    q.physicalMean φ W d B s m (q.radialChoice d B s) j (q.point j z).i (q.point j z).G
      (q.align φ W d B s m j p z) = q.localMean φ W d B s m j p := by
  by_cases he : q.Same j p z
  · rw [q.align_same φ W d B s m j p z he.1 he.2,←he.1,←he.2]
    rfl
  rw [align,if_neg he]
  exact (Match.solved (c := (q.point j z).c) (F := q.alongMean φ W d B s m j z) h).2

end Critical.Trajectory.Chart
