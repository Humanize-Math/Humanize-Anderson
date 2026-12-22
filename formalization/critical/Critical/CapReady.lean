import Critical.CapHistory

/-!
For the deterministic midpoint all the sweeps reach their final
radius. The unclipped endpoint and every intermediate measurement
are controlled on each traversed interval. The transport of displaced
masses can use this stronger invariant.
-/
noncomputable section
namespace Critical.Trajectory.Plan
open PAM4D FixedMass MeasureTheory Filter Topology Set Shooting
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {p : Plan} {b : MassBox φ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {i : Cutoff}

def Ready (p : Plan) : Prop :=
  p.Safe p.base ∧ ∀ n ≤ p.k, ∃ (I : Interval) (r : Cap.Sweep p.B (p.F n) (points I)),
    p.base ∈ points I ∧ r.stop p.base = r.last ∧
    p.F n p.base = r.a (p.base,r.last) / r.q p.base ∧
    ∀ t ∈ r.I, |r.a (p.base,t)| < 5*p.B*r.q p.base

theorem Conditions.strips (c : p.Conditions) : Strips p.B p.F p.I p.k := by
  have hl := c.left.sign abs_one c.pos
  have hr := c.right.sign (by norm_num) c.pos
  exact Cap.strips c.pos ⟨c.ordered,c.first.continuous c.pos,by linarith only [hl,c.pos],
    by linarith only [hr,c.pos]⟩ c.next

theorem Conditions.inside (c : p.Conditions) (n : ℕ) (hn : n ≤ p.k) :
    p.base ∈ points (nested p.B p.F p.I n) := by
  have hs := c.strips
  have hm : p.base ∈ points (nested p.B p.F p.I p.k) := by
    have hu := (hs.admissible p.k le_rfl).band.ordered
    unfold base baseMass
    constructor <;> linarith only [hu]
  suffices h : ∀ l ≤ p.k, n ≤ l →
      points (nested p.B p.F p.I l) ⊆ points (nested p.B p.F p.I n) from
    h p.k le_rfl hn hm
  intro l
  induction l with
  | zero =>
    intro _ hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact Subset.rfl
  | succ l ih =>
    intro hl hnl
    rcases Nat.eq_or_lt_of_le hnl with rfl | h
    · exact Subset.rfl
    have hx := hs.admissible l (Nat.le_of_succ_le hl)
    rw [nested]
    exact ((hs.step l hl _ hx).reduce_spec c.pos).1.trans
      (ih (Nat.le_of_succ_le hl) (Nat.le_of_lt_succ h))

theorem History.ready (h : p.History b W i)
    (hs : 100*b.B ≤ b.value W i (b.ends i).1 ∧ 100*b.B ≤ -b.value W i (b.ends i).2) :
    p.Ready := by
  have hc := p.conditions b W i h.motion hs
  have hu := p.safe hc
  refine ⟨hu,fun n hn => ?_⟩
  have he : ∃ (I : Interval) (_ : Cap.Sweep p.B (p.F n) (points I)), p.base ∈ points I := by
    cases n with
    | zero => exact ⟨p.I,h.initial,hu.1⟩
    | succ l =>
      have hl := Nat.le_of_succ_le hn
      obtain ⟨r,-⟩ := h.step l hn _ (hc.strips.admissible l hl)
      exact ⟨_,r,hc.inside l hl⟩
  obtain ⟨I,r,hI⟩ := he
  obtain ⟨hr,hf⟩ := r.clipped hI hc.pos (hu.2 n hn)
  refine ⟨I,r,hI,hr,?_,r.interior hI hc.pos (hu.2 n hn)⟩
  rw [← hr]
  exact hf

end Critical.Trajectory.Plan
