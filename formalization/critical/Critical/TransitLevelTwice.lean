import Critical.AlarmHalfRepeat
import Critical.TransitLevelScreen

/-! Reproduce the entire original mesh on the doubled scale. Even a
zero-length last step remains in the same position. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance transitLevelTwiceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}



def repeatAt (r : Mesh q.setup N τ) (h : M = 2*N) : Mesh q.half.setup M τ where
  k := r.k
  t := r.t
  start := r.start
  stop := by rw [h]; exact (twice r).stop
  pos := r.pos
  unit := r.unit
  step := r.step
  full := r.full
  count := by rw [h]; exact (twice r).count

open MeanPath
variable {R : ℝ}

theorem exact_screen (h : M = 2*N) (hk : r₁.k = s₁.k) (ht : r₁.t = s₁.t) :
    BelowLevel (physical W φ m L B N ρ c x hG hn r₁) P R ↔
      BelowLevel (physical W φ m.half L B M ρ c x hG hn s₁) P R := by
  subst M
  have he : s₁ = twice r₁ := by
    cases s₁
    dsimp at hk ht
    subst_vars
    rfl
  subst s₁
  have eq := same_height (m:=m) (W:=W) (φ:=φ) (P:=P) (hG:=hG)
    (hn:=hn) (r₁:=r₁) (x:=x) (c:=c)
  constructor
  · intro h
    refine ⟨fun i hi t ht => ?_,?_⟩
    · rw [← eq i t]
      exact h.bound i hi t ht
    · unfold terminalValue
      rw [← eq]
      exact h.final
  · intro h
    refine ⟨fun i hi t ht => ?_,?_⟩
    · rw [eq i t]
      exact h.bound i hi t ht
    · unfold terminalValue
      rw [eq]
      exact h.final

end Critical.Shield.Method.Half
