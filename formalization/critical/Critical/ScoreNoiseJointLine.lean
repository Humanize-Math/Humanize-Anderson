import Critical.ScoreNoiseJointLaw
import Critical.ScoreNoiseStable

/-!
# A fixed line in the joint experiment

The retained external coordinate does not move. A deterministic
microscopic clipping estimate supplies the gap on every reconstructed
tape, so no additional exceptional event is needed along the interval.
-/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {T Y : Type} [MeasurableSpace T]
  {P : ProbabilityMeasure T} {β N τ : ℝ} {s : Setup β}
  {q : Parameters} {r : Mesh s N τ} {m : Method s} {j : ℕ}
  (b : Replay q m r j)
  (F : Y → FieldSample)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

theorem gapped_bound {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : b.a = matrixHeat G hG) (hg : b.d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal b.d) (fit : Fits s N q.N m.width.B) (good : s.Good N q.N)
    (hj : j < r.k) (hd : q.δ/2 ≤ 10*s.δ)
    (hb : 0 < b.B) (hc : τ*(|b.c-1| + b.B/b.i.ε^2) ≤ 1/8)
    (u : Tape j) : b.Gapped u := by
  have h₀ : τ*‖(Method.base b.i b.B b.c b.d j).V u‖ ≤ 1/8 := by
    refine (mul_le_mul_of_nonneg_left ?_ ((r.pos 0).trans_eq r.start).le).trans hc
    change ‖-initialEffectivePotential b.B b.i.strength b.i.ε (b.c-1) (u 0)‖ ≤ _
    rw [norm_neg,add_comm |b.c-1|]
    exact initialEffectivePotential_norm_le hb.le _ _ _
  intro k hk v
  rw [actual,ha]
  have he := m.replay_gap b.i r b.B b.c b.d q.pos j hG fit hg hp good u h₀
    k (hk.trans_lt hj) v
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (r.pos _).le)
    (sq_nonneg _)).trans he

theorem joint_head (x : External.Tape Y T) (t u : ℝ) :
    (b.readJoint F W (x,t+u)).2 0 =
      (b.readJoint F W (x,t)).2 0 + (u:ℂ) • b.profile := by
  let e := b.withRest (F x.1)
  let p := e.program.protocol
  exact e.undo_head (p.fixed W (j+1) (x.2,t)).1 t u

theorem joint_line {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : b.a = matrixHeat G hG) (hg : b.d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal b.d) (fit : Fits s N q.N m.width.B) (good : s.Good N q.N)
    (hj : j < r.k) (hd : q.δ/2 ≤ 10*s.δ)
    (hb : 0 < b.B) (hc : τ*(|b.c-1| + b.B/b.i.ε^2) ≤ 1/8)
    (x : External.Tape Y T) (t : ℝ)
    (hs : ∀ k ≤ j, ‖jitter r j q.N k (b.readJoint F W (x,t)).2‖ ≤ 1/32)
    {h u : ℝ} (hh : q.rate*r.t (j+1)*(q.operatorRate*h) ≤ 1/32)
    (hu : u ∈ Set.Icc (0:ℝ) h) :
    m.Preserves b.i r b.B b.c b.d b.a q.pos j
      (b.readJoint F W (x,t)).2 (b.readJoint F W (x,t+u)).2 ∧
      (b.readJoint F W (x,t+u)).2 0 =
        (b.readJoint F W (x,t)).2 0 + (u:ℂ) • b.profile := by
  let e := b.withRest (F x.1)
  let p := e.program.protocol
  refine ⟨?_,b.joint_head F W x t u⟩
  exact e.preserves_interval hj (e.gapped_bound hG ha hg hp fit good hj hd hb hc)
    (p.fixed W (j+1) (x.2,t)).1 t hs hh hu

end Critical.ScoreNoise.Replay
