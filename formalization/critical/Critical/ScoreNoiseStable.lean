import Critical.ScoreNoiseUndo
import Critical.CollarTape
import Critical.LocalUpperPhysical

/-!
# Keeping all masks fixed during the displacement average

Holding the observation codes fixed changes the inverse auxiliary inputs
by at most the change of their smoothed scores. An anchor at half the
clipping threshold therefore controls a whole interval. The replay gap
on this interval follows from the actual microscopic truncation.
-/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Seed TopologicalSpace
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

variable {β N τ : ℝ} {s : Setup β} {q : Parameters} {r : Mesh s N τ} {m : Method s}
  {j : ℕ} (b : Replay q m r j)

theorem gapped {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : b.a = matrixHeat G hG) (hg : b.d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal b.d) (fit : Fits s N q.N m.width.B) (good : s.Good N q.N)
    (hj : j < r.k) (hd : q.δ/2 ≤ 10*s.δ)
    {L : ℝ} (ht : τ = micro L b.B b.i) (hl : 0 ≤ L) (hb : 0 < b.B)
    (hc : |b.c-1| ≤ L/b.i.ε^2) (u : Tape j) : b.Gapped u := by
  have h₀ : τ*‖(Method.base b.i b.B b.c b.d j).V u‖ ≤ 1/8 := by
    conv_lhs => lhs; rw [ht]
    exact Method.base_clipped b.i b.B b.c b.d j hl hb hc u
  intro k hk v
  rw [actual,ha]
  have he := m.replay_gap b.i r b.B b.c b.d q.pos j hG fit hg hp good u h₀
    k (hk.trans_lt hj) v
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (r.pos _).le)
    (sq_nonneg _)).trans he

theorem predict_diff (k : ℕ) (hk : k < j+1) (x : Code (j+1)) (t v : ℝ) (y : UnitTorus) :
    |b.predict k hk (x,t) y - b.predict k hk (x,v) y| ≤
      q.rate * r.t (k+1) * (q.operatorRate * |t-v|) := by
  let l := b.program.stages k hk
  let p := sliceCode x k hk.le
  apply l.signal.delta m.d l.sqrt_pos (p,t) (p,v) y
  intro z _
  have he := l.tests.cappedChoice_difference l.pre l.heat l.positive q.switch q.lip
    q.threshold q.tolerance q.gap l.small l.wide (p,t) (p,v) z (fun i => l.normalized i z)
  exact he.trans (mul_le_mul_of_nonneg_left (l.perturb p t v) (mul_nonneg q.rate_nonneg l.positive.le))

theorem residue_diff (hj : j < r.k) (k : ℕ) (hk : k < j+1) (x : Code (j+1)) (t u : ℝ) :
    ‖b.residue k hk (x,t+u) - b.residue k hk (x,t)‖ ≤
      q.rate * r.t (j+1) * (q.operatorRate * |u|) := by
  have hp : 0 ≤ q.operatorRate := (abs_nonneg _).trans (b.size 0)
  have ha := mul_nonneg hp (abs_nonneg u)
  have hl := r.increasing (show k+1 ≤ j+1 by omega) hj
  apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg q.rate_nonneg (r.pos _).le) ha)).mpr
  intro y
  have h := b.predict_diff k hk x t (t+u) y
  rw [show t-(t+u) = -u by ring,abs_neg] at h
  rw [residue,residue,sub_sub_sub_cancel_left,ContinuousMap.sub_apply,Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl q.rate_nonneg) ha)

theorem undo_head (x : Code (j+1)) (t u : ℝ) :
    b.undo (x,t+u) 0 = b.undo (x,t) 0 + (u:ℂ) • b.profile := by
  change b.rest + ((t+u : ℝ):ℂ) • b.profile = b.rest + (t:ℂ) • b.profile + (u:ℂ) • b.profile
  rw [Complex.ofReal_add,add_smul,add_assoc]

theorem preserves (hj : j < r.k) (hg : ∀ v, b.Gapped v) (x : Code (j+1)) (t u : ℝ)
    (hs : ∀ k ≤ j, ‖jitter r j q.N k (b.undo (x,t))‖ ≤ 1/32)
    (hu : q.rate*r.t (j+1)*(q.operatorRate*|u|) ≤ 1/32) :
    m.Preserves b.i r b.B b.c b.d b.a q.pos j (b.undo (x,t)) (b.undo (x,t+u)) := by
  have h₀ : Small (q := q) (r := r) (b.undo (x,t)) :=
    fun k hk => (hs k hk).trans (by norm_num)
  have h₁ : Small (q := q) (r := r) (b.undo (x,t+u)) := by
    intro k hk
    have h := hs k hk
    rw [(b.matches_undo _).aux k (by omega)] at h ⊢
    have hn (a b : C(UnitTorus,ℝ)) : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
      simpa only [sub_add_cancel] using norm_add_le (a-b) b
    exact (hn _ _).trans ((add_le_add
      ((b.residue_diff hj k (by omega) x t u).trans hu) h).trans (by norm_num))
  intro k hk
  exact ((b.matches_undo _).masks (hg _) h₁ k hk).trans
    ((b.matches_undo _).masks (hg _) h₀ k hk).symm

theorem preserves_interval (hj : j < r.k) (hg : ∀ v, b.Gapped v) (x : Code (j+1)) (t : ℝ)
    (hs : ∀ k ≤ j, ‖jitter r j q.N k (b.undo (x,t))‖ ≤ 1/32)
    {h u : ℝ} (hh : q.rate*r.t (j+1)*(q.operatorRate*h) ≤ 1/32)
    (hu : u ∈ Set.Icc (0:ℝ) h) :
    m.Preserves b.i r b.B b.c b.d b.a q.pos j (b.undo (x,t)) (b.undo (x,t+u)) := by
  apply b.preserves hj hg x t u hs
  rw [abs_of_nonneg hu.1]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu.2 ((abs_nonneg _).trans (b.size 0)))
    (mul_nonneg q.rate_nonneg (r.pos _).le)).trans hh

end Critical.ScoreNoise.Replay
