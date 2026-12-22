import Critical.SamplingNoise
import Critical.ScoreNoiseJointLine
import Critical.CollarSite

/-! Reconstruction affects the auxiliary reference only. The source
along the observed path has the prescribed displacement and every
previous mask stays fixed on a good segment. -/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Shield Shield.Method
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 99000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ : ℝ} {s : Setup β} {m : Method s} {r : Mesh s N τ} {j : ℕ}
  {q : Parameters} (b : Replay q m r j)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar



omit [MeasurableSpace Ω] in
private theorem lifted {k : ℕ} (H : Reader Ω k → Draw k × Tape j)
    (f : Tape j × ℝ → Tape j) (u : Reader Ω k) :
    (reconstruct j f (H u)).2.1 = (H u).2 ∧
    (reconstruct j f (H u)).1 = (H u).1.1.1 := ⟨rfl,rfl⟩

private theorem fixed {k : ℕ} (u : Reader Ω k) :
    (b.readJoint Prod.snd W u : Draw k × Tape j).1 = u.1.1 := rfl

theorem forward {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : b.a = matrixHeat G hG) (hg : b.d.D = (matrixKinetic G hG).D)
    (hk : Seed.Principal b.d) (fit : Fits s N q.N m.width.B) (good : s.Good N q.N)
    (hj : j < r.k) (hd : q.δ/2 ≤ 10*s.δ)
    (hb : 0 < b.B) (hc : τ*(|b.c-1| + b.B/b.i.ε^2) ≤ 1/8)
    {h : ℝ} (hh : q.rate*r.t (j+1)*(q.operatorRate*h) ≤ 1/32)
    (he : b.profile = φ.coordinateProfile b.i.positive (direction z R w))
    (f : Tape j × ℝ → Tape j) (u : Reader Ω (r.tiles j).n)
    (hv : Clear b.i (b.B/2) ((b.observe W f u).2.1 0))
    (hs : ∀ k ≤ j, ‖jitter r j q.N k (b.observe W f u).2.1‖ ≤ 1/32) :
    m.Straight b.i r b.B b.c b.d b.a q.pos j φ z R w u.2 h
      (fun v => b.observe W f (u.1,v)) := by
  cases u with
  | mk y t =>
    let F : Reader Ω (r.tiles j).n → Draw (r.tiles j).n × Tape j := b.readJoint Prod.snd W
    have H (v : ℝ) :
        (b.observe W f (y,v)).2.1 = (F (y,v)).2 ∧
        (b.observe W f (y,v)).1 = y.1.1.1 := by
      have hh' : (F (y,v)).1 = y.1 := b.fixed W (y,v)
      change (reconstruct j f (F (y,v))).2.1 = _ ∧ (reconstruct j f (F (y,v))).1 = _
      exact ⟨(lifted F f (y,v)).1,(lifted F f (y,v)).2.trans (congrArg (fun z => z.1.1) hh')⟩
    rw [(H t).1] at hs
    have h₀ (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) h) :
        m.Preserves b.i r b.B b.c b.d b.a q.pos j (F (y,t)).2 (F (y,t+x)).2 ∧
          (F (y,t+x)).2 0 = (F (y,t)).2 0 + (x:ℂ) • b.profile :=
      b.joint_line (Y := Draw (r.tiles j).n) Prod.snd W hG ha hg hk fit good hj hd hb hc
        y t hs hh hx
    refine ⟨hv,fun x _ => (H (t+x)).2.trans (H t).2.symm,?_,?_⟩
    · intro v h'
      dsimp only
      rw [(H t).1,(H (t+v)).1]
      exact (h₀ v (Set.Ioc_subset_Icc_self h')).1
    · intro v h'
      dsimp only
      rw [(H t).1,(H (t+v)).1,← he]
      exact (h₀ v (Set.Ioc_subset_Icc_self h')).2

end Critical.ScoreNoise.Replay
