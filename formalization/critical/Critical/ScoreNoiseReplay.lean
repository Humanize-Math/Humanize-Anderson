import Critical.ScoreNoiseClip
import Critical.ScoreNoiseMesh
import Critical.LocalRefreshSample

/-!
# A fixed-mask program built from the actual mesh

Each previous insertion is reconstructed directly from the decoded
coordinates. Neither its operator nor its dependence on the history is
an input of the program. The only variable not held fixed is the initial
field along the localized affine line.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Seed TopologicalSpace
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 690000

abbrev Code (k : ℕ) := Fin k → ℕ → ℝ

def sliceCode {n : ℕ} (x : Code n) (k : ℕ) (hk : k ≤ n) : Code k :=
  fun i => x (i.castLE hk)

theorem measurable_sliceCode {n k : ℕ} (hk : k ≤ n) : Measurable (fun x : Code n => sliceCode x k hk) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i.castLE hk)

def decoded (q : Parameters) (t : ℝ) (x : ℕ → ℝ) : C(UnitTorus,ℝ) :=
  decode (fun i => q.N⁻¹*t*x i)

theorem measurable_decoded (q : Parameters) (t : ℝ) : Measurable (decoded q t) :=
  decode_measurable.comp (measurable_pi_lambda _ fun i =>
    measurable_const.mul (measurable_pi_apply i))

def painted (q : Parameters) (t : ℝ) (x : ℕ → ℝ) : C(UnitTorus,ℝ) :=
  ⟨fun y => ψ (decoded q t x y),ψ_smooth.continuous.comp (decoded q t x).continuous⟩

theorem measurable_painted (q : Parameters) (t : ℝ) : Measurable (painted q t) := by
  apply Shield.measurable_field
  intro y
  exact ψ_smooth.continuous.measurable.comp
    ((continuous_eval_const y).measurable.comp (measurable_decoded q t))

variable {β N τ : ℝ} {s : Setup β}

def codePaint (q : Parameters) (r : Mesh s N τ) (n : ℕ) : Paint (Code n) where
  m k := if hk : k < n then fun x => painted q (r.t (k+1)) (x ⟨k,hk⟩) else 0
  meas k := by
    split
    · exact (measurable_painted q _).comp (measurable_pi_apply _)
    · exact measurable_const
  range k x y := by
    split
    · exact ψ_range _
    · exact ⟨le_rfl,zero_le_one⟩

structure Replay (q : Parameters) (m : Method s) (r : Mesh s N τ) (j : ℕ) where
  i : Cutoff
  B : ℝ
  c : ℝ
  d : Kinetic
  a : RealAxis.HeatSymbol
  rest : FieldSample
  profile : FieldSample
  center : UnitTorus
  radius : ℝ
  localized : ∀ y, radius ≤ dist y center → profile y = 0
  size : ∀ y, |coupling i.strength i.ε * (profile y).re| ≤ q.operatorRate
  probes : ∀ k ≤ j, ∀ i y, ‖(m.probes (Real.sqrt (r.t (k+1)))).p i y‖ ≤ 1
  reach : ∀ k ≤ j, radius + max (m.width.B*Real.sqrt (r.t (k+1)))
    (m.C*q.N*Real.sqrt (r.t (k+1))) ≤ q.reach
  threshold : q.H = m.H
  cutoff : q.d = 10*s.δ

namespace Replay
variable {q : Parameters} {r : Mesh s N τ} {m : Method s} {j : ℕ} (b : Replay q m r j)

def field (t : ℝ) := b.rest + (t : ℂ) • b.profile
def bare (t : ℝ) := initialEffectivePotential b.B b.i.strength b.i.ε (b.c-1) (b.field t)

def zero (n : ℕ) : Sample (Code n) where
  ref := b.d
  V _ := 0
  meas _ := measurable_const
  symm _ _ _ := by simp

def staged (n k : ℕ) : CutLayer (Code n) (r.tiles k).n :=
  ((codePaint q r n).flow r q.pos).layer (b.zero n) k

def previous (k : ℕ) : Frozen q (Code k) where
  ref := b.d
  previous := (b.staged k k).start.V
  symmetric := (b.staged k k).start.symm
  measurable := (b.staged k k).start.meas
  rest _ := b.rest
  field := measurable_const
  profile := b.profile
  center := b.center
  radius := b.radius
  localized := b.localized
  i := b.i
  B := b.B
  mass := b.c-1
  size := b.size

def program : Program q ℕ (j+1) where
  ρ := m.d
  points := denseSeq UnitTorus
  stages k hk :=
    let w := Real.sqrt (r.t (k+1))
    (b.previous k).layer (m.probes w) (sensorRef s b.a) (r.pos (k+1))
      (m.width.B*w) (m.C*q.N*w) (b.probes k (by omega)) (b.reach k (by omega))

theorem time (k : ℕ) (hk : k < j+1) : (b.program.stages k hk).t = r.t (k+1) := rfl

def actual (k : ℕ) := m.staged b.i r b.B b.c b.d b.a q.pos j k

def actualMask (k : ℕ) (u : Tape j) :=
  ((m.replay r b.a j q.N).paint r q.pos (Method.base b.i b.B b.c b.d j)).m k u

private theorem correction {u : Tape j} {n k : ℕ} {x : Code n}
    (he : b.actualMask k u = (codePaint q r n).m k x)
    (v : Cells.Mask (r.tiles k).n) :
    (b.actual k).U v u = (b.staged n k).U v x := by
  let f := m.panel b.i r b.B b.c b.d b.a q.pos j k
  let g := ((codePaint q r n).masks r).cell k
  have hm : f.m u = g.m x := he
  have hh : f.K v u = g.K v x := by
    simp only [CellsData.K,hm]
    all_goals rfl
  exact congrArg (Screen.correction s.M (r.t (k+1)) (b.actual k).Φ) hh

theorem before {u : Tape j} {n : ℕ} {x : Code n} {t : ℝ} (hu : u 0 = b.field t)
    (k : ℕ) (hh : ∀ l < k, b.actualMask l u = (codePaint q r n).m l x) :
    (b.actual k).start.V u = (b.staged n k).start.V x - b.bare t := by
  induction k with
  | zero =>
    change -initialEffectivePotential b.B b.i.strength b.i.ε (b.c-1) (u 0) = 0 - b.bare t
    rw [hu,zero_sub]
    rfl
  | succ k ih =>
    have he := b.correction (hh k (by omega)) (fun _ => true)
    change (b.actual k).start.V u + (b.actual k).U (fun _ => true) u =
      (b.staged n k).start.V x + (b.staged n k).U (fun _ => true) x - b.bare t
    rw [ih (fun l hl => hh l (by omega)),he,sub_add_eq_add_sub]

theorem prior {u : Tape j} {k : ℕ} {x : Code k} {t : ℝ} (hu : u 0 = b.field t)
    (hh : ∀ l < k, b.actualMask l u = (codePaint q r k).m l x) :
    (b.actual k).start.A u = (b.previous k).sample.A (x,t) := by
  have href : (b.actual k).start.ref = b.d :=
    (m.replay r b.a j q.N).principal r q.pos (Method.base b.i b.B b.c b.d j) k
  rw [Sample.A,Sample.A,href,b.before hu k hh]
  rfl

def correctionAt (x : Code (j+1)) (v : Cells.Mask (r.tiles j).n) :=
  ((b.staged (j+1) j).sample v).V x

theorem final_potential {u : Tape j} {x : Code (j+1)} {t : ℝ} (hu : u 0 = b.field t)
    (hh : ∀ l ≤ j, b.actualMask l u = (codePaint q r (j+1)).m l x)
    (v : Cells.Mask (r.tiles j).n) :
    ((b.actual j).sample v).V u = b.correctionAt x v - b.bare t := by
  change (b.actual j).start.V u + (b.actual j).U v u =
    (b.staged (j+1) j).start.V x + (b.staged (j+1) j).U v x - b.bare t
  rw [b.before hu j (fun l hl => hh l hl.le),b.correction (hh j le_rfl) v,sub_add_eq_add_sub]

end Replay
end Critical.ScoreNoise
