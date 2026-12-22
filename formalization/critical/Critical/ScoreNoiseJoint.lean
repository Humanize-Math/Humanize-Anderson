import Critical.ScoreNoiseUndo
import Critical.ScoreNoiseBundle

/-!
# A jointly measurable family of mask processes

Allow the orthogonal remainder of the field to depend on arbitrary
external data. The same data are available before every observation.
We keep the same deterministic bound on the derivative norm.
-/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory ProbabilityTheory Modes Readout Shield Seed TopologicalSpace
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

variable {T Y : Type} [MeasurableSpace T] [MeasurableSpace Y]
  {P : ProbabilityMeasure T} {v : ℝ≥0}
  {β N τ : ℝ} {s : Setup β} {q : Parameters} {r : Mesh s N τ} {m : Method s}
  {j : ℕ} (b : Replay q m r j)
  (μ : Measure Y) [IsProbabilityMeasure μ] (F : Y → FieldSample) (hF : Measurable F)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T)) (hv : v ≠ 0)

def withRest (f : FieldSample) : Replay q m r j := {b with rest := f}

def frozenFamily (k : ℕ) : Frozen q (Y × Code k) where
  ref := b.d
  previous x := (b.staged k k).start.V x.2
  symmetric x := (b.staged k k).start.symm x.2
  measurable u := ((b.staged k k).start.meas u).comp measurable_snd
  rest x := F x.1
  field := hF.comp measurable_fst
  profile := b.profile
  center := b.center
  radius := b.radius
  localized := b.localized
  i := b.i
  B := b.B
  mass := b.c-1
  size := b.size

def family (k : ℕ) (hk : k < j+1) : Layer q (Y × Code k) :=
  let w := Real.sqrt (r.t (k+1))
  (b.frozenFamily F hF k).layer (m.probes w) (Method.sensorRef s b.a) (r.pos (k+1))
    (m.width.B*w) (m.C*q.N*w) (b.probes k (by omega)) (b.reach k (by omega))

def paths (y : Y) := ((b.withRest (F y)).program.protocol.line W)

private def observation (k : ℕ) (z : (Y × (Fin k → T)) × ℝ) : (Y × Code k) × ℝ :=
  let p := b.program.protocol
  ((z.1.1,(p.collect W k (z.1.2,z.2)).1),z.2)

private theorem observed (k : ℕ) : Measurable (b.observation (Y := Y) W k) :=
  (measurable_fst.fst.prodMk ((b.program.protocol.measurable_collect W k).comp
    (measurable_fst.snd.prodMk measurable_snd)).fst).prodMk measurable_snd

private theorem agree {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (l : Layer q U) (l' : Layer q V) (x : U) (y : V) (t : ℝ)
    (ht : l.t = l'.t) (hf : ∀ s, l.signal.F (x,s) = l'.signal.F (y,s)) :
    l.shift.vector (x,t) = l'.shift.vector (y,t) ∧
      l.tangent.vector (x,t) = l'.tangent.vector (y,t) := by
  have he (s z) : l.shift.val (x,s) z = l'.shift.val (y,s) z := by
    change q.N/l.t * l.signal.F (x,s) z = q.N/l'.t * l'.signal.F (y,s) z
    rw [ht,hf]
  constructor
  · apply Lp.ext
    exact (l.shift.coe (x,t)).trans
      ((Filter.EventuallyEq.of_eq (funext (he t))).trans (l'.shift.coe (y,t)).symm)
  · apply Lp.ext
    refine (l.tangent.coe (x,t)).trans (Filter.EventuallyEq.trans ?_
      (l'.tangent.coe (y,t)).symm)
    apply Filter.EventuallyEq.of_eq
    funext z
    change velocity q.slope (fun s => l.shift.val (x,s) z) t =
      velocity q.slope (fun s => l'.shift.val (y,s) z) t
    rw [show (fun s => l.shift.val (x,s) z) = (fun s => l'.shift.val (y,s) z)
      from funext (fun s => he s z)]

private theorem compare (k : ℕ) (hk : k < j+1) (z : (Y × (Fin k → T)) × ℝ) :
    (b.paths F W z.1.1).m k (z.1.2,z.2) =
      (b.family F hF k hk).shift.vector (b.observation W k z) ∧
    (b.paths F W z.1.1).h k (z.1.2,z.2) =
      (b.family F hF k hk).tangent.vector (b.observation W k z) := by
  let l := (b.withRest (F z.1.1)).program.stages k hk
  let x := (b.program.protocol.collect W k (z.1.2,z.2)).1
  have he : ∀ t, l.signal.F (x,t) = (b.family F hF k hk).signal.F ((z.1.1,x),t) := by
    intro t
    rfl
  have h := agree l (b.family F hF k hk) x (z.1.1,x) z.2 rfl he
  simp only [paths,Protocol.line,Function.comp_apply,Program.protocol,dif_pos hk]
  exact h

include hF in
theorem measurable_m (k : ℕ) (hk : k < j+1) :
    Measurable (fun z : (Y × (Fin k → T)) × ℝ => (b.paths F W z.1.1).m k (z.1.2,z.2)) := by
  have he : (fun z : (Y × (Fin k → T)) × ℝ => (b.paths F W z.1.1).m k (z.1.2,z.2)) =
      (b.family F hF k hk).shift.vector ∘ b.observation W k := by
    exact funext fun z => (b.compare F hF W k hk z).1
  rw [he]
  exact (b.family F hF k hk).shift.measurable.comp (b.observed W k)

include hF in
theorem measurable_h (k : ℕ) (hk : k < j+1) :
    Measurable (fun z : (Y × (Fin k → T)) × ℝ => (b.paths F W z.1.1).h k (z.1.2,z.2)) := by
  have he : (fun z : (Y × (Fin k → T)) × ℝ => (b.paths F W z.1.1).h k (z.1.2,z.2)) =
      (b.family F hF k hk).tangent.vector ∘ b.observation W k := by
    exact funext fun z => (b.compare F hF W k hk z).2
  rw [he]
  exact (b.family F hF k hk).tangent.measurable.comp (b.observed W k)

def process :
    Process (μ.prod (Seed.product P : Measure (ℕ → T))) W v (j+1) q.rms :=
  External.bundle μ W hv (b.paths F W) (b.measurable_m F hF W) (b.measurable_h F hF W)

theorem regular : (b.process μ F hF W hv).Regular :=
  External.bundle_regular μ W hv (b.paths F W) (b.measurable_m F hF W) (b.measurable_h F hF W)

end Critical.ScoreNoise.Replay
