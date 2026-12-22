import Critical.SamplingPhysical
import Critical.ScoreNoiseJointLaw

/-! The density on the translated path recovers the *joint*
distribution of all three data, including the reference tape. -/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Shield Shield.Method
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ : ℝ} {s : Setup β} {m : Method s} {r : Mesh s N τ} {j : ℕ}
  {q : Parameters} (b : Replay q m r j)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar


abbrev Reader (Ω : Type) (k : ℕ) := External.Tape (Draw k) Ω × ℝ

def observe {k : ℕ} (f : Tape j × ℝ → Tape j) (u : Reader Ω k) : Experiment j k :=
  reconstruct j f (b.readJoint Prod.snd W u)

theorem observe_measurable {k : ℕ} {f : Tape j × ℝ → Tape j} (hf : Measurable f) :
    Measurable (b.observe W (k := k) f) :=
  (reconstruct_measurable j hf).comp (b.measurable_readJoint Prod.snd measurable_snd W)

def precision (z : UnitTorus) (R w : ℝ) :=
  ((‖direction z R w‖^2)⁻¹).toNNReal

theorem experiment (hw : 0 < w) (hr : 0 < R)
    (he : b.profile = φ.coordinateProfile b.i.positive (direction z R w))
    (hv : precision z R w ≠ 0) :
    let k := (r.tiles j).n
    let μ := Method.drawLaw W φ b.i z k hp R w
    let d := b.process μ Prod.snd measurable_snd W hv
    ∃ f : Tape j × ℝ → Tape j, Measurable f ∧
      d.ν.map (b.observe W (k := k) f) = m.pairLaw W φ b.i r j t q.N p₀ := by
  intro k μ d
  obtain ⟨f,hf,h⟩ := m.reconstruction W φ b.i r j t hp z hw hr q.N
  refine ⟨f,hf,?_⟩
  let g := reconstruct j (k := k) f
  have hg : Measurable g := reconstruct_measurable j hf
  let F : Draw k → FieldSample := Prod.snd
  have hl := b.joint_tape_law μ F measurable_snd W hv
  change d.ν.map (g ∘ b.readJoint F W) = _
  rw [← Measure.map_map hg (b.measurable_readJoint F measurable_snd W),hl,
    Measure.map_map hg (b.measurable_originalJoint F measurable_snd W)]
  refine Eq.trans ?_ h
  apply congrArg (fun v => ((μ.prod (Seed.product P : Measure (ℕ → Ω))).prod
    (gaussianReal 0 (precision z R w))).map v)
  funext u
  change reconstruct j f (u.1.1,m.splice W r j
    (F u.1.1 + (u.2:ℂ) • b.profile,u.1.2)) = _
  rw [he]
  rfl

end Critical.ScoreNoise.Replay
