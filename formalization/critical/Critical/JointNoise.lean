import Critical.JointDraw
import Critical.SamplingNoise

/-! The process on a Gaussian line samples the entire layer. Its
projection at the displaced site is the original pair experiment,
pointwise on the line. -/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Shield Shield.Method
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ : ℝ} {s : Setup β} {m : Method s} {r : Mesh s N τ} {j : ℕ}
  {q : Parameters} (b : Replay q m r j)
  (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar

theorem joint_experiment (hw : 0 < w) (hr : 0 < R)
    (he : b.profile = φ.coordinateProfile b.i.positive (direction z R w))
    (hv : precision z R w ≠ 0) :
    let k := (r.tiles j).n
    let μ := Method.drawLaw W φ b.i z k hp R w
    let d := b.process μ Prod.snd measurable_snd W hv
    ∃ (π : Reader Ω k → World j k) (f : Tape j × ℝ → Tape j),
      Measurable π ∧ Measurable f ∧ d.ν.map π = (m.world W φ b.i r j q.N hp).val ∧
      project t ∘ π = b.observe W f ∧
      d.ν.map (b.observe W (k := k) f) = m.pairLaw W φ b.i r j t q.N p₀ := by
  intro k μ d
  obtain ⟨f,hf,hs,hl⟩ := m.draw_world W φ b.i r j t hp z hw hr q.N
  let F : Draw k → FieldSample := Prod.snd
  let π := assemble f ∘ b.readJoint F W
  let g (x : Tape j × ℝ) := (f x).1
  have hg : Measurable g := hf.fst
  have hm := measurable_assemble hf
  have hπ : Measurable π := hm.comp (b.measurable_readJoint F measurable_snd W)
  have hpj : project t ∘ π = b.observe W g := by
    funext u
    let a := b.readJoint F W u
    change (a.1.1.1,(f (a.2,a.1.1.2)).2 t,(f (a.2,a.1.1.2)).1) =
      (a.1.1.1,a.2,g (a.2,a.1.1.2))
    rw [hs]
  have hw' : d.ν.map π = (m.world W φ b.i r j q.N hp).val := by
    have h := b.joint_tape_law μ F measurable_snd W hv
    unfold π
    rw [← Measure.map_map hm (b.measurable_readJoint F measurable_snd W),h,
      Measure.map_map hm (b.measurable_originalJoint F measurable_snd W)]
    refine Eq.trans ?_ hl
    apply congrArg (fun v => ((μ.prod (Seed.product P : Measure (ℕ → Ω))).prod
      (gaussianReal 0 (precision z R w))).map v)
    funext u
    change assemble f (u.1.1,m.splice W r j
      (F u.1.1 + (u.2:ℂ) • b.profile,u.1.2)) = _
    rw [he]
    rfl
  refine ⟨π,g,hπ,hg,hw',hpj,?_⟩
  rw [← hpj,← Measure.map_map (measurable_project t) hπ,hw']
  exact m.project_law W φ b.i r j t q.N hp

end Critical.ScoreNoise.Replay
