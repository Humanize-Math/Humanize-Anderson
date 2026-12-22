import Critical.TransitEndLower
import Critical.TransitCourse

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndModelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {q : Seed.Plan β} (m : Method q.setup) {N L B c x : ℝ}
  (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))


open Decay

/-- All full updates taken together have a bounded conjugation cost
at the terminal radius. -/
theorem end_prepared (c x : ℝ) (h₂ : 2 ≤ (⌊i.length⌋₊:ℝ))
    (hf : (r.k:ℝ)*Decay.fee q.setup.M ⌊i.length⌋₊ ≤ 1) (ω : Space Ω) :
    let b := physical W φ m L B N i c x hG hn r
    Prepared ((b.pre r.k).V ω) (Real.sqrt (r.t r.k)) 1 := by
  intro b
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let p := (m.rule W r (matrixHeat G hG) ⌊i.length⌋₊).paint r hn d
  let w := Real.sqrt (r.t r.k)
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hi (j : ℕ) (hj : j ≤ r.k) :
      Prepared (((p.flow r hn).before d j).V ω) w ((j:ℝ)*Decay.fee q.setup.M ⌊i.length⌋₊) := by
    induction j with
    | zero =>
      rw [Flow.before,Nat.cast_zero,zero_mul]
      exact Decay.initial φ (Seed.copy W 0) B i c (matrixKinetic G hG) ω w
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have ht : r.t (j+1) ≤ 2*w^2 := by
        rw [show w^2 = r.t r.k from Real.sq_sqrt (r.pos _).le]
        exact (r.increasing hj le_rfl).trans (by linarith only [r.pos r.k])
      intro ψ k g h₁
      exact Prepared.add (ih (Nat.le_of_succ_le hj))
        (Decay.layer p r hn d h₂ hw j ht (fun _ => true) ω) g h₁
  intro ψ k g h₁
  exact Prepared.mono (hi r.k le_rfl) hf g h₁

structure TerminalSample {m : Method q.setup} (b : Course (Space Ω) m) (ω : Space Ω) : Prop where
  lower : ∀ {τ : ℝ}, 0 < τ → τ ≤ b.finalTime →
    Screen.Lower Screen.iso (Screen.form ((b.pre b.r.k).A ω)) τ (5*q.setup.δ)
  prepared : Prepared ((b.pre b.r.k).V ω) (Real.sqrt b.finalTime) 1
  layers : Nonempty (Rings.Layered ((b.pre b.r.k).A ω) q.setup.M ⌊b.i.length⌋₊ b.r.k)

theorem terminal_sample (h₂ : 2 ≤ (⌊i.length⌋₊:ℝ))
    (hf : (r.k:ℝ)*Decay.fee q.setup.M ⌊i.length⌋₊ ≤ 1) (hk : 0 < r.k)
    (near : matrixCube G ((10*q.setup.δ)/256))
    (ho : (physical W φ m L B N i c x hG hn r).Origin W φ L B) (ω : Space Ω) :
    TerminalSample (physical W φ m L B N i c x hG hn r) ω := by
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let p := (m.rule W r (matrixHeat G hG) ⌊i.length⌋₊).paint r hn d
  have hd : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  refine ⟨?_,end_prepared W φ m i r hn hG c x h₂ hf ω,
    ⟨Rings.layered φ (Seed.copy W 0) hG B i c p r hn ω r.k⟩⟩
  exact fun {_} ht hu => end_lower ho hk ω (matrixHeat_near hG hd near) ht hu

variable {m} {b : Course (Space Ω) m} {ω : Space Ω}

theorem TerminalSample.inverse (h : TerminalSample b ω) :
    ∃ p : Stage Screen.iso ((b.pre b.r.k).A ω) b.finalTime (5*q.setup.δ),
      b.plainVector ω = p.R zeroMode := by
  have ht := b.r.pos b.r.k
  have hd : 0 < 5*q.setup.δ := by have := q.setup.pos; positivity
  obtain ⟨p⟩ := Alarm.stage (b.pre b.r.k) ω ht hd (h.lower ht le_rfl)
  refine ⟨p,?_⟩
  have hu : ∃ U, IsDomainInverse (Local.op Screen.iso ((b.pre b.r.k).A ω) b.finalTime) U :=
    ⟨p.R,p.eqn⟩
  rw [Course.plainVector,← Screen.corr_iso (show 0 < b.finalTime from ht)]
  change resolved (Local.op Screen.iso ((b.pre b.r.k).A ω) b.finalTime) zeroMode = _
  rw [resolved,dif_pos hu,hu.choose_spec.unique p.eqn]

end Critical.Shield.Method
