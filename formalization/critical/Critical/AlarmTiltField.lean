import Critical.AlarmTiltGaussian
import Critical.RadialCompareUpdate

/-! A constant change in mass can be paid for entirely at the initial
input. On the agreement event the subsequent decisions use the same
operator and the same independent noise at every radius. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


open MeanPath MeanPath.Sync VaryMass

variable (m W) (a : RealAxis.HeatSymbol) (hn' : 0 < n)

private theorem mask_eq (p b : Choice (Space Ω)) (d : Density) {w : ℝ} (hw : 0 < w)
    (η : Space Ω → C(UnitTorus,ℝ)) (y z : Space Ω)
    (hf : p.F y = b.F z) (he : η y = η z) :
    p.mask d hw η y = b.mask d hw η z := by
  apply ContinuousMap.ext
  intro x
  change ψ (p.smooth d hw y x + j₀ (η y x)) = ψ (b.smooth d hw z x + j₀ (η z x))
  rw [Choice.smooth,Choice.smooth,hf,he]

private theorem choose_eq (j : ℕ) {t : ℝ} (ht : 0 < t) (u v : Sample (Space Ω))
    (y z : Space Ω) (hy : y.1 = z.1) (ha : u.A y = v.A z) :
    Sync.decision W m a j ht n u y = Sync.decision W m a j ht n v z := by
  unfold Sync.decision
  apply mask_eq
  · funext x
    simp only [Frozen.guarded,Probes.run,ha]
  · exact congrArg (aux m.d.φ W j n _) hy

theorem phases (r : Mesh q.setup N τ) (u v : Sample (Space Ω))
    (y z : Space Ω) (hy : y.1 = z.1) (hr : u.ref = v.ref)
    (hu : u.V y = v.V z) (j : ℕ) :
    let f := m.rule W r a n
    (VaryMass.phase r hn' f u j).V y = (VaryMass.phase r hn' f v j).V z := by
  let f := m.rule W r a n
  induction j with
  | zero => exact hu
  | succ j ih =>
    let b := VaryMass.phase r hn' f u j
    let d := VaryMass.phase r hn' f v j
    have hh : b.ref = d.ref := (f.principal r hn' u j).trans
      (hr.trans (f.principal r hn' v j).symm)
    have hA : b.A y = d.A z := by
      ext w : 1
      rw [Sample.apply,Sample.apply,hh,show b.V y = d.V z from ih]
    exact (Sync.update hn' a u W m r j y).trans ((congrArg₂ (· + ·) ih
      (congrArg (fun T => Screen.correction q.setup.M (r.t (j+1)) (Sync.heat (r.pos (j+1)) hn')
        (Screen.multiplication T)) (choose_eq (n := n) (m := m) (W := W) a j
        (r.pos (j+1)) b d y z hy hA))).trans
      (Sync.update hn' a v W m r j z).symm)

variable (φ B ρ)

private theorem initial (c d t : ℝ) (u : Kinetic) (z : Space Ω)
    (he : coupling ρ.strength ρ.ε*t = c-d)
    (h₁ : z ∉ changed φ (Seed.copy W 0) B ρ)
    (h₂ : move t z ∉ changed φ (Seed.copy W 0) B ρ) :
    (sample φ (Seed.copy W 0) B ρ d u).V z =
      (sample φ (Seed.copy W 0) B ρ c u).V (move t z) := by
  let F := Resampling.field φ (Seed.copy W 0) ρ
  have ha : F (move t z) = F z + ContinuousMap.const UnitTorus (t:ℂ) := by
    ext x
    simp only [F,Resampling.field,move,ContinuousMap.add_apply,ContinuousMap.const_apply,
      Complex.ofReal_add,add_assoc]
  rw [Seed.agrees _ _ _ _ _ _ (not_not.mp h₁),Seed.agrees _ _ _ _ _ _ (not_not.mp h₂)]
  change fixedMassPerturbation _ _ _ (F z) = fixedMassPerturbation _ _ _ (F (move t z))
  rw [ha,fixedMassPerturbation,fixedMassPerturbation,torusScaledNoiseOperator,
    torusScaledNoiseOperator,map_add,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply,
    torusMultiplication_const,smul_add,smul_smul,← Complex.ofReal_mul,he]
  simp only [Complex.ofReal_sub,sub_smul,ContinuousLinearMap.one_def]
  abel

variable (hG hn r₁ c x)

theorem scalar (d t : ℝ) (he : coupling ρ.strength ρ.ε*t = c-d)
    (j : ℕ) (u : ℝ) (z : Space Ω) (h₁ : z ∉ changed φ (Seed.copy W 0) B ρ)
    (h₂ : move t z ∉ changed φ (Seed.copy W 0) B ρ) :
    Kernel.constant (courseField (physical W φ m L B N ρ d x hG hn r₁) j u) z =
    Kernel.constant (courseField (physical W φ m L B N ρ c x hG hn r₁) j u) (move t z) := by
  have hi := initial W φ B ρ c d t (matrixKinetic G hG) z he h₁ h₂
  have hh : ((physical W φ m L B N ρ d x hG hn r₁).pre j).V z =
      ((physical W φ m L B N ρ c x hG hn r₁).pre j).V (move t z) :=
    phases (m := m) (W := W) (matrixHeat G hG) hn r₁
      (sample φ (Seed.copy W 0) B ρ d (matrixKinetic G hG))
      (sample φ (Seed.copy W 0) B ρ c (matrixKinetic G hG)) z (move t z) rfl rfl hi j
  unfold Kernel.constant courseField arcPotential
  rw [hh]
  rfl

end Critical.Shield.Method.Tilt
