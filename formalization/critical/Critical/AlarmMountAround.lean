import Critical.AlarmMountBody
import Critical.AlarmTiltSmall

/-! A displaced mass within a fixed neighborhood can use a reading
at the original point if the coupling and kinetic matrix agree. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfMountAroundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}



variable {R : ℝ} (m W φ)

def Related (β : ℝ) (p z : Record.Point N L) : Prop :=
  p.i = z.i ∧ p.G = z.G ∧ |z.c-p.c| ≤ Real.sqrt (β/2)

def Around (R B : ℝ) (p : Record.Point N L) : Prop :=
  ∃ c : ℝ, |c| ≤ L*Real.exp (2*N) ∧ |c-p.c| ≤ Real.sqrt (β/2) ∧
    One W φ m R (L+1) B N p.i c (p.i.y*Real.sqrt p.G.det/N - 1)
      (matrixCube_of_upper p.symm p.cube)

variable {m W φ}

theorem One.around (p z : Record.Point N L)
    (h : One W φ m R (L+1) B N z.i z.c (z.i.y*Real.sqrt z.G.det/N - 1)
      (matrixCube_of_upper z.symm z.cube))
    (hr : Related β p z) : Around m W φ R B p := by
  refine ⟨z.c,z.mass,hr.2.2,?_⟩
  rcases p with ⟨i,c,G,_,_,_,_⟩
  rcases z with ⟨j,d,H,_,_,_,_⟩
  have he : i = j := hr.1
  have hf : G = H := hr.2.1
  subst j H
  exact h

theorem Related.refl (p : Record.Point N L) : Related β p p :=
  ⟨rfl,rfl,by rw [sub_self,abs_zero]; exact Real.sqrt_nonneg _⟩

theorem Around.runs {p : Record.Point N L}
    (hu : Around m W φ R B p) (hr : 0 < R) (hJ : threshold φ L B R < J)
    (hd : β ≤ 10*q.δ) (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hs : Start φ (Seed.copy W 0) q.half.setup (L+1) B N p.i)
    (hf : Fits q.half.setup N ⌊p.i.length⌋₊ m.half.width.B)
    (hv : 2*(φ.radius+3) < Real.exp p.i.length)
    (hx : |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2)/1000)
    (hG : matrixCube p.G (1/Real.sqrt p.i.length)) :
    ∃ c : ℝ, |c| ≤ L*Real.exp (2*N) ∧ |c-p.c| ≤ Real.sqrt (β/2) ∧
      Trajectory.Chart.RunsIn W φ (Domain W φ m L B J (4*R)) (L+1) B N p.i c
        (p.i.y*Real.sqrt p.G.det/N - 1) (matrixCube_of_upper p.symm p.cube) := by
  obtain ⟨c,hm,hc,hu⟩ := hu
  let z := Vary.atMass p c hm
  let x := p.i.y*Real.sqrt p.G.det/N - 1
  obtain ⟨h₁,h₂⟩ := one_check m W φ hr hJ hd z x
    (by linarith only [p.i.length_pos,p.size.length]) hp hs hf hv hu
  refine ⟨c,hm,hc,fun hn r => ⟨h₂ hn r,N,N,z,r,h,ht,hp,h₁,hx,hG,?_⟩⟩
  change _ = Alarm.physical W φ m (L+1) B N p.i c
    (p.i.y*Real.sqrt p.G.det/p.i.length - 1) (matrixCube_of_upper p.symm p.cube) hn r
  rw [p.size.length]

theorem threshold_mono (hl : 0 < L) (hb : 0 < B) (ha : R ≤ A) :
    threshold φ L B R ≤ threshold φ L B A := by
  unfold threshold massLimit
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [ha]) (by positivity)) (Real.exp_pos _).le

end Critical.Shield.Method.Half
