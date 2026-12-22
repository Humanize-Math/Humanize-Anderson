import Critical.AlarmHalfTransfer

/-! A record uses one actual kinetic matrix and one mass. The mesh
length may be any admissible number between half and all of the cutoff
length. All its tests are obtained from the full-length estimates. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfDomainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def Domain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ)
    (a : Course (Space Ω) m) : Prop :=
  BeforeCap P A a ∧
  ∃ (M N : ℝ) (p : Record.Point M L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B ∧ Principal p.kinetic ∧
    |p.c-1| < J*p.g^2/p.i.ε^2 ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2)/1000 ∧
    matrixCube p.G (1/Real.sqrt p.i.length) ∧
    a = Alarm.physical W φ m (L+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
      (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r

theorem Domain.record {a : Course (Space Ω) m} (u : Domain W φ m L B J A a) :
    WideRecord W φ m L B J a := by
  obtain ⟨_,M,N,p,r,h,ht,hp,hc,hx,hG,rfl⟩ := u
  have hf : Record.Corridor p.i.length p.i := by rw [p.size.length]; exact p.size
  refine ⟨hf,⟨p.c,?_,hc⟩,p.G,matrixCube_of_upper p.symm p.cube,hG,rfl,rfl⟩
  exact ⟨N,p.i,p.i.y*Real.sqrt p.G.det/p.i.length - 1,p.G,matrixCube_of_upper p.symm p.cube,
    h.good.2.1.1,r,ht,h,hp,point_mass p.size.length p.mass,by linarith only [hx,q.beta],rfl⟩

theorem range (hp : PeelControl W φ q.half m.half L B J rates e)
    (hs : Trajectory.Chart.SeedRange φ (Seed.copy W 0) (β/2) L B)
    (hd : β ≤ 10*q.δ) (hA : A ≤ rates.height φ (β/2) J) :
    SurveyRange W φ m L B J (Domain W φ m L B J A) rates e := by
  obtain ⟨T,ht⟩ := hs q.half
  refine ⟨fun _ h => h.record,fun K hK => ?_⟩
  filter_upwards [hp K hK,eventually_ge_atTop T,Shield.fits q.half.setup m.half.width.B]
    with n he hn hf
  intro a ha hu j hj hprior t hy
  obtain ⟨hbc,M,N,p,r,h,fit,principal,hm,hx,hG,rfl⟩ := hu
  have hlen : p.i.length = M := p.size.length
  have heq : M = n := hlen.symm.trans ha
  clear ha
  subst n
  have h' := (ht M hn p.i hlen.ge (by linarith only [hlen,p.i.length_pos]) p.size.strength).1
  obtain ⟨s⟩ := h'.grid_exists
  let a' := Alarm.physical W φ m.half (L+1) B M p.i p.c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
    (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 s
  have ha' : AdmissibleRecord W φ q.half m.half L B J a' :=
    ⟨M,p,s,h',hf p.i hlen.ge,principal,by change β/2 ≤ 10*q.δ; linarith only [hd,q.beta],
      hm,hx,hG,rfl⟩
  have hM : M ≤ 2*N := hlen.ge.trans h.high
  have htr := transfer (s₁ := s) hM hj hy hbc hprior hA
  have hu' := he a' hlen ha' j (common r s hM hj).1 t (included r s hM hj hy) htr.1 htr.2
  exact costs (s₁ := s) hM hj hu'

end Critical.Shield.Method.Half

