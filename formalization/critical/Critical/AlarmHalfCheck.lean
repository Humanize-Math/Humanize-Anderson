import Critical.AlarmHalfRead
import Critical.AlarmHalfInitial
import Critical.AlarmHalfDomain

/-! A small scalar output of the stopped physical course implies both
the full prefix bound and the microscopic mass window. No prior mass
window or safety hypothesis is used in this implication. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfCheckInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open MeanPath
variable {R : ℝ} (m W φ)

def threshold (φ : UnitTorusMollifier) (L B R : ℝ) :=
  massLimit (L+1) B (4*R) φ.exists_initialNoiseTest_scale.choose

theorem accept (hr : 0 < R) (hJ : threshold φ L B R < J)
    (hd : β ≤ 10*q.δ) (p : Record.Point M L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hs : Start φ (Seed.copy W 0) q.half.setup (L+1) B M p.i)
    (hf : Fits q.half.setup M ⌊p.i.length⌋₊ m.half.width.B)
    (hu : 2*(φ.radius+3) < Real.exp p.i.length)
    (hx : |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2)/1000)
    (hG : matrixCube p.G (1/Real.sqrt p.i.length)) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
      (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r
    Small P R a → Domain W φ m L B J (4*R) a := by
  intro a ha
  have hM : M ≤ 2*N := p.size.length.ge.trans h.high
  obtain ⟨s⟩ := hs.grid_exists
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let a' := Alarm.physical W φ m.half (L+1) B M p.i p.c ξ
    (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 s
  have hd' : β/2 ≤ 10*q.half.δ := by
    change β/2 ≤ 10*q.δ
    linarith only [hd,q.beta]
  have hc : ∀ i ≤ s.k, ContinuousOn (heightAt a' P i) (s.arc i) := by
    intro i hi
    apply (m.half.track_continuous W φ q.half p s hs hf hp hd' i hi).congr
    intro t he
    exact (m.half.track_supply W φ q.half p s hs hf hp hd' ξ hi he).symm
  have hb := ha.below hr (continuous (r₁ := r) hM hc)
  refine ⟨fun i hi _ => hb i hi.le,M,N,p,r,h,ht,hp,?_,hx,hG,rfl⟩
  have h₀ : |heightAt a P 0 (r.logPoint 0)| ≤ 4*R*p.g^2 :=
    (hb 0 (Nat.zero_le _) _ (r.arc_left 0)).le
  have he : r.logPoint 0 = s.logPoint 0 := by
    simp only [Mesh.logPoint,min_eq_left (Nat.zero_le _),r.start,s.start]
  rw [he] at h₀
  have hi : |m.half.track W φ q.half p s hs 0 (s.logPoint 0)| ≤ 4*R*p.g^2 := by
    rw [m.half.track_supply W φ q.half p s hs hf hp hd' ξ (Nat.zero_le _) (s.arc_left 0)]
    exact h₀
  rw [show Real.exp p.i.length = 1/p.i.ε from Real.exp_log (one_div_pos.mpr p.i.positive),
    lt_div_iff₀ p.i.positive,mul_comm] at hu
  have hD := φ.exists_initialNoiseTest_scale.choose_spec.2 _ p.i.positive hu
  exact (m.half.recover_mass W φ q.half p s hs hf hp hd' hD hi).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hJ (sq_pos_of_pos p.g_positive))
      (sq_pos_of_pos p.i.positive))

end Critical.Shield.Method.Half

