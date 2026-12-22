import Critical.AlarmWideBounds
import Critical.AlarmOffFixed

/-! The numerical stopping condition is required only on the current
arc of a trajectory whose preceding tests were accepted. It does not
include any bound on the probability of the current event. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance alarmWideDomainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}
  {a : Course (Space Ω) m} {H M : ℝ}
open Alarm.Mass Alarm.Mass.Force Set OffBall.Source.Scan

def BeforeCap (P : ProbabilityMeasure Ω) (A : ℝ) (a : Course (Space Ω) m) : Prop :=
  ∀ j < a.r.k, priorSafe a P j → ∀ t ∈ a.r.arc j,
    |heightAt a P j t| < A*a.i.variance

theorem BeforeCap.prefix {A : ℝ} (h : BeforeCap P A a) {j : ℕ} (hj : j < a.r.k)
    (hp : priorSafe a P j) :
    withinCap a P (A*a.i.variance) (j+1) :=
  fun i hi => h i (hi.trans_le hj) (fun l hl => hp l (hl.trans_le (Nat.le_of_lt_succ hi)))

def WideDomain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J A : ℝ)
    (a : Course (Space Ω) m) : Prop :=
  WideRecord W φ m L B J a ∧ BeforeCap P A a

theorem wide_recorded {A : ℝ} (p : Record.Point N L)
    (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (fit : Fits q.setup N ⌊p.i.length⌋₊ m.width.B)
    (hg : matrixCube p.G (1/16))
    (hx : |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000)
    (hn : matrixCube p.G (1/Real.sqrt p.i.length))
    (hc : |p.c-1| < J*p.g^2/p.i.ε^2)
    (h₀ : 0 < (⌊p.i.length⌋₊:ℝ)) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/N-1)
      (matrixCube_of_upper p.symm p.cube) h₀ r
    BeforeCap P A a → WideDomain W φ m L B J A a := by
  intro a ha
  have he : N = p.i.length := p.size.length.symm
  have hf : Record.Corridor p.i.length p.i := by rw [← he]; exact p.size
  have h₁ : p.i.y*Real.sqrt p.G.det/N-1 = p.i.y*Real.sqrt p.G.det/p.i.length-1 :=
    congrArg (fun t => p.i.y*Real.sqrt p.G.det/t-1) he
  refine ⟨⟨hf,⟨p.c,?_,hc⟩,p.G,matrixCube_of_upper p.symm p.cube,hn,rfl,h₁⟩,ha⟩
  exact ⟨N,p.i,p.i.y*Real.sqrt p.G.det/N-1,p.G,matrixCube_of_upper p.symm p.cube,h₀,r,
    fit,h,recorded_principal p hg,point_mass p.size.length p.mass,by rw [h₁]; exact hx,rfl⟩

theorem wide_terminal {A : ℝ} {i : Cutoff} {c : ℝ}
    (r : Mesh q.setup N (micro (L+1) B i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N i)
    (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B) (hi : Record.Corridor i.length i)
    (hx : |i.y/i.length - 1| ≤ 2*β/1000) (hc : |c-1| < J*i.variance/i.ε^2)
    (hm : J*i.variance ≤ L+1)
    (h₀ : 0 < (⌊i.length⌋₊:ℝ)) (hg : matrixCube (1:KineticMatrix) (1/8)) :
    let a := Alarm.physical W φ m (L+1) B N i c (i.y/i.length-1) hg h₀ r
    BeforeCap P A a → WideDomain W φ m L B J A a := by
  intro a ha
  have hn : matrixCube (1:KineticMatrix) (1/Real.sqrt i.length) := by
    intro l k
    rw [sub_self,abs_zero]
    positivity
  have h₁ : i.y/i.length-1 = i.y*Real.sqrt (1:KineticMatrix).det/i.length-1 := by simp
  refine ⟨⟨hi,⟨c,?_,hc⟩,1,hg,hn,rfl,h₁⟩,ha⟩
  exact ⟨N,i,i.y/i.length-1,1,hg,h₀,r,fit,h,free_principal,
    hc.le.trans (div_le_div_of_nonneg_right hm (sq_nonneg _)),hx,rfl⟩

end Critical.Shield.Method

